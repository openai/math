module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ActorBasic

/-!
# Patching along time bands; Frobenius and speed arithmetic
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Phase

lemma prime_large (p : Nat.Primes) : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt

lemma prime_pos (p : Nat.Primes) : (0:ℝ) < p := lt_trans zero_lt_one (prime_large p)

lemma continuous_wave (p : Nat.Primes) (j) : Continuous (wave p j) :=
  continuous_const.mul continuous_id'.neg.rexp

lemma length_mono {I J : NonemptyInterval ℝ} (h : I ≤ J) : I.length ≤ J.length :=
  sub_le_sub h.2 h.1

def strip (p : Nat.Primes) := Ico 0 (period p)

section
variable {R : Type*} [Ring R] {t : Events ℝ R}

/-- Patching along events within the time strip. -/
lemma patch (ht : t (strip p) = 1) {B} (P : R → Prop)
    (hz : P 0) (ha : ∀ ⦃a b⦄, P a → P b → P (a+b))
    (h : ∀ x ∈ closure (B ∩ strip p),
      ∃ U ∈ 𝓝 x, ∀ V, MeasurableSet V → V ⊆ U → V ⊆ B → P (t V)) :
    P (t B) := by
  by_cases hb : MeasurableSet B
  swap
  · rw [t.not_measurable hb]; exact hz
  have hb' : IsCompact (closure (B ∩ strip p)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans Ico_subset_Icc_self) isClosed_Icc)
  let F := fun S => ∃ U, S ⊆ U ∧ MeasurableSet U ∧
    ∀ V, MeasurableSet V → V ⊆ U → V ⊆ B → P (t V)
  suffices F (closure (B ∩ strip p)) by
    obtain ⟨U,hu,-,hv⟩ := this
    unfold strip at ht
    simpa only [t.inter hb measurableSet_Ico,ht,mul_one] using
      hv _ (hb.inter measurableSet_Ico) (subset_closure.trans hu) inter_subset_left

  refine hb'.induction_on ?_ ?_ ?_ ?_
  · refine ⟨∅,subset_rfl,MeasurableSet.empty,fun V _ hv _ => ?_⟩
    rw [subset_empty_iff.mp hv,t.empty]; exact hz
  · rintro _ _ hs ⟨U,hu,h⟩; exact ⟨U,hs.trans hu,h⟩
  · rintro _ _ ⟨U,hU,mu,hu⟩ ⟨U',hU',mu',hu'⟩
    refine ⟨U ∪ U',union_subset_union hU hU',mu.union mu',fun V mv hv hb => ?_⟩
    rw [← inter_union_sdiff V U,t.union_of_disjoint (mv.inter mu) (mv.diff mu) (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2)]
    exact ha (hu _ (mv.inter mu) inter_subset_right (inter_subset_left.trans hb))
      (hu' _ (mv.diff mu) (fun _ hx => (mem_union _ _ _ |>.mp (hv hx.1)).resolve_left hx.2) (sdiff_subset.trans hb))
  · intro x hx
    obtain ⟨U,hu,hv⟩ := h x hx
    exact ⟨interior U,mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hu),
      interior U,subset_rfl,isOpen_interior.measurableSet,
      fun V mv h => hv V mv (h.trans interior_subset)⟩

lemma patch_one (ht : t (strip p) = 1) (P : R → Prop)
    (hz : P 0) (ha : ∀ ⦃a b⦄, P a → P b → P (a+b))
    (h : ∀ x ∈ Icc 0 (period p),
      ∃ U ∈ 𝓝 x, ∀ V, MeasurableSet V → V ⊆ U → P (t V)) :
    P 1 := by
  rw [← t.univ]
  refine patch ht P hz ha (fun x hx => ?_)
  obtain ⟨U,hu,hv⟩ := h x
    (closure_minimal (inter_subset_right.trans Ico_subset_Icc_self) isClosed_Icc hx)
  exact ⟨U,hu,fun V mv hs _ => hv V mv hs⟩

end

abbrev phi (j : ℤ) : TiltInt p ≃+* TiltInt p := TiltInt.phi ^ j

lemma phi_add (i j) (a : TiltInt p) : phi (i+j) a = phi i (phi j a) := by
  rw [phi,zpow_add];rfl

lemma phi_cancel (i) (a : TiltInt p) : phi (-i) (phi i a) = a := by
  rw [← phi_add,neg_add_cancel,phi,zpow_zero];rfl

lemma phi_nat (k : ℕ) (a : TiltInt p) :
    phi k a = a ^ ((p:ℕ)^k) := by
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    rw [Nat.cast_succ,add_comm,phi_add,ih,phi,zpow_one,TiltInt.phi_apply,← pow_mul,pow_succ]

/-- A finite tilt valuation. -/
def Mark (a : TiltInt p) (v : ℝ) := Tilt.v a.val = ↑v

lemma mark_exists {a : TiltInt p} (ha : a ≠ 0) : ∃ v, Mark a v := by
  have h := Tilt.v.ne_top_iff.mpr (fun h => ha (Subtype.ext h))
  exact ⟨_,(WithTop.coe_untop _ h).symm⟩

namespace Mark
variable {a : TiltInt p} {v : ℝ} (h : Mark a v)
include h

lemma val : Tilt.v a.val = ↑v := h

lemma ne : a ≠ 0 := by
  rintro rfl
  simp [Mark] at h

lemma nonneg : 0 ≤ v :=
  WithTop.coe_le_coe.mp ((show (0 : WithTop ℝ) ≤ Tilt.v a.val from
    (valp_nonneg p).mpr a.property).trans h.val.le)

lemma unique {v'} (h' : Mark a v') : v = v' :=
  WithTop.coe_eq_coe.mp (h.val.symm.trans h'.val)

lemma sharp : valp p (TiltInt.sharp a).val = ↑v :=
  (Tilt.valp_sharp _).trans h.val

lemma pow (k : ℕ) : Mark (a^k) (k*v) := by
  change Tilt.v (a.val^k) = _
  rw [AddValuation.map_pow,h.val]
  exact_mod_cast (nsmul_eq_mul k v)

lemma up (k : ℕ) : Mark (phi k a) (p^k*v) := by
  rw [phi_nat]; simpa using h.pow ((p:ℕ)^k)


lemma root (k : ℕ) : Mark (phi (-(k:ℤ)) a) (v / p^k) := by
  obtain ⟨u,hu⟩ := mark_exists ((map_ne_zero_iff _ (phi (-(k:ℤ))).injective).mpr h.ne)
  have hh := hu.up k
  rw [← phi_add,add_neg_cancel,phi,zpow_zero] at hh
  rw [h.unique hh,mul_div_cancel_left₀ _ (pow_pos (prime_pos p) k).ne']
  exact hu

lemma rotate (j : ℤ) : Mark (phi j a) (p^j*v) := by
  rcases j.eq_nat_or_neg with ⟨k,rfl|rfl⟩
  · rw [zpow_natCast]; exact h.up k
  rw [zpow_neg,zpow_natCast,← div_eq_inv_mul]
  exact h.root k

end Mark


section
variable {C₀ : Type*} [Category* C₀] [Abelian C₀] {X : C₀}
    {t : Events ℝ (End X)} {S T : Subobject X} {z : End X}

lemma patch_on (ht : t (strip p) = 1) {B} {x : El X} (hx : x ∈ reach (t B))
    (P : El X → Prop) (hz : P 0) (ha : ∀ ⦃a b⦄, P a → P b → P (a+b))
    (h : ∀ s ∈ closure (B ∩ strip p),
      ∃ U ∈ 𝓝 s, ∀ V, MeasurableSet V → V ⊆ U → V ⊆ B → P (t V ❯ x)) :
    P x := by
  have h' := patch ht (fun e => P (e ❯ x)) (by simpa) (fun _ _ hu hv => by
    rw [add_act]; exact ha hu hv) h
  rwa [(mem_reach_idem (t.idempotent _)).mp hx] at h'


end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
