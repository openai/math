module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Catalog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Motion

/-!
# Discreteness and existence of cyclotomic layers

The J-invariant layer already has ε−1 as uniformizer, using untilting.
For smaller fixing subgroups this implies discreteness by products.
As the layers grow their stabilizers shrink to the identity.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc

open Common Common.Hodge WeilGroup Topology Filter

variable {p : Nat.Primes}

private lemma discrete_J {x : TiltInt p} (hx : x ∈ layer (J p)) (hx0 : x ≠ 0) :
    ∃ n : ℕ, v x = ↑(n * depth p) := by
  rw [← fixField_bot] at hx
  exact (uniformizer_param p).discrete_layer (v_param p) hx hx0

namespace Chart

instance : OrderBot (Chart p) where
  bot := {
    S := J p
    sub := .rfl
    t := param p
    mem := layer_param .rfl
    wt := depth p
    v_t := v_param p
    pos := depth_pos p
    minimal := by rw [← fixField_bot]; exact (uniformizer_param p).minimal_layer
  }
  bot_le A := A.H_le_J

instance : Inhabited (Chart p) := ⟨⊥⟩

variable (p)
lemma bot_t : (⊥ : Chart p).t = param p := by rfl
lemma bot_wt : (⊥ : Chart p).wt = depth p := by rfl
lemma bot_H : (⊥ : Chart p).H = J p := by rfl

end Chart

/-- Representatives of S/T when finite. -/
structure Reps (S T : Subgroup (WeilGroup p)) where
  ι : Type
  [fin : Fintype ι]
  elt : ι → WeilGroup p
  mem : ∀ i, elt i ∈ S
  inj : ∀ i j, (elt i)⁻¹ * elt j ∈ T → i = j
  perm_err : ∀ g ∈ S, ∃ π : Equiv.Perm ι, ∀ i, (elt (π i))⁻¹ * (g * elt i) ∈ T
  [ne : Nonempty ι]

attribute [instance] Reps.fin Reps.ne

variable {S T : Subgroup (WeilGroup p)}

lemma exists_reps (hc : IsCompact (S : Set (WeilGroup p)))
    (h : ∀ᶠ g in 𝓝 1, g ∈ S → g ∈ T) : Nonempty (Reps S T) := by
  let K := T.subgroupOf S
  have : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have : Finite (S ⧸ K) := K.quotient_finite_of_isOpen <|
    K.isOpen_of_mem_nhds (g := 1) (by
      filter_upwards [(continuous_subtype_val.tendsto (1:S)).eventually h] with g hg
      exact hg g.property)
  let := Fintype.ofFinite (S ⧸ K)
  refine ⟨{ ι := S ⧸ K
            elt := fun i => i.out.val
            mem := fun i => i.out.property
            inj := ?_
            perm_err := ?_ }⟩
  · intro i j hij
    change i.out⁻¹ * j.out ∈ K at hij
    exact (QuotientGroup.out_eq' i).symm.trans
      ((QuotientGroup.eq.mpr hij).trans (QuotientGroup.out_eq' j))
  · intro g hg
    let a : S := ⟨g,hg⟩
    refine ⟨MulAction.toPerm a, fun i => ?_⟩
    change (a • i).out⁻¹ * (a * i.out) ∈ K
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact congrArg (a • ·) (QuotientGroup.out_eq' i).symm

lemma ev_fix {x : TiltInt p} (hx : x ∈ SepInt p) :
    ∀ᶠ g in 𝓝 1, g ∈ J p → g ∈ fix x := by
  have ht : Tendsto gal (𝓝 (1 : WeilGroup p)) (𝓝 1) := map_one gal ▸ gal.continuous.tendsto 1
  filter_upwards [ht.eventually (eventually_stab hx)] with g hg hm
  exact ⟨hm.1, hg (mem_J.mp hm).2⟩

namespace Chart

/-- Finite representatives when (in particular) A ≤ B. -/
def reps (A B : Chart p) : Reps A.H B.H :=
  Classical.choice <| exists_reps A.compact (by
    filter_upwards [ev_fix B.sep] with g hg hm
    exact hg (A.H_le_J hm))

end Chart

namespace Reps
variable (U : Reps S T)

/-- Permutation law for images of a T-fixed element. -/
lemma perm (g : WeilGroup p) (hg : g ∈ S) {x : TiltInt p}
    (hx : ∀ g ∈ T, gal g • x = x) :
    ∃ π : Equiv.Perm U.ι, ∀ i,
      gal g • (gal (U.elt i) • x) = gal (U.elt (π i)) • x := by
  obtain ⟨π,hπ⟩ := U.perm_err g hg
  refine ⟨π, fun i => ?_⟩
  have he := hx _ (hπ i)
  rwa [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at he

lemma norm_mem {x : TiltInt p} (hx : x ∈ layer T) :
    ∏ i, gal (U.elt i) • x ∈ layer S := by
  refine ⟨(SepInt p).prod_mem (fun i _ => smul_mem_sep (gal (U.elt i)) hx.1), ?_⟩
  intro g hg
  obtain ⟨π,hπ⟩ := U.perm g hg hx.2
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv π _ _ hπ

end Reps

namespace Chart

lemma discrete (U : Reps (J p) T) {x : TiltInt p}
    (hx : x ∈ layer T) (hx0 : x ≠ 0) :
    ∃ n : ℕ, v x = ↑(n * (depth p / Fintype.card U.ι)) := by
  have hz : ∏ i, gal (U.elt i) • x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => fun he => hx0 (by simpa using (eq_inv_smul_iff.mpr he)))
  obtain ⟨n,hn⟩ := discrete_J (U.norm_mem hx) hz
  obtain ⟨r,hr⟩ := v_real hx0
  rw [v_prod] at hn
  simp only [v_smul, hr, Finset.sum_const, Finset.card_univ, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul] at hn
  refine ⟨n, ?_⟩
  rw [hr, WithTop.coe_eq_coe, ← mul_div_assoc, ← hn, mul_comm, mul_div_cancel_right₀]
  positivity

lemma of_subgroup (hs : T ≤ J p) (h : ∀ᶠ g in 𝓝 1, g ∈ J p → g ∈ T) :
    ∃ A : Chart p, A.S = (T : Set (WeilGroup p)) := by
  classical
  obtain ⟨U⟩ := exists_reps (compact_fix _) h
  let c := depth p / Fintype.card U.ι
  have hc : 0 < c := div_pos (depth_pos p) (by positivity)
  have ex : ∃ n : ℕ, ∃ x ∈ layer (T : Set (WeilGroup p)), 0 < v x ∧ v x = ↑(n*c) := by
    obtain ⟨n,hn⟩ := discrete U (layer_param hs) (param_ne_zero p)
    exact ⟨n,_, layer_param hs, (v_param p).symm ▸ WithTop.coe_pos.mpr (depth_pos p), hn⟩
  obtain ⟨x,hx,hv,he⟩ := Nat.find_spec ex
  refine ⟨⟨T, hs, x, hx, _, he, WithTop.coe_pos.mp (he ▸ hv), ?_⟩, rfl⟩
  intro y hy hv
  by_cases hz : y = 0
  · simp [hz]
  obtain ⟨n,hn⟩ := discrete U hy hz
  rw [he, hn, WithTop.coe_le_coe]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.find_min' ex ⟨y,hy,hv,hn⟩)) hc.le

private lemma exists_two {x y : TiltInt p} (hx : x ∈ SepInt p) (hy : y ∈ SepInt p) :
    ∃ A : Chart p, x ∈ layer A.S ∧ y ∈ layer A.S := by
  let T := J p ⊓ (fix x ⊓ fix y)
  obtain ⟨A,hA⟩ := of_subgroup (show T ≤ J p from inf_le_left) (by
    filter_upwards [ev_fix hx, ev_fix hy] with g h k m
    exact ⟨m,h m,k m⟩)
  exact ⟨A, hA.symm ▸ ⟨hx,fun _ hg => hg.2.1.2⟩, hA.symm ▸ ⟨hy,fun _ hg => hg.2.2.2⟩⟩

instance : IsDirectedOrder (Chart p) := by
  refine ⟨?_⟩
  intro A B
  obtain ⟨C,h,k⟩ := exists_two A.sep B.sep
  exact ⟨C,C.H_le_fix h,C.H_le_fix k⟩

private lemma dense_int (p) : Dense (SepInt p : Set (TiltInt p)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp (dense p x.val) _ (lt_min hε one_pos)
  obtain ⟨he,he'⟩ := lt_min_iff.mp he
  have yn : ‖y‖ ≤ 1 := by
    rw [dist_comm, dist_eq_norm] at he'
    rw [← sub_add_cancel y x.val]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le he'.le x.property)
  exact ⟨⟨y,yn⟩,hy,he⟩

/-- For any given input, all sufficiently large charts have a layer
element approximating it to the requested precision. -/
lemma eventually_dense (x : TiltInt p) (r : ℝ) :
    ∀ᶠ A : Chart p in atTop, ∃ y ∈ layer A.S, ↑r ≤ v (y-x) := by
  obtain ⟨y,he,hy⟩ := mem_closure_iff_nhds.mp (dense_int p x) _ (eventually_v_sub r x)
  obtain ⟨A,h,-⟩ := exists_two hy hy
  filter_upwards [eventually_ge_atTop A] with B hb
  exact ⟨y,layer_le hb h,he⟩

private lemma sep_H (g : WeilGroup p) (hg : ∀ A : Chart p, g ∈ A.H) : g = 1 := by
  refine WeilGroup.ext ?_ (hg ⊥).1
  refine ext_Gp fun x => (dense_int p).denseRange_val.induction_on x (isClosed_eq
    (continuous_const_smul _) (continuous_const_smul _)) ?_
  rintro ⟨x,hx⟩
  obtain ⟨A,h,-⟩ := exists_two hx hx
  rw [map_one, one_smul]
  exact (A.H_le_fix h (hg A)).2

lemma eventually_sub {U : Set (WeilGroup p)} (h : U ∈ 𝓝 1) :
    ∀ᶠ A : Chart p in atTop, (A.H : Set (WeilGroup p)) ⊆ U := by
  suffices ∃ A : Chart p, (A.H : Set (WeilGroup p)) ⊆ U by
    obtain ⟨A,hA⟩ := this
    filter_upwards [eventually_ge_atTop A] with B hB g hg
    exact hA (hB hg)
  by_contra! hn
  let t (A : Chart p) := (A.H : Set (WeilGroup p)) ∩ (interior U)ᶜ
  have hc (A) : IsCompact (t A) := A.compact.inter_right isOpen_interior.isClosed_compl
  have hd : Directed (· ⊇ ·) t := by
    intro A B
    obtain ⟨C,h,k⟩ := exists_ge_ge A B
    exact ⟨C, fun _ m => ⟨h m.1,m.2⟩, fun _ m => ⟨k m.1,m.2⟩⟩
  have ne (A) : (t A).Nonempty := by
    obtain ⟨g,hg,ng⟩ := Set.not_subset.mp (hn A)
    exact ⟨g,hg,fun m => ng (interior_subset m)⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd ne hc
    (fun A => (hc A).isClosed)
  rw [Set.mem_iInter] at hg
  have e := sep_H g (fun A => (hg A).1)
  exact (hg ⊥).2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr h)

end Chart

lemma nhds_stable {α : Type*} {f : WeilGroup p → α}
    {s : Set (WeilGroup p)} (hs : IsCompact s) (hf : IsLocallyConstant f) :
    ∀ᶠ g in 𝓝 1, ∀ x ∈ s, f (x*g) = f x := by
  have ho : IsOpen {z : WeilGroup p × WeilGroup p | f (z.1*z.2) = f z.1} := by
    refine isOpen_iff_mem_nhds.mpr (fun z hz => ?_)
    filter_upwards [continuous_mul.continuousAt (x := z) |>.eventually (hf.eventually_eq _),
      continuous_fst.continuousAt (x := z) |>.eventually (hf.eventually_eq _)]
       with y h k
    exact h.trans (hz.trans k.symm)
  obtain ⟨_,_,_,hv,hu,h1,h⟩ := generalized_tube_lemma hs (isCompact_singleton (x := 1)) ho
    (by rintro ⟨x,g⟩ ⟨-,rfl : g = 1⟩; simp)
  filter_upwards [hv.mem_nhds (h1 rfl)] with g hg x hx
  exact h (a := (x,g)) ⟨hu hx,hg⟩

namespace Chart

variable (A : Chart p) {α : Type*}

/-- Constant on the right H-cosets. -/
@[expose] def Stable (f : WeilGroup p → α) : Prop :=
  ∀ g ∈ A.H, ∀ x, f (x*g) = f x

lemma Stable.mono {A B : Chart p} {f : WeilGroup p → α} (hf : A.Stable f) (h : A ≤ B) :
    B.Stable f := fun g hg => hf g (h hg)

lemma eventually_stable {f : WeilGroup p → α} {a : α} (hf : IsLocallyConstant f)
    (hc : IsCompact {g | f g ≠ a}) :
    ∀ᶠ B : Chart p in atTop, B.Stable f := by
  filter_upwards [eventually_sub (nhds_stable hc hf)] with A h g hg x
  by_cases hx : f x ≠ a
  · exact h hg x hx
  by_cases hy : f (x*g) ≠ a
  · simpa using (h (A.H.inv_mem hg) (x*g) hy).symm
  simp only [not_ne_iff] at hx hy
  exact hy.trans hx.symm

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
