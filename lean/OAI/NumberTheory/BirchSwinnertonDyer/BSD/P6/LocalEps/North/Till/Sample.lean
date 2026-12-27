module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Money

/-!
# Integrate two-cochains compatibly

Want a linear functional extending the invariant, natural across coefficient
rings. Use an ultralimit of integer-weighted samples. At finite level, on
any finite list of test functions, the desired functional can just be written
that way by taking a common level-set partition.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


open Filter Topology QModZ

private structure Scan (X : Type) where
  I : Type
  [finite : Fintype I]
  point : I → X
  weight : I → ℕ

attribute [instance] Scan.finite

variable {X : Type}

private def scan {A : Type} [AddCommMonoid A] (u : Scan X) (x : X → A) : A :=
  ∑ i, u.weight i • x (u.point i)

private lemma realize {N : ℕ} [NeZero N] (T : Dual (X → ZMod N)) {F : Type} [Finite F]
    (x : F → X → ZMod N) :
    ∃ u, ∀ j, ofZMod N (scan u (x j)) = T (x j) := by
  classical
  let q : X → (F → ZMod N) := fun a j => x j a
  let I := Set.range q
  choose a ha using (fun i : I => i.2)
  let := Fintype.ofFinite I
  let e (i : I) (b : X) : ZMod N := if Set.rangeFactorization q b = i then 1 else 0
  have t (i) : T (e i) ∈ (ofZMod N).range := by
    rw [ofZMod_range,mem_torsion,← map_nsmul]
    rw [show N • e i = 0 from funext fun _ => by simp [nsmul_eq_mul],map_zero]
  choose w hw using t
  refine ⟨⟨I,a,fun i => (w i).val⟩,fun j => ?_⟩

  have eq : x j = ∑ i : I, (x j (a i)).val • e i := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul,ZMod.natCast_zmod_val,e]
    simp
    exact (congrFun (ha (Set.rangeFactorization q b)) j).symm

  change ofZMod N (∑ i, (w i).val • x j (a i)) = _
  conv_rhs => rw [eq]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul T, ← hw, ← map_nsmul]
  simp [nsmul_eq_mul,mul_comm]

abbrev Locus (p : Nat.Primes) := Fin 2 → Gp p
abbrev ear (p : Nat.Primes) := (ratPlace p).prolong.toRingHom

private abbrev Tests (p : Nat.Primes) := ℕ × Finset (Locus p → ℤ_[p])

private def listen (p : Nat.Primes) (n : ℕ) :
    Dual (Locus p → ZMod (p.1^n)) where
  toFun x := Br.talk (ear p) _ (fun g h => x ![g,h])
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _


private lemma target (f : Tests p) :
    ∃ u : Scan (Locus p), ∀ x ∈ f.2,
      padicStep f.1 (scan u x) = listen p f.1 (PadicInt.toZModPow f.1 ∘ x) := by
  obtain ⟨u,h⟩ := realize (listen p f.1)
    (fun x : f.2 => PadicInt.toZModPow f.1 ∘ x.1)
  refine ⟨u,fun x hx => Eq.trans ?_ (h ⟨x,hx⟩)⟩
  rw [padicStep_apply,scan,map_sum]
  simp only [map_nsmul]; rfl

private def sweep {R : Type} [AddCommMonoid R] (x : Locus p → R) (f : Tests p) : R :=
  scan (target f).choose x

private def net (p : Nat.Primes) : Ultrafilter (Tests p) :=
  by classical exact Ultrafilter.of atTop

variable {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]

abbrev Meter (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :=
  C(Locus p, R) →ₗ[R] R

def Cal (t : Meter p R) : Prop :=
  ∀ x : C(Locus p, R), Tendsto (sweep x) ↑(net p) (𝓝 (t x))

lemma Cal.map {t : Meter p R} {s : Meter p S} (h : Cal t) (k : Cal s)
    [T2Space S] {σ : R →+* S} (c : Continuous σ)
    (x y) (e : ∀ g, σ (x g) = y g) :
    σ (t x) = s y := by
  refine tendsto_nhds_unique (c.continuousAt.tendsto.comp (h x)) ?_
  simp only [map_nsmul,Function.comp_def,sweep,scan,map_sum,e]; exact k y

private lemma exists_cal [T2Space R]
    (b : ∀ x : C(Locus p, R), ∃ S, IsCompact S ∧ ∀ u, scan u x ∈ S) :
    ∃ t : Meter p R, Cal t := by
  have first (x : C(Locus p, R)) :
      ∃ y, Tendsto (sweep x) ↑(net p) (𝓝 y) := by
    obtain ⟨_,c,h⟩ := b x
    obtain ⟨y,_,e⟩ := c.ultrafilter_le_nhds ((net p).map (sweep x))
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem $ fun f _ => h _)))
    exact ⟨y,e⟩
  choose t h using first
  refine ⟨⟨⟨t,?_⟩,?_⟩,h⟩
  · intro x y
    refine tendsto_nhds_unique (h _) (((h x).add (h y)).congr' (.of_forall fun _ => ?_))
    simp [sweep,scan,Finset.sum_add_distrib]
  · intro r x
    refine tendsto_nhds_unique (h _) (((h x).const_mul r).congr' (.of_forall fun _ => ?_))
    simp [sweep,scan,Finset.mul_sum,mul_left_comm r]

lemma compact_cal (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [CompactSpace R] :
    ∃ t : Meter p R, Cal t :=
  exists_cal (fun _ => ⟨_,isCompact_univ,fun _ => Set.mem_univ _⟩)

lemma rational_cal (p : Nat.Primes) : ∃ t : Meter p ℚ_[p], Cal t := by
  apply exists_cal
  intro x
  refine ⟨_,isCompact_closedBall 0 ‖x‖,fun u => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Finset.sum_induction _ (fun v => ‖v‖ ≤ ‖x‖)
    (fun _ _ i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le i j))
    (by simp) (fun _ _ => (IsUltrametricDist.norm_nsmul_le ..).trans (x.norm_coe_le_norm _))


abbrev zil (p : Nat.Primes) := tateZ ℚ_[p] p 1
abbrev zilC (p : Nat.Primes) := (zil p).cochains

private lemma step_down {m n : ℕ} {x y : ℤ_[p]} (h : m ≤ n)
    (e : padicStep n x = padicStep n y) :
    padicStep m x = padicStep m y := by
  induction h with
  | refl => exact e
  | @step k _ ih =>
    apply ih
    rw [← padicStep_succ k, e, padicStep_succ]

lemma Cal.integer {t : Meter p ℤ_[p]} (h : Cal t)
    (x : (zilC p).X 2) (c : (zilC p).d 2 (2+1) x = 0) :
    t x = tateZ.inv p (ear p) ((zilC p).cls 2 x c) := by
  classical
  refine padicStep_ext _ _ (fun n => ((padicStep_lc n).isClosed_fiber _).mem_of_tendsto (h x) ?_)
  apply (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ((n,{⇑x}) : Tests p)] with f ge
  apply step_down ge.1
  refine Eq.trans ?_ (tateZ.padicStep_inv_cls p (ear p) f.1 x c).symm
  exact (target f).choose_spec _ (ge.2 (by simp))


abbrev qil (p : Nat.Primes) := tateQ ℚ_[p] p 1
abbrev qilC (p : Nat.Primes) := (qil p).cochains

lemma Cal.rational {t : Meter p ℚ_[p]} (h : Cal t)
    (x : (qilC p).X 2) (c : (qilC p).d 2 (2+1) x = 0) :
    t x = tateQ.inv p (ear p) ((qilC p).cls 2 x c) := by
  obtain ⟨s,k⟩ := compact_cal p ℤ_[p]
  let L := tateZ.lattice ℚ_[p] p 1
  obtain ⟨n,y,e⟩ := L.C_surj 2 x
  have cy : L.T.cochains.d 2 (2+1) y = 0 := by
    apply L.C_injective
    rw [← CRep.SHom.d_C,e,map_nsmul,c,smul_zero,map_zero]
  have eg : L.inc.H 2 (L.T.cochains.cls 2 y cy) = (p.1 ^ n : ℕ) • (qilC p).cls 2 x c := by
    rw [CRep.SHom.H_cls, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← (qilC p).cls_smul]
    apply CochainComplex.cls_congr
    rw [e,Nat.cast_smul_eq_nsmul]
  apply smul_right_injective _ (pow_ne_zero n p.prop.ne_zero)
  beta_reduce
  rw [← map_nsmul,← map_nsmul,← eg]
  refine (k.map h (continuous_algebraMap ..) y _ (fun g => ?_)).symm.trans ?_
  · exact (tateZ.inc_apply ..).symm.trans (congrArg (· g) e)
  · rw [k.integer y cy]
    exact (tateQ.inv_inc ..).symm


end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
