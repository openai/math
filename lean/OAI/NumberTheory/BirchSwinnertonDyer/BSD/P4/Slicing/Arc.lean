module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Picard.Picard

/-!
# Controlled power series

The condition is scalar control coefficientwise and simultaneous
majorant bounds at all places with the radius and bound given by
an admissible profile. Again we have simple root lifting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open BSD.P2 Topology

local notation "Ω" => AlgebraicClosure ℚ

open PowerSeries DiskSeries

/-- We need ℂ and arbitrary nonarchimedean test fields. -/
inductive TestField : (K : Type) → [NontriviallyNormedField K] → Prop where
| complex : TestField ℂ
| nonarch {K : Type} [NontriviallyNormedField K] : IsUltrametricDist K → TestField K

/-- Realization of a test place. -/
structure World (v : AbsPlace) where
  K : Type
  [normed : NontriviallyNormedField K]
  [complete : CompleteSpace K]
  [closed : IsAlgClosed K]
  test : TestField K
  σ : Ω →+* K
  norm_eq (a) : ‖σ a‖ = v.abs a

attribute [instance] World.normed World.complete World.closed


namespace World

variable {v : AbsPlace} (W : World v)

instance : CharZero W.K where
  cast_injective m n h :=
    Nat.cast_injective (R := Ω) (W.σ.injective (by rw [map_natCast, map_natCast, h]))

lemma arch (hu : ¬ IsUltrametricDist W.K) : v.IsArch := by
  obtain @⟨K, _, _, _, ht, σ, hn⟩ := W
  cases ht with
  | complex =>
    by_contra hv
    have h := AbsPlace.abs_natCast_le_one hv 2
    rw [← hn, map_natCast] at h
    norm_num at h
  | nonarch h => exact (hu h).elim

end World

namespace Scene

variable {I : Type} (S : Scene I)

structure ArcPred (a : Ω⟦X⟧) (x : I → Ω⟦X⟧) : Prop where
  coeff (n) : S.scalar.Good (PowerSeries.coeff n a) (fun i => (x i).coeff n)
  cost : ∀ᶠ t in S.cost, ∀ W : World t.v,
    Bound ((x t.i).map W.σ) t.c⁻¹ t.c

namespace ArcPred

variable {S} {a b : Ω⟦X⟧} {x y : I → Ω⟦X⟧}

lemma congr (h : S.ArcPred a x) (e : x =ᶠ[S.base] y) : S.ArcPred a y where
  coeff n := (h.coeff n).congr (e.fun_comp _)
  cost := by
    filter_upwards [h.cost, S.cost_base e] with t ht he
    rwa [← he]


lemma ofC {a : Ω} {x : I → Ω} (h : S.scalar.Good a x) :
    S.ArcPred (C a) (fun i => C (x i)) where
  coeff n := by
    simp only [coeff_C]
    split
    · exact h
    · exact S.scalar.zero
  cost := by
    filter_upwards [S.cost_scalar h] with t ht W
    rw [map_C]
    rw [← W.norm_eq] at ht
    exact (bound_C _ _).of_le ht

lemma add (h : S.ArcPred a x) (k : S.ArcPred b y) :
    S.ArcPred (a+b) (fun i => x i + y i) where
  coeff n := by
    simp only [_root_.map_add]
    exact (h.coeff n).add (k.coeff n)
  cost := by
    filter_upwards [S.cost_pow 2 (h.cost.and (k.cost.and (S.cost_arch 2)))] with t ht W
    obtain ⟨c, hc, e, hx, hy, arch⟩ := ht
    rw [_root_.map_add]
    have hle := (le_self_pow₀ hc (by decide : 2 ≠ 0)).trans e
    suffices Bound ((x t.i).map W.σ + (y t.i).map W.σ) c⁻¹ t.c from
      this.mono (inv_anti₀ (by positivity) hle)
    by_cases hu : IsUltrametricDist W.K
    · exact ((hx W).ultra_add (hy W)).of_le hle
    · apply ((hx W).add (hy W)).of_le
      have h2 : 2 ≤ c := arch (W.arch hu)
      nlinarith


lemma neg (h : S.ArcPred a x) :
    S.ArcPred (-a) (fun i => -x i) where
  coeff n := by
    simp only [_root_.map_neg]
    exact (h.coeff n).neg
  cost := by
    filter_upwards [h.cost] with t ht W
    rw [_root_.map_neg]
    exact (ht W).neg

lemma mul (h : S.ArcPred a x) (k : S.ArcPred b y) :
    S.ArcPred (a*b) (fun i => x i * y i) where
  coeff n := by
    simp only [coeff_mul]
    exact Control.sum (fun _ _ => (h.coeff _).mul (k.coeff _))
  cost := by
    filter_upwards [S.cost_pow 2 (h.cost.and k.cost)] with t ht W
    obtain ⟨c, hc, e, hx, hy⟩ := ht
    rw [_root_.map_mul]
    have hle := (le_self_pow₀ hc (by decide : 2 ≠ 0)).trans e
    rw [sq] at e
    exact (((hx W).mul (hy W)).of_le e).mono (inv_anti₀ (by positivity) hle)

end ArcPred


namespace Build

/-- This will be the run ring. -/
def run : Subring (Ω⟦X⟧ × (I → Ω⟦X⟧)) where
  carrier := {z | S.ArcPred z.1 z.2}
  add_mem' := ArcPred.add
  neg_mem' := ArcPred.neg
  mul_mem' := ArcPred.mul
  zero_mem' := by
    change S.ArcPred 0 (fun _ => 0)
    simpa using ArcPred.ofC S.scalar.zero
  one_mem' := by
    change S.ArcPred 1 (fun _ => 1)
    simpa using ArcPred.ofC S.scalar.one

def anchor : run S →+* Ω⟦X⟧ := (RingHom.fst ..).comp (run S).subtype

def read (i : I) : run S →+* Ω⟦X⟧ :=
  (Pi.evalRingHom _ i).comp ((RingHom.snd ..).comp (run S).subtype)

lemma pred (z : run S) : S.ArcPred (anchor S z) (fun i => read S i z) := z.2

def cc : run S →+* S.scalar.run :=
  S.scalar.lift (constantCoeff.comp (anchor S))
    (fun i => constantCoeff.comp (read S i)) (fun z => by
      simpa using (pred S z).coeff 0)

lemma step (p : Polynomial (run S)) (n : ℕ) :
    S.ArcPred (Picard.step (p.map (anchor S)) n)
      (fun i => Picard.step (p.map (read S i)) n) := by
  induction n with
  | zero =>
    simp only [Picard.step]
    simpa using pred S 0

  | succ n ih =>
    let z : run S := ⟨⟨_, _⟩, ih⟩
    have hz := pred S (p.eval z)
    simp only [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map] at hz
    simp only [Picard.step]
    exact hz

/-- Picard solver preserves control, provided it is contracting
at eventual indices (with no condition at the anchor). -/
lemma solve (p : Polynomial (run S))
    (h : ∀ᶠ i in S.base, Picard.Contracting (p.map (read S i))) :
    S.ArcPred (Picard.solve (p.map (anchor S)))
      (fun i => Picard.solve (p.map (read S i))) where
  coeff n := by
    simp only [Picard.solve, coeff_mk]
    exact (step S p n).coeff n
  cost := by
    have hev : ∀ᶠ t in S.cost, ∀ j ∈ Finset.range (p.natDegree + 1), ∀ W : World t.v,
        Bound ((read S t.i (p.coeff j)).map W.σ) t.c⁻¹ t.c :=
      (eventually_all_finset _).mpr (fun j _ => (pred S (p.coeff j)).cost)
    filter_upwards [S.cost_pow 5 (hev.and (S.cost_arch (p.natDegree + 1))),
      S.cost_base h] with t ht hi W
    obtain ⟨c, hc, e, hz, ha⟩ := ht
    rw [Picard.map_solve]
    have hd : ((p.map (read S t.i)).map (PowerSeries.map W.σ)).natDegree ≤ p.natDegree := by
      rw [Polynomial.map_map]
      exact Polynomial.natDegree_map_le
    refine (DiskSeries.Bound.mono ?_ (inv_anti₀ (by positivity) e)).of_le
      (show (c^2)⁻¹ ≤ t.c from (inv_le_one_of_one_le₀ (one_le_pow₀ hc)).trans
        ((one_le_pow₀ hc).trans e))

    apply (hi.map W.σ).bound hc
    · intro hu
      refine le_trans ?_ (ha (W.arch hu))
      exact add_le_add_left (Nat.cast_le.mpr hd) _
    · intro j hj
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact hz j (by simpa using hj.trans hd) W


open Polynomial (derivative eval₂)

lemma cc_eval {R : Type} [CommRing R] (p : Polynomial R)
    (f : R →+* Ω⟦X⟧) (x : Ω⟦X⟧) :
    constantCoeff ((p.map f).eval x) =
      p.eval₂ (constantCoeff.comp f) (constantCoeff x) := by
  rw [Polynomial.eval_map, Polynomial.hom_eval₂]

lemma lift (p : Polynomial (run S)) (u : Ω⟦X⟧)
    (hu : p.eval₂ (anchor S) u = 0)
    (hd : IsUnit ((derivative p).eval₂ (anchor S) u))
    (y : I → Ω) (hy : S.scalar.Good (constantCoeff u) y)
    (he : ∀ᶠ i in S.base, p.eval₂ (constantCoeff.comp (read S i)) (y i) = 0) :
    ∃ x, S.ArcPred u x ∧ ∀ᶠ i in S.base,
      p.eval₂ (read S i) (x i) = 0 ∧ constantCoeff (x i) = y i := by
  let r : run S := ⟨⟨_, _⟩, ArcPred.ofC hy⟩
  have ra : constantCoeff (anchor S r) = constantCoeff u := constantCoeff_C _
  have ri (i) : constantCoeff (read S i r) = y i := constantCoeff_C _
  let d := (derivative p).eval r
  have da : IsUnit (constantCoeff (anchor S d)) := by
    unfold d
    rw [← Polynomial.eval₂_at_apply, Polynomial.hom_eval₂, ra, ← Polynomial.hom_eval₂]
    exact hd.map constantCoeff
  have dg : S.scalar.Good (constantCoeff (anchor S d))
      (fun i => constantCoeff (read S i d)) :=
    S.scalar.good (cc S d)

  let b : run S := ⟨⟨_, _⟩, ArcPred.ofC (dg.inverse da)⟩
  have oka : Picard.Ok (p.map (anchor S)) (anchor S r) (anchor S b) := by
    constructor
    · rw [cc_eval, ra, ← Polynomial.hom_eval₂, hu, map_zero]
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [show constantCoeff (anchor S b) = Ring.inverse (constantCoeff (anchor S d))
      from constantCoeff_C _]
    exact Ring.inverse_mul_cancel _ da
  have oki : ∀ᶠ i in S.base, Picard.Ok (p.map (read S i)) (read S i r) (read S i b) := by
    filter_upwards [he, dg.eventually_isUnit da] with i hi du
    constructor
    · rw [cc_eval, ri, hi]
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [show constantCoeff (read S i b) = Ring.inverse (constantCoeff (read S i d))
      from constantCoeff_C _]
    exact Ring.inverse_mul_cancel _ du
  have g := solve S (Picard.adjust p r b) (by
    filter_upwards [oki] with i hi
    rw [Picard.map_adjust]
    exact hi.contracting)
  simp_rw [Picard.map_adjust] at g
  have e := oka.eq_root (x := u) (by rwa [Polynomial.eval_map]) ra.symm
  refine ⟨_, e.symm ▸ g.add (pred S r), ?_⟩
  filter_upwards [oki] with i hi
  rw [← Polynomial.eval_map]
  exact ⟨hi.root, by rw [_root_.map_add, Picard.solve_zero, zero_add, ri]⟩


lemma inverse {a : Ω⟦X⟧} {x : I → Ω⟦X⟧} (h : S.ArcPred a x) (ha : IsUnit a) :
    (∀ᶠ i in S.base, IsUnit (x i)) ∧
    S.ArcPred (Ring.inverse a) (fun i => Ring.inverse (x i)) := by
  let z : run S := ⟨⟨_, _⟩, h⟩
  have g : S.scalar.Good (constantCoeff a) (fun i => constantCoeff (x i)) :=
    S.scalar.good (cc S z)
  have u := g.eventually_isUnit (ha.map _)
  have ui : ∀ᶠ i in S.base, IsUnit (x i) :=
    u.mono (fun _ => isUnit_iff_constantCoeff.mpr)
  let p := Polynomial.C z * Polynomial.X - 1
  have he : p.eval₂ (anchor S) (Ring.inverse a) = 0 := by
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_one, sub_eq_zero]
    exact Ring.mul_inverse_cancel _ ha
  have hd : IsUnit ((derivative p).eval₂ (anchor S) (Ring.inverse a)) := by
    simpa [p, Polynomial.derivative_mul] using (show IsUnit (anchor S z) from ha)
  obtain ⟨y, hy, e⟩ := lift S p _ he hd
    (fun i => Ring.inverse (constantCoeff (x i))) (by
      have eq : constantCoeff (Ring.inverse a) = Ring.inverse (constantCoeff a) := by
        apply (ha.map constantCoeff).mul_right_inj.mp
        rw [← _root_.map_mul, Ring.mul_inverse_cancel _ ha, map_one,
          Ring.mul_inverse_cancel _ (ha.map _)]
      rw [eq]
      exact g.inverse (ha.map _)) (by
      filter_upwards [u] with i hi
      simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.eval₂_one, sub_eq_zero]
      exact Ring.mul_inverse_cancel _ hi)

  refine ⟨ui, hy.congr ?_⟩
  filter_upwards [e, ui] with i hi hu
  simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_one, sub_eq_zero] at hi
  exact hu.mul_right_inj.mp (hi.1.trans (Ring.mul_inverse_cancel _ hu).symm)

end Build

/-- Control of arc families. -/
def arc : Control S.base (algebraMap Ω Ω⟦X⟧) where
  Good := S.ArcPred
  congr' := ArcPred.congr
  const a := ArcPred.ofC (S.scalar.const a)
  add' := ArcPred.add
  mul' := ArcPred.mul
  inv' := Build.inverse S


lemma arc_hasLift : S.arc.HasLift := by
  intro p hp u hu hd
  let f : S.arc.run →+* S.scalar.run := Build.cc S
  obtain ⟨y, hy, e⟩ := S.scalar_hasLift (p.map f) (hp.map _) (constantCoeff u) (by
    rw [Polynomial.eval₂_map]
    change p.eval₂ (constantCoeff.comp S.arc.anchor) _ = _
    rw [← Polynomial.hom_eval₂, hu, map_zero]) (by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map]
    change IsUnit ((Polynomial.derivative p).eval₂ (constantCoeff.comp S.arc.anchor) _)
    rw [← Polynomial.hom_eval₂]
    exact hd.map _)
  simp only [Polynomial.eval₂_map] at e
  obtain ⟨x, hx, ex⟩ := Build.lift S p u hu hd y hy e
  exact ⟨x, hx, ex.mono fun _ h => h.1⟩

lemma arc_C {a : Ω} {x : I → Ω} (h : S.scalar.Good a x) :
    S.arc.Good (C a) (fun i => C (x i)) :=
  ArcPred.ofC h

lemma arc_X : S.arc.Good X (fun _ => X) := by
  constructor
  · intro n
    simp only [coeff_X]
    split
    · exact S.scalar.one
    · exact S.scalar.zero
  · filter_upwards [S.cost_one] with t ht W
    rw [map_X]
    exact (bound_X (by positivity)).of_le ((inv_le_one_of_one_le₀ ht).trans ht)


lemma arc_coeff {a : Ω⟦X⟧} {x : I → Ω⟦X⟧} (h : S.arc.Good a x) (n : ℕ) :
    S.scalar.Good (a.coeff n) (fun i => (x i).coeff n) :=
  ArcPred.coeff h n

lemma arc_cc {a : Ω⟦X⟧} {x : I → Ω⟦X⟧} (h : S.arc.Good a x) :
    S.scalar.Good (constantCoeff a) (fun i => constantCoeff (x i)) := by
  simpa using S.arc_coeff h 0

lemma arc_cost {a : Ω⟦X⟧} {x : I → Ω⟦X⟧} (h : S.arc.Good a x) :
    ∀ᶠ t in S.cost, ∀ W : World t.v, Bound ((x t.i).map W.σ) t.c⁻¹ t.c :=
  ArcPred.cost h

private lemma bound_shift {K : Type} [NormedField K] {x y : K⟦X⟧} {c : ℝ}
    (hc : 1 ≤ c) (h : Bound x c⁻¹ c) (e : ∀ n, y.coeff n = x.coeff (n+1)) :
    Bound y c⁻¹ (c^2) := by
  have cp : 0 < c := by positivity
  have f (j) : ‖y.coeff j‖ * max 0 c⁻¹ ^ j =
      c * (‖x.coeff (j+1)‖ * max 0 c⁻¹ ^ (j+1)) := by
    rw [e, max_eq_right (by positivity), pow_succ]
    field_simp
  intro n
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (n+1)) cp.le)

  by_cases hu : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    intro j hj
    rw [f]
    exact mul_le_mul_of_nonneg_left (le_size _ _ (by omega)) cp.le
  · rw [size_arch hu x, Finset.sum_range_succ', size_arch hu y]
    simp_rw [f]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) cp.le

lemma arc_shift {a b : Ω⟦X⟧} {x y : I → Ω⟦X⟧} (h : S.arc.Good a x)
    (ha : ∀ n, b.coeff n = a.coeff (n+1))
    (hx : ∀ᶠ i in S.base, ∀ n, (y i).coeff n = (x i).coeff (n+1)) :
    S.arc.Good b y := by
  constructor
  · intro n
    rw [ha]
    exact (S.arc_coeff h _).congr (hx.mono (fun _ hi => (hi n).symm))
  · filter_upwards [S.cost_pow 2 (S.arc_cost h), S.cost_base hx] with t ht hi W
    obtain ⟨c, hc, e, bound⟩ := ht
    have hle := (le_self_pow₀ hc (by decide : 2 ≠ 0)).trans e
    refine ((bound_shift hc (bound W) ?_).of_le e).mono (inv_anti₀ (by positivity) hle)
    intro n
    rw [coeff_map, coeff_map, hi]


lemma tracks_arc {Y : Sch Ω} {x : Y.pts Ω} {y : I → Y.pts Ω} (h : S.scalar.Tracks Y x y) :
    S.arc.Tracks Y (Y.map (algebraMap Ω Ω⟦X⟧) rfl x) (fun i => Y.map (algebraMap Ω Ω⟦X⟧) rfl (y i)) :=
  h.push _ _ S.arc_C

lemma cc_comp_C : constantCoeff.comp (algebraMap Ω Ω⟦X⟧) = algebraMap Ω Ω :=
  RingHom.ext (constantCoeff_C)

lemma tracks_cc {Y : Sch Ω} {x : Y.pts Ω⟦X⟧} {y : I → Y.pts Ω⟦X⟧}
    (h : S.arc.Tracks Y x y) :
    S.scalar.Tracks Y (Y.map _ cc_comp_C x) (fun i => Y.map _ cc_comp_C (y i)) :=
  h.push _ _ S.arc_cc

end Scene
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
