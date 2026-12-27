module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.SpotChart

/-!
# Relative chart tests

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

variable {q : Nat.Primes} {s : Shape q}

/-- Stabilizer test. It is enough to test conjugations that take the
point to another chart point; this becomes automatic after a parameter
is produced with the probe interior value. -/
def Fits {L : Type} [CommRing L] [Algebra ℂ L]
    (P : s.Point) (φ : L →ₐ[ℂ] ProbeField q) : Prop :=
  ∀ h : ProbeField q ≃+* ProbeField q, ProbeCore 1 h →
    ∀ Q : s.Point, (∀ a, h (P.readout a) = Q.readout a) →
      ((∀ a, h (φ a) = φ a) ↔ h P.x = P.x)

/-- Ability to produce a parameter with prescribed value. -/
def Param (P : s.Point) (u : ProbeField q) : Prop :=
  ∃ f, s.Parameter f ∧ P.readout f = u

/-- A field point over residue spot. -/
def Near : Spot q → ProbeField q → Prop
| none, t => 1 < ‖t‖
| some r, t => ‖Spot.coord (some r) t‖ < 1

/-- A disk suffices at this spot (of t).
This flexible test allows changing the projection coordinate later. -/
def DiskAt {L : Type} [CommRing L] [Algebra ℂ L] (t : L) (i : Spot q) : Prop :=
  ∀ φ : L →ₐ[ℂ] ProbeField q, Near i (φ t) →
    ∃ P : (Shape.disk (q := q)).Point, Fits P φ ∧ Param P (i.coord (φ t))

namespace Near
variable {i j : Spot q} {t u : ProbeField q}

lemma seed (i : Spot q) : Near i i.seed := by
  cases i with
  | none => exact Spot.seed_inf q
  | some _ => rw [Near,Spot.coord_seed]; exact ProbeField.small q

lemma small (h : Near i t) : ‖i.coord t‖ < 1 := by
  cases i with
  | none => rw [Spot.coord_none,norm_inv]; exact inv_lt_one_of_one_lt₀ h
  | some _ => exact h

lemma some_iff {x : kq q} :
    Near (some x) t ↔ Red t (algebraMap (kq q) _ x) := by
  rw [Near, Spot.coord_some,norm_sub_rev]
  have h := (teich_red x).map_alg (ProbeField q)
  exact ⟨h.congr,fun ht => (h.close ht).mpr rfl⟩

lemma congr (h : Near i t) (e : ‖t - u‖ < 1) : Near i u := by
  cases i with
  | none =>
      rw [Near, NA.eq (by rw [norm_sub_rev]; exact e.trans h)]
      exact h
  | some _ => exact some_iff.mpr ((some_iff.mp h).congr e)

lemma not_fresh (h : Near i t) : ¬ Fresh q t := by
  intro hf
  cases i with
  | none => exact hf.norm.not_gt h
  | some _ => exact (hf.sub_ge _).not_gt h

lemma finite (h : Near i t) (ht : ‖t‖ ≤ 1) : ∃ x, i = some x := by
  cases i with
  | none => exact (ht.not_gt h).elim
  | some _ => exact ⟨_,rfl⟩

lemma infinity (h : Near i t) (ht : 1 < ‖t‖) : i = none := by
  cases i with
  | none => rfl
  | some _ => exact (ht.not_ge (some_iff.mp h).le).elim

lemma eq_some (h : Near i t) {x} (ht : Near (some x) t) : i = some x := by
  obtain ⟨y,rfl⟩ := h.finite (some_iff.mp ht).le
  exact congrArg _ ((algebraMap _ _).injective
    ((some_iff.mp h).unique (some_iff.mp ht) rfl))

lemma exists_some (ht : ‖t‖ ≤ 1) (hf : ¬ Fresh q t) : ∃ x, Near (some x) t := by
  rw [Fresh,trans_iff] at hf
  push Not at hf
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,some_iff.mpr (hx ▸ red_self ht)⟩

end Near

/-! ## Producing parameters via side reduction -/

lemma read_small (P : s.Point) (f : s.R) : ‖P.readout f‖ < 1 ↔ s.center f = 0 := by
  rw [(P.red f).lt,map_eq_zero]

lemma read_unit (P : s.Point) (f : s.R) : ‖P.readout f‖ = 1 ↔ IsUnit f := by
  rw [(P.red f).norm_iff,Ne,map_eq_zero,← s.center_ne]

lemma Param.of {P : s.Point} {u} (hu : ‖u‖ < 1) (f : s.R)
    (hf : P.readout f = u) (h : ∀ i, s.side i f ≠ 0) : Param P u :=
  ⟨f,⟨(read_small P f).mp (hf.symm ▸ hu),h⟩,hf⟩

lemma parameter_disk (q : Nat.Primes) :
    (Shape.disk (q := q)).Parameter Shape.disk.X := by
  refine ⟨Shape.disk.center_X,fun i => ?_⟩
  change DiskPos.side DiskPos.X ≠ _
  rw [DiskPos.side_X]
  exact PowerSeries.X_ne_zero

lemma Param.disk (P : (Shape.disk (q := q)).Point) : Param P P.x :=
  ⟨_,parameter_disk q,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
