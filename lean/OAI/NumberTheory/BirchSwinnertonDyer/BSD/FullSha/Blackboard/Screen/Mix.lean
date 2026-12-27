module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.DVR

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Fixing the columns

Pass from residual full-row-rank (provided later by the sections calculation)
to a single mixing prescription giving all the static matrices. Its coefficients
are restricted to a finite set *independent of jet depth*.
-/

open Geo P2 Common Filter

variable {K : Level}

/-- Integral and invertible by descent from the local ring. -/
def LocalUnit {α : Type} [Fintype α] [DecidableEq α]
    (v : FPlace K) (A : Matrix α α K) : Prop :=
  ∃ B : Matrix α α (ringAt v), IsUnit B ∧ B.map (inc v) = A

section

variable {α R S : Type} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]

private theorem inv_map (f : R →+* S) {A : Matrix α α R} (h : IsUnit A) :
    (A.map f)⁻¹ = (A⁻¹).map f := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp h)]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem map_unit (f : R →+* S) {A : Matrix α α R} (h : IsUnit A) :
    IsUnit (A.map f) :=
  h.map f.mapMatrix

theorem of_map_unit (f : R →+* S) [IsLocalHom f]
    {A : Matrix α α R} (h : IsUnit (A.map f)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff f, f.map_det,
    ← Matrix.isUnit_iff_isUnit_det]
  exact h

theorem LocalUnit.unit {A : Matrix α α K} {v : FPlace K}
    (h : LocalUnit v A) : IsUnit A := by
  obtain ⟨B,h,rfl⟩ := h
  exact map_unit _ h

end

theorem unitAt {v : FPlace K} {A : Axis} {B : BoardMat A K}
    (h : ∀ n, LocalUnit v (B n)) : B.UnitAt v where
  int := Eventually.of_forall fun n i j => by
    obtain ⟨D,-,hd⟩ := h n
    rw [← hd]
    exact abs_inc_le _
  isUnit := Eventually.of_forall fun n => (h n).unit
  intInv := Eventually.of_forall fun n i j => by
    obtain ⟨D,hu,hd⟩ := h n
    rw [Pi.inv_apply, ← hd, inv_map _ hu]
    exact abs_inc_le _

variable {O : Type} [CommRing O] {g n s : ℕ} {M : Sketch O n} {P : M.Pins g}
variable {i : O →+* K} {I menu : Type} [Fintype I] [DecidableEq I]
variable {H : Grid M i s I menu} {T : Set (FPlace K)}

/-- One fixed mixing for the grid, with finite coefficient alphabet. -/
structure Mix (h : H.Sound P T) where
  k : ℕ
  μ (j : ℕ) : Matrix (Word n s k j) (Row I g j) K
  ink : Set K
  fin : ink.Finite
  mem (j w t) : μ j w t ∈ ink
  localMix {v} (hv : v ∈ T) (j : ℕ) : Matrix (Word n s k j) (Row I g j) (ringAt v)
  compat {v} (hv : v ∈ T) (j) : (localMix hv j).map (inc v) = μ j
  good {v} (hv : v ∈ T) (j) (u : menu) :
    IsUnit (plate P (H.liftB v) (localMix hv j)
      (fun t => M.lift (h.fits hv) (H.site t) + M.lift (h.fits hv) (H.z u)))

namespace Mix

variable {h : H.Sound P T} (m : Mix h) {v : FPlace K}

/-- Static screen matrix. -/
def static (u : menu) (j : ℕ) : Matrix (Row I g j) (Row I g j) K :=
  plate P H.b (m.μ j) (fun t => H.site t + H.z u)

private theorem static_integral (hv : v ∈ T) (u : menu) (j : ℕ) :
    (plate P (H.liftB v) (m.localMix hv j)
      (fun t => M.lift (h.fits hv) (H.site t) + M.lift (h.fits hv) (H.z u))).map (inc v)
      = m.static u j := by
  rw [map_plate P (fun t => h.frame hv t u) (inc v) (h.fits hv).compat, m.compat,
    H.inc_liftB]
  simp only [map_add,Sketch.map_inc_lift,static]

theorem static_localUnit (hv : v ∈ T) (u : menu) (j : ℕ) :
    LocalUnit v (m.static u j) :=
  ⟨_, m.good hv j u, m.static_integral hv u j⟩

theorem static_unit (u : menu) (j : ℕ) : IsUnit (m.static u j) := by
  obtain ⟨_,hv⟩ := h.nonempty
  exact (m.static_localUnit hv u j).unit

theorem skip (hv : v ∈ T) {π : ringAt v} {u u' : menu}
    (hc : M.Congr (h.fits hv) π (H.z u) (H.z u'))
    {j N : ℕ} {t l : Row I g j} (hne : t.1 ≠ l.1)
    (ht : t.2.val.degree < j - N) :
    v.abs ((m.static u j * (m.static u' j)⁻¹) t l) ≤ v.abs (inc v π) ^ N := by
  rw [← m.static_integral hv u j, ← m.static_integral hv u' j,
    inv_map _ (m.good hv j u'), ← Matrix.map_mul, Matrix.map_apply, ← map_pow,
    ← map_pow, ← dvd_ringAt]
  refine plate_skip P _ _ _ (fun t => h.frame hv t u) (fun t => h.frame hv t u') ?_
    (m.good hv j u') hne ht
  intro t R _ _ f hf
  rw [map_add,map_add,hc f hf]

end Mix

/-- Full row rank modulo test places. The fixed-degree high power cutoff `k`
can depend on the setup and the places; crucially it is independent of `j`. -/
def Residual (h : H.Sound P T) : Prop :=
  ∀ {v} (hv : v ∈ T) (u : menu), ∀ᶠ k : ℕ in atTop, ∀ j,
    Submodule.span (IsLocalRing.ResidueField (ringAt v))
      (Set.range (raw P s k j (res v ∘ H.liftB v)
        (fun t => M.reduction (h.fits hv) (H.site t) + M.reduction (h.fits hv) (H.z u))).col)
    = ⊤

theorem Residual.mix [Finite menu] {h : H.Sound P T} (hr : Residual h) : Nonempty (Mix h) := by
  let A (k j : ℕ) (v : T) (u : menu) :=
    raw P s k j (res v.val ∘ H.liftB v.val)
      (fun t => M.reduction (h.fits v.prop) (H.site t) + M.reduction (h.fits v.prop) (H.z u))
  have := h.finite.fintype
  obtain ⟨k, hk⟩ : ∃ k, ∀ (v : T) u j,
      Submodule.span (IsLocalRing.ResidueField (ringAt v.val)) (Set.range (A k j v u).col)
        = ⊤ :=
    (eventually_all.mpr fun v : T => eventually_all.mpr (hr v.prop)).exists
  choose B hB using fun (j) (v : T) =>
    simultaneous (A k j v) (fun u => hk v u j) (h.big v.prop)
  obtain ⟨ink,fin,-,hi⟩ := residue_crt T h.finite
  choose μ hμ hm using fun j w t => hi (fun v => B j v w t)
  choose l hl hl' using hm
  let L {v} (hv : v ∈ T) j : Matrix (Word n s k j) (Row I g j) (ringAt v) :=
    .of fun w t => l j w t ⟨v,hv⟩
  refine ⟨k, fun j => .of (μ j), ink, fin, hμ, L, ?_, ?_⟩
  · intro v hv j
    ext1 w t
    exact hl j w t ⟨v,hv⟩
  intro v hv j u
  have hlB : (L hv j).map (res v) = B j ⟨v,hv⟩ := by
    ext1 w t
    exact hl' j w t ⟨v,hv⟩
  apply of_map_unit (res v)
  rw [map_plate P (fun t => h.frame hv t u) (res v) rfl, hlB]
  simp only [map_add]
  exact hB j ⟨v,hv⟩ u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen
