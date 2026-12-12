module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Index
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Dyadic

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Matrix OAI.NumberTheory.Transcendence.Groups

section
variable [M : World]

open Classical in
/-- Internalize a matrix. -/
def inside (R I J : Type) [CommRing R] [FrameIx I] [FrameIx J]
    (f : Matrix I J (★ R)) : iMat R I J :=
  if h : ∃ g, asMat R I J g = f then h.choose else ✧0

variable {I J : Type} [FrameIx I] [FrameIx J]

theorem inside_asMat (R : Type) [CommRing R] (inj : Function.Injective (asMat R I J))
    (g : iMat R I J) : inside R I J (asMat R I J g) = g := by
  have h : ∃ u, asMat R I J u = asMat R I J g := ⟨g,rfl⟩
  rw [inside,dite_eq_left h]
  exact inj h.choose_spec

abbrev line (K : Band) (I : Type) [FrameIx I] : Wire := K.wire (ixOf I)

def zMap (K : Band) (f : Matrix J I (★ ℤ)) : Hom (K.line I) (K.line J) :=
  K.mapZ (inside ℤ J I f)
def pMap (K : Band) (f : Matrix J I (★ ℤ_[2])) : Hom (K.line I) (K.line J) :=
  K.mapP (inside ℤ_[2] J I f)

end


class ExternalKit (M : World) [Arith M] : Prop extends IndexKit M, TwoAdic M where
  zMap_asMat (K : Band) {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (f : iMat ℤ J I) :
    K.zMap (asMat ℤ J I f) = K.mapZ f
  zMap_add (K : Band) {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (f g : Matrix J I (★ ℤ)) : K.zMap (f+g) = K.zMap f + K.zMap g
  zMap_mul (K : Band) {I J L : Type} [FrameIx I] [FrameIx J] [FrameIx L]
      [Finite I] [Fintype J] [Finite L]
      (g : Matrix L J (★ ℤ)) (f : Matrix J I (★ ℤ)) :
    K.zMap (g*f) = (K.zMap g).comp (K.zMap f)
  zMap_one (K : Band) (I : Type) [FrameIx I] [Finite I] [DecidableEq I] :
    K.zMap (1 : Matrix I I (★ ℤ)) = Hom.id _
  zMap_matInl (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq I] :
    K.zMap (matInl I J _) = K.inl (ixOf I) (ixOf J)
  zMap_matInr (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq J] :
    K.zMap (matInr I J _) = K.inr (ixOf I) (ixOf J)
  zMap_matFst (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq I] :
    K.zMap (matFst I J _) = K.fst (ixOf I) (ixOf J)
  zMap_matSnd (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq J] :
    K.zMap (matSnd I J _) = K.snd (ixOf I) (ixOf J)
  pMap_asMat (K : Band) {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (f : iMat ℤ_[2] J I) :
    K.pMap (asMat ℤ_[2] J I f) = K.mapP f
  pMap_add (K : Band) {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (f g : Matrix J I (★ ℤ_[2])) : K.pMap (f+g) = K.pMap f + K.pMap g
  pMap_mul (K : Band) {I J L : Type} [FrameIx I] [FrameIx J] [FrameIx L]
      [Finite I] [Fintype J] [Finite L]
      (g : Matrix L J (★ ℤ_[2])) (f : Matrix J I (★ ℤ_[2])) :
    K.pMap (g*f) = (K.pMap g).comp (K.pMap f)
  pMap_one (K : Band) (I : Type) [FrameIx I] [Finite I] [DecidableEq I] :
    K.pMap (1 : Matrix I I (★ ℤ_[2])) = Hom.id _
  pMap_matInl (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq I] :
    K.pMap (matInl I J _) = K.inl (ixOf I) (ixOf J)
  pMap_matInr (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq J] :
    K.pMap (matInr I J _) = K.inr (ixOf I) (ixOf J)
  pMap_matFst (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq I] :
    K.pMap (matFst I J _) = K.fst (ixOf I) (ixOf J)
  pMap_matSnd (K : Band) (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      [DecidableEq J] :
    K.pMap (matSnd I J _) = K.snd (ixOf I) (ixOf J)
  pMap_int (K : Band) {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (f : Matrix J I (★ ℤ)) : K.pMap (f.map (algebraMap (★ ℤ) (★ ℤ_[2]))) = K.zMap f
  det_inside (I : Type) [FrameIx I] [Fintype I] [DecidableEq I] (f : Matrix I I (★ ℤ)) :
    let i := ixOf I
    let g : IMat i i ℤ := inside ℤ I I f
    let d := f.det
    ☆(g.det = d)

export ExternalKit (
  zMap_asMat zMap_add zMap_mul zMap_one zMap_matInl zMap_matInr zMap_matFst zMap_matSnd
  pMap_asMat pMap_add pMap_mul pMap_one pMap_matInl pMap_matInr pMap_matFst pMap_matSnd
  pMap_int det_inside)

variable [M : World] [Arith M] [ExternalKit M]
variable {I J L : Type} [FrameIx I] [FrameIx J] [FrameIx L]
variable {k : ★ ℝ}

theorem zMap_mass [Fintype I] [DecidableEq I] (hk : Huge k) (K : Band)
    (f : Matrix I I (★ ℤ)) (ne : f.det ≠ 0) (h : Subpower k |(f.det : ★ ℝ)|) :
    (K.zMap f).kernel.mass (sLog k) = 0 :=
  mapZ_mass hk K _ (det_inside I f) ne h

theorem zMap_mass_scalar (I : Type) [FrameIx I] [Finite I] [DecidableEq I]
    (hk : Huge k) (K : Band) (d : ★ ℤ) (ne : d ≠ 0) (h : Subpower k |(d : ★ ℝ)|) :
    (K.zMap (d • 1 : Matrix I I (★ ℤ))).kernel.mass (sLog k) = 0 := by
  let := Fintype.ofFinite I
  apply zMap_mass hk
  · simpa [det_smul] using pow_ne_zero (Fintype.card I) ne
  · rw [det_smul,det_one,mul_one,coeZR,map_pow,abs_pow]
    exact h.pow (abs_nonneg _) _ hk

theorem twines_zMap (f : Matrix J I (★ ℤ)) : BandPairing (fun K => K.zMap f) := twines_mapZ _

@[simp] theorem zMap_zero [Finite I] [Finite J] (K : Band) :
    K.zMap (0 : Matrix J I (★ ℤ)) = 0 := by
  simpa using K.zMap_add (0 : Matrix J I (★ ℤ)) 0

@[simp] theorem zMap_neg [Finite I] [Finite J] (K : Band) (f : Matrix J I (★ ℤ)) :
    K.zMap (-f) = -K.zMap f :=
  eq_neg_of_add_eq_zero_left (by rw [← zMap_add]; simp)

theorem zMap_GL [Fintype I] [DecidableEq I] (K : Band) (g : GL I (★ ℤ)) :
    (K.zMap g.val).Bij :=
  Hom.bij_of_inverse (g := K.zMap g⁻¹.val)
    (by rw [← zMap_mul]; simp [zMap_one])
    (by rw [← zMap_mul]; simp [zMap_one])

theorem twines_pMap (f : Matrix J I (★ ℤ_[2])) : BandPairing (fun K => K.pMap f) := twines_mapP _

@[simp] theorem pMap_zero [Finite I] [Finite J] (K : Band) :
    K.pMap (0 : Matrix J I (★ ℤ_[2])) = 0 := by
  simpa using K.pMap_add (0 : Matrix J I (★ ℤ_[2])) 0

@[simp] theorem pMap_neg [Finite I] [Finite J] (K : Band) (f : Matrix J I (★ ℤ_[2])) :
    K.pMap (-f) = -K.pMap f :=
  eq_neg_of_add_eq_zero_left (by rw [← pMap_add]; simp)

theorem pMap_GL [Fintype I] [DecidableEq I] (K : Band) (g : GL I (★ ℤ_[2])) :
    (K.pMap g.val).Bij :=
  Hom.bij_of_inverse (g := K.pMap g⁻¹.val)
    (by rw [← pMap_mul]; simp [pMap_one])
    (by rw [← pMap_mul]; simp [pMap_one])

variable [Fintype I] [Fintype J] [Finite L] (K : Band)

theorem zMap_inl (f : Matrix L (I ⊕ J) (★ ℤ)) :
    (K.zMap f).comp (K.inl (ixOf I) (ixOf J)) = K.zMap f.toCols₁ := by
  classical
  rw [← K.zMap_matInl I J,← zMap_mul,mul_matInl]

theorem zMap_inr (f : Matrix L (I ⊕ J) (★ ℤ)) :
    (K.zMap f).comp (K.inr (ixOf I) (ixOf J)) = K.zMap f.toCols₂ := by
  classical
  rw [← K.zMap_matInr I J,← zMap_mul,mul_matInr]

theorem fst_zMap (f : Matrix (I ⊕ J) L (★ ℤ)) :
    (K.fst (ixOf I) (ixOf J)).comp (K.zMap f) = K.zMap f.toRows₁ := by
  classical
  rw [← K.zMap_matFst I J,← zMap_mul,matFst_mul]

theorem snd_zMap (f : Matrix (I ⊕ J) L (★ ℤ)) :
    (K.snd (ixOf I) (ixOf J)).comp (K.zMap f) = K.zMap f.toRows₂ := by
  classical
  rw [← K.zMap_matSnd I J,← zMap_mul,matSnd_mul]

theorem pMap_inl (f : Matrix L (I ⊕ J) (★ ℤ_[2])) :
    (K.pMap f).comp (K.inl (ixOf I) (ixOf J)) = K.pMap f.toCols₁ := by
  classical
  rw [← K.pMap_matInl I J,← pMap_mul,mul_matInl]

theorem pMap_inr (f : Matrix L (I ⊕ J) (★ ℤ_[2])) :
    (K.pMap f).comp (K.inr (ixOf I) (ixOf J)) = K.pMap f.toCols₂ := by
  classical
  rw [← K.pMap_matInr I J,← pMap_mul,mul_matInr]

theorem fst_pMap (f : Matrix (I ⊕ J) L (★ ℤ_[2])) :
    (K.fst (ixOf I) (ixOf J)).comp (K.pMap f) = K.pMap f.toRows₁ := by
  classical
  rw [← K.pMap_matFst I J,← pMap_mul,matFst_mul]

theorem snd_pMap (f : Matrix (I ⊕ J) L (★ ℤ_[2])) :
    (K.snd (ixOf I) (ixOf J)).comp (K.pMap f) = K.pMap f.toRows₂ := by
  classical
  rw [← K.pMap_matSnd I J,← pMap_mul,matSnd_mul]

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
