module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Vectors

/-!
# Coordinates

Triples (x,v,y) for the three weight spaces: the top coordinate, the
input space, the bottom coordinate. Also a basis adapted for diagonalizing
a pure Hodge structure on the triples.

Coordinates as linear maps; simp lemmas scoped to the `Tri` namespace.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups Pink

abbrev Three (n : Type) := Unit ⊕ n ⊕ Unit

namespace Tri

variable {n : Type}

/-- Coordinates in the three-block space. -/
def tri (x : ℂ) (v : n → ℂ) (y : ℂ) : Three n → ℂ :=
  Sum.elim (fun _ => x) (Sum.elim v (fun _ => y))

def topC : (Three n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (.inl ())

def midC : (Three n → ℂ) →ₗ[ℂ] (n → ℂ) :=
  LinearMap.pi fun i => LinearMap.proj (.inr (.inl i))

def botC : (Three n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (.inr (.inr ()))

variable (x : ℂ) (v : n → ℂ) (y : ℂ) (w : Three n → ℂ)

lemma top_tri : topC (tri x v y) = x := rfl

lemma mid_tri : midC (tri x v y) = v := rfl

lemma bot_tri : botC (tri x v y) = y := rfl

lemma tri_eta : tri (topC w) (midC w) (botC w) = w :=
  funext (by rintro (_|_|_) <;> rfl)

lemma tri_add (x' v' y') :
    tri x v y + tri x' v' y' = tri (x+x') (v+v') (y+y') :=
  funext (by rintro (_|_|_) <;> rfl)

lemma tri_neg : -tri x v y = tri (-x) (-v) (-y) :=
  funext (by rintro (_|_|_) <;> rfl)

lemma tri_smul (t : ℂ) : t • tri x v y = tri (t*x) (t • v) (t*y) :=
  funext (by rintro (_|_|_) <;> rfl)

lemma tri_eq (x' v' y') :
    tri x v y = tri x' v' y' ↔ x = x' ∧ v = v' ∧ y = y' :=
  ⟨fun h => ⟨congrArg topC h,congrArg midC h,congrArg botC h⟩,
    by rintro ⟨rfl,rfl,rfl⟩; rfl⟩

lemma tri_zero : tri 0 (0:n → ℂ) 0 = 0 := tri_eta (0:Three n → ℂ)

lemma tri_eq_zero : tri x v y = 0 ↔ x = 0 ∧ v = 0 ∧ y = 0 :=
  by rw [← tri_zero, tri_eq]

lemma twist_tri (σ : GalC) :
    twist σ (tri x v y) = tri (σ x) (twist σ v) (σ y) :=
  funext (by rintro (_|_|_) <;> rfl)

@[elab_as_elim]
lemma casesTri {motive : (Three n → ℂ) → Prop} (h : ∀ x v y, motive (tri x v y)) :
    motive w := tri_eta w ▸ h _ _ _

attribute [scoped simp] top_tri mid_tri bot_tri tri_eta tri_add tri_neg tri_smul tri_eq tri_eq_zero

variable {X : Type} [Preaffine X]

lemma tri_regular {x y : X → ℂ} {v : X → n → ℂ} (hx : Regular x) (hv : Regular v)
    (hy : Regular y) : Regular (fun z => tri (x z) (v z) (y z)) :=
  regular_pi (by
    rintro (_|i|_)
    · exact hx
    · exact hv.apply i
    · exact hy)

lemma top_regular : Regular (topC (n := n)) := regular_id.apply _

lemma mid_regular : Regular (midC (n := n)) :=
  regular_pi fun _ => regular_id.apply _

lemma bot_regular : Regular (botC (n := n)) := regular_id.apply _

attribute [scoped fun_prop] tri_regular top_regular mid_regular bot_regular

/-- Eigenbasis coordinates (x on top−i bot, y on top+i bot). -/
def eig (x : ℂ) (v : n → ℂ) (y : ℂ) :=
  tri (x+y) v (Complex.I*(y-x))

def fstC : (Three n → ℂ) →ₗ[ℂ] ℂ :=
  (1/2:ℂ) • (topC + Complex.I • botC)

def sndC : (Three n → ℂ) →ₗ[ℂ] ℂ :=
  (1/2:ℂ) • (topC - Complex.I • botC)

lemma fst_eig : fstC (eig x v y) = x := by
  simp [fstC,eig,← mul_assoc]
  ring

lemma mid_eig : midC (eig x v y) = v := rfl

lemma snd_eig : sndC (eig x v y) = y := by
  simp [sndC,eig,← mul_assoc]
  ring

lemma eig_eta : eig (fstC w) (midC w) (sndC w) = w := by
  induction w using casesTri with | _ x v y =>
  simp [fstC,sndC,eig]
  constructor
  · ring
  · linear_combination -y * Complex.I_sq

lemma eig_add (x' v' y') :
    eig x v y + eig x' v' y' = eig (x+x') (v+v') (y+y') := by
  simp [eig]; constructor <;> ring

lemma eig_smul (t : ℂ) : t • eig x v y = eig (t*x) (t • v) (t*y) := by
  simp [eig]; constructor <;> ring

attribute [scoped simp] fst_eig mid_eig snd_eig eig_eta eig_add eig_smul

lemma eig_eq (x' v' y') :
    eig x v y = eig x' v' y' ↔ x = x' ∧ v = v' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg fstC h, congrArg midC h, by simpa using congrArg sndC h⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

lemma eig_zero : eig 0 (0:n → ℂ) 0 = 0 := by simp [eig]

lemma eig_eq_zero : eig x v y = 0 ↔ x = 0 ∧ v = 0 ∧ y = 0 := by
  rw [← eig_zero, eig_eq]

lemma cc_eig : twist cc (eig x v y) = eig (cc y) (twist cc v) (cc x) := by
  simp [eig,twist_tri, add_comm]
  ring

@[elab_as_elim]
lemma casesEig {motive : (Three n → ℂ) → Prop} (h : ∀ x v y, motive (eig x v y)) :
    motive w := eig_eta w ▸ h _ _ _

lemma eig_regular {x y : X → ℂ} {v : X → n → ℂ} (hx : Regular x) (hv : Regular v)
    (hy : Regular y) : Regular (fun z => eig (x z) (v z) (y z)) :=
  tri_regular (hx.add hy) hv (regular_const.mul (hy.sub hx))

attribute [scoped simp] eig_eq eig_eq_zero

end Tri
end OAI.AlgebraicGeometry.ZilberPink.Boundary
