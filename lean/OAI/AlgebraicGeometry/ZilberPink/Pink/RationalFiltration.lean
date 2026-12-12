module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightPropagation
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RestrictedWeights
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Hodge representations when the weight filtration is rational
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G H : QGrp}

/-- Rational weight filtration. -/
def RationalW (h : Hodge H) : Prop :=
  ∀ n, DefinedOver ℚ (SetLike.coe (h.hue.W n))

lemma defined_part (h : Hodge G) {K : Type} [Field K] [Algebra K ℂ] (f : G.Hom H)
    (a : ℂˣ →* SDel) (hr : ∀ σ, Fixes σ K → ∀ t,
      h (a (twist σ t)) = G.gal σ (h (a t))) (p : ℤ → Prop) :
    DefinedOver K (SetLike.coe (part (cocharWeight ((h.map f).hue.act.comp a)) p)) := by
  refine DefinedOver.sub_iSup (fun i => DefinedOver.sub_iSup (fun _ => ?_))
  intro σ hσ x hx
  refine mem_cocharWeight.mpr (fun t => ?_)
  obtain ⟨t,rfl⟩ := twist_surjective σ t
  have e : H.mat (f (h (a t))) *ᵥ x = ((t : ℂ)^i) • x :=
    mem_cocharWeight.mp hx t
  change H.mat (f (h (a (twist σ t)))) *ᵥ _ = _
  rw [hr σ hσ,f.gal]
  change twist σ (H.mat (f (h (a t)))) *ᵥ _ = _
  rw [← twist_matrix_mulVec,e,twist_smul,twist_complex,map_zpow₀]
  rfl

lemma rationalW (h : Hodge G) (f : G.Hom H)
    (hw : ∀ σ t, h (twist σ t, twist σ t) = G.gal σ (h (t,t))) :
    (h.map f).RationalW := by
  intro n
  rw [DeligneAction.W_eq]
  exact h.defined_part f onWeight (fun σ _ => hw σ) _

lemma WeightReality.exists_mhs {h : Hodge G} {U : G.QSub} (v : h.WeightReality U)
    (f : G.Hom H) (hw : (h.map f).RationalW) :
    ∃ M : Groups.MHS H.n, M.W = (h.map f).hue.W ∧ M.F = (h.map f).F ∧
      ∀ t, M.action t = f.rep (h t⁻¹) := by
  let s := (h.map f).hue
  have hm : s.Mirror (cvec H.n) := v.mirror_map f
  have conj : (fun p => conjSub (s.F p)) = fun p => (s.F p).map (cvec H.n) :=
    funext fun p => (map_star_eq (s.F p)).symm
  let M : Groups.MHS H.n := ⟨s.W,s.F,hw,by rw [conj]; exact hm.opposed⟩
  have e : M.piece = s.piece := (congrArg _ conj).trans hm.deligne
  refine ⟨M,rfl,(h.map f).F_eq.symm, fun t => M.action_eq (fun i x hx => ?_)⟩
  rw [e] at hx
  change s.act t⁻¹ x = _
  rw [s.mem_piece.mp hx t⁻¹]
  simp [char,hodgeChar_apply]

end Hodge

namespace Hodge
variable {G : QGrp}

def Realizes (h : Hodge G) (M : Groups.MHS G.n) : Prop :=
  ∀ t, M.action t = (h t⁻¹).val

namespace Realizes
variable {h : Hodge G} {M : Groups.MHS G.n} (e : h.Realizes M)
include e

lemma piece : M.piece = h.hue.piece := by
  funext i
  ext v
  rw [M.mem_piece,h.hue.mem_piece,(inv_surjective (G := HT)).forall]
  simp [e _,hue_act,mat,hodgeChar_apply,char]

lemma flag : M.F = h.F := by
  rw [h.F_eq]; funext n; rw [M.F_eq,e.piece]

lemma weight : M.W = h.hue.W := by
  funext n; rw [M.W_eq,e.piece]

lemma mt : M.mt = h.mt := by
  have r : Set.range M.action = Set.range h.rep := by
    ext g
    simp only [Set.mem_range,e _]
    symm; rw [(inv_surjective (G := SDel)).exists]; rfl
  rw [Groups.MHS.mt,r]
