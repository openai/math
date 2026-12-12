module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalPairing
public import OAI.AlgebraicGeometry.ZilberPink.Pink.EulerLift

/-!
# The middle-layer instruments
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {h : Hodge G} {U : G.QSub} {X Y : G.lie}

namespace QGrp

def cell (G : QGrp) (i j : G.n) : G.lie →ₗ[ℂ] ℂ :=
  ⟨⟨fun X => X.val i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩

namespace LieSubquotient
variable (p : LieSubquotient G.unipRad U)

lemma violin_formula (v : h.WeightReality U) (s) :
    let k := h.map p.rep
    (k.rep s).val = OAI.NumberTheory.Transcendence.MixedTate.Jets.hMatrix k.J s := by
  intro k
  refine Matrix.ext_of_mulVec_single fun i => ?_
  unfold OAI.NumberTheory.Transcendence.MixedTate.Jets.hMatrix
  generalize (Pi.single i 1 : p.V) = x
  refine k.hue.internal.induction x ?_ (by simp) (fun _ _ ha hb => by
    rw [mulVec_add,mulVec_add,ha,hb])
  intro t y hy
  by_cases n : y = 0
  · simp [n]
  have e (s) : (k.rep s).val *ᵥ y = char t.1 t.2 s • y :=
    (stdOp_eq (k s) y).symm.trans (k.stdOp_mem.mp hy s)
  rw [add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,e,
    show k.J = (k.rep iDel).val from rfl,e,smul_smul,← add_smul]
  congr 1
  obtain ⟨a,b,c⟩ := (RadLayer.mid.slab v).test p v.shape.types hy n
  rcases show (t.1 = -1 ∧ t.2 = 0) ∨ (t.1 = 0 ∧ t.2 = -1) by omega with h|h <;>
    simp [char,h.1,h.2,iDel] <;> field_simp <;> ring

lemma audible (t : h.HodgeLaws U) : ∃ ψ, PositivePairing (h.map p.rep) ψ := by
  obtain ⟨B,b,-⟩ := t.polar (.rad .mid) p
  exact ⟨_,AbelianType.audible ⟨(RadLayer.mid.slab t.varnish).bright p t.varnish,
    b.felt.cog,p.violin_formula t.varnish⟩ b.felt⟩

variable (i j : G.n)

def bil : LinearMap.BilinForm ℂ p.V :=
  LinearMap.mk₂ ℂ (fun x y => G.cell i j ⁅p.lift x, p.lift y⁆)
    (by simp [add_lie]) (by simp [smul_lie]) (by simp [lie_add]) (by simp [lie_smul])

def scroll := Matrix.toBilin'.symm (p.bil i j)

lemma scroll_entry (k l) :
    p.scroll i j k l = G.cell i j ⁅p.lift (Pi.single k 1),p.lift (Pi.single l 1)⁆ :=
  LinearMap.BilinForm.toMatrix'_apply (p.bil i j) k l

lemma scroll_π (v : h.WeightReality U) (hx : X ∈ G.unipRad.skin) (hy : Y ∈ G.unipRad.skin) :
    Matrix.toBilin' (p.scroll i j) (p.π X) (p.π Y) = G.cell i j ⁅X,Y⁆ := by
  rw [scroll,LinearEquiv.apply_symm_apply]
  have a := v.bracket_u (p.mem (p.π X)) (p.lift_sub hy)
  have b := v.bracket_u hy (p.lift_sub hx)
  rw [lie_sub,sub_eq_zero] at a
  rw [← lie_skew,neg_eq_zero,sub_lie,sub_eq_zero] at b
  exact congrArg (G.cell i j) (a.trans b)

lemma scroll_bow (v : h.WeightReality U) : ShearCalibration (h.map p.rep).J (p.scroll i j) where
  rat σ _ := by
    have f (k : p.n) : twist σ (Pi.single k 1 : p.V) = Pi.single k 1 := by
      ext l
      change σ ((Pi.single k 1 : p.V) l) = _
      rw [Pi.single_apply]; split <;> simp
    ext k l
    change σ (p.scroll i j k l) = _
    rw [scroll_entry]
    rw [show ∀ X, σ (G.cell i j X) = G.cell i j (G.lieGal σ X) from fun _ => rfl]
    rw [lieGal_bracket,← p.lift_gal, ← p.lift_gal,f,f]
  skew := by
    ext k l
    rw [transpose_apply,Matrix.neg_apply,scroll_entry,scroll_entry,← map_neg,lie_skew]
  paired := by
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp]
    refine LinearMap.BilinForm.ext fun x y => ?_
    obtain ⟨X,hx,rfl⟩ := p.surj x
    obtain ⟨Y,hy,rfl⟩ := p.surj y
    rw [LinearMap.BilinForm.comp_apply]
    have f (Z) (hz : Z ∈ G.unipRad.skin) :
        Matrix.toLin' (h.map p.rep).J (p.π Z) = p.π (G.ad (h iDel) Z) := by
      rw [p.π_ad _ hz,stdOp_eq]; rfl
    rw [f X hx,f Y hy,p.scroll_π i j v hx hy,
      p.scroll_π i j v ((p.normal.ad_skin ..).mpr hx) ((p.normal.ad_skin ..).mpr hy),
      ← ad_bracket, v.ad_u _ (v.bracket_w hx hy)]
    simp [iDel]
