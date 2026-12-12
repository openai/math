module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DatumPair
public import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood

/-!
# Real chart of datum by axis slicing
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped RealApproximation Matrix.Norms.Operator

namespace Datum

variable (D : Datum)

lemma continuous_h (t) : Continuous (fun x => D.h x t) := by
  apply (D.quotient D.nonempty.some).continuous_iff.mpr
  simp only [Function.comp_def,D.equivariant]
  exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv

lemma continuous_act : ContinuousSMul D.plus D.X := by
  obtain ⟨x⟩ := D.nonempty
  refine ⟨(IsOpenQuotientMap.id.prodMap (D.orbit_open x)).isQuotientMap.continuous_iff.mpr ?_⟩
  exact ((D.quotient x).continuous.comp continuous_mul).congr
    (fun p => mul_smul p.1 p.2 x)

lemma _root_.OAI.AlgebraicGeometry.ZilberPink.Pink.QGrp.second (G : QGrp) : SecondCountableTopology G := by
  let : SecondCountableTopology (Matrix G.n G.n ℂ) := inferInstanceAs (SecondCountableTopology (G.n → G.n → ℂ))
  exact G.embedding_mat.isInducing.secondCountableTopology

lemma second : SecondCountableTopology D.X := by
  have := D.P.second
  have : SecondCountableTopology D.plus := IsInducing.subtypeVal.secondCountableTopology
  exact (D.orbit_open D.nonempty.some).secondCountableTopology

abbrev V := D.stain.steamL

lemma steam : AnalyticSubgroup D.plus D.V := D.drop.steam

variable (x : D.X)

abbrev motion := (D.h x).motion D.V

abbrev calm := (D.h x).calm D.V

lemma types : (D.h x).Types := (D.varnish x).shape.types

lemma score_mem : D.h x score ∈ D.plus := (D.varnish x).mem_plus _ score_real

private lemma smul_period (g : D.plus) (hg : ∀ t, Commute g.val (D.h x t)) :
    g ^ (Nat.card (Equiv.Perm ↥(D.h ⁻¹' {D.h x}))) • x = x := by
  let s := D.h ⁻¹' {D.h x}
  have e (y) : g • y ∈ s ↔ y ∈ s := by
    change D.h _ = _ ↔ D.h _ = _
    constructor
    · intro h
      rw [← inv_smul_smul g y]
      refine Hodge.ext (MonoidHom.ext fun t => (D.equivariant _ _ t).trans ?_)
      change g.val⁻¹ * _ * g.val⁻¹⁻¹ = _
      rw [h,(hg t).inv_left.eq,mul_inv_cancel_right]
    · intro h
      refine Hodge.ext (MonoidHom.ext fun t => (D.equivariant _ _ t).trans ?_)
      rw [h,(hg t).eq,mul_inv_cancel_right]
  have b : ((MulAction.toPermHom _ _ g).subtypePerm e) ^
      Nat.card (Equiv.Perm s) = 1 := pow_card_eq_one'
  erw [Equiv.Perm.subtypePerm_pow] at b
  change MulAction.toPermHom _ _ _ x = _
  rw [map_pow]
  exact congrArg (fun p : Equiv.Perm s => (p ⟨x,rfl⟩).val) b

lemma calm_fix {p} (hp : p ∈ D.calm x) :
    D.steam.lift ⟨p,hp.1⟩ • x = x := by
  have := (D.finite (D.h x)).to_subtype
  let n := Nat.card (Equiv.Perm ↥(D.h ⁻¹' {D.h x}))
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := Equiv.Perm _)).ne'
  have hv := (D.calm x).smul_mem (n : ℝ)⁻¹ hp
  have e : D.steam.lift ⟨_,hv.1⟩ ^ n = D.steam.lift ⟨_,hp.1⟩ := Subtype.ext <|
    (D.P.ex_nsmul ((n : ℝ)⁻¹ • p) n).symm.trans (congrArg D.P.ex (show _ = p by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hn,one_smul]))
  rw [← e]; exact smul_period D x _ (Hodge.still_commute hv.2)

/-- Exponentiate motion and act. -/
def pose (p : D.motion x) : D.X := D.steam.lift ⟨_,p.property.1⟩ • x

lemma continuous_pose : Continuous (D.pose x) :=
  (D.quotient x).continuous.comp (D.steam.continuous_lift.comp (continuous_subtype_val.subtype_mk _))

lemma pose_zero : D.pose x 0 = x := by
  change D.steam.lift 0 • x = _
  rw [D.steam.lift_zero,one_smul]

/-- Near x, one moves by exponentiating motion. -/
lemma map_pose : Filter.map (D.pose x) (𝓝 0) = 𝓝 x := by
  have c := (D.continuous_pose x).tendsto 0
  rw [D.pose_zero] at c
  refine le_antisymm c ?_
  obtain ⟨s⟩ := ProductInversion.pair D.steam ((D.h x).disjoint_motion D.V)
    ((D.h x).sup_motion D.steam (D.score_mem x) (D.types x))
  have e := (D.orbit_open x).map_nhds_eq 1
  simp only [one_smul] at e
  rw [← e]
  let k (g : D.plus) : D.motion x := ⟨(s.cut g).1,(s.parts _).1⟩
  have i : Tendsto Subtype.val (𝓝 (1 : D.plus)) (𝓝 1) := continuous_subtype_val.tendsto 1
  have t : Tendsto k (𝓝 1) (𝓝 0) := tendsto_subtype_rng.mpr ((continuous_fst.tendsto _).comp (s.tendsto.comp i))
  intro U hU
  rw [mem_map] at *
  filter_upwards [i.eventually s.right,t.eventually hU] with g e hg
  have ep : D.pose x (k g) = g • x := by
    obtain ⟨ha,hb⟩ := s.parts g.val
    rw [stitch_one] at e
    have eq : D.steam.lift ⟨_,ha.1⟩ * D.steam.lift ⟨_,hb.1⟩ = g := Subtype.ext (e g.property)
    have h := congrArg (fun g => g • x) eq
    rw [mul_smul,D.calm_fix x hb] at h
    exact h
  exact show g • x ∈ U from ep ▸ (show D.pose x (k g) ∈ U from hg)

abbrev Armature (h : Hodge D.P) :=
  ProductInversion h.axis (h.motion D.V) (h.calm D.V) D.plus

def armature : D.Armature (D.h x) :=
  ((D.h x).axis_sew D.steam (D.score_mem x) (D.types x)).some

section
variable {h : Hodge D.P} (s : D.Armature h)

def pace (y : D.X) : h.motion D.V :=
  ⟨(s.cut (D.h y score * (h score)⁻¹)).1, (s.parts _).1⟩

def stride (y : D.X) : D.plus :=
  D.steam.lift ⟨_,(D.pace s y).property.1⟩

lemma pace_self (s : D.Armature (D.h x)) : D.pace s x = 0 := by
  apply Subtype.ext
  simp [pace,s.cut_one]

lemma stride_self (s : D.Armature (D.h x)) : D.stride s x = 1 := by
  apply Subtype.ext
  change D.P.ex (D.pace s x).val = 1
  rw [D.pace_self]
  exact D.P.ex_zero

lemma pace_cont (s : D.Armature (D.h x)) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (D.pace s) y := by
  have c := (D.continuous_h score).mul (continuous_const (y := (D.h x score)⁻¹))
  have t := c.tendsto x
  change Tendsto _ _ (𝓝 (D.h x score * _)) at t
  simp only [mul_inv_cancel] at t
  filter_upwards [t.eventually s.cont] with y hy
  exact tendsto_subtype_rng.mpr (hy.comp c.continuousAt).fst

lemma stride_cont (s : D.Armature (D.h x)) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (D.stride s) y := by
  filter_upwards [D.pace_cont x s] with y hy
  have hh := continuous_subtype_val.continuousAt.comp hy
  have h : ContinuousAt (fun z => (⟨_,(D.pace s z).property.1⟩ : D.V)) y :=
    tendsto_subtype_rng.mpr hh
  exact D.steam.continuous_lift.continuousAt.comp h

lemma pace_pose (s : D.Armature (D.h x)) :
    ∀ᶠ p in 𝓝 0, D.pace s (D.pose x p) = p := by
  have t : Tendsto (fun p : D.motion x => (p.val,(0 : D.P.lie))) (𝓝 0) (𝓝 0) :=
    (continuous_subtype_val.prodMk continuous_const).tendsto _
  filter_upwards [t.eventually s.left] with p hp
  apply Subtype.ext
  change (s.cut (_ * _)).1 = _
  have e : D.h (D.pose x p) score * (D.h x score)⁻¹ = stitch (D.h x).axis (p.val,0) :=
    (mul_inv_eq_iff_eq_mul).mpr <| by
      rw [Hodge.axis_stitch]
      dsimp only
      rw [D.P.ex_zero,one_mul]
      exact D.equivariant (D.steam.lift ⟨_,p.property.1⟩) x score
  rw [e,hp ⟨p.property,zero_mem _⟩]

lemma stride_move (hx : D.h x = h) : ∀ᶠ y in 𝓝 x, D.stride s y • x = y := by
  subst h
  rw [← D.map_pose,eventually_map]
  filter_upwards [D.pace_pose x s] with p hp
  exact congrArg (D.pose x) hp

lemma local_inj : ∀ᶠ p in 𝓝 (x,x), D.h p.1 = D.h p.2 → p.1 = p.2 := by
  have e := D.stride_move x (D.armature x) rfl
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually e,
    (continuous_snd.tendsto _).eventually e] with p hx hy h
  have q : D.stride (D.armature x) p.1 = D.stride (D.armature x) p.2 := by
    simp [stride,pace,h]
  rw [← hx,← hy,q]

end

lemma t2 : T2Space D.X := by
  rw [t2Space_iff_nhds]
  intro x y h
  by_cases e : D.h y = D.h x
  · refine ⟨_,D.stride_move x (D.armature x) rfl,_,D.stride_move y (D.armature x) e,?_⟩
    exact disjoint_left.mpr fun z (hx : _ • _ = z) hy =>
      h (MulAction.injective _ (hx.trans (Eq.symm hy)))
  · have f : ¬∀ t, D.h x t = D.h y t := fun he => e (Hodge.ext (MonoidHom.ext he)).symm
    obtain ⟨t,ht⟩ := not_forall.mp f
    obtain ⟨U,hU,V,hV,d⟩ := t2Space_iff_nhds.mp inferInstance ht
    exact ⟨_,(D.continuous_h t).continuousAt.preimage_mem_nhds hU,
      _,(D.continuous_h t).continuousAt.preimage_mem_nhds hV, d.preimage _⟩
