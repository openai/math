module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.LabelRotationAndNodeGeometry
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Implicit
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Deck charts of the fold

These are layer charts on the cover (torus periods plus meridional reflection).
We use them to push fields around the holes, i.e., extend by zero, and for
exact clearance and uniqueness. In particular this covers a layer whose
registrations depend on parameters.

* `Base` -- a unit-jet chart, e.g., the placement at a node.
* `Good` -- also includes reparametrized (registered) charts, keeping
  unit reach on the clear set, without requiring unit jets there.
* `push` -- extension by zero; `Ink` -- regular field with the
  symmetries and clearance needed to use this.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open ConormalBounds
open SmoothRepresentative OAI.Analysis.NormEstimates
open scoped StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Set Filter Metric
open scoped FastCol Topology Matrix.Norms.Elementwise

section
/-- Lipschitz at most 1. -/
def NL {X Y : Type} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) : Prop := ∀ x y, ‖f x - f y‖ ≤ ‖x - y‖

/-- Size and Lipschitz at most 1. -/
structure BL {X Y : Type} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) : Prop where
  bound (x) : ‖f x‖ ≤ 1
  lip : NL f

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  {f g : X → Y}

lemma NL.id : NL (id : X → X) := fun _ _ => le_rfl

lemma BL.comp {g : Y → Z} (hg : BL g) (hf : NL f) : BL (fun x => g (f x)) :=
  ⟨fun x => hg.bound (f x), fun x y => (hg.lip _ _).trans (hf x y)⟩

lemma BL.const {y : Y} (hy : ‖y‖ ≤ 1) : BL (fun _ : X => y) :=
  ⟨fun _ => hy, fun x y => by rw [sub_self, norm_zero]; exact norm_nonneg _⟩

section
variable [IsUltrametricDist Y]

lemma NL.add (hf : NL f) (hg : NL g) : NL (fun x => f x + g x) := by
  intro x y
  rw [add_sub_add_comm]
  exact um_add (hf x y) (hg x y)

lemma BL.sub (hf : BL f) (hg : BL g) : BL (fun x => f x - g x) :=
  ⟨fun x => um_sub (hf.bound x) (hg.bound x), fun x y => by
    rw [sub_sub_sub_comm]
    exact um_sub (hf.lip x y) (hg.lip x y)⟩

lemma BL.smul [Scale] [NormedSpace 𝓡 Y] {a : X → 𝓡} (ha : BL a) (hf : BL f) :
    BL (fun x => a x • f x) where
  bound x := by rw [norm_smul]; exact ProductBound.le_one (ha.bound x) (norm_nonneg _) (hf.bound x)
  lip x y := by
    rw [← sub_add_sub_cancel (a x • f x) (a x • f y), ← smul_sub, ← sub_smul]
    apply um_add <;> rw [norm_smul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ha.bound x)).trans (hf.lip x y)
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf.bound y)).trans (ha.lip x y)

end

lemma NL.lipschitz (hf : NL f) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hf x y

variable [Scale] [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]

lemma NL.cd (hf : NL f) (x v) : ‖dirDerivWithin univ v f x‖ ≤ ‖v‖ := by
  rw [dirDerivWithin_univ]
  exact ((fderiv 𝓡 f x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_le_of_lipschitz _ hf.lipschitz))

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

lemma BL.of_jet [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] (hf : Regular f)
    (hj : ∀ x, JetBound {v | ‖v‖ ≤ 1} f x 1) : BL f :=
  ⟨fun x => (hj x).norm, fun x y => by
    simpa only [mul_one] using hf.lip_unit (x := y) (y := x) isOpen_univ
      (fun _ _ => trivial) (fun _ _ => hj _)⟩

end

variable [Scale]

lemma NL.cjac {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : NL f) (x) : ‖jacobianWithin univ f x‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun i j =>
    (norm_le_pi_norm _ i).trans ((hf.cd x (asymptoticUnitVec j)).trans_eq (norm_asymptoticUnitVec j))

end

variable [Scale]

/-- Chart, with a clearance score. -/
structure DeckChart where
  level : Lab → 𝓡
  site : Lab → AsymptoticVector3

def Route.chart (r : Route) (i : 𝓡) : DeckChart :=
  ⟨r.level i, r.place i⟩

namespace DeckChart

structure Shape (c : DeckChart) : Prop where
  regular_level : Regular c.level
  per_level : Per c.level
  even_level (x) : c.level (blink x) = c.level x
  jet_level (x) : JetBound {v | ‖v‖ ≤ 1} c.level x 1
  reg : Regular c.site
  per : Per c.site
  even (x) : c.site (blink x) = c.site x
  inj {x y} (hx : 1 ≤ c.level x) (hy : 1 ≤ c.level y)
    (he : c.site x = c.site y) :
    Period (x - y) ∨ Period (x - blink y)

structure Base (c : DeckChart) : Prop extends c.Shape where
  jet (x) : JetBound {v | ‖v‖ ≤ 1} c.site x 1
  jac {x} (hx : 1 ≤ c.level x) : ‖(jacobianWithin univ c.site x).det‖ = 1

structure Good (c : DeckChart) : Prop extends c.Shape, bl : BL c.site where
  iso {x} (hx : 1 ≤ c.level x) (v) : ‖dirDerivWithin univ v c.site x‖ = ‖v‖
  reach {x} (hx : 1 ≤ c.level x) {y} (hy : ‖y - c.site x‖ < 1) :
    ∃ w, c.site w = y ∧ ‖w - x‖ ≤ ‖y - c.site x‖

variable {c : DeckChart}

lemma Base.good (hc : c.Base) : c.Good where
  toShape := hc.toShape
  bl := BL.of_jet hc.reg hc.jet
  iso hx v := (hc.jet _).dirDerivWithin_iso (hc.jac hx) v
  reach {x} hx {y} hy := by
    have hr := hc.reg.mono (subset_univ (ball x 1))
    have hj := fun w (_ : w ∈ ball x 1) => hc.jet w
    obtain ⟨w, hw, rfl⟩ := unit_fill_det hr hj (hc.jac hx)
      (show y ∈ ball _ _ by rwa [mem_ball, dist_eq_norm])
    exact ⟨w, rfl, (unit_iso_det hr hj (hc.jac hx)
      (mem_ball_self zero_lt_one) hw).ge⟩

end DeckChart

lemma Route.Good.chart {r : Route} (hr : r.Good) {i} (hi : i ∈ r.nodes) :
    (r.chart i).Base where
  regular_level := (hr.node hi).regular_level
  per_level := (hr.node hi).per_level
  even_level := (hr.node hi).even_level
  jet_level := (hr.node hi).jet_level
  reg := (hr.node hi).regular_place
  per := (hr.node hi).per_place
  even := (hr.node hi).even_place
  inj := (hr.node hi).inj_place
  jet := (hr.node hi).jet_place
  jac {x} hx := by
    change ‖(jacobianWithin _ (r.place i) x).det‖ = 1
    rw [(hr.node hi).det_place hx, hr.norm_volume hi]

namespace DeckChart

variable {c : DeckChart}

lemma Good.deriv (hc : c.Good) (x v) : ‖dirDerivWithin univ v c.site x‖ ≤ ‖v‖ :=
  hc.lip.cd x v

lemma Shape.move (hc : c.Shape) {x y : Lab} (h : ‖y - x‖ < 1) :
    c.level x < c.level y + 1 := by
  refine sub_lt_iff_lt_add'.mp (lt_of_not_ge fun hh => h.not_ge ?_)
  calc
    1 ≤ ‖c.level x - c.level y‖ := by simpa using norm_mono zero_le_one hh
    _ ≤ ‖y - x‖ := ((BL.of_jet hc.regular_level hc.jet_level).lip x y).trans_eq (norm_sub_rev ..)

lemma Shape.move' (hc : c.Shape) {x y : Lab} (h : ‖y - x‖ < 1)
    {a} (hx : a + 1 ≤ c.level x) : a < c.level y :=
  lt_of_add_lt_add_right (hx.trans_lt (hc.move h))

lemma Good.near (hc : c.Good) {x : Lab} (hx : 2 ≤ c.level x) {y}
    (h : ‖y - c.site x‖ < 1) : ∃ w, 1 < c.level w ∧ c.site w = y := by
  obtain ⟨w, e, h'⟩ := hc.reach (one_le_two.trans hx) h
  exact ⟨w, hc.move' (h'.trans_lt h) (by rwa [one_add_one_eq_two]), e⟩

lemma Good.bijective (hc : c.Good) {x} (hx : 1 ≤ c.level x) :
    Function.Bijective (fderiv 𝓡 c.site x) := by
  let L := (fderiv 𝓡 c.site x).toLinearMap
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun v hv => by
    change fderiv 𝓡 c.site x v = 0 at hv
    apply norm_eq_zero.mp
    rw [← hc.iso hx, dirDerivWithin_univ, hv, norm_zero]
  exact ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩

/-- Strictly covered region. -/
def patch (c : DeckChart) : Set AsymptoticVector3 := c.site '' {x | 1 < c.level x}

/-- Away from fields supported on level ≥ 2. -/
def exterior (c : DeckChart) : Set AsymptoticVector3 := (c.site '' {x | 2 ≤ c.level x})ᶜ

lemma cover (c : DeckChart) : c.patch ∪ c.exterior = univ :=
  eq_univ_of_forall fun y => by
    by_cases h : y ∈ c.site '' {x | 2 ≤ c.level x}
    · obtain ⟨x, hx, rfl⟩ := h
      exact .inl ⟨x, one_lt_two.trans_le hx, rfl⟩
    · exact .inr h

lemma Shape.openRep_level (hc : c.Shape) (a) :
    OpenRep {x | a < c.level x} :=
  (OpenRep.Ioi a).preimage hc.regular_level.ni

lemma Good.openRep_patch (hc : c.Good) : OpenRep c.patch :=
  OpenRep.image_of_reg (hc.openRep_level _) (hc.reg.mono (subset_univ _))
    (fun _ hx => hc.bijective (le_of_lt hx))

lemma Shape.openRep_exterior (hc : c.Shape) : OpenRep c.exterior := by
  let out (y : AsymptoticVector3) (x : Lab) := c.level x < 2 ∨ c.site x - y ≠ 0
  have h : OpenRep {p : AsymptoticVector3 × Lab | out p.1 p.2} :=
    ((OpenRep.Iio 2).preimage (hc.regular_level.ni.after NearlyInternalOn.id.snd)).union
      ((OpenRep.compl_singleton 0).preimage
        ((hc.reg.ni.after NearlyInternalOn.id.snd).sub NearlyInternalOn.id.fst))
  have e : c.exterior = {y | ∀ x ∈ cube, out y x} := by
    ext y
    constructor
    · intro hy x _
      exact (lt_or_ge (c.level x) 2).imp_right fun hx E => hy ⟨x, hx, sub_eq_zero.mp E⟩
    · rintro hy ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hp⟩ := mod_period x
      specialize hy z hz
      unfold out at hy
      rw [← hc.per_level.sub hp, ← hc.per.sub hp] at hy
      exact hy.elim (not_lt.mpr hx) (fun e => e (sub_self _))
  rw [e]; exact OpenRep.forall_compact (h := h) kSet_cube

open Classical in
/-- Extend by zero. Uses closed coverage for convenience in evaluation. -/
def push {Y : Type} [Zero Y] (c : DeckChart) (f : Lab → Y) (y : AsymptoticVector3) : Y :=
  if h : ∃ x, 1 ≤ c.level x ∧ c.site x = y then f h.choose else 0

lemma push_ne {Y : Type} [Zero Y] {f : Lab → Y} {y} (hy : c.push f y ≠ 0) :
    ∃ x, 1 ≤ c.level x ∧ c.site x = y ∧ f x ≠ 0 := by
  unfold push at hy
  split at hy
  · rename_i h; exact ⟨_, h.choose_spec.1, h.choose_spec.2, hy⟩
  · exact (hy rfl).elim

lemma Good.support_push {Y : Type} [Zero Y] (hc : c.Good) (f : Lab → Y) :
    Function.support (c.push f) ⊆ closedBall 0 1 := by
  intro y hy; obtain ⟨x, _, rfl, _⟩ := push_ne hy
  exact mem_closedBall_zero_iff.mpr (hc.bound x)

lemma norm_push {Y : Type} [SeminormedAddCommGroup Y] {f : Lab → Y} {A}
    (h : ∀ x, ‖f x‖ ≤ A) (y) : ‖c.push f y‖ ≤ A := by
  unfold push
  split
  · exact h _
  · exact (norm_zero.trans_le (norm_nonneg _)).trans (h 0)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A smooth field that descends and avoids the holes. -/
structure Ink (c : DeckChart) (f : Lab → Y) : Prop where
  reg : Regular f
  per : Per f
  even (x) : f (blink x) = f x
  supp {x} (hx : c.level x < 2) : f x = 0

namespace Ink

variable {f : Lab → Y} (hf : c.Ink f)
include hf

lemma eval (hc : c.Good) {x} (hx : 1 ≤ c.level x) :
    c.push f (c.site x) = f x := by
  unfold push
  split
  · rename_i h
    obtain h1 | h2 := hc.inj h.choose_spec.1 hx h.choose_spec.2
    · exact hf.per.sub h1
    · exact (hf.per.sub h2).trans (hf.even x)
  · rename_i h; exact (h ⟨x, hx, rfl⟩).elim

lemma pull (hc : c.Good) {x} (hx : 1 < c.level x) :
    c.push f ∘ c.site =ᶠ[𝓝 x] f :=
  mem_of_superset ((hc.openRep_level 1).isOpen.mem_nhds hx)
    (fun _ hz => hf.eval hc (le_of_lt hz))

lemma on {y} (hy : c.push f y ≠ 0) :
    ∃ x, 2 ≤ c.level x ∧ c.site x = y ∧ f x ≠ 0 := by
  obtain ⟨x, _, he, hn⟩ := push_ne hy
  exact ⟨x, le_of_not_gt fun hx => hn (hf.supp hx), he, hn⟩

lemma off {y} (hy : y ∈ c.exterior) : c.push f y = 0 := by
  by_contra h
  obtain ⟨x, hx, e, _⟩ := hf.on h
  exact hy ⟨x, hx, e⟩

lemma off_germ (hc : c.Good) {y} (hy : y ∈ c.exterior) :
    c.push f =ᶠ[𝓝 y] (fun _ => 0) :=
  mem_of_superset (hc.openRep_exterior.isOpen.mem_nhds hy) (fun _ hz => hf.off hz)

lemma regular_push [ModelVectorSpace Y Y₀] (hc : c.Good) : Regular (c.push f) := by
  unfold Regular
  rw [← c.cover]
  refine RegularOn.union ?_ ?_ hc.openRep_patch hc.openRep_exterior
  · exact (hc.reg.mono (subset_univ _)).descend
      ((hf.reg.mono (subset_univ _)).congr (fun _ hx => hf.eval hc (le_of_lt hx)))
      (hc.openRep_level _) (fun _ hx => hc.bijective (le_of_lt hx))
  · exact (RegularOn.const 0).congr (fun _ hx => hf.off hx)

lemma jet_push [ModelVectorSpace Y Y₀] (hc : c.Good) {r A : ℝ} (hr : 0 ≤ r)
    (hsite : ∀ x, PositiveOrderJetBound {d | ‖d‖ ≤ r} c.site x {d | ‖d‖ ≤ r})
    (h : ∀ x, JetBound {d | ‖d‖ ≤ r} f x A)
    (y) : JetBound {d | ‖d‖ ≤ r} (c.push f) y A := by
  have hy : y ∈ c.patch ∪ c.exterior := by rw [c.cover]; trivial
  rcases hy with ⟨x, (hx : 1 < c.level x), rfl⟩ | hy
  · exact ((h x).congr (hf.pull hc hx)).descend (hsite x) (hc.bijective hx.le)
      (by simpa)
      (fun _ hv _ hw => um_sub hv hw)
      (fun v hv => (hc.iso hx.le v).symm.trans_le hv)
  · exact ((JetBound.const 0).mono (by rw [norm_zero]; exact (h 0).nonneg)).congr
      (hf.off_germ hc hy)

lemma jet_base [ModelVectorSpace Y Y₀] (hc : c.Base) {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ x, JetBound {d | ‖d‖ ≤ r} f x A) (y) :
    JetBound {d | ‖d‖ ≤ r} (c.push f) y A :=
  hf.jet_push hc.good hr.le (fun x => by
    simpa only [mul_one] using (hc.jet x).map.shrink_ball hr hr') h y

lemma bl_push [ModelVectorSpace Y Y₀] (hc : c.Good) (h : BL f) : BL (c.push f) := by
  refine ⟨norm_push h.bound, fun y z => ?_⟩
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have one (y z) (d : ‖y - z‖ < 1) (hz : c.push f z ≠ 0) :
      ‖c.push f y - c.push f z‖ ≤ ‖y - z‖ := by
    obtain ⟨x, hx, rfl, _⟩ := hf.on hz
    have hx₁ := one_le_two.trans hx
    obtain ⟨w, rfl, hw⟩ := hc.reach hx₁ d
    have hw₁ : 1 < c.level w := hc.move' (hw.trans_lt d) (by rwa [one_add_one_eq_two])
    rw [hf.eval hc hx₁, hf.eval hc hw₁.le]
    exact (h.lip w x).trans hw
  rcases le_or_gt 1 ‖y - z‖ with d | d
  · exact (um_sub (norm_push h.bound y) (norm_push h.bound z)).trans d
  by_cases hz : c.push f z = 0
  · by_cases hy : c.push f y = 0
    · rw [hy, hz, sub_self, norm_zero]
      exact norm_nonneg _
    rw [norm_sub_rev, norm_sub_rev y]
    exact one z y (by rwa [norm_sub_rev]) hy
  exact one y z d hz

end Ink

/-- Change of covering labels by a deck-equivariant isometry. -/
lemma Good.register (hc : c.Good) {g : Lab → Lab} (hg : Regular g)
    (hiso : ∀ x y, ‖g x - g y‖ = ‖x - y‖)
    (hd : ∀ x v, ‖dirDerivWithin univ v g x‖ = ‖v‖)
    (hs : Function.Surjective g)
    (hp : ∀ x h, Period h → g (x + h) = g x + h)
    (hb : ∀ x, g (blink x) = blink (g x))
    (hl : ∀ x, 1 ≤ c.level x → 1 ≤ c.level (g x)) :
    (⟨c.level, c.site ∘ g⟩ : DeckChart).Good := by
  have gp {x y} (h : Period (g x - g y)) : Period (x - y) := by
    have e : x = y + (g x - g y) := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← hiso, hp _ _ h, add_sub_cancel, sub_self, norm_zero]
    rw [e, add_sub_cancel_left]; exact h
  have chain x v : dirDerivWithin univ v (c.site ∘ g) x =
      dirDerivWithin univ (dirDerivWithin univ v g x) c.site (g x) := by
    simp only [dirDerivWithin_univ]
    rw [fderiv_comp _ ((hc.reg).regAt univ_mem).diff (hg.regAt univ_mem).diff]
    rfl
  refine
    { regular_level := hc.regular_level
      per_level := hc.per_level
      even_level := hc.even_level
      jet_level := hc.jet_level
      reg := hc.reg.after hg
      per := ?_
      even := ?_
      inj := ?_
      bl := hc.bl.comp (fun x y => (hiso x y).le)
      iso := ?_
      reach := ?_ }
  · intro x h hh
    simp only [Function.comp_apply, hp _ _ hh]
    exact hc.per _ _ hh
  · intro x; simp only [Function.comp_apply, hb, hc.even]
  · intro x y hx hy he
    rcases hc.inj (hl x hx) (hl y hy) he with p | p
    · exact .inl (gp p)
    · rw [← hb] at p; exact .inr (gp p)
  · intro x hx v; dsimp only
    rw [chain, hc.iso (hl x hx), hd]
  · intro x hx y h
    obtain ⟨z, e, d⟩ := hc.reach (hl x hx) h
    obtain ⟨w, rfl⟩ := hs z
    exact ⟨w, e, (hiso w x).symm.trans_le d⟩

end DeckChart

/-!
## Deck chart clearance masks and Lipschitz estimates
-/

namespace DeckChart

variable {c : DeckChart} {a : 𝓡}

/-- Clearance cutoff. -/
def mask (c : DeckChart) (a : 𝓡) (x : Lab) : 𝓡 := cstep (c.level x - a)

lemma mask_zero {x} (hx : c.level x ≤ a) : c.mask a x = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr hx)

lemma mask_one {x} (hx : a + 1 ≤ c.level x) : c.mask a x = 1 :=
  cstep_one_of_one_le (le_sub_iff_add_le'.mpr hx)

namespace Shape
variable (hc : c.Shape)
include hc

lemma regular_mask (a) : Regular (c.mask a) :=
  (hc.regular_level.sub (.const _)).cstep

lemma jet_mask (a x) : JetBound {v | ‖v‖ ≤ 1} (c.mask a) x 1 :=
  (cjet_cstep _).comp ((hc.jet_level x).map.sub_const a)

lemma bl_mask (a) : BL (c.mask a) := BL.of_jet (hc.regular_mask _) (hc.jet_mask _)

lemma per_mask (a) : Per (c.mask a) := by
  intro x h hh; rw [mask, mask, hc.per_level _ _ hh]

lemma even_mask (a x) : c.mask a (blink x) = c.mask a x := by
  rw [mask, mask, hc.even_level]

end Shape
end DeckChart

/-!
## Vertical registrations

Small Lipschitz perturbation of identity, preserving deck action. A
unit-jet field pulled back through a conormally controlled registration
has conormal bounds too. We use this extensively on the placement itself.
-/

/-- Lipschitz small vertical shift. -/
structure Registration (η : Lab → 𝓡) (σ : ℝ) : Prop where
  reg : Regular η
  per : Per η
  odd (x) : η (blink x) = -η x
  bound (x) : ‖η x‖ ≤ σ
  deriv (x) : ‖fderiv 𝓡 η x‖ ≤ σ
  small : σ < 1

variable {η : Lab → 𝓡} {σ : ℝ}

namespace Registration

lemma of_con {b K} (hb : Frame b K) (he : Con b K η σ) (hv : Con b K (vv η) σ)
    (ho : ∀ x, η (blink x) = -η x) (hs : σ < 1) :
    Registration η σ :=
  ⟨he.reg, he.per, ho, he.le, deriv_bound hb he hv, hs⟩

variable (h : Registration η σ)
include h

lemma nonneg : 0 ≤ σ := (norm_nonneg _).trans (h.bound 0)

lemma regular_slide : Regular (slide η) := .add .id (h.reg.smul (.const _))

lemma deriv_bound' (x v) : ‖fderiv 𝓡 η x v‖ ≤ σ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right (h.deriv x) (norm_nonneg _))

lemma vv_le (x) : ‖vv η x‖ ≤ σ := by
  change ‖fderiv 𝓡 η x (asymptoticUnitVec 2)‖ ≤ σ
  simpa only [norm_asymptoticUnitVec, mul_one] using h.deriv_bound' x (asymptoticUnitVec 2)

lemma unit (x) : ‖1 + vv η x‖ = 1 := by
  refine Eq.trans (b := ‖(1 : 𝓡)‖) ?_ norm_one
  apply norm_eq_of_near
  rw [add_sub_cancel_left, norm_one]
  exact (h.vv_le x).trans_lt h.small

lemma period (x k) (hk : Period k) : slide η (x + k) = slide η x + k := by
  rw [slide, slide, h.per x k hk, add_right_comm]

lemma slide_blink (x) : slide η (blink x) = blink (slide η x) := by
  simp [slide, h.odd]

lemma close (x) : ‖slide η x - x‖ < 1 := by
  rw [slide, add_sub_cancel_left, norm_smul, norm_asymptoticUnitVec, mul_one]
  exact (h.bound x).trans_lt h.small

lemma lip (x y) : ‖η x - η y‖ ≤ σ * ‖x - y‖ := by
  rw [← sub_zero (η x - η y)]
  exact h.reg.approx_sub isOpen_univ (fun _ _ => trivial)
    (fun _ _ => by rw [sub_zero, dirDerivWithin_univ]; exact h.deriv_bound' ..)

private lemma perturbs :
    (∀ x y, ‖slide η x - slide η y‖ = ‖x - y‖) ∧ Function.Bijective (slide η) :=
  um_perturb (g := fun z => η z • asymptoticUnitVec 2) h.small fun x y => by
    rw [← sub_smul, norm_smul, norm_asymptoticUnitVec, mul_one]
    exact h.lip x y

lemma iso (x y) : ‖slide η x - slide η y‖ = ‖x - y‖ := h.perturbs.1 x y
lemma bijective : Function.Bijective (slide η) := h.perturbs.2

lemma dirDerivWithin_slide (x v) :
    dirDerivWithin univ v (slide η) x = v + fderiv 𝓡 η x v • asymptoticUnitVec 2 := by
  have he := h.reg.regAt (x := x) univ_mem
  unfold slide
  rw [RegularAt.id.cdr.dirDerivWithin_add (he.smul (.const _)).cdr,
    he.cdr.dirDerivWithin_smul (RegularAt.const _).cdr,
    dirDerivWithin_const, smul_zero, add_zero,
      dirDerivWithin_id uniqueDiffWithinAt_univ, dirDerivWithin_univ]

lemma vertical (x) :
    dirDerivWithin univ (asymptoticUnitVec 2) (slide η) x = (1 + vv η x) • asymptoticUnitVec 2 := by
  rw [h.dirDerivWithin_slide, add_smul, one_smul]; rfl

lemma norm_dirDerivWithin_slide (x v) : ‖dirDerivWithin univ v (slide η) x‖ = ‖v‖ := by
  rw [h.dirDerivWithin_slide]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  apply norm_eq_of_near
  rw [add_sub_cancel_left, norm_smul, norm_asymptoticUnitVec, mul_one]
  exact (h.deriv_bound' ..).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) h.small)

lemma det (x) : (jacobianWithin univ (slide η) x).det = 1 + vv η x := by
  simp [Matrix.det_fin_three, jacobianWithin_apply, h.dirDerivWithin_slide, asymptoticUnitVec, vv, cv]

section Deck
variable {c : DeckChart}

lemma clear (hc : c.Shape) (hs : ∀ x, c.level x < 8 → η x = 0)
    {x} (hx : 1 ≤ c.level x) : 1 ≤ c.level (slide η x) := by
  rcases lt_or_ge (c.level x) 8 with hlo | hhi
  · simpa only [slide, hs x hlo, zero_smul, add_zero]
  exact (hc.move' (h.close x) (le_trans (by norm_num) hhi)).le

lemma register (hc : c.Good) (hs : ∀ x, c.level x < 8 → η x = 0) :
    (⟨c.level, c.site ∘ slide η⟩ : DeckChart).Good :=
  hc.register h.regular_slide h.iso h.norm_dirDerivWithin_slide h.bijective.surjective
    h.period h.slide_blink (fun _ => h.clear hc.toShape hs)

end Deck
end Registration

section Con

/-- Analytic lemma for unit-jet fields. -/
lemma wdisc_unit {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : X → Y} (hf : Regular f) {A} (hj : ∀ x, JetBound {v | ‖v‖ ≤ 1} f x A)
    {x p} (hp : WDisc x 1 p) :
    WDisc (f x) A (fun z => f (p z)) :=
  hp.of_cjet zero_lt_one (hf.mono (subset_univ _)) fun y _ =>
    (hj y).mono_set fun _ => mem_closedBall_zero_iff.mp

lemma wdisc_slide {p} (hp : WDisc (p 0) 1 p) {e : 𝓡 → Lab → 𝓡}
    (he : Disc fun z => e z (p z)) (h : ∀ z, ‖z‖ < 1 → ‖e z (p z)‖ ≤ 1) :
    WDisc (slide (e 0) (p 0)) 1 (fun z => slide (e z) (p z)) :=
  hp.add
    ⟨rfl, he.smul (.const _), fun z hz => by
      rw [← sub_smul, norm_smul, norm_asymptoticUnitVec, mul_one]
      exact um_sub (h z hz) (h 0 (by simp))⟩

variable {b : Lab → 𝓡} {K}

lemma Frame.wdisc (hb : Frame b K) {v} (hv : v ∈ alf b K) (x) :
    WDisc x 1 (fun z => coFlow v z x) := by
  have h (z) (hz : ‖z‖ < 1) : ‖coFlow v z x - x‖ ≤ ‖z‖ := by
    simpa only [mul_one] using hb.chart.norm_move hv (mem_univ x) hz
  obtain ⟨_, ha⟩ := hb.chart_fields v hv
  refine ⟨?_, hb.chart.disc_flow hv ha (mem_univ x), fun z hz => (h z hz).trans hz.le⟩
  simpa [sub_eq_zero] using h 0 (by simp)

lemma con_slide {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    (hb : Frame b K) (he : Con b K η 1) {f : Lab → Y} (hf : Regular f) (hp : Per f)
    {A} (hj : ∀ x, JetBound {v | ‖v‖ ≤ 1} f x A) :
    Con b K (f ∘ slide η) A := by
  have hr : Regular (slide η) := .add .id (he.reg.smul (.const _))
  apply con_of_disc hb (hf.after hr) _ (fun _ => (hj _).norm)
  · intro w hw x
    have h := hb.wdisc hw x
    have h' : WDisc (coFlow w 0 x) 1 (fun z => coFlow w z x) := by
      rw [show coFlow w 0 x = x from h.center]
      exact h
    exact (wdisc_unit hf hj (wdisc_slide (e := fun _ => η) h'
      (he.disc hb hw x) (fun _ _ => he.le _))).disc
  · intro x k hk
    dsimp only
    rw [slide, he.per x k hk, add_right_comm, hp _ _ hk]
    rfl

end Con
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
