import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.OrderedCylinders

/-!
A transverse slice of a cylinder determines an outgoing boundary decoration. Shortening the
transverse segment preserves the induced boundary data.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle CylinderReparam LittleDisks
open scoped ContDiff

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {e : Cylinder.Boundary h Y}

private lemma pullField_germ {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {f g : A.X → B.X}
    {x : A.X} (he : f =ᶠ[𝓝 x] g) (b : Field B) :
    gaugePull A f 1 b x = gaugePull A g 1 b x := by
  change Fiber.mk (((b (f x)).frame).comp (derivAt A B f x)) ((b (f x)).phase / 1) = _
  rw [d_congr he, he.eq_of_nhds]
  rfl

namespace Transversality

def readSlice (r : ℝ) (b : Field (infiniteCylinder Y)) :=
  gaugePull Y.toOpenManifold (fun y => (y, r)) 1 b

def Crosses (b : Field (infiniteCylinder Y)) :=
  ∀ (r : ℝ) (y : Y.X), (y, r) ∈ TangleCategory.support b.frame → Surjective (readSlice r b y).frame

lemma surj_vertical {b : Field (infiniteCylinder Y)} (hc : Crosses b)
    {f : ℝ → ℝ} {z : Y.X × ℝ}
    (hf : SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) (Prod.map id f) z)
    (hz : Prod.map id f z ∈ TangleCategory.support b.frame) :
    Surjective (gaugePull (infiniteCylinder Y) (B := infiniteCylinder Y)
        (Prod.map id f) 1 b z).frame := by
  rcases z with ⟨y, r⟩
  have e :
      readSlice r (gaugePull (infiniteCylinder Y) (B := infiniteCylinder Y) (Prod.map id f) 1 b) y =
      readSlice (f r) b y :=
    pullField_comp (smoothAt_id.pair (smoothAt_const _)) hf _
  have h := hc (f r) y hz
  rw [← e] at h
  intro w
  obtain ⟨v, hv⟩ := h w
  exact ⟨_, hv⟩

lemma reparam {b : Field (infiniteCylinder Y)} (hc : Crosses b)
    {f : ℝ → ℝ} (hf : ∀ z, SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) (Prod.map id f) z) :
    Crosses (gaugePull (infiniteCylinder Y) (B := infiniteCylinder Y) (Prod.map id f) 1 b) := by
  intro r y hy
  have e :
      readSlice r (gaugePull (infiniteCylinder Y) (B := infiniteCylinder Y) (Prod.map id f) 1 b) y =
      readSlice (f r) b y :=
    pullField_comp (smoothAt_id.pair (smoothAt_const _)) (hf _) _
  rw [e]
  exact hc _ _ (by
    intro h
    apply hy
    change (b (y, f r)).frame = 0 at h
    change (b (y, f r)).frame.comp _ = 0
    rw [h]
    rfl)

end Transversality

open Transversality

def ExtendedDecoration.Transverse (a : ExtendedDecoration e) : Prop := Crosses a.field

namespace ExtendedDecoration.Transverse
variable {a : ExtendedDecoration e} (hc : a.Transverse)

private theorem hasDots :
    a.Transverse → ∃ d : ℝ → Endpoint h Y, BoundaryFamilyOn R univ d ∧
      ∀ r, (d r).field = readSlice r a.field ∧ (d r).phases = e.src.phases := by
  intro hc
  have w : BoundaryFamilyOn R univ (fun _ => e.src) := .const _
  have l :
      PhasedOn h R Y.toOpenManifold univ (fun _ => e.src.phases)
        (fun r => readSlice r a.field) := by
    refine PhasedOn.mk w.regularBackground ?_
    intro z hz
    let F (p : ℝ × Y.X) := (p.2, p.1)
    exact ((ExtendedDecorationFamily.const a).phaseCondition _ hz).pull (F := F)
      (L := fun _ => e.src.phases) (G := 1) (area hz)
      (smoothAt_snd.pair smoothAt_fst).smoothGermWithin self_mem_nhdsWithin .refl (hc _ _)
  have sm : UniformAtInfinity R univ (fun r y => e.src.phases y = 1 ∧ readSlice r a.field y = 0) :=
    (a.small.and e.src.trivialAtInfinity).mono fun _ hy r _ => ⟨hy.2.1, pullField_blank (hy.1 r)⟩
  choose d h using fun r => l.mkMarkedPoint sm r trivial
  refine ⟨d, ?_, h⟩
  constructor
  · simp_rw [fun r => (h r).2]
    exact w.regularBackground
  · simp_rw [fun r => (h r).2, fun r => (h r).1]
    exact l.phaseCondition
  · exact sm.mono fun y hy p hp => ⟨(congrFun (h p).2 y).trans (hy p hp).1,
      (congrFun (h p).1 y).trans (hy p hp).2⟩

private lemma segment (b : ℝ) (hb : 0 < b) (h1 : b < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ w : ℝ → ℝ, (∀ r, SmoothAt R R w r) ∧
      (∀ x, -b ≤ x → x ≤ b → w x = x) ∧
      (∀ x, x ≤ -b → w x ≤ -b) ∧ (∀ x, b ≤ x → b ≤ w x) ∧
      (∀ x, x ≤ -c → w x = -1) ∧ (∀ x, c ≤ x → w x = 1) := by
  obtain ⟨c, bc, c1⟩ := exists_between h1
  let p := fun x => Real.smoothTransition ((x - b)/(c - b)) * (1 - x)
  have sm : ContDiff ℝ ∞ p :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)
  have left x (hx : x ≤ b) : p x = 0 := by
    dsimp [p]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr bc.le)), zero_mul]
  have right x (hx : c ≤ x) : p x = 1-x := by
    dsimp [p]
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr bc)).mpr
      (by linarith)), one_mul]
  have bound x (hx : b ≤ x) : b ≤ x+p x := by
    rcases le_total c x with h|h
    · rw [right _ h]; linarith
    exact le_add_of_le_of_nonneg hx
      (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  refine ⟨c, hb.trans bc, c1, fun x => x + p x - p (-x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r => (smoothAt_self_iff ..).mpr (.of_forall fun _ =>
      ((contDiff_id.add sm).sub (sm.comp contDiff_id.neg)).contDiffAt)
  · intro x l u
    dsimp only
    rw [left x u, left _ (by linarith)]; ring
  · intro x h
    dsimp only
    rw [left x (by linarith)]
    linarith [bound (-x) (by linarith)]
  · intro x h
    dsimp only
    rw [left (-x) (by linarith)]
    linarith [bound x h]
  · intro x h
    dsimp only
    rw [left x (by linarith), right _ (by linarith)]; ring
  · intro x h
    dsimp only
    rw [left (-x) (by linarith), right x h]; ring

end ExtendedDecoration.Transverse

structure OutgoingDecoration (p : Endpoint h Y) where
  tgt : Endpoint h Y
  same : tgt.phases = p.phases
  extendedDecoration : ExtendedDecoration ⟨p, tgt, same⟩

abbrev OutgoingDecoration.boundary {p : Endpoint h Y} (s : OutgoingDecoration p) :
    Cylinder.Boundary h Y :=
  ⟨p, s.tgt, s.same⟩

def ExtendedDecoration.outgoingDecoration (a : ExtendedDecoration e) : OutgoingDecoration e.src :=
  ⟨e.tgt, e.same, a⟩

lemma OutgoingDecoration.ext {p : Endpoint h Y} {s s' : OutgoingDecoration p}
    (e : s.extendedDecoration.field = s'.extendedDecoration.field) :
    s = s' := by
  have h : s.tgt = s'.tgt := by
    refine PhasedTangle.Boundary.ext (funext fun y => ?_) (s.same.trans s'.same.symm)
    refine (gaugePull_cancel (g := 1) (x := (y, (1 : ℝ)))
      (A := infiniteCylinder Y) (B := Y.toOpenManifold) surj_fst).mp ?_
    exact (s.extendedDecoration.east _ le_rfl).symm.trans ((congrFun e _).trans
        (s'.extendedDecoration.east _ le_rfl))
  cases s; cases s'; cases h; exact congrArg _ (ExtendedDecoration.ext e)

namespace ExtendedDecoration.Transverse

theorem shorten {a : ExtendedDecoration e} (hc : a.Transverse) :
    ∃ q : ℝ → OutgoingDecoration e.src,
      ExtendedDecorationFamily R univ (fun t => (q t).extendedDecoration) ∧
      (∀ t, (q t).extendedDecoration.Transverse) ∧
      q 0 = a.outgoingDecoration ∧ q 1 = (through e.src).outgoingDecoration := by
  obtain ⟨b, hb, hb1, stop⟩ := a.constantEnds
  obtain ⟨c, hc0, hc1, w, sw, mid, left, right, start, finish⟩ := segment b hb hb1
  obtain ⟨c', cc, c1⟩ := exists_between hc1
  let top (t : ℝ) := (1 - t) - t
  let f (t r : ℝ) := (1 - t) * w r - t
  let g t : (infiniteCylinder Y).X → (infiniteCylinder Y).X := Prod.map id (f t)
  let v t := gaugePull (infiniteCylinder Y) (B := infiniteCylinder Y) (g t) 1 a.field
  have sg z : SmoothAt (R.prod (infiniteCylinder Y)) (infiniteCylinder Y) (uncurry g) z := by
    have i := smoothAt_id (A := R.prod (infiniteCylinder Y)) (x := z)
    have one : SmoothAt (R.prod (infiniteCylinder Y)) R (fun _ => (1 : ℝ)) z := smoothAt_const _
    exact i.snd.fst.pair (((one.sub i.fst).mul
      ((sw _).comp i.snd.snd)).sub i.fst)
  have gs t z : SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) (g t) z := (sg (t, z)).slice

  obtain ⟨d, hd, rd⟩ := hasDots hc
  let k (t : ℝ) : Cylinder.Boundary h Y := ⟨e.src, d (top t), (rd _).2⟩
  have rt : SmoothChangeOn R R univ univ top :=
    ⟨mapsTo_univ .., fun _ _ =>
      (((smoothAt_const (1 : ℝ)).sub smoothAt_id).sub smoothAt_id).smoothGermWithin⟩
  have wk : Cylinder.BoundaryFamily R univ k :=
    ⟨.const _, hd.reparam rt⟩
  have glow :
      CompatibleFamily h R (infiniteCylinder Y) univ (fun _ => e.src.phases ∘ Prod.fst) v := by
    intro z hz
    have h₁ := (ExtendedDecorationFamily.const a).phaseCondition («over» (uncurry g) z) hz
    refine h₁.pull (L := fun _ => e.src.phases ∘ Prod.fst) (G := 1) (area hz)
      (sg _).smoothGermWithin self_mem_nhdsWithin .refl ?_
    exact surj_vertical hc (gs z.1 z.2)
  have sm : ∀ᶠ y in cocompact Y.X, ∀ t r, v t (y, r) = 0 :=
    a.small.mono fun _ hy _ _ => pullField_blank (hy _)

  have west t (z : Y.X × ℝ) (hz : f t z.2 ≤ -b) :
      v t z = gaugePull (infiniteCylinder Y) Prod.fst 1 e.src.field z :=
    (gaugePull_mono (stop.west (g t z) hz)).trans (pullField_comp (gs t z) smoothAt_fst _)

  have stop' t : ConstantEnds (k t) (v t) c' := by
    constructor
    · intro z hz
      apply west
      dsimp only [f]
      rw [start z.2 (hz.trans (neg_le_neg cc.le))]
      linarith
    · intro z hz
      change v _ _ = gaugePull _ _ _ (d (top t)).field z
      rw [(rd _).1]
      unfold readSlice
      refine Eq.trans ?_ (pullField_comp smoothAt_fst (smoothAt_id.pair (smoothAt_const _)) _).symm
      apply pullField_germ
      filter_upwards [(continuous_snd.continuousAt (x := z)).eventually
        (lt_mem_nhds (cc.trans_le hz))] with x hx
      refine Prod.ext rfl ?_
      change f t x.2 = top t
      dsimp [f, top]; rw [finish _ hx.le]; ring

  let q t : OutgoingDecoration e.src := ⟨(k t).tgt, (k t).same,
    ⟨v t, fun z => (glow (t, z) trivial).fiberwise trivial (.of_forall fun _ => trivial),
     sm.mono fun _ hy => hy t,
     ⟨_, hc0.trans cc, c1, stop' t⟩⟩⟩
  refine ⟨q, ⟨wk, glow, sm.mono (fun _ hy t _ => hy t),
    _, hc0.trans cc, c1, fun t _ => stop' t⟩,
    fun t => reparam hc (gs t), ?_, ?_⟩
  · apply OutgoingDecoration.ext
    funext z
    have zero r : f 0 r = w r := by simp [f]
    rcases le_or_gt z.2 (-b) with hz|hl
    · exact (west _ _ (by rw [zero]; exact left _ hz)).trans (stop.west _ hz).symm
    rcases le_or_gt b z.2 with hz|hr
    · refine Eq.trans ?_ (stop.east _ hz).symm
      have hi : b ≤ f 0 z.2 := by rw [zero]; exact right _ hz
      exact (gaugePull_mono (stop.east (g 0 z) hi)).trans (pullField_comp (gs _ _) smoothAt_fst _)
    refine (pullField_germ ?_ _).trans (congrFun (gaugePull_id _) _)
    filter_upwards [(continuous_snd.continuousAt (x := z)).eventually
      (eventually_mem_set.mpr (Ioo_mem_nhds hl hr))] with x hx
    exact Prod.ext rfl ((zero _).trans (mid _ hx.1.le hx.2.le))
  · apply OutgoingDecoration.ext
    funext z
    exact west 1 _ (by dsimp [f]; linarith)

end ExtendedDecoration.Transverse

end

end OAI.Geometry.Skein.Cylinder
