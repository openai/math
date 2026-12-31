module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Vent
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Free
public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.Mark.Exists
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Iris
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Fog
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.BlochKato.Shade.Law.Prism
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Fitting a rack in the Workshop

Spool environment: a Kit, a conversion factor to calibrated units,
and chosen repetition of labels (kit functor); we realize it as
a Geo equipped with a marking map (state to state on repeated label).
This is the spool geometry we are going to pressurize.

Frames comprise an ordinary placement and a further circuit.
Thus any frame can be restricted over tensor factors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]

class RackAPI : Prop where
  vent : VentAPI
  sweep : SweepAPI
  stab : StabilizeAPI
  window : Cart.WindowAPI
  free : Cart.FreeAPI

attribute [scoped instance] RackAPI.vent RackAPI.sweep RackAPI.stab RackAPI.window RackAPI.free

structure Rack (F : Fam B.D) [Scene F] [Gates F] where
  K : Kit F
  valid : K.Valid
  u : ℝ
  pos : 0 < u
  Y : Geo finiteKit
  f : KitFun finiteKit finiteKit
  load {A} : State Y A → State K.X (f A)
  base (A) : load (0 : State Y A) = 0
  iso {A} (x y : State Y A) : dist (load x) (load y) = dist x y
  onto (A) : Function.Surjective (@load A)
  load_push {A A'} (g : Gate A A') (x) : load (push g x) = push (f.gate g) (load x)
  load_tens {A A'} (x : State Y A) (y : State Y A') :
    load (x ⊗ₑ y) = push (f.mul ..) (load x ⊗ₑ load y)

namespace Rack

variable (T : Rack F) {A A' : Lab finiteKit}

abbrev C := T.K.toCart

def D : Deck F := ⟨T.u, T.pos, T.K.radar⟩

lemma cv : T.C.Valid := T.valid.cart

lemma dv : T.D.Valid := ⟨T.valid.radar, T.cv.score⟩

structure Frame (A : Lab finiteKit) where
  p : Place (T.f A)
  g : Circuit

def draw (r : T.Frame A) (x : State T.Y A) : Score2 F.Generic :=
  r.g • T.C.draw r.p (T.load x)

def pin (A) : T.Frame A := ⟨Classical.ofNonempty, 1⟩

lemma pin_draw (x : State T.Y A) :
    T.draw (T.pin A) x = T.C.draw (T.pin A).p (T.load x) :=
  one_smul _ _

lemma mean (r : T.Frame A) (x) : (T.draw r x).mean = 0 := by
  rw [draw, Score2.toScore_smul, Score.mean_smul, Cart.mean_draw]

variable [RackAPI]

lemma dist_draw (r : T.Frame A) (x y) : dist (T.draw r x) (T.draw r y) = dist x y := by
  rw [draw, draw, Score2.dist_smul, T.cv.dist_draw, T.iso]

lemma draw_zero (r : T.Frame A) : T.draw r 0 = 0 := by
  rw [draw, T.base, T.cv.draw_zero, Score2.smul_zero]

lemma inj (r : T.Frame A) : Function.Injective (T.draw r) :=
  (Isometry.of_dist_eq (T.dist_draw r)).injective

lemma between (r r' : T.Frame A) :
    ∃ g : Circuit, ∀ x, T.draw r' x = g • T.draw r x := by
  obtain ⟨c, h⟩ := r.p.exists_sends r'.p
  refine ⟨r'.g * c * r.g⁻¹, fun x => ?_⟩
  rw [draw, draw, mul_smul, inv_smul_smul, mul_smul, T.cv.draw_sends h]

lemma place (r : T.Frame A) (p : Place (T.f A)) :
    ∃ g : Circuit, ∀ x, T.draw r x = g • T.C.draw p (T.load x) := by
  simpa only [draw, one_smul] using T.between ⟨p, 1⟩ r

lemma turn (r : T.Frame A) (r' : T.Frame A') (e : Gate A A') :
    ∃ g : Circuit, ∀ x, T.draw r' (push e x) = g • T.draw r x := by
  simp only [draw, T.load_push, T.cv.draw_push]
  exact T.between r ⟨_, r'.g⟩

lemma left (r : T.Frame (A.prod A')) :
    ∃ q, ∀ x, T.draw q x = T.draw r (x ⊗ₑ 0) := by
  obtain ⟨p'⟩ : Nonempty (Place (T.f A')) := inferInstance
  obtain ⟨p, h⟩ := Place.exists_disjoint (T.f A) (.of_finite p'.finite)
  simp only [draw, T.load_tens, T.cv.draw_push]
  obtain ⟨c, hc⟩ := (p.prod p' h).exists_sends (r.p.trans (T.f.mul A A').toEquiv.symm)
  refine ⟨⟨p, r.g*c⟩, fun x => ?_⟩
  rw [T.base, ← T.cv.draw_sends (A := (T.f A).prod (T.f A')) hc, T.cv.draw_tens, T.cv.draw_zero, add_zero]
  exact mul_smul _ _ _

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Fine states of a rack
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

open Combinatorics.Langlands ArithmeticIntersections

variable (T : Rack F)

def Fine (x : State T.Y A) (k : ℝ) : Prop :=
  T.D.Fine (T.draw (T.pin A) x) k

def fee (x : State T.Y A) := T.D.fee (T.draw (T.pin A) x)

lemma g_eq (i X) : T.D.g F.free i X = T.u * F.free.pot i X := rfl

variable [F.Sound] [RackAPI] {X Y : Score2 F.Generic} {k l : ℝ}
  {x : State T.Y A} {y : State T.Y A'}

lemma g_smul (g : Circuit) (i X) :
    T.D.g F.free i (g • X) = T.D.g F.free i X := by
  rw [T.g_eq, T.g_eq, F.free_circuit]

lemma g_smul_mem (g : Circuit) (i X) :
    g • X ∈ (T.D.g F.free i).dom ↔ X ∈ (T.D.g F.free i).dom :=
  F.free_circuit_mem ..

lemma fee_smul (g : Circuit) (X) : T.D.fee (g • X) = T.D.fee X := by
  simp [Deck.fee, T.g_smul]

lemma fit_smul (g : Circuit) (h : T.D.Fit X k) : T.D.Fit (g • X) k := by
  intro i
  refine ⟨(T.g_smul_mem ..).2 (h i).mem, (h i).nonneg, fun Z hz => ?_⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, g • Y = Z := ⟨_, smul_inv_smul ..⟩
  rw [T.g_smul, T.g_smul, Score2.dist_smul]
  exact (h i).le ((T.g_smul_mem ..).1 hz)

lemma fine_smul (g : Circuit) (h : T.D.Fine X k) : T.D.Fine (g • X) k := by
    refine ⟨T.fit_smul g h.fit, ?_, ?_⟩
    · let f := RankAction.map F.Generic g
      rw [Score2.toScore_smul, Score.smul_eq, Score.InRange,
        ← f.mapScore_constant, ← f.mapScore_constant k]
      exact ⟨f.monotone_mapScore h.range.1, f.monotone_mapScore h.range.2⟩
    · exact (h.finite.image (g • ·)).subset (by
        rintro _ ⟨t, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, (Score.ge_smul ..).symm⟩)

lemma fine_iff (r : T.Frame A) :
    T.Fine x k ↔ T.D.Fine (T.draw r x) k := by
  constructor
  · obtain ⟨g, e⟩ := T.between (T.pin A) r
    rw [e x]
    exact T.fine_smul g
  · obtain ⟨g, e⟩ := T.between r (T.pin A)
    rw [Fine, e x]
    exact T.fine_smul g

lemma fee_eq (r : T.Frame A) (x) : T.D.fee (T.draw r x) = T.fee x := by
  obtain ⟨g, e⟩ := T.between (T.pin A) r
  rw [fee, e x, T.fee_smul]

lemma fine_push (e : Gate A A') (h : T.Fine x k) : T.Fine (push e x) k := by
  obtain ⟨g, z⟩ := T.turn (T.pin A) (T.pin A') e
  rw [Fine, z x]
  exact T.fine_smul g h

lemma fee_push (e : Gate A A') (x) : T.fee (push e x) = T.fee x := by
  obtain ⟨g, z⟩ := T.turn (T.pin A) (T.pin A') e
  rw [fee, fee, z x, T.fee_smul]

omit [F.Sound] in
lemma fine_add (apart : Packet.Apart X Y) (hx : T.D.Fine X k) (hy : T.D.Fine Y l) :
    T.D.Fine (X+Y) (k+l) ∧ T.D.fee (X+Y) = T.D.fee X + T.D.fee Y := by
  have sx (i) : (F.free.pot i).SlopeLe X (k/T.u) :=
    (slope_scale _ T.pos ..).mp (hx.fit i)
  have sy (i) : (F.free.pot i).SlopeLe Y (l/T.u) :=
    (slope_scale _ T.pos ..).mp (hy.fit i)
  have both := T.cv.sweep.tensor apart (fun i => (sx i).regular) (fun i => (sy i).regular)
  refine ⟨⟨fun i => ?_, ?_, hx.finite.add hy.finite⟩, ?_⟩
  · apply (slope_scale _ T.pos ..).mpr
    apply ((both i).2 (sx i) (sy i)).mono
    rw [add_div]
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (sx i).nonneg (sy i).nonneg, ?_⟩
    linarith only [mul_nonneg (sx i).nonneg (sy i).nonneg]
  · rw [neg_add]
    exact hx.range.add hy.range
  · simp only [Deck.fee, T.g_eq, (both _).1]
    ring

omit [F.Sound] [RackAPI] in
lemma plain (p : Place (T.f A)) (x) : T.draw ⟨p, 1⟩ x = T.C.draw p (T.load x) :=
  one_smul _ _

omit [F.Sound] in
lemma draw_tens (p : Place (T.f A)) (q : Place (T.f A')) (h) (x y) :
    T.draw ⟨(p.prod q h).trans (T.f.mul A A').toEquiv, 1⟩ (x ⊗ₑ y) =
      T.draw ⟨p, 1⟩ x + T.draw ⟨q, 1⟩ y := by
  rw [T.plain, T.load_tens, T.cv.draw_push, T.plain, T.plain]
  let e := (T.f.mul A A').toEquiv
  have z : ((p.prod q h).trans e).trans e.symm = p.prod q h := by ext <;> simp
  rw [z, T.cv.draw_tens]

lemma fine_tens (hx : T.Fine x k) (hy : T.Fine y l) :
    T.Fine (x ⊗ₑ y) (k+l) ∧ T.fee (x ⊗ₑ y) = T.fee x + T.fee y := by
  obtain ⟨q⟩ : Nonempty (Place (T.f A')) := inferInstance
  obtain ⟨p, h⟩ := Place.exists_disjoint (T.f A) (.of_finite q.finite)
  let r : T.Frame (A.prod A') := ⟨(p.prod q h).trans (T.f.mul A A').toEquiv, 1⟩
  rw [T.fine_iff r, ← T.fee_eq r, ← T.fee_eq ⟨p, 1⟩ x, ← T.fee_eq ⟨q, 1⟩ y, T.draw_tens]
  apply T.fine_add _ ((T.fine_iff _).1 hx) ((T.fine_iff _).1 hy)
  rw [T.plain, T.plain]
  exact ⟨_, _, .of_finite p.finite, .of_finite q.finite,
    (T.cv.draw_on p _).2.1, (T.cv.draw_on q _).2.1, h⟩

lemma fine_zero (A) : T.Fine (0 : State T.Y A) 0 := by
  rw [Fine, T.draw_zero]; exact T.D.fine_zero

omit [F.Sound] in
lemma fee_zero (A) : T.fee (0 : State T.Y A) = 0 := by
  rw [fee, T.draw_zero, T.D.fee_zero]

variable {T}

lemma Fine.norm (hx : T.Fine x k) : dist x 0 ≤ k := by
  rw [← T.dist_draw (T.pin A), T.draw_zero]
  exact Deck.Fine.norm hx

lemma Fine.nonneg (hx : T.Fine x k) : 0 ≤ T.fee x :=
  T.D.fee_nonneg hx.fit.dom

lemma Fine.draw (hx : T.Fine x k) (r : T.Frame A) :
    T.D.Fine (T.draw r x) k :=
  (T.fine_iff r).1 hx

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Fog geometry of a rack aperture

Similar to Workshop solar specialization (`EyeBuild`), here for views.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

variable (i : Bool) (d : B.D)

def mist : Shade T.C.X where
  D {A} x y :=
    let p : Place A := Classical.ofNonempty
    dist (T.D.view i d (T.C.draw p x)) (T.D.view i d (T.C.draw p y))

def fog : Cal.Fog T.Y :=
  letI : Nonempty (Cal.Fog T.Y) := ⟨Cal.clearFog _⟩
  Classical.epsilon fun f => ∀ (A : Lab finiteKit) (x y : State T.Y A),
    f.gap x y = (T.mist i d).D (T.load x) (T.load y)

variable [RackAPI]

lemma window : T.C.Window (T.D.lens i d) :=
  T.cv.window (T.D.phys_nn (Deck.glass_ok ..).1) (T.D.headroom ..)

lemma mist_eq (p : Place A) (x y) :
    (T.mist i d).D x y =
      dist (T.D.view i d (T.C.draw p x)) (T.D.view i d (T.C.draw p y)) := by
  obtain ⟨c, h⟩ := p.exists_sends Classical.ofNonempty
  simp only [mist, ← T.cv.draw_sends h]
  exact (T.window i d).gate.dist_view ..

lemma mist_sector : (T.mist i d).Prismatic where
  sector {A A'} x y := by
    obtain ⟨q⟩ : Nonempty (Place A') := inferInstance
    obtain ⟨p, h⟩ := Place.exists_disjoint A (.of_finite q.finite)
    rw [T.mist_eq i d (A := A.prod A') (p.prod q h),
      ← T.cv.dist_draw (A := A.prod A') (p.prod q h), T.cv.draw_tens, T.cv.draw_tens,
      T.cv.draw_zero, T.cv.draw_zero, add_zero, zero_add]
    exact (T.window i d).view_apart _ ⟨_, _, .of_finite p.finite, .of_finite q.finite,
      (T.cv.draw_on p x).2.1, (T.cv.draw_on q y).2.1, h⟩

variable [F.Sound]

lemma mist_law : (T.mist i d).Law where
  exists_image A := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    exact ⟨{ Space := Score2 (T.D.Window i d), pt := T.D.view i d ∘ T.C.draw p
             dist_pt := fun x y => (T.mist_eq i d p x y).symm }⟩
  le {A} x y := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [T.mist_eq i d p, ← T.cv.dist_draw p x y]
    exact T.D.view_dist ..
  norm {A} x := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [T.mist_eq i d p, ← T.cv.dist_draw p x, T.cv.draw_zero,
      T.D.view_zero, T.D.view_norm]
  gate {A A'} e x y := by
    obtain ⟨p⟩ : Nonempty (Place A') := inferInstance
    rw [T.mist_eq i d p, T.cv.draw_push, T.cv.draw_push, ← T.mist_eq]
  pad {A} A' x y := by
    obtain ⟨q⟩ : Nonempty (Place A') := inferInstance
    obtain ⟨p, h⟩ := Place.exists_disjoint A (.of_finite q.finite)
    rw [T.mist_eq i d (A := A.prod A') (p.prod q h), T.cv.draw_tens, T.cv.draw_tens,
      T.cv.draw_zero, add_zero, add_zero, ← T.mist_eq]
  line A s t := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [T.mist_eq i d p, ← T.cv.dist_draw p, T.cv.draw_anchor, T.cv.draw_anchor]
    let x := T.C.heat.line p.wires s
    let y := T.C.heat.line p.wires t
    refine ((T.window i d).view_ext 1 |>.dist_eq x.val y.val).trans ?_
    change dist x y = dist (T.C.hom.mapCentered x) (T.C.hom.mapCentered y)
    simp [RankHom.dist_mapCentered]

lemma fog_eq (x y : State T.Y A) :
    (T.fog i d).gap x y = (T.mist i d).D (T.load x) (T.load y) := by
  have := T.cv.cone
  have a := T.mist_law i d
  have h : ∃ f : Cal.Fog T.Y, ∀ (A : Lab finiteKit) (x y : State T.Y A),
      f.gap x y = (T.mist i d).D (T.load x) (T.load y) := by
    refine ⟨{
      gap x y := (T.mist i d).D (T.load x) (T.load y)
      symm _ _ := a.symm ..
      triangle _ _ _ := a.triangle ..
      le _ _ := (a.le ..).trans_eq (T.iso ..)
      iso _ _ _ := by rw [T.load_push, T.load_push, a.gate]
      pad _ _ _ := by rw [T.load_tens, T.load_tens, a.gate, a.prism (T.mist_sector ..)]
    }, fun _ _ _ => rfl⟩
  exact Classical.epsilon_spec h A x y

lemma fog_gap (r : T.Frame A) (x y) :
    (T.fog i d).gap x y =
      dist (T.D.view i d (T.draw r x)) (T.D.view i d (T.draw r y)) := by
  rw [T.fog_eq, T.mist_eq i d r.p, draw, draw]
  exact ((T.window i d).gate.dist_view ..).symm

lemma clear (x : State T.Y A) : (T.fog i d).gap 0 x = dist 0 x := by
  rw [Cal.Fog.symm, T.fog_eq, ← T.iso 0 x, T.base, (T.mist_law ..).norm, dist_comm]

lemma read (r : T.Frame A) (x y) :
    T.D.matchlit i d (T.draw r x) (T.draw r y) =
    (dist 0 x ^ 2 + dist 0 y ^ 2 - (T.fog i d).gap x y ^ 2) / 2 := by
  rw [Deck.matchlit, pairing, T.fog_gap i d r, T.D.view_norm, T.D.view_norm,
    ← T.draw_zero r, T.dist_draw, T.dist_draw, dist_comm 0 x, dist_comm 0 y]

lemma prism (r : T.Frame (A.prod A')) (x y : State T.Y A) (z : State T.Y A') :
    T.D.matchlit i d (T.draw r (x ⊗ₑ 0)) (T.draw r (y ⊗ₑ z)) =
      T.D.matchlit i d (T.draw r (x ⊗ₑ 0)) (T.draw r (y ⊗ₑ 0)) := by
  have := T.cv.cone
  have a := T.mist_law i d
  have w w' :
      (T.fog i d).gap (x ⊗ₑ 0) (y ⊗ₑ (w' : State T.Y A')) ^ 2 =
        (T.fog i d).gap y x ^ 2 + dist w' 0 ^ 2 := by
    rw [Cal.Fog.symm, T.fog_eq, T.load_tens, T.load_tens, a.gate,
      ← T.iso w' 0, T.base, a.prism_sq (T.mist_sector ..), T.fog_eq]
  rw [T.read, T.read, w, w, dist_comm 0 (y ⊗ₑ z),
    dist_comm 0 (y ⊗ₑ (0 : State T.Y A')), dist_tens_zero_sq, dist_tens_zero_sq y]
  ring

lemma four (r : T.Frame A) (X Y z w) :
    T.D.matchlit i d X (T.draw r z) + T.D.matchlit i d Y (T.draw r w) -
      (T.D.matchlit i d X (T.draw r w) + T.D.matchlit i d Y (T.draw r z)) ≤
        dist X Y * (T.fog i d).gap z w := by
  rw [T.fog_gap i d r]
  apply le_trans _ (mul_le_mul_of_nonneg_right (T.D.view_dist i d X Y) dist_nonneg)
  unfold Deck.matchlit
  linarith only [(abs_le.mp (pairing_quadrilateral (T.D.view i d X) (T.D.view i d Y)
    (T.D.view i d (T.draw r z)) (T.D.view i d (T.draw r w)))).2]

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump
