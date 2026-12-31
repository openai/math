module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Boiler
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Fixture.Piston.Crossed
import OAI.NumberTheory.Langlands.BlochKato.Pump.Rates
import OAI.NumberTheory.Langlands.BlochKato.Pump.Rack.Recover
import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Contacts
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Ticket rates on Workshop spools
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

lemma pair_shift_right {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (X Y : Score2 L) (c) :
    pairing X (Y.addConst c) = pairing X Y + c * X.mean := by
  rw [pairing_comm, pair_shift, pairing_comm]

lemma dist_shift {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (X Y : Score2 L) (c) :
    dist (X.addConst c) (Y.addConst c) = dist X Y := by
  have x := pair_shift X (X.addConst c) c
  have y := pair_shift Y (Y.addConst c) c
  have a := pair_shift X (Y.addConst c) c
  have b := pair_shift Y (X.addConst c) c
  rw [pairing_self, pair_shift_right, pairing_self] at x y
  rw [pairing, pair_shift_right, pairing] at a b
  rw [dist_comm Y X, dist_comm (Y.addConst c) (X.addConst c)] at b
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [x, y, a, b])

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

variable (s : Scale) {b a : Band B} (w : Belt b a)

def bake (f : Sky G → State T.Y A) := T.coal (T.pin A) s ∘ f

def cross (f g : Sky G → State T.Y A) :=
  (T.patch s w).cross s (T.bake s f) (T.bake s g)

def fare (f g : Sky G → State T.Y A) :=
  √((T.patch s w).motion s (T.bake s f) (T.bake s g))

def Dry (f : Sky G → State T.Y A) : Prop := ∀ k, T.Fine (f k) (2*s 1)

structure Pass : Prop extends T.D.Nozzle s w (T.patch s w) where
  ok : w.Valid s

lemma pass (h : T.D.Contacts) (hw : w.Valid s) : T.Pass s w :=
  ⟨Classical.epsilon_spec (h w hw), hw⟩

lemma ticket (x : State T.Y A) (e) :
    T.core.ticket s w x e =
      T.fare s w (fun _ => x) (fun k => push (e k) x) := rfl

variable {T s w} {x : State T.Y A} {f g h j : Sky G → State T.Y A}

lemma Fine.dry (hx : T.Fine x (2*s 1)) : T.Dry s (fun _ => x) := fun _ => hx

variable [RackAPI] [F.Sound]

lemma Dry.brief (hf : T.Dry s f) (k) : Brief (s 2) (T.bake s f k).toScore :=
  ((hf k).kindled _).brief

lemma Dry.turn (hf : T.Dry s f) (e : Sky G → Gate A A) :
    T.Dry s (fun k => push (e k) (f k)) :=
  fun k => T.fine_push _ (hf k)

namespace Pass

variable (n : T.Pass s w)
include n

lemma symm (hf : T.Dry s f) (hg : T.Dry s g) : T.fare s w f g = T.fare s w g f :=
  congrArg Real.sqrt (n.toGood.symm hf.brief hg.brief)

lemma triangle (hf : T.Dry s f) (hg : T.Dry s g) (hh : T.Dry s h) :
    T.fare s w f h ≤ T.fare s w f g + T.fare s w g h :=
  n.toGood.tri hf.brief hg.brief hh.brief

lemma quad (hf : T.Dry s f) (hg : T.Dry s g) (hh : T.Dry s h) (hj : T.Dry s j) :
    T.cross s w f h - T.cross s w f j - T.cross s w g h + T.cross s w g j ≤
      T.fare s w f g * T.fare s w h j :=
  n.toGood.four hf.brief hg.brief hh.brief hj.brief

lemma transport (hf : T.Dry s f) (hg : T.Dry s g)
    (e : ∀ k, ∃ a : Gate A A, push a (f k) = h k ∧ push a (g k) = j k) :
    T.cross s w h j = T.cross s w f g ∧ T.fare s w h j = T.fare s w f g := by
  have m : Deck.Nozzle.Move T.D (T.bake s f) (T.bake s g) (T.bake s h) (T.bake s j) := by
    intro k
    obtain ⟨a, h₁, h₂⟩ := e k
    obtain ⟨σ, v, t⟩ := T.coal_turn (T.pin A) s a
    simp only [bake, Function.comp_apply, ← h₁, ← h₂]
    exact ⟨σ, v, t _, t _⟩
  exact ⟨n.move hf.brief hg.brief m, congrArg Real.sqrt (n.move_motion hf.brief hg.brief m)⟩

variable (hx : T.Fine x (2*s 1))
include hx

lemma ticket_symm (e) :
    T.core.ticket s w x (fun k => (e k).symm) = T.core.ticket s w x e := by
  rw [T.ticket, T.ticket, n.symm hx.dry (hx.dry.turn e)]
  exact (n.transport (hx.dry.turn e) hx.dry (fun k => ⟨(e k).symm, by simp, rfl⟩)).2

lemma ticket_trans (e e') :
    T.core.ticket s w x (fun k => (e k).trans (e' k)) ≤
      T.core.ticket s w x e + T.core.ticket s w x e' := by
  rw [T.ticket, T.ticket, T.ticket, add_comm]
  apply (n.triangle hx.dry (hx.dry.turn e') (hx.dry.turn _)).trans_eq
  congr 1
  exact (n.transport hx.dry (hx.dry.turn e) (fun k => ⟨e' k, rfl, (push_trans ..).symm⟩)).2

omit hx [F.Sound] [RackAPI] in
lemma ticket_live {e e'} (he : ∀ k, w.Live k → e k = e' k) :
    T.core.ticket s w x e = T.core.ticket s w x e' := by
  apply congrArg Real.sqrt
  apply Belt.air_congr
  filter_upwards [n.ok.ok.live] with k hk
  simp only [Rack.spray, he k hk]

omit hx n [F.Sound] [RackAPI] in
private lemma tip {M V} {a : ℤ} (hm : 0 ≤ M) (ha : a ≤ -200)
    (h : V ≤ M^2 + s a) : √V ≤ M + s (-100) := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hm (s.nn _), h.trans ?_⟩
  have e : s a ≤ s (-100)^2 := by rw [s.sq]; exact s.mono ha
  linarith only [e, mul_nonneg hm (s.nn (-100))]

lemma ticket_generic {e M} (hm : 0 ≤ M) (he : ∀ k, w.Live k → dist x (push (e k) x) ≤ M) :
    T.core.ticket s w x e ≤ M + s (-100) := by
  apply tip hm (a := -500) (by decide)
  apply n.motion_upper ((hx.kindled (T.pin A)).shower) (hx.shower _ _)
  filter_upwards [n.ok.ok.live] with k hk
  rw [spray, coal, coal, dist_shift, T.dist_draw]
  exact pow_le_pow_left₀ dist_nonneg (he _ hk) _

omit hx n in
private lemma sweep (o : Band B) (e) :
    T.D.sweep o (fun _ => T.coal (T.pin A) s x) (T.spray (T.pin A) s x e) =
      T.core.shake o x e ^ 2 := by
  erw [Spool.shake, Real.sq_sqrt]
  swap; · exact FinLaw.expect_nonneg _ (fun _ _ => sq_nonneg _)
  unfold Deck.sweep
  simp only [spray, coal, T.D.view_shift, dist_shift, ← T.fog_gap]
  rfl

lemma less {o c C} (hc : 0 ≤ C)
    (low : T.D.Less s w (T.patch s w) o c (C^2)) (e) :
    T.core.ticket s w x (e ∘ c) ≤ C * T.core.shake o x e + s (-100) := by
  apply tip (mul_nonneg hc (Real.sqrt_nonneg _)) (a := -1000) (by decide)
  have h := n.motion_less low ((hx.kindled (T.pin A)).shower) (hx.shower _ e)
  rw [sweep, ← mul_pow] at h
  exact h

lemma less_one {o c} (low : T.D.Less s w (T.patch s w) o c 1) (e) :
    T.core.ticket s w x (e ∘ c) ≤ T.core.shake o x e + s (-100) :=
  (n.less hx zero_le_one (by simpa) e).trans_eq (by rw [one_mul])

lemma ticket_reverse (r : w.Reverse s) (e) :
    T.core.shake b x e ≤ T.core.ticket s w x (e ∘ w.l) + s (-100) := by
  rw [← Real.sqrt_sq (show 0 ≤ T.core.shake b x e from Real.sqrt_nonneg _)]
  apply tip (by exact Real.sqrt_nonneg _) (a := -1000) (by decide)
  have h := n.sweep_reverse r ((hx.kindled (T.pin A)).shower) (hx.shower _ e)
  rw [sweep] at h
  exact h.trans (add_le_add_left ((Real.sqrt_le_iff.mp le_rfl).2) _)

lemma rates : T.core.Rates s w x where
  nonneg _ := Real.sqrt_nonneg _
  symm := n.ticket_symm hx
  trans := n.ticket_trans hx
  live := n.ticket_live
  generic := n.ticket_generic hx
  left := n.less_one hx n.left
  right := n.less_one hx n.right
  third h := n.less hx h.nonneg (n.third h)
  reverse := n.ticket_reverse hx

end Pass
end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Workshop linked piston

The joint activation achieves its rebate up to losses bounded by
ticket products once summed over signs. Thus the rack motor is linked
(given deck contacts).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

variable (s : Scale) {b a : Band B} (w : Belt b a)

def loss (y x : State T.Y A) (g m : Sky G → Gate A A) :=
  T.cross s w (fun k => push (g k) y) (fun _ => x) -
    T.cross s w (fun k => push (g k) y) (fun k => push (m k) x)

variable [RackAPI] [F.Sound] {T s w} {x y : State T.Y A}

lemma Pass.joint (n : T.Pass s w) (hb : b.Hot s false) (ha : a.Hot s true) (hi : w.low = false)
    (hy : T.Fine y (2*s 1)) (hx : T.Fine x (2*s 1)) (g m) :
    T.motor.Joint (T.pin A) s b y g a x m (T.loss s w y x (g ∘ w.l) (m ∘ w.r)) := by
  let r := T.pin A
  have h := Deck.coupled (hy.port r hb g) (hx.port r ha m) n.toNozzle hi T.dv n.ok.apart
  rw [T.gleam_coal, hb.side, ha.side] at h
  have z (i) {v : State T.Y A} (hv : T.Fine v (2*s 1)) :
      T.D.g F.free i (T.coal r s v) = T.D.g F.free i (T.draw r v) :=
    T.D.shift_free i ((hv.draw r).fit i).mem _
  rw [z true hy, z false hx] at h
  unfold Fixture.Piston.Joint
  -- fire tempo needs rewrite
  simp only [motor, hb.side, ha.side]
  exact h

lemma Pass.losses (n : T.Pass s w) (hy : T.Fine y (2*s 1)) (hx : T.Fine x (2*s 1)) (g m) :
    T.loss s w y x g m + T.loss s w y x g (fun k => (m k).symm) ≤
      T.core.ticket s w x m *
        T.core.ticket s w y (fun k => through (g k) (m k)) := by
  let f (k) := push (g k) y
  let h (k) := push (m k) (f k)
  have df : T.Dry s f := hy.dry.turn g
  have dh : T.Dry s h := df.turn m
  have diag :
      T.cross s w h (fun k => push (m k) x) = T.cross s w f (fun _ => x) :=
    (n.transport df hx.dry (fun k => ⟨m k, rfl, rfl⟩)).1
  have side :
      T.cross s w h (fun _ => x) = T.cross s w f (fun k => push (m k).symm x) :=
    (n.transport df (hx.dry.turn (fun k => (m k).symm)) (fun k => ⟨m k, rfl, by simp⟩)).1
  have fare :
      T.core.ticket s w y (fun k => through (g k) (m k)) = T.fare s w f h := by
    rw [T.ticket]
    refine (n.transport df dh (fun k => ⟨(g k).symm, ?_, ?_⟩)).2
    · simp [f]
    · rw [through, push_trans, push_trans]
  rw [fare, T.ticket, mul_comm]
  apply le_trans _ (n.quad df dh hx.dry (hx.dry.turn m))
  rw [diag, side]
  unfold loss
  exact le_of_eq (by ring)

lemma linked (c : T.D.Contacts) : T.motor.Linked where
  toWorking := T.working
  rates hw _ _ hx := (T.pass _ _ c hw).rates hx
  joint hb ha hw hi _ _ _ hy hx g m :=
    have n := T.pass _ _ c hw
    ⟨_, _, n.joint hb ha hi hy hx g m, n.joint hb ha hi hy hx g _,
      n.losses hy hx _ _⟩

lemma rules [SecondCountableTopology G] (T : Rack F) : T.spool.Rules :=
  (T.linked T.dv.contacts).rules T.recovers

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump
