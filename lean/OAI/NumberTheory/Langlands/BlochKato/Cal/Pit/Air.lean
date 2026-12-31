module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Keyboard

/-!
# Projecting a bag

A leased bag can give a sung note: embed to replica, split project,
retain exposed port. Fog fees jointly pass through projection on
scenes. A probe shadows its true scalar note.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

namespace Bag

variable {Y : Geo finiteKit} {A T : Bus}
    (x : Bag Y A) (y : Bag Y T)

abbrev air : Node Y A := keep x.node

abbrev lace : Node Y ((A × T) × x.tail × y.tail) :=
  sendBy interlace (tandem x.node y.node)

lemma air_bare (u : Node Y A) : (bare A u).air = u := keep_pair ..

lemma air_even (h : x.Even) : sendBy (Equiv.neg _) x.air = x.air :=
  (keep_send x.node _ (.refl _)).symm.trans (congrArg keep h)

lemma embed_even {Z : Geo finiteKit} (e : Y.Embed Z) (h : x.Even) :
    (x.embed e).Even :=
  (e.map_push (regate (x.lift (Equiv.neg _))) _).symm.trans (congrArg _ h)

lemma air_size {Z : Geo finiteKit} (e : Y.Embed Z) (v : Node Y x.tail) :
    dist (x.embed e).air 0 ≤ dist x.node (tandem 0 v) := by
  rw [← (e.isometry _).dist_eq,embed_pair,e.map_zero]
  refine le_trans ?_ (keep_le ..)
  rw [keep_pair]
  exact le_rfl

variable [Split Y]

lemma air_drift {d : Fog Y} {η} (h : Drifts d η (x.lace y) (x.lace y)) (f : A →+ T) :
    d.feed x.air y.air f ≤ x.give y d f + η := by
  have k : keep (x.lace y) = tandem x.air y.air := keep_interlace ..
  have a := h (lowerWire f) (.refl _)
  erw [k] at a
  refine a.trans_eq (congrArg (· + η) ?_)
  refine (d.trip_sq (x.shear y f) _ interlace interlace _ _ ?_).trans (cost_shakes ..).symm
  intro i
  rw [x.shear_apply]
  rfl

lemma air_give (f : A →+ T) :
    (clearFog Y).feed x.air y.air f ≤ x.give y (clearFog Y) f :=
  (x.air_drift y (keeps_clear _ _) f).trans_eq (add_zero _)

lemma air_bracket (u) : Bracket x.air u (2 * (sendLow x + getHigh x u)) := by
  apply Bracket.of_self
  · have h := x.air_give (low Y A) (.id _)
    rw [low,air_bare] at h
    rw [temp,anchor_zero]
    exact h.trans (le_add_of_nonneg_right (cost_nn ..))
  · have h := (high Y A u).air_give x (.id _)
    rw [high,air_bare] at h
    exact h.trans (le_add_of_nonneg_left (cost_nn ..))

end Bag

variable {m : Mission} {A T : Line}

lemma Kit.lit (s : Kit m) {v : Seats s.drum A} (hv : Quiet 0.404 v) :
    m.g.Lit (fun k => s.e k (v k)) := by
  obtain ⟨_,a,c⟩ := hv.thin
  refine ⟨_,_,a,hv.low,c.mono fun k h => light_iff.mpr ⟨?_,(s.reach k).cheap h⟩⟩
  rw [←(s.e k).map_zero, ((s.e k).isometry _).dist_eq]
  exact (s.reach k).norm h

variable (s : Kit m)

abbrev Kit.rise (x : Carton s.drum A) (k) := (x k).embed (s.e k)

abbrev Kit.air (x : Carton s.drum A) : Songs m A := fun k => (s.rise x k).air

/-- A bag and its sung note. -/
structure Air (x : Carton s.drum A) (note : Songs m A) : Prop where
  care : Care 0.404 x
  sign k : (x k).Even
  envelope : Envelope m.g (hot m.D) note
  even (k) : sendBy (Equiv.neg _) (note k) = note k
  error : (tiny home).Pays (fun k => dist (note k) (s.air x k))

lemma Lease.air {r} {x : Carton s.drum A} (h : Lease r x) (p : 0.404 < r) :
    Air s x (s.air x) where
  care := h.care _ p
  sign := h.even
  even k := (s.rise x k).air_even ((x k).embed_even _ (h.even k))
  envelope := by
    obtain ⟨z,e⟩ := h.short
    refine ⟨⟨(s.lit (h.care _ p)).keep, e.pay (.of_forall fun _ => Bag.air_size ..)⟩,
      _,hush_tiny ((h.sends.add h.receives).times 2),.of_forall fun k => ?_⟩
    have b := ((x k).embed (s.e k)).air_bracket (hot m.D k)
    rw [sendLow_embed] at b
    exact b
  error := by simp only [dist_self]; exact .zero

lemma Keyboard.probe_air (b : Keyboard m) (h) :
    Air b.toKit (b.probe h) (voice m h) where
  care := (b.lease h).care _ (by norm_num)
  sign := (b.lease h).even
  envelope := m.tune.blast_envelope h
  even _ := m.tune.even ..
  error := (hush_tiny (b.sound h).error).congr (.of_forall fun k => by
    dsimp only [Kit.air,Kit.rise,probe,loose]
    rw [Bag.embed_bare,Bag.air_bare]
    exact dist_comm ..)

private lemma bias {Y : Geo finiteKit} (d : Fog Y) {A T : Bus}
    (x x' : Node Y A) (y y' : Node Y T) (f : A →+ T) :
    d.feed x y f ≤ d.feed x' y' f + 2 * (dist x x' + dist y y') := by
  rw [Fog.feed,Fog.feed,←cost_shakes,←cost_shakes]
  exact (cost_pay ..).trans (by gcongr; exact dist_tens_le ..)

variable {I : Type} {p : Run I}

abbrev Moves (p : Run I) (A T : Line) := ∀ i, A (p.k i) →+ T (p.k i)

/-- Pre-release fee. -/
def Awake (v : Grant p) (x : Carton s.drum A) (y : Carton s.drum T)
    (d : Fogs m.g p) (f : Moves p A T) :=
  v.Pays (fun i => (s.rise x (p.k i)).give (s.rise y (p.k i)) (d i) (f i))

def Rung (v : Grant p) (x : Songs m A) (y : Songs m T) (d : Fogs m.g p) (f : Moves p A T) :=
  v.Pays (fun i => (d i).feed (x (p.k i)) (y (p.k i)) (f i))

variable {s} {x : Carton s.drum A} {y : Carton s.drum T}
  {x' : Songs m A} {y' : Songs m T} {d w : Fogs m.g p} {f f' : Moves p A T} {v : Grant p}

/-- From mission bags to actual sung notes. -/
lemma Awake.ring (h : Awake s v x y d f) (l : tiny p ≤ v)
    (a : Air s x x') (b : Air s y y') (q : Scene d w) :
    Rung v x' y' d f := by
  have r : m.g.Lit (fun k => (s.rise x k).lace (s.rise y k)) :=
    ((s.lit a.care).tens (s.lit b.care)).push (fun _ => regate interlace)
  refine ((Pays.add h (l tiny_dapple)).add (l ((a.error.pull.add b.error.pull).times 2))).pay
    ((q.drifts r r).mono fun i c => ?_)
  exact (bias (A := A (p.k i)) (T := T (p.k i)) _ _ (s.air x (p.k i)) _ (s.air y (p.k i)) _).trans
    (add_le_add (Bag.air_drift _ _ c _) le_rfl)

lemma Awake.congr (h : Awake s v x y d f) (e : ∀ᶠ i in p.f, f i = f' i) :
    Awake s v x y d f' :=
  Pays.congr h (e.mono fun _ c => congrArg _ c)

lemma Sings.awake {g : Lead A T} (h : Sings (tiny home) x y g) (d : Fogs m.g p) :
    Awake s (tiny p) x y d (fun i => g (p.k i)) :=
  (Pays.pull h).pay (.of_forall fun _ => (cost_clear ..).trans_eq (Bag.give_emb ..))

lemma awake_funded {J : ℕ → Type} [∀ k, Nonempty (J k)] (g : ∀ k, J k → A k →+ T k)
    {u : ∀ k, J k → Prop}
    (h : ∀ i : ∀ k, J k, (∀ᶠ k in home.f, u k (i k)) →
      Sings (tiny home) x y (fun k => g k (i k)))
    {j : ∀ i, J (p.k i)} (e : ∀ᶠ i in p.f, u (p.k i) (j i)) :
    Awake s (tiny p) x y d (fun i => g (p.k i) (j i)) :=
  let ⟨_,a,b⟩ := sings_funded g h
  a.pull.pay (((p.tendsto.eventually b).and e).mono fun _ ⟨m,c⟩ =>
    (cost_clear ..).trans ((Bag.give_emb ..).trans_le (m _ c)))


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
