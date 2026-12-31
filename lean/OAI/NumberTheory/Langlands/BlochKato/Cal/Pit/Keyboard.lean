module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Mission
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Campaign

/-!
# Staging the pressure campaigns

Choose a pressure spool at each k. With the replica powers in
a mission, can arrange that all scalar noise probes and all
center anchors cast inexpensive shadows into this spool.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

structure Kit (m : Mission) where
  P : ∀ k, Spool (m.B k)
  e : ∀ k, (P k).Y.Embed (m.g.G k)
  reach (k) : Pump.Reaches (m.E k) (P k) (e k)

variable {m : Mission}

abbrev Kit.drum (s : Kit m) : Drum where
  G := m.C.G
  B := m.B
  P := s.P
  rules k := (s.reach k).toRules
  X := m.g.G
  e := s.e
  u := hot m.D
  pos := hot_nonneg _

abbrev Songs (m : Mission) (A : Line) :=
  ∀ k, Node (m.g.G k) (A k)

abbrev mic (D : Hub) : Line :=
  fun k => wire (Ribbon (D.W k) Unit)

abbrev pair (D : Hub) (n : ℕ) : Line :=
  fun k => wire (Pairline (D.W k) (Sq n))

abbrev voice (m : Mission) (h : Horn) : Songs m (mic m.D) := blast m.g m.D h
abbrev tonic (m : Mission) (n : ℕ) : Songs m (pair m.D n) :=
  fun k => temp _ _ (hot m.D k)

structure Pure {A} (x : Songs m A) : Prop where
  free (k) : Pump.Free (m.E k) 0 (x k)
  size : (linear home).Pays (fun k => dist (x k) 0)

structure Shadow (s : Kit m) {A} (x : Songs m A) (y : Seats s.drum A) : Prop where
  quiet : Quiet 0.405 y
  error : hush.Pays (fun k => dist ((s.e k) (y k)) (x k))
  fixed (k g) : sendBy g (x k) = x k → sendBy g (y k) = y k

structure Keyboard (m : Mission) extends Kit m where
  horn (h : Horn) : Seats toKit.drum (mic m.D)
  key (n : ℕ) : Seats toKit.drum (pair m.D n)
  sound (h) : Shadow toKit (voice m h) (horn h)
  ring (n) : Shadow toKit (tonic m n) (key n)

lemma light_iff {k} {A : Lab finiteKit} {x : State (m.g.G k) A} {w h} :
    Light (m.g.D k) w h x ↔ dist x 0 ≤ w ∧ Pump.Free (m.E k) h x :=
  ⟨fun a => ⟨a.size,a.mem,a.height⟩, fun a => ⟨a.1,a.2.mem,a.2.le⟩⟩

lemma voice_pure (m h) : Pure (voice m h) where
  free k := (light_iff.mp (m.tune.blast_light h k)).2
  size := (m.tune.blast_envelope h).size

lemma tonic_pure (m n) : Pure (tonic m n) where
  free k := (light_iff.mp ((m.g.stock k).light_anchor _ _)).2
  size := by
    have a := m.tune.anchor_linear (Sq n) (u := hot m.D) (by
      simp only [abs_of_nonneg (hot_nonneg ..)]
      exact m.tune.mass)
    refine (a.add a).pay (.of_forall fun k => ?_)
    change dist (temp _ (_ × _) _) _ ≤ _
    erw [temp_pair]
    refine le_trans ?_ (dist_tens_le ..)
    rw [zero_tens_zero]
    exact le_rfl

private abbrev w (k) := EE 0.4031 k
private abbrev ε (k) := (EE 0.406 k)⁻¹

private def casts {A} (x : Songs m A) (k : ℕ)
    (P : Spool (m.B k)) (e : P.Y.Embed (m.g.G k)) :=
  ∃ y : Node P.Y (A k),
    P.Fine y (w k) ∧ P.fee y ≤ ε k ∧
    dist (e y) (x k) ≤ 10 * dist (x k) 0 ^ 2 / w k + ε k ∧
    ∀ g : Gate _ _, push g (x k) = x k → push g y = y

private lemma kit_at (m : Mission) (h : ℕ → Horn) (k) :
    ∃ (P : Spool (m.B k)) (e : P.Y.Embed (m.g.G k)),
      Pump.Reaches (m.E k) P e ∧ ∀ i : Fin k,
      casts (voice m (h i)) k P e ∧ casts (tonic m i) k P e := by
  obtain ⟨P,e,r,z⟩ := (m.power k).spools
  have a {A} (x : Songs m A) (hx : Pure x) :
      ∀ᶠ n in UFrame.omega.f, casts x k (P n) (e n) :=
    z _ (hx.free k) _ _ (EE_pos ..) (inv_pos.mpr (EE_pos ..))
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i : Fin k =>
    (a _ (voice_pure m (h i))).and (a _ (tonic_pure m i))).exists
  exact ⟨_,_,r n,hn⟩

private lemma shadow (s : Kit m) {A} (x : Songs m A) (hx : Pure x)
    (c : ∀ᶠ k in home.f, casts x k (s.P k) (s.e k)) :
    ∃ y, Shadow s x y := by
  have a (k) : ∃ y : Node (s.P k).Y (A k),
      (∀ g, sendBy g (x k) = x k → sendBy g y = y) ∧
      (casts x k (s.P k) (s.e k) →
        (s.P k).Fine y (w k) ∧ (s.P k).fee y ≤ ε k ∧
        dist ((s.e k) y) (x k) ≤ 10 * dist (x k) 0 ^ 2 / w k + ε k) := by
    by_cases h : casts x k (s.P k) (s.e k)
    · obtain ⟨y,p,u,d,f⟩ := h
      exact ⟨y,(fun _ => f _),fun _ => ⟨p,u,d⟩⟩
    · exact ⟨0,(fun _ _ => push_zero ..),fun r => (h r).elim⟩
  choose y f d using a
  have z : home.N 0.405 ε := Run.N.inv (by norm_num) (by norm_num)
  refine ⟨y,⟨⟨_,.self,c.mono fun k e => (d k e).1⟩,
    z.lower (c.mono fun k e => ⟨(s.reach k).nonneg (d k e).1,(d k e).2.1⟩)⟩,?_,f⟩
  have l := hx.size.linear_m (.of_forall fun _ => dist_nonneg)
    (by norm_num : (0:ℝ) < 0.402)
  have n : home.N 0.402 (fun k => (w k)⁻¹) := Run.N.inv (by norm_num) (by norm_num)
  refine (pays_small ((((Run.M.const 10).mul (l.pow 2)).mn n).add
    (z.weaken (by norm_num)))).pay (c.mono fun k e => ?_)
  rw [←div_eq_mul_inv]
  exact (d k e).2.2

lemma keyboard (m : Mission) : Nonempty (Keyboard m) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × ℤ)
  let h (i) : Horn := ⟨(f i).1,(f i).2⟩
  have hh : Function.Surjective h := by
    rintro ⟨n,z⟩
    obtain ⟨i,e⟩ := hf (n,z)
    exact ⟨i,by simp [h,e]⟩
  choose P e r c using kit_at m h
  let s : Kit m := ⟨P,e,r⟩
  have a (g : Horn) : ∃ y, Shadow s (voice m g) y := by
    obtain ⟨i,rfl⟩ := hh g
    exact shadow s _ (voice_pure ..) ((home.wide.eventually (eventually_gt_atTop i)).mono
      fun k l => (c k ⟨i,l⟩).1)
  have b (n) : ∃ y, Shadow s (tonic m n) y :=
    shadow s _ (tonic_pure ..) ((home.wide.eventually (eventually_gt_atTop n)).mono
      fun k l => (c k ⟨n,l⟩).2)
  choose x p using a; choose y q using b
  exact ⟨⟨s,x,y,p,q⟩⟩

lemma hush_tiny : hush ≤ tiny home := small_le (by norm_num)

namespace Shadow

variable {s : Kit m} {A} {x : Songs m A} {y : Seats s.drum A} (h : Shadow s x y)
include h

lemma size (p : Pure x) : (linear home).Pays (fun k => dist (y k) 0) :=
  ((tiny_linear (hush_tiny h.error)).add p.size).pay (.of_forall fun k => by
    rw [← ((s.e k).isometry _).dist_eq,(s.e k).map_zero]
    exact dist_triangle ..)

lemma lease (p : Pure x) (b : ∀ k, Bracket (x k) (hot m.D k) 0)
    (f : ∀ k, sendBy (Equiv.neg _) (x k) = x k) :
    Lease 0.405 (loose y) where
  care _ l := (h.quiet.weaken l.le).bare
  receives := (h.error.times 2).pay (.of_forall fun k => by
    dsimp only [loose]
    rw [Bag.embed_bare,getHigh]
    refine (Bag.pay_bare_r _ _ _ _ (x k)).trans (add_le_of_nonpos_left ?_)
    rw [high,Bag.give_bare]
    exact (b k).gets _)
  sends := (h.error.times 2).pay (.of_forall fun k => by
    dsimp only [loose]
    rw [←sendLow_embed _ (s.e k),Bag.embed_bare,sendLow]
    refine (Bag.pay_bare_l _ _ _ _ (x k)).trans (add_le_of_nonpos_left ?_)
    rw [low,Bag.give_bare]
    simpa only [temp,anchor_zero] using! (b k).sends (.id _))
  short := ⟨fun _ => 0,(h.size p).congr (.of_forall fun _ => (dist_pair_l ..).symm)⟩
  even k := by
    change sendBy ((Equiv.neg _).prodCongr (.refl Unit)) (tandem (y k) 0) = tandem _ _
    rw [send_pair,h.fixed k _ (f k),send_refl]

lemma sings {A'} {x' : Songs m A'} {y' : Seats s.drum A'}
    (h' : Shadow s x' y') {f : Lead A A'}
    (r : hush.Pays (fun k => (clearFog _).feed (x k) (x' k) (f k))) :
    Sings hush (loose y) (loose y') f :=
  ((r.add (h'.error.times 2)).add (h.error.times 2)).pay (.of_forall fun k => by
    dsimp only [loose]
    rw [←Bag.give_emb _ _ _ (s.e k),Bag.embed_bare,Bag.embed_bare]
    refine (Bag.pay_bare_l ..).trans (add_le_add ?_ le_rfl)
    exact (Bag.pay_bare_r _ _ _ _ (x' k)).trans (add_le_add (Bag.give_bare ..).le le_rfl))

end Shadow

/-- Scalar lead in mic coordinates. -/
def micron (D : Hub) (k : ℕ) (w : D.W k) : mic D k →+ mic D k where
  toFun z i := w * z i
  map_zero' := funext fun _ => mul_zero _
  map_add' _ _ := funext fun _ => mul_add ..

lemma micron_apply (D k w z i) : micron D k w z i = w * z i := rfl

lemma micron_eq (D k w) :
    (micron D k w : _ → _) = (Matrix.of (fun (_ _ : Unit) => w)).mulVec := by
  ext z i
  cases i
  simp [Matrix.mulVec,dotProduct]
  rfl

namespace Keyboard
variable (b : Keyboard m)

lemma center {t} (p : Price t) (n) : Center (late t) (b.key n) where
  quiet := (b.ring n).quiet.weaken p.lease.2.le
  size := (b.ring n).size (tonic_pure ..)
  error := (b.ring n).error
  fixed := .of_forall fun k g => (b.ring n).fixed k g (send_temp ..)

abbrev probe (h) := loose (b.horn h)

lemma lease (h) : Lease 0.405 (b.probe h) :=
  (b.sound h).lease (voice_pure ..) (fun _ => m.tune.blast_caps ..)
    (fun _ => m.tune.even ..)

lemma relay {h h' : Horn} (l : h.level < h'.level) {x : ℕ → m.D.R}
    (c : ∀ᶠ k in home.f, Proper m.D k (x k))
    (a : (h.rank < h'.rank ∧ home.M 0.813 (fun k => ‖m.D.active (x k)‖)) ∨
      home.N 0.82 (fun k => ‖m.D.active (x k)‖)) :
    Sings hush (b.probe h) (b.probe h') (fun k => micron m.D k (m.D.red k (x k))) := by
  refine (b.sound h).sings (b.sound h') (small_le (by norm_num : (0.402:ℝ) ≤ 0.6) ?_)
  refine (m.tune.relay (clear m.g home) h h' l (x := x) c a).congr (.of_forall fun k => ?_)
  exact congrArg ((clearFog _).feed (voice m h k) (voice m h' k)) (micron_eq ..).symm

end Keyboard

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
