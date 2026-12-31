module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.KitSource
public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.NumberTheory.Langlands.RingFacts
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Produce
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Relevant
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Sees
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Lattice
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Snippet

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

universe u

lemma ht_pick {i : ℤ} (h : 0 < i) : ∃ m, i = height m := ⟨(i - 1).toNat, by unfold height; omega⟩

abbrev ht_slot (i : ℤ) := (i - 1).toNat

lemma ht_slot_eq (m) : ht_slot (height m) = m := by unfold ht_slot height; omega

namespace Packet.Frame
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Packet S ι} {s : V.Size} {F : Frame s} {b : V.Column} {G : Frame (s.over b)} (h : F.Bigger G)
variable (D : S.Sees)

def tax (m) := (snippets G D h m).choose

def wing : F.kit.Wing :=
  ⟨G.kit, fun i a => ((snippets G D h (ht_slot i)).choose_spec a).choose, b.lev⟩

lemma chunk (m a) : G.Snippet D m (tax h D m) a ((wing h D).table (height m) a) := by
  have t : G.Snippet D (ht_slot (height m)) (tax h D (ht_slot (height m))) a ((wing h D).table (height m) a) :=
    ((snippets G D h _).choose_spec a).choose_spec
  rwa [ht_slot_eq] at t

lemma wing_mark : (wing h D).mark = b.tail := by
  ext i j; cases i <;> rfl

lemma wing_formal : (wing h D).Formal where
  proj a hi := by
    obtain ⟨_, rfl⟩ := ht_pick hi
    exact (chunk h D _ a).bottom
  growth hi := by
    obtain ⟨m, rfl⟩ := ht_pick hi
    rw [show (height m).toNat = m + 1 by unfold height; omega]
    exact ⟨_, fun a => (chunk h D m a).cost⟩
  read a lo hi := by
    obtain ⟨_, rfl⟩ := ht_pick (lo.trans_lt hi)
    rw [wing_mark]
    exact (chunk h D _ a).read hi
  thick hi le := by
    obtain ⟨_, rfl⟩ := ht_pick hi
    exact (chunk h D _ _).thick (chunk h D _ _) le
  frequency a hi le := by
    obtain ⟨_, rfl⟩ := ht_pick hi
    obtain ⟨_, rfl⟩ := ht_pick (hi.trans_le le)
    exact (chunk h D _ a).freq (chunk h D _ _) le
  frob a b hi hj d := by
    obtain ⟨_, rfl⟩ := ht_pick hi
    obtain ⟨_, e⟩ := ht_pick hj
    rw [e]
    exact (chunk h D _ a).frob _ (chunk h D _ b) e d

lemma wing_sound : (wing h D).Sound.{u} where
  toFormal := wing_formal h D
  under := F.sound D
  upper := G.sound D
  wt := rfl
  n := rfl
  w := rfl
  ρ _ := rfl
  up le := h.up le
  dn le := h.dn le
  decode lt := h.decode lt
  triangular T ht i _ _ m n := by
    have g := h.up (show ⊥ ≤ (↑i : Cut) from bot_le)
    rw [jump_bot] at g
    exact Kit.Moves.triangular (F.basic D) (G.basic D) ht rfl (fun _ => ⟨_, rfl⟩) g m n
  compat T ht i hi pos _ hm _ _ e a b d := by
    obtain ⟨_, rfl⟩ := ht_pick pos
    exact (chunk h D _ a).compat (chunk h D _ b) ht hi hm e d

end Packet.Frame

variable [PeriodRings] [PeriodRingFacts] [FF.Theory] [FF.Theta] [PeriodRealization]
variable [FF.WittData] [FF.Divisors] [FF.TLaws]

lemma finish {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Packet (Actual.shape p) ι} {s : V.Size} (F : Packet.Frame s) :
    ∃ W : F.kit.Wing, W.Sound.{u} ∧ W.Relevant := by
  obtain ⟨D⟩ := Actual.sees p
  obtain ⟨l, a⟩ := Actual.lines V
  obtain ⟨k, h⟩ := F.bigger D l
  obtain ⟨c, hc, e⟩ := a k
  rw [e] at h
  obtain ⟨_, big⟩ := h
  exact ⟨_, Packet.Frame.wing_sound big D, fun _ _ hb hn => c.relevant hc hn hb⟩

public theorem assemble [Sen.TateH0] [PeriodMonodromy] : Source.{u} where
  general {p} _ _ _ _ _ _ _ hb hd := by
    obtain ⟨V, e⟩ := Actual.general hb hd
    refine ⟨V.wt, fun n w le lo hi => ?_⟩
    let s : V.Size := ⟨n, w, le, lo, hi⟩
    obtain ⟨F⟩ := s.nonempty_frame (Actual.sees p).some
    obtain ⟨W, h⟩ := finish F
    exact ⟨_, W, e, rfl, rfl, rfl, h⟩
  tate p _ ι _ _ := by
    obtain ⟨V, v⟩ := Actual.tate p ι
    obtain ⟨W, h⟩ := finish v.frame
    exact ⟨_, W, v.tate (Actual.sees p).some, h⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
