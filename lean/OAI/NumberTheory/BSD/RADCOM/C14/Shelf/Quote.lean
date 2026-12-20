module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Spin
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Tariff
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Register

/-! Lifting a price rule to a tariff on atlas flags. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Atlas

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob}
  {M : Type 1} [RankLat M] {D : Atlas base M}
  {R : Type} [Fintype R] {rel : Setoid R} {P : Price W R}

/-- Good price rule, with a designated patch of atlas addresses ("office")
hosting its auxiliary register. -/
structure Broker (D : Atlas base M) (rel : Setoid R) (P : Price W R) where
  good : P.Good rel
  patch : Finset α
  office : Chart W α
  loc : D.Loc patch P.aux office

namespace Broker
variable (k : Broker D rel P)

/-- One quoted price in a local chart. -/
structure Ticket (s : Finset α) (A : W.C.Ob) (e : Chart W α)
    (f : R → W.G.Back.NFlag) (x : R → F M) (y : F M) : Prop where
  loc : D.Loc s A e
  away : Disjoint k.patch s
  offer : Offer rel A f
  input (r) : D.send e (f r) = x r
  out : D.send (k.office * e) (P.eval A f) = y

def Quote (x : R → F M) (y : F M) : Prop := ∃ s A e f, k.Ticket s A e f x y

variable {k} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {f : R → W.G.Back.NFlag} {x x' : R → F M} {y y' : F M}

theorem ticket (k : Broker D rel P) (loc : D.Loc s A e) (away : Disjoint k.patch s)
    (off : Offer rel A f) :
    k.Ticket s A e f (fun r => D.send e (f r)) (D.send (k.office * e) (P.eval A f)) :=
  ⟨loc, away, off, fun _ => rfl, rfl⟩

namespace Ticket
variable (h : k.Ticket s A e f x y)
include h

theorem quoted : k.Quote x y := ⟨_, _, _, _, h⟩

theorem stage : D.Loc (k.patch ∪ s) (P.aux * A) (k.office * e) :=
  k.loc.mul h.loc h.away

theorem test : W.TestF (P.aux * A) (P.eval A f) := k.good.test h.offer

theorem change (hd : D.Loc s B d) :
    ∃ g, k.Ticket s B d g x y := by
  obtain ⟨u, on, i, rfl⟩ := h.loc.bridge hd
  refine ⟨fun r => (W.Harr u).act (f r), hd, h.away, ⟨hd.register,
    fun r => (h.offer.test r).act on i hd.register.neutral,
    fun p => congrArg _ (h.offer.invariant p)⟩, ?_, ?_⟩
  · intro r
    rw [← h.input, hd.send_pre on i (h.offer.test r).host]
  · have w : P.aux.back.id * u :ₒ (P.aux * A).back ⟶ (P.aux * B).back := by wt
    rw [k.good.act h.offer hd.register on i, ← h.out, k.loc.mul_pre hd on.tgt,
      (k.loc.mul hd h.away).send_pre w (by wt) h.test.host, W.Harr_mul, W.Harr_id]

variable [W.TensorCompat]

theorem tensor (hd : D.Loc t B d) (dj : Disjoint s t) (away : Disjoint k.patch t)
    {g} (tg : W.TestF B g) :
    k.Ticket (s ∪ t) (A * B) (e * d) (fun r => f r * g)
      (fun r => cadd (x r) (D.send d g)) (cadd y (D.send d g)) := by
  have pair := h.loc.mul hd dj
  refine ⟨pair, Finset.disjoint_union_right.mpr ⟨h.away, away⟩, ⟨pair.register,
    fun r => (h.offer.test r).mul tg, fun p => by rw [h.offer.invariant p]⟩, ?_, ?_⟩
  · intro r
    rw [h.loc.send_mul hd dj (h.offer.test r).host tg.host, h.input]
  · rw [k.good.tensor h.offer hd.register tg, ← mul_assoc,
      h.stage.send_mul hd (Finset.disjoint_union_left.mpr ⟨away, dj⟩) h.test.host tg.host, h.out]

theorem enlarge (sub : s ⊆ t) (away : Disjoint k.patch t)
    (hd : D.Loc t B d) :
    ∃ g, k.Ticket t B d g x y := by
  have m := D.loc_std (t \ s)
  have j := h.tensor m Finset.disjoint_sdiff (away.mono_right Finset.sdiff_subset)
    (m.register.neutral.test_anchor 0)
  simp only [Finset.union_sdiff_of_subset sub, m.send_anchor,
    anchor_zero, cadd_zero] at j
  exact j.change hd
end Ticket

variable [W.TensorCompat]

theorem Quote.unify (h : k.Quote x y) (h' : k.Quote x' y') :
    ∃ s A e f g, k.Ticket s A e f x y ∧ k.Ticket s A e g x' y' := by
  obtain ⟨s, _, _, _, l⟩ := h
  obtain ⟨t, _, _, _, r⟩ := h'
  have dj := Finset.disjoint_union_right.mpr ⟨l.away, r.away⟩
  have std := D.loc_std (s ∪ t)
  obtain ⟨_, hl⟩ := l.enlarge Finset.subset_union_left dj std
  obtain ⟨_, hr⟩ := r.enlarge Finset.subset_union_right dj std
  exact ⟨_, _, _, _, _, hl, hr⟩

theorem tariff (k : Broker D rel P) : Tariff k.Quote where
  mean := by
    rintro x y ⟨_, _, _, _, l⟩
    rw [← l.out, l.stage.len_send l.test.host, k.good.mean l.offer]
    refine Finset.expect_congr rfl (fun r _ => ?_)
    rw [← l.input, l.loc.len_send (l.offer.test r).host]
  mono := by
    intro x y x' y' h h' le
    obtain ⟨_, _, _, _, _, l, r⟩ := h.unify h'
    rw [← l.out, ← r.out, l.stage.send_le l.test.host r.test.host]
    refine k.good.mono l.offer r.offer (fun i => ?_)
    rw [← l.loc.send_le (l.offer.test i).host (r.offer.test i).host, l.input, r.input]
    exact le i
  shift := by
    rintro x y ⟨_, _, _, f, l⟩ t
    refine ⟨_, _, _, fun r => (f r).shift t, l.loc, l.away, ⟨l.offer.register,
      fun i => (l.offer.test i).shift t, fun p => by rw [l.offer.invariant p]⟩, ?_, ?_⟩
    · intro r; rw [l.loc.send_shift (l.offer.test r).host, l.input]
    · rw [k.good.shift _ l.offer, l.stage.send_shift l.test.host, l.out]
  sup := by
    intro x y x' y' h h'
    obtain ⟨_, _, _, f, g, l, r⟩ := h.unify h'
    refine ⟨_, _, _, _, fun i => f i ⊔ g i, l.loc, l.away, ⟨l.offer.register,
      fun i => (l.offer.test i).sup (r.offer.test i),
      fun p => by rw [l.offer.invariant p, r.offer.invariant p]⟩, ?_, rfl⟩
    intro i
    rw [l.loc.send_sup (l.offer.test i).host (r.offer.test i).host, l.input, r.input]

theorem Quote.spin (h : k.Quote x y) (he : D.Loc s A e)
    (hd : D.Loc s A d) (dj : Disjoint k.patch s) :
    k.Quote (fun r => pushF (D.spin e d) (x r)) (pushF (D.spin e d) y) := by
  obtain ⟨t, _, _, _, l⟩ := h
  obtain ⟨_, u⟩ := l.enlarge Finset.subset_union_right
    (Finset.disjoint_union_right.mpr ⟨dj, l.away⟩) (D.loc_std (s ∪ t))
  have sub : s ⊆ s ∪ t := Finset.subset_union_left
  have loc := he.rotate_loc hd u.loc sub
  refine ⟨_, _, _, _, loc, u.away, u.offer, ?_, ?_⟩
  · intro i
    rw [← u.input, (he.spin_rotate hd u.loc sub).send u.loc loc (u.offer.test i).host]
  · rw [← u.out, (he.spin_mul_rotate hd k.loc u.loc sub u.away).send
      u.stage (k.loc.mul loc u.away) u.test.host]

end Broker
end OAI.NumberTheory.BSD.RADCOM.C14
