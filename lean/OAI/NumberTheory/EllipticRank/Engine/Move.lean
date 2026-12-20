module
public import OAI.NumberTheory.EllipticRank.Engine.Run

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

variable {a : Target s}

/-- Shift times of card. -/
def Card.move (E : Card b a) {d} (md : G.Mod d) : Card b a :=
  ⟨E.g.move (Socket.id s) d,post (Socket.id s) d ⋆ₑ E.x,
    E.ok.move _ md,E.good.post _ md⟩

@[legal] theorem Card.legal_move : Legal (@Card.move _ _ b) := by unfold move; legal

@[simp] theorem Socket.comp_right_id (i : Socket s) : i.comp (Socket.id s) = i :=
  Socket.ext _ _ (by simp)

@[simp] theorem Card.back (E : Card b a) {d} (md : G.Mod d) :
    (E.move md.neg).move md = E := by
  apply Card.ext
  · simp only [move,Guard.move_move]
    simp [Guard.move]
  · simp [move,← Op.mul_act,Op.post_mul_post]

@[simp] theorem Card.out (E : Card b a) {d} (md : G.Mod d) :
    (E.move md).move md.neg = E := by
  simpa using E.back md.neg

/-- Pure solution values before passing to points. -/
private def values (H : Motor b K) (o : Obs G) (E : H.Ticket A) (x : H.Signal A) :=
  ∃ i, H.Ready o i ∧ H.Silent o (plug i ▷ E.g) ∧ plug i ⋆ₑ E.x = x

private theorem hop_value {E : H.Ticket A} {x} {d} (md : G.Mod d) :
    values H o E x → values H o (E.move md) (hop d ⋆ₑ x) := by
  rintro ⟨i,w,g,rfl⟩
  refine ⟨_,w.tick md,?_,?_⟩
  · simpa [Card.move,Guard.tick,Guard.move,Guard.load_shift,← Op.mul_load] using g.tick md
  · simp [Card.move,hop,← Op.mul_act]

/-- Moved ticket gives image, by transporting socket solutions (in either direction
we can shift the underlying solutions before passing to points). -/
theorem Tick.mem_move (E : H.Ticket A) (d : Tick G) (p : H.model.Pin o A) :
    p ∈ₕ H.zone (E.move d.mod) ↔ ∃ q ∈ₕ H.zone E, d.run q = p := by
  constructor
  · intro m
    obtain ⟨i,w,g,rfl⟩ := H.mem_zone.mp m
    have z := hop_value (H := H) (E := E.move d.mod) d.neg_mod ⟨i,w,g,rfl⟩
    rw [Card.out] at z
    obtain ⟨j,v,h,t⟩ := z
    exact ⟨_,H.plays_zone E v.plays h,by
      rw [d.run_pin (v.plays.live E.good), t, ← Op.mul_act,hop_hop]
      simp⟩
  · rintro ⟨_,m,rfl⟩
    obtain ⟨i,w,g,rfl⟩ := H.mem_zone.mp m
    obtain ⟨j,v,h,t⟩ := hop_value (H := H) (E := E) d.mod ⟨i,w,g,rfl⟩
    rw [d.run_pin (w.plays.live E.good),← t]
    exact H.plays_zone _ v.plays h
