module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Ping
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Unwind

/-!
# Linked movement suffices for the gust

Bridge paths and H-level calls. The gust uses a more expensive
first movement, reserving enough for a premium.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {U P X : Hull E I G} {D ι : Type}
variable {K : Set (HD I G)} {x z : ℕ} {g : Trip I G z x} {h : Trip I G x z}
variable {r d e : HD I G}
variable {can : Admit I G}

abbrev burst (t : Roll P.F MonoT) (g : Trip I G z x) (h : Trip I G x z)
    (mg : g.flag ∈ K) (mh : h.flag ∈ K) :=
  (t.atom x z h.line h.fee (h.board_of_mem mh)).comp
    (t.atom z x g.line g.fee (g.board_of_mem mg))

private theorem cheaper (o : U.F.Op P.F ∅ 0) (t : Roll P.F MonoT)
    (glide : t.Glides can)
    (mg : g.flag ∈ K) (mh : h.flag ∈ K)
    (premium : 0 ≤ r) (old : g.Ok can) (new : (g.plus r).Ok can) :
    wire o K 0 ≫ₛ op (burst t g h mg mh) 0 ≫ₛ P.clip K 0 ≤
      Lantern.gust o t (g.plus r) h K := by
  rw [Lantern.gust]
  apply preSeq
  apply postSeq
  rw [burst,op_comp,Trip.atom,Trip.atom, h.bar_eq _ (h.board_of_mem mh)]
  apply postSeq
  rw [Trip.bar_plus glide old new (g.board_of_mem mg) premium, op_pay,
    g.bar_eq _ (g.board_of_mem mg)]
  exact le_pay ..

theorem pulls {l : Lantern U P X D ι}
    (gp : l.gP.t.Glides can) (gx : l.gX.t.Glides can)
    (mg : g.flag ∈ K) (mh : h.flag ∈ K)
    (premium : 0 ≤ r) (old : g.Ok can) (new : (g.plus r).Ok can)
    (paid : d + (g.fee + h.fee) + r = e)
    (de : d + (g.fee + h.fee) ≤ e)
    (linked : l.dock.Linked (burst l.gP.t g h mg mh) (burst l.gX.t g h mg mh) I.e de 0) :
    l.Pulls (g.plus r) h K e := by
  intro p q gust
  have price : d + (g.fee + r + h.fee) = e := by
    rw [add_right_comm _ r, ← add_assoc, paid]
  obtain ⟨u,ep,eq⟩ := gust.witness (a := d)
    (by simpa [Lantern.gust,Trip.plus] using price)
    (by simpa [Lantern.gust,Trip.plus] using price)
  have p₀ := ep.cheaper (cheaper _ _ gp mg mh premium old new)
  have x₀ := eq.cheaper (cheaper _ _ gx mg mh premium old new)
  rw [p₀.uniq (((Lantern.along_p ..).lands u).seq
        (((op_runs _ _ de).lands _).seq ((P.clip_runs ..).lands _))),
      x₀.uniq (((Lantern.along_x ..).lands u).seq
        (((op_runs _ _ de).lands _).seq ((X.clip_runs ..).lands _)))]
  exact linked _ _ ⟨u,rfl,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
