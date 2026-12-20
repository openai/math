module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Song

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

namespace Song
variable {z : Input} (ω : Oracle.Eye) {x : Bed z} {v : Mode z} {t u : Song x v}

/-- Shift depths including starts. -/
@[internal] def late (t : Song x v) (d) : Song (x.late d) v := ★(t.shift d)

theorem Good.late (h : t.Good) {d} (hd : z.G.Mod d) : (t.late d).Good := by
  obtain ⟨a,m,l⟩ := h.bounded
  refine ⟨h.ready.late hd, ?_, a+d,m.add hd,?_⟩
  · std_named [c := h.clear]; exact ⟨c.1.shift _,c.2.shift⟩
  · standardize with l; exact l.shift d

private theorem give {W : Type} {α : W → Type} {c : Ctx α} {P : Ports}
    (t : Test P c.Ω) (d) : t.Stitch (Tape.step c d (P:=Clock.dry)).scene (t.shift d) := by
  simpa using Test.Stitch.carry t id 0 d (by simp : (t.pull id).shift 0 ≤ t)
    (Tape.step_read c d id (P:=Clock.dry))

theorem gross_late (h : t.Good) {d} (hd : z.G.Mod d) :
    (t.late d).gross ω = t.gross ω + z.G.res d * x.rate ω := by
  let r := h.record ω
  let s := (h.late hd).record ω
  apply le_antisymm
  · refine s.stitch r (h.ready.sound.step ω (cold z) hd) ?_
    standardize
    intro w hw
    apply hw.db.merge
    rw [Slab.scene_late]
    exact give _ d
  · have a : t.gross ω ≤ (t.late d).gross ω + z.G.res (-d) * x.rate ω := by
      refine r.stitch s (h.ready.sound.step ω (cold z) hd.neg) ?_
      standardize; intro w hw
      apply hw.db.merge
      rw [Slab.scene_late]
      simpa using! give ((x.play t).scene.shift d) (-d)
    rw [Scale.res_neg d] at a
    linarith

/-- Net price shift invariant: gross changes by shift times rate
(stitch with cold step). -/
theorem price_late (h : t.Good) {d} (hd : z.G.Mod d) : (t.late d).price ω = t.price ω := by
  rw [price, price, show (0 : Song (x.late d) v) = late 0 d from by standardize; simp,
    gross_late ω h hd,gross_late ω (good_zero h.ready v) hd]
  ring

theorem tiny (h : t.Good) (k : u.Good) {d} (hd : z.G.Tiny d) (l : 0 ≤ d)
    (q : ★(t ≤ u.shift d)) : t.price ω ≤ u.price ω := by
  have a := (h.record ω).stitch (k.record ω)
    (h.ready.sound.step ω (cold z) hd.mod) (by
      standardize with l q
      intro w hw
      apply hw.db.merge
      apply (give _ d).down
      rw [Slab.scene_play, Slab.scene_play,Test.add_shift,Test.pull_shift]
      exact add_le_add (Test.le_shift _ l) (Test.pull_mono q _))
  rw [show z.G.res d = 0 from by rtrop,zero_mul,add_zero] at a
  exact sub_le_sub a le_rfl
