module
public import OAI.NumberTheory.EllipticRank.FQ.Voice
public import OAI.NumberTheory.EllipticRank.FQ.Qualified

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits Flow NSA
set_option synthInstance.maxSize 4096

namespace FQ.Frame.Valid

variable {F : Frame} {a b : Shape F.g} {r : Voice a}

theorem zero : F.Valid (0 : F.Cmd r) := by intro v; simp

theorem add {t u : F.Cmd r} (h : F.Valid t) (k : F.Valid u) : F.Valid (t+u) :=
  fun v => ⟨(h v).1.add (k v).1,
    Test.bounded_add.mpr ⟨(h v).2.1,(k v).2.1⟩,
    (h v).2.2.add (k v).2.2⟩

theorem shift {t : F.Cmd r} (h : F.Valid t) {d} (hd : 0 ≤ d) :
    F.Valid (r := r) (fun v => (t v).shift (-d)) :=
  fun v => ⟨(h v).1.shift _,((h v).2.1.shift _).mono (by simpa using hd), (h v).2.2.shift⟩

theorem tap (f : a.Hom b) : F.Valid (F.tap r f) :=
  fun _ => ⟨Test.additive_exact _ ((f.compLeft F.g.Rep).toAddMonoidHom.comp r.cast),
    Test.bounded_exact.mpr le_rfl,Qualified.exact⟩

theorem blind (mask) : F.Valid (F.blind r mask) := by
  intro v
  unfold Frame.blind
  split
  · exact ⟨Test.additive_exact _ r.cast,Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
  · simp

theorem stereo {s : Voice b} {t : F.Cmd r} {u : F.Cmd s} (h : F.Valid t) (k : F.Valid u) :
    F.Valid (F.stereo t u) :=
  fun v => ⟨((h v).1.pull (AddMonoidHom.fst r.Band s.Band)).add
      ((k v).1.pull (AddMonoidHom.snd r.Band s.Band)),
    Test.bounded_add.mpr
      ⟨Test.bounded_pull.mpr (h v).2.1, Test.bounded_pull.mpr (k v).2.1⟩,
    (h v).2.2.pull.add (k v).2.2.pull⟩

end FQ.Frame.Valid

namespace FQ.Input
variable {z : Input} {a b : z.Reg} {r : z.Voices a}

theorem valid_zero : z.Valid (0 : z.Cmd r) := by standardize; exact Frame.Valid.zero

theorem Valid.add {t u : z.Cmd r} (h : z.Valid t) (k : z.Valid u) : z.Valid (t+u) := by
  standardize with h k; exact h.add k

theorem Valid.waitCmd {t : z.Cmd r} (h : z.Valid t) {d} (hd : 0 ≤ d) :
    z.Valid (z.waitCmd t d) := by standardize with h hd; exact h.shift hd

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape in
theorem Valid.stereo {s : z.Voices b} {t : z.Cmd r} {u : z.Cmd s}
    (h : z.Valid t) (k : z.Valid u) : z.Valid (z.stereo t u) := by
  standardize with h k; exact h.stereo k

theorem valid_tap (f : z.Map a b) : z.Valid (z.tap r f) := by
  standardize; exact Frame.Valid.tap _

theorem valid_blind (mask) : z.Valid (z.blind r mask) := by
  standardize; exact Frame.Valid.blind _
