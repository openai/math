module

public import OAI.NumberTheory.BSD.C10.Match.Lit
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Outer.Start
public import OAI.NumberTheory.BSD.C10.Match.Diagonal

/-!
# Applying interval results to a film

API for lighting Caps, and layout frame identification via a reader.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {e : Engine}

section
variable {Ω : Sample} {X : XSystem e Ω} {I : Idx} {E : e.External}
    {s : X.Sel} {r : XStage .unit Ω}

theorem XStage.Caps.start [e.Good] [e.N.Master] [e.Queryable] [QueryAPI] [DSL]
    {m} {K T : Formula e (r.pow I).cfg E} (h : (r.pow I).Caps m K T)
    (j : r.Emb (X.stage s)) :
    (X.space s I).Caps m (X.startTpl j K) (X.startTpl j T) :=
  (h.tr (j.pow I)).grow (.right (X.ampPow s I) E) (X.total_vol s I E)

namespace Outer.Film
variable {M : Stage} [M.Tensor] [M.Full] {c : Carrier e.L M}
    {O : Outer X c} [O.Good] {π : c.Profile} (h : O.Film π)
    [Nonempty I]
include h

theorem lit_embed (s : X.Sel) :
    (X.space s I).Lit π (O.embed s (E := E)) :=
  ⟨h.toSound, h.reg_embed s, h.F_embed s⟩

theorem lit_start (j : r.Emb (X.stage s)) :
    (r.pow I).Lit π (O.start j (E := E)) :=
  ⟨h.toSound, h.reg_start j, h.F_start j⟩

end Outer.Film
end

namespace PairSeed

variable (s : PairSeed e) {X : XSystem e s.noise.sample}
    {M : Stage} [M.Tensor] [M.Full] {c : Carrier e.L M}
    (O : Outer X c) [O.Good] {i : X.Sel} (j : s.root.Emb (X.stage i))

private def reader : s.Reader c where
  read := O.startHom j _ _
  len_read := O.len_start j
  read_hop := O.start_pushLim j
  read_map := O.start_mapLim j

/-- Starting pair interval. -/
@[expose] def stagePair : Span (c.cube (.of Bool) s.duo.lim) where
  lo := O.start j (s.bot s.pair)
  hi := O.start j (s.top s.pair)
  le := O.start_mono j _ _ (s.bot_le_top s.pair)

omit [M.Full] in
theorem len_stagePair :
    len (s.stagePair O j).hi - len (s.stagePair O j).lo = s.tiny := by
  simp only [stagePair, Outer.len_start]
  rfl

variable [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]
    [M.TensorVol] [M.TensorFlat] [CubeAPI]
    {R P : Type} [Fintype R] [Fintype P] [DecidableEq P]

theorem start_bot_panel (I : Idx) [Nonempty I] (E : e.External)
    (d : Layout s.duo.lim E.lim R P I) :
    O.start j (s.bot (s.panel I E d)) = (d.interval c (s.stagePair O j)).lo :=
  congrArg Span.lo ((s.reader O j).frame_layout (I := I) (E := E) d)

theorem start_top_panel (I : Idx) [Nonempty I] (E : e.External)
    (d : Layout s.duo.lim E.lim R P I) :
    O.start j (s.top (s.panel I E d)) = (d.interval c (s.stagePair O j)).hi :=
  congrArg Span.hi ((s.reader O j).frame_layout (I := I) (E := E) d)

end PairSeed
end OAI.NumberTheory.BSD.C10
