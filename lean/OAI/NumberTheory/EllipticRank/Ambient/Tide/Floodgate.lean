module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Mayday
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Tonnage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance OAI.NumberTheory.EllipticRank.FQ
attribute [local legal] plot_push_index
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  snapshot sceneOf

namespace Run
variable (z : Run)

open Lean in
/-- Also name A, the atlas at p. -/
scoped macro:max "ℙᵃ(" t:term ")" : term => do
  let z := mkIdent `z
  `(★[$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val,
    $(mkIdent `F) := ($z).panel, $(mkIdent `A) := ($z).cfg.atlas $(mkIdent `p)]($t))

scoped syntax &"dstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| dstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  `(tactic| std_named [$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val,
    $(mkIdent `F) := ($z).panel,
    $(mkIdent `A) := ($z).cfg.atlas $(mkIdent `p)] $[with $hs*]?)

variable {R : z.feed.sig.Wire} {r : z.Horn R} {I : NSA.Obj.{0}}

/-- Tapes linearly drawn from a horn. -/
@[internal] def Lineup (I : NSA.Obj.{0}) (r : z.Horn R) :=
  ℙᶠ(P.BandRead F.Seats I r)

@[internal] def Focus (x : z.Pool R) (f : z.Lineup I r) (w : ℝˢ) :=
  ℙᶠ(P.Focus F.stops w (P.floor x) (P.broadcast x f))

variable [PrismAPI] [fin : HFinite I] {p : HPrime}

@[internal] def siren (f : z.Lineup I r) (X : z.cfg.Land p I) : z.Call r :=
  ℙᵃ(letI := fin; P.siren A f X)

/-- Zone inside the flood kept by a siren. -/
abbrev lock (x : z.Pool R) (f : z.Lineup I r) (X : z.cfg.Land p I) :=
  z.mute p x (z.siren f X)

variable [z.toPlayhouse.OffBook]

lemma valid_siren (f : z.Lineup I r) (X : z.cfg.Land p I) : z.Valid (z.siren f X) := by
  have h := z.ink
  dstd with fin h
  have := fin
  exact P.valid_siren _ _ _ h

variable {x : z.Pool R}

lemma lock_legal (q : z.Cued x r) (f : z.Lineup I r) :
    Legal (fun (p : HPrime) (X : z.cfg.Land p I) => z.lock x f X) := by
  change Legal (fun p X =>
    z.press.silence (z.label z.v p) x (z.siren f X) q.listen (z.valid_siren ..))
  legal

lemma lock_le (q : z.Cued x r) (f : z.Lineup I r) (X : z.cfg.Land p I) :
    z.lock x f X ≤ z.flood p x :=
  z.mute_le p q (z.valid_siren ..)

variable {f : z.Lineup I r} {w : ℝˢ}

lemma lock_digit (hp : z.cfg.Has p) (q : z.Cued x r) (h : z.Focus x f w)
    {j : ℕˢ} (hj : j ≤ z.cfg.countMaster p)
    (lo : w + 2 ≤ z.n * z.cfg.fare p j) :
    z.lock x f (z.cfg.crates (p := p) j) = ⊥ := by
  refine bot_unique ((z.bonus hp q (z.valid_siren ..)
    (FQ.Input.valid_tap (Knobs.id (K := z.feed.knobs) R)) ?_).trans ?_)
  · have s := z.score
    dstd with fin hp h hj lo s
    have := fin
    have := s.laws
    apply P.siren_cleat hp hj _ h
    rwa [mul_div_cancel₀ _ (show (P.n : ℝ) ≠ 0 from P.stage.n_pos.ne'),
      Int.cast_natCast] at lo
  · rw [z.mute_tap p q]
    intro _ _ m
    rw [Zone.mem_ker,HX.act_id] at m
    exact Zone.mem_bot.mpr m.2

omit [z.toPlayhouse.OffBook] in
lemma lock_meter [Spectrum.WAPI] (g : Provisions z.p) (hw : 0 ≤ w)
    (h : z.Focus x f w)
    (hp : z.cfg.Has p) {X : z.cfg.Land p I} (hX : z.cfg.sea ≤ X) :
    z.meter p x (z.siren f X) ≤
      z.strings * z.cfg.vol X z.cfg.earth +
        2*z.bar * (8 * (z.strings * z.cfg.multiple I / z.n)) ∧
    z.meter p x (z.siren f (z.cfg.sea (p := p))) ≤
      z.meter p x (z.siren f X) +
        z.strings * z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) +
        2*z.bar * ((w+8)*(z.strings * z.cfg.multiple I / z.n) -
            z.heard x (Knobs.id (K := z.feed.knobs) R)) := by
  have a := g.privileges
  rw [← z.cfg.total_req,← z.cfg.total_req]
  dstd with fin hw h hp hX a
  have := fin
  have := a.score.laws
  exact F.weighing a.house.some.estate hw h hp hX

end Run

end OAI.NumberTheory.EllipticRank.Casting
