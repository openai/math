module
public import OAI.NumberTheory.EllipticRank.FQ.Ore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

open Flow

/-- Integral (or other) side signal. Its recoding recovers
the shape label. Encoding need not be additive, but decoding (`cast`) must. -/
structure Voice {g : Grid} (a : Shape g) where
  Band : Type
  [group : AddCommGroup Band]
  code : a.Label → Band
  cast : Band →+ a.Label
  cast_code (v) : cast (code v) = v

attribute [instance] Voice.group

variable {g : Grid} {a b : Shape g}

namespace Voice

abbrev std (a : Shape g) : Voice a where
  Band := a.Label
  code v := v
  cast := .id _
  cast_code _ := rfl

abbrev prod (r : Voice a) (s : Voice b) : Voice (a.prod b) where
  Band := r.Band × s.Band
  code v := (r.code (fun j => (v j).1), s.code (fun j => (v j).2))
  cast := {
    toFun x j := (r.cast x.1 j, s.cast x.2 j)
    map_zero' := by funext j; simp
    map_add' x y := by funext j; simp }
  cast_code v := by funext j; simp [cast_code]

end Voice

namespace Frame

variable (F : Frame) {a b : Shape F.g}

/-- Reader on difference of voices (to test admissibility). -/
def joint (x : Bundle F.C a) (r : Voice a) : Oracle.Reader :=
  F.reader.fresh ⟨x.ctx.prod x.ctx, none, 0, Test.exact 1 (fun u => r.code u.1 - r.code u.2)⟩

abbrev Cmd (r : Voice a) := (v : F.K.V) → Test (F.K.hot v) r.Band

/-- Eligible tests (to be imposed in hot reduction). Depths relative to
reduction depth: relative `0` means full depth. -/
def Valid {r : Voice a} (t : F.Cmd r) :=
  ∀ v, (t v).Additive ∧ (t v).Bounded 0 ∧ Qualified (F.book v) (t v)

/-- Exact tap on label via wiring. -/
def tap (r : Voice a) (f : a.Hom b) : F.Cmd r :=
  fun _ => Test.exact 0 (fun x j => f (r.cast x j))

open Classical in
/-- Tap at just some of the places. -/
def blind (r : Voice a) (mask : F.K.V → Prop) : F.Cmd r :=
  fun v => if mask v then Test.exact 0 r.cast else 0

/-- Joint command. -/
def stereo {r : Voice a} {s : Voice b} (t : F.Cmd r) (u : F.Cmd s) : F.Cmd (r.prod s) :=
  fun v => (t v).pull (X := (r.prod s).Band) Prod.fst + (u v).pull (X := (r.prod s).Band) Prod.snd

/-- Query to price a command on a primitive bundle. -/
def beam (x : Bundle F.C a) {r : Voice a} (t : F.Cmd r) (v : F.K.V) :
    Query F.C.Sym F.K :=
  ⟨x.ctx, some v, 0, ((t v).shift F.depth).pull r.code⟩

/-- Total grouped charge. -/
def meter (p : F.Label) (x : Bundle F.C a) {r : Voice a} (t : F.Cmd r) : Oracle.Reader :=
  fun w => ∑ v ∈ F.group p, F.K.wt v * F.reader.fresh (F.beam x t v) w

end Frame

attribute [local implicit_reducible] Knobs.prod

namespace Input
variable (z : Input) {a b : z.Reg}

@[internal] def Voices (a : z.Reg) : NSA.Obj.{1} := ★[a := a.val](Voice a)

@[internal] def prodVoice (r : z.Voices a) (s : z.Voices b) : z.Voices (z.pair a b) :=
  (★(r.prod s) : z.Voices ⟨z.pairShape a.val b.val, (z.pair a b).property⟩)

@[internal] def Cmd (r : z.Voices a) : NSA.Obj.{1} := ★[F := z.f](F.Cmd r)

variable {r : z.Voices a}
instance : Zero (z.Cmd r) := ⟨★(0)⟩
instance : Add (z.Cmd r) := ⟨fun t u => ★(t + u)⟩

@[internal] def Valid (t : z.Cmd r) := ★[F := z.f](F.Valid t)

/-- Lower command depths. -/
@[internal] def waitCmd (t : z.Cmd r) (d : ℝˢ) : z.Cmd r :=
  ★(fun v => (t v).shift (-d))

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape in
@[internal] def stereo {s : z.Voices b} (t : z.Cmd r) (u : z.Cmd s) :
    z.Cmd (z.prodVoice r s) :=
  ★[F := z.f](F.stereo t u)

@[internal] def tap (r : z.Voices a) (f : z.Map a b) : z.Cmd r := ★[F := z.f](F.tap r f)
@[internal] def blind (r : z.Voices a) (mask : IPred z.loc) : z.Cmd r :=
  ★[F := z.f](F.blind r mask)

@[internal] def flip (mask : IPred z.loc) : IPred z.loc := ★(fun v => ¬ mask v)

@[internal] def meter (p : z.P) (x : z.Ore a) (t : z.Cmd r) : Oracle.Read :=
  ★[F := z.f](F.meter p x t)

@[internal] def joint (x : z.Ore a) (r : z.Voices a) : Oracle.Read :=
  ★[F := z.f](F.joint x r)

/-- Eligible voice on a fine bundle: the signed self-sum has
entropy no more than that of the bundle. Must hold across oracle
variations in order to allow simultaneous presentations. -/
def Clear (x : z.Ore a) (r : z.Voices a) :=
  z.Fine x ∧ ∀ ω : Oracle.Eye, ω.eval (z.joint x r) ≤ₐ[z.G.v] z.normOre x
