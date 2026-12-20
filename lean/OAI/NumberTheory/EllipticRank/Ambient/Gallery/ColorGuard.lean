module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Span

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

/-- All input spools (using the quota indexing) and first output spool. -/
abbrev wheel : z.Via z.Sock (Knobs.prod (Knobs.pi fun _ : Quota => z.String) z.String) :=
  (Knobs.tuple (fun i => z.spool (z.stepIn (z.seat i)))).pair z.push

variable [PrismAPI] [z.toPlayhouse.OffBook]

abbrev pairzone (s x y A) := (z.cable (z.cardKey s x y A)).image z.both
abbrev cartzone (c f) := (z.cable (z.cartKey c f)).image z.wheel

/-- Cold slot and price result, with masks. -/
structure Colored (p : Printing z.sheets) : Prop
    extends SectionPage (z.plates p), ColdPage (z.plates p), PlusPage (z.plates p) where
  sale : (z.plates p).Sale
  ev_card {s x} : z.cfg.Live s ∨ z.cfg.Extra s → z.cfg.Width x →
    ((z.plates p).ev s x).graph.zone = z.pairzone s x s.mu 1
  br_card {s A} : z.cfg.Live s → z.cfg.CheapB A →
    ((z.plates p).br s A).graph.zone = z.pairzone s s.mu s.mu A
  cart {c f} : z.cfg.Client c → z.cfg.Filled c f →
    ((z.plates p).maskCols c.s c.x c.y f ⊥).zone = z.cartzone c f
  guard_MM {s x y A} : z.cfg.Live s → z.cfg.Width x → z.cfg.Width y → z.cfg.CheapB A →
    (z.plates p).MM s x y A ≤ z.pairzone s x (max y s.mu) A

/-- Cold slot target (see Ambient/Blues). -/
def Guard :=
  z.Span → z.NilSale → ∃ p, z.Colored p

end Run

end OAI.NumberTheory.EllipticRank.Casting
