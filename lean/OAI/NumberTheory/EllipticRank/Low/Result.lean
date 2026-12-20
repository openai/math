module
public import OAI.NumberTheory.EllipticRank.Low.Render
public import OAI.NumberTheory.EllipticRank.Low.Compiler
public import OAI.NumberTheory.EllipticRank.Rebase.Result

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

structure Ask (z : Plates false) (r : Scope z.toParams) where
  grid : GridAction z.toSheets
  pages : Pages z
  total : Total z
  W : ℕˢ
  mod : r.L.Mod W
  top : z.C.Zone z.w
  bounded : Bounded z grid W top
  pos : 0 < z.unit
  discount : z.rate.val ≺ₐ[z.h.v] 1
  strict : r.L < z.G
  thin : Oracle.Thin z.G.v
  low : Oracle.Low r.L
  compiler : Pairing z.C z.H z.Q.red z.Q.ht
  room : 1 ≺ₐ[r.L.v] compiler.cold.A

  S : Obj.{0}
  menu : S → z.C.Zone z.w
  legal_menu : Legal menu
  range (i) : z.den ≤ menu i ∧ menu i ≤ top

variable {z : Plates false} {r : Scope z.toParams}

structure Outcome (a : Ask z r) where
  b : KitParts r.drop
  pages : Pages b.out
  render : Render z r b
  discount : b.out.rate.val ≺ₐ[b.out.h.v] 1

  grid : GridAction b.out.toSheets
  menu : a.S → b.out.C.Zone b.out.w
  legal_menu : Legal menu
  menu_matches (i x) : (render.V x).Matches
    (z.restrict (a.menu i) x) (b.out.restrict (menu i) x)
  good (i) : GoodCut z a.grid (a.menu i) → GoodCut b.out grid (menu i)

  top : b.out.C.Zone b.out.w
  top_all (u) : u ≤ top
  bounded : Bounded b.out grid a.W top
  total : Total b.out

  strut (x y M) (h : Descends (z.V x) (z.V y) (a.grid.strut M)) :
    ∃ h' : Descends (b.out.V x) (b.out.V y) (grid.strut M),
      (render.V x).Maps (render.V y) h.hom h'.hom

  ht_MM (s x y A) :
    (b.out.height (b.out.MM s x y A)).val ≤ₐ[r.L.v] (z.height (z.MM s x y A) / z.unit).val

namespace Outcome

variable {a : Ask z r} (o : Outcome a)

abbrev trial : Trial true := ⟨o.b.out,o.pages⟩

abbrev factory (p : PricePage o.b.out) : Factory :=
  ⟨o.trial,o.render.one,o.discount,p⟩

open ScaleSeq

theorem meshSale (q : QuoteSheet) (h : MeshSale z q) (e : r.L = SlackS 600000000) :
    MeshSale o.b.out q := by
  intro j c hx hy A hA
  rw [o.render.one,div_one]
  change _ ≤ₐ[Slack 600000000] z.limit c
  have H := h j hx hy A hA
  have K := o.ht_MM c.s c.x c.y A
  rw [e] at K
  subst c
  trop only [K,H,SlackS_cmp 600000000]

end Outcome
