module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Pixel
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link

/-!
# Album

An album has a quadrature, a unary frame for each index, and
associated islands (for the telescope geometry). From a collage
we can form pixels. `Good`: what we ask of the unary frames.
`Prints`: what we ask of pixels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg
open scoped Quaternion

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : Prog s Ω} {t : Telescope g.geo} {C : Type} [Fintype C]

structure Album (G : QGroup) (F : W.Strong V) (L : Joint U V D)
    (Φ : s.N.Map D.G) (g : Prog s Ω) (t : Telescope g.geo) where
  q : Quad Ω
  c : q.I → Ctx t.gazer.P
  e : q.I → Φ.Link
  f : q.I → s.N.Arr
  r : q.I → Realize G F L ℍ

namespace Album
variable (a : Album G F L Φ g t)

/-- Source stack for the islands. -/
abbrev srcStack := stack (fun i => (a.e i).src)

/-- On the target side we stack packs along this stack. -/
abbrev tgtStack := stack (fun i => (a.e i).tgt)

/-- Link of totals. -/
def link : Φ.Link := Map.Link.sum a.e

abbrev islands : Islands (g.atGeo t.gazer) a.q.I :=
  ⟨t.gazer.cov 0 ∘ a.q.pt, a.srcStack, a.c, a.f⟩

structure Good (ext : Φ.Link → Pack F L) (N : Rig F L ρ) : Prop where
  weight (i) : (a.e i).src.rk * g.Cf.rk = a.q.wt i
  form (i c) : D.Form ((a.r i).obj c) (a.e i).tgt
  neutral (i c) : D.Neutral ((a.r i).obj c)
  blank (i) : (a.r i).blank.Same (ext (a.e i))
  H_zero (i) : ((a.r i).H 0).Same (a.r i).blank
  V_zero (i z) : (a.r i).V 0 z = (a.r i).blank.tgt
  ready (x) : ∃ fee, ∀ i, N.Ready fee (a.r i).blank ((a.r i).V x)

def pixel (col : Collage a.islands) [Nonempty C] (j : C → a.q.I) :
    Pixel G F L Φ t C where
  sample := a.q.pt ∘ j
  d := col.c j
  e := Finset.univ.ten (a.e ∘ j)
  f := col.f j
  obj c := Finset.univ.ten fun i => (a.r (j i)).obj (c i)
  pack c := Finset.univ.ten fun i => (a.r (j i)).pack (c i)

structure Prints (lens : Lens ext N) (col : Collage a.islands) : Prop where
  nat : col.Natural
  lit {C : Type} [Fintype C] [Nonempty C] (j : C → a.q.I) :
    (a.pixel col j).Lit lens
  mass {C : Type} [Fintype C] [Nonempty C] (j : C → a.q.I) :
    (a.pixel col j).mass (g.wt C) = (a.q.pi C).wt j

omit [Φ.PP] [Φ.Sym] in section

theorem link_src : a.link.src = a.srcStack.total := rfl

theorem link_tgt : a.link.tgt = a.tgtStack.total := rfl

theorem linked : Map.LinkedStack a.srcStack a.tgtStack a.e a.link :=
  Map.Link.linkedStack_sum a.e

end

end Album
end OAI.NumberTheory.BSD.RADCOM.C10
