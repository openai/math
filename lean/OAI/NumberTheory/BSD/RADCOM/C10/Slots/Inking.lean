module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Wire
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Collage
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Record

/-!
# Inking

The generic evaluation chain from Collages to Records over a cursor
UL, before pressure and coherent arithmetic. Two service tasks:
`Harness.Theory` builds the harness (by composing with the generic
limit) and `Inking` constructs the natural lifts of evaluations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter

class Harness.Theory : Prop where
  compose {ι : Type 1} [UPTheory] {U : Ultrafilter ι}
    {N G J : Sheet}
    [N.Ab] [N.Tensor] [N.Rectangle] [N.Length] [N.Ranked] [N.ProductLength] [N.Biexact]
    [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Ranked] [G.ProductLength] [G.Biexact]
    [J.Ab] [J.Tensor] [J.Rectangle] [J.Length] [J.Ranked] [J.ProductLength] [J.Biexact]
    (K : Type) [Field K] [N.Linear K] [G.Linear K] [J.Linear K]
    (Φ : N.Map G) [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving] [Φ.Linear K]
    (F : (UP U (fun _ => G)).Map J) [F.Total] [F.PP] [F.Sym] [F.LengthPreserving] [F.Linear K] :
    ∃ (Ψ : N.Map J) (_ : Ψ.Total) (_ : Ψ.PP) (_ : Ψ.Sym)
      (_ : Ψ.LengthPreserving) (_ : Ψ.Linear K),
      Nonempty (Harness Φ F Ψ)

/-- Only change geometry. -/
@[instance_reducible] def Prog.atGeo {s : Kit} {Ω : Samples} (g : Prog s Ω)
    (q : SiteGeo Ω) : Prog s Ω :=
  { g with geo := q }

section

variable {s : Kit} {Ω : Samples}
    {G : Sheet} [G.Tensor] {Φ : s.N.Map G} [Φ.PP] [Φ.Sym]

open scoped Classical in
/-- One slot cursor evaluation: restrict from a Collage and then
push through the external functor. The letter link `m` should
start at `A.M`. -/
def Prog.ink (g : Prog s Ω) {q : SiteGeo Ω} (u : PinEmb g.geo.P q.P)
    {α : Type} [Fintype α] {A : Islands (g.atGeo q) α}
    (d : Collage A) (m : Φ.Link) :
    g.Eval Φ where
  atWord C _ y T := if _h : Nonempty C then
      ((Finset.univ.ten fun _ : C => m) * y).cut
        (d.eval (T.lift (u.repeat C)))
    else ⊥

end

section

variable {s : Kit} {Ω : Samples}
    {I : Type 1} [Preorder I] (p : Portfolio s Ω I)

namespace Portfolio

open scoped Classical in
/-- Lift a template to a later stage if possible; else bottom. -/
def later {C : Type} [Fintype C] {i : I} {Y : s.N.Ob}
    (T : (p.prog i).Tpl C Y) (j : I) : (p.prog j).Tpl C Y :=
  if h : i ≤ j then (p.step h).lift T else ⊥

theorem later_of_le {C : Type} [Fintype C] {i j : I} {Y : s.N.Ob}
    (h : i ≤ j) (T : (p.prog i).Tpl C Y) :
    p.later T j = (p.step h).lift T :=
  dite_eq_left h

variable {ι : Type 1} [UPTheory] {U : Ultrafilter ι}
    {G J : Sheet} [G.Reg] [G.Tensor] [G.Rectangle] [G.Length] [G.ProductLength] [J.Tensor]
    {Φ : s.N.Map G} {F : (UP U (fun _ => G)).Map J} {Ψ : s.N.Map J}
    [Φ.PP] [Φ.Sym] [F.PP] [F.Sym] [Ψ.PP] [Ψ.Sym]

/-- Compatibility of record evaluations at the cursor UL. -/
def Tracks (t : Harness Φ F Ψ) (m : F.UPLink) (cursor : ι → I)
    (e : ∀ k, (p.prog (cursor k)).Eval Φ)
    (r : p.Record Ψ) : Prop :=
  ∀ {C : Type} [Fintype C] [Nonempty C] (i) {y : Ψ.Link}
    {w : CoeffWire Φ F y}, t.Good w → ∀ T : (p.prog i).Tpl C y.src,
    ((Finset.univ.ten fun _ : C => m) * w.col).Cut
      (fun k => (e k).atWord C w.row (p.later T (cursor k)))
      ((r.eval i).atWord C y T)

end Portfolio
end

class Inking : Prop where
  row {s : Kit} {Ω : Samples} (g : Prog s Ω) {q : SiteGeo Ω}
    (u : PinEmb g.geo.P q.P)
    {α : Type} [Fintype α] {A : Islands (g.atGeo q) α}
    {d : Collage A} (hd : d.Natural)
    {G : Sheet}
    [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Ranked] [G.ProductLength] [G.Biexact]
    {Φ : s.N.Map G} [Φ.Total] [Φ.PP] [Φ.Sym]
    (m : Φ.Link) (hm : m.src = A.M) :
    (g.ink u d m).Natural m.tgt
  limit {s : Kit} {Ω : Samples} {I : Type 1} [Preorder I]
    {p : Portfolio s Ω I} (hp : p.Law)
    {ι : Type 1} [UPTheory] {U : Ultrafilter ι}
    {G J : Sheet}
    [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Ranked] [G.ProductLength] [G.Biexact]
    [J.Ab] [J.Tensor] [J.Rectangle] [J.Length] [J.Ranked] [J.ProductLength] [J.Biexact]
    {Φ : s.N.Map G} [Φ.Total] [Φ.PP] [Φ.Sym]
    {F : (UP U (fun _ => G)).Map J} [F.Total] [F.PP] [F.Sym] [F.LengthPreserving]
    {Ψ : s.N.Map J} [Ψ.Total] [Ψ.PP] [Ψ.Sym]
    (t : Harness Φ F Ψ) (m : F.UPLink)
    {cursor : ι → I} (hc : Tendsto cursor U atTop)
    (e : ∀ k, (p.prog (cursor k)).Eval Φ)
    (he : ∀ k, (e k).Natural (m.src k)) :
    ∃ r : p.Record Ψ,
      r.Coherent m.tgt ∧ p.Tracks t m cursor e r

end OAI.NumberTheory.BSD.RADCOM.C10
