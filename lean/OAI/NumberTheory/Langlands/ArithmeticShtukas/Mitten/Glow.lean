module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode


/-!
# Warm criterion via raw crate plates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Pillar (Orchard Cash addC)
open scoped Topology

variable {I : Type} {U : UFrame I} {g : I → Gear} {X Y Z : Wire g}
    {σ : Type} (O : Orchard σ)

/-- Request to warm the given three crates. -/
structure Bid (d : ℝ → ℝ) (x y : σ → ℝ) where
  a : O.Fee
  b : O.Fee
  m : ℝ
  h : ℝ
  u : ℝ
  e : ℝ
  va : O.Valid a
  live : O.Live y b
  zoom : 1 ≤ m
  weak : O.weak (m • y - x) (m • b - a)
  pos : 0 < h
  unit : 0 < u
  gross : O.gross y ≤ u
  eps : 0 < e

variable {O} {d : ℝ → ℝ} {x y : σ → ℝ}

namespace Bid
variable (i : Bid O d x y)
abbrev c := addC (i.a+i.b) i.h
abbrev margin := d i.e * i.h * i.u
abbrev price := i.h * O.gross x - i.e * i.h * i.u * i.m ^ O.dim

lemma vb : O.Valid i.b := i.live.valid
lemma vc (so : O.Sound) : O.Valid i.c :=
  (i.va.add i.vb).shift so i.pos.le

variable (p : Crate U g O.S X) (q : Crate U g O.S Y) (r : Crate U g O.S Z)
structure Eligible : Prop where
  deep : p.Deep i.h
  air : p.Room (addC i.a i.h)
  iri : q.Room (addC i.b i.h)
  heat : r.Room i.c

variable {p q r i}
lemma breath {a : O.Fee} {h : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (h : p.Room (addC a h)) : p.Room a := by
  obtain ⟨-, t, ht, H⟩ := h
  exact ⟨ha, t, ht, fun s => le_trans (le_add_of_nonneg_right hh.le) (H s)⟩

lemma Eligible.left (v : i.Eligible p q r) (no : ¬ O.credit) : p.Room i.a :=
  breath (i.va.nonneg no) i.pos v.air

lemma Eligible.right (v : i.Eligible p q r) (no : ¬ O.credit) : q.Room i.b :=
  breath (i.vb.nonneg no) i.pos v.iri

end Bid

variable (O)


def bill {S : Type*} (p : Crate U g S X) : Cash U :=
  ⟨p.cash, .of_forall p.cash_pos⟩

section Raw
variable (d x y) (p : Crate U g O.S X) (q : Crate U g O.S Y) (r : Crate U g O.S Z)
    (L : Shelves g) (f : Pair X Y Z)

def Glow : Prop :=
  ∀ (i : Bid O d x y), i.Eligible p q r →
    ∃ A B C, p.Pays i.a A ∧ q.Pays i.b B ∧ r.Full i.c C ∧
      Heat L (bill p) (bill q) f A B C i.margin i.price

def Blaze : Prop :=
  ∀ (i : Bid O d x y), i.Eligible p q r →
    ∀ A B C, p.Pays i.a A → q.Full i.b B → r.Pays i.c C →
      ∀ rate, Tendsto (p.cost A) U.f (𝓝 rate) →
        ∀ ε, rate ≤ p.value i.a + ε →
          Heat L (bill p) (bill q) f A B C i.margin (i.price - ε)

end Raw

variable [SemiRotorKit.{0,0}]
    {O} {p : Register U g O.S X} {q : Register U g O.S Y} {r : Register U g O.S Z}
    {L : Shelves g} {f : Pair X Y Z} {f₀ : Pair p.amb q.amb r.amb}

theorem Glow.warm (h : Glow O d x y p.crate q.crate r.crate L f₀)
    {s t : ℝ} (hp : p.Fiscal s) (hq : q.Fiscal t)
    (hf : p.Blend q r f f₀) (hl : Weather U O L) (par : Par p.money r.money) :
    p.Warm O q r L d x y f := by
  intro a b m k va live zoom weak pos deep air iri heat u e unit gross eps
  obtain ⟨A,B,C,hA,hB,hC,fire⟩ :=
    h ⟨a,b,m,k,u,e,va,live,zoom,weak,pos,unit,gross,eps⟩ ⟨deep, air, iri, heat⟩
  exact honors_of_heat hf hp hq hl.stock par hA hB hC fire

theorem blaze (h : p.Deal O q r L d x y f)
    (hf : p.Blend q r f f₀) (hl : Weather U O L) :
    Blaze O d x y p.crate q.crate r.crate L f₀ := by
  intro i hi A B C hA hB hC rate hr ε le
  exact heat_of_honors hf h.ctx.fiscal h.slow.fiscal h.prod.fiscal hl.stock h.par
    (hi.left hl.debit) (hi.right hl.debit) hi.heat hA hB hC hr
    (h.warm i.a i.b i.m i.h i.va i.live i.zoom i.weak i.pos hi.deep hi.air hi.iri hi.heat
      i.u i.e i.unit i.gross i.eps)
    (show i.price - ε + (rate - p.crate.value i.a) ≤ i.price by linarith)


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
