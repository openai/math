module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Money
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Through a shared mint; plaque helper
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Cache _root_.CategoryTheory


open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

class MedalLaw : Prop where
  scale {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      [Abel D] [Measured D] [LengthComplete D]
      {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
      {r : Row M C} {k : M → Sb r.src} {μ : M → ℝ} {f : AF C D} :
    Assembly Ω k μ r.cash → f.Scales 1 →
      ∃ ν, Assembly Ω (f.sub ∘ k) ν (fun i => f.map (r.cash i))

theorem visa_mates {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {x y : Row M C} {k : M → Sb x.src} {j : M → Sb y.src} {μ ν : M → ℝ}
    (hx : Assembly Ω k μ x.cash) (hy : Assembly Ω j ν y.cash)
    (e : IsoA x.src y.src) (g : ∀ i, e.hom.push (k i) = j i) :
    x.Visa y e.hom := by
  have f i := (g i).le
  have l i : e.inv.push (j i) ≤ k i := by
    rw [← g, ← Mor.seq_push, e.hom_inv]; simp
  let t : IsoA x.tgt y.tgt := ⟨act x.cash y.cash e.hom, act y.cash x.cash e.inv,
    by rw [← hx.act_seq hy hx f l, e.hom_inv, hx.act_id],
    by rw [← hy.act_seq hx hy l f, e.inv_hom, hy.act_id]⟩
  exact ⟨Row.isoMk ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩ ⟨t.hom,t.inv,t.hom_inv,t.inv_hom⟩
    (hx.comm hy f), rfl⟩

variable {X Y N : Heart}

abbrev plaque (n : Mint N) (f : AF X.C N.C) : Mint X := ⟨n.metal, f.seq n.lift⟩

theorem good_plaque {n : Mint N} (h : n.Good 1) {f : AF X.C N.C} (s : f.Scales 1) :
    (plaque n f).Good 1 :=
  ⟨h.metal, s.exact.seq h.exact, h.pos,
    fun x => (h.mass _).trans (congrArg _ (s.len_eq x))⟩

theorem visa_plaque [MedalLaw] [LengthComplete X.C] [LengthComplete Y.C]
    [LengthComplete N.C] {x : Row M X.C} {y : Row M Y.C}
    {k : M → Sb x.src} {j : M → Sb y.src} {μ ν : M → ℝ}
    {f : AF X.C N.C} {g : AF Y.C N.C} (n : Mint N)
    (hf : f.Scales 1) (hg : g.Scales 1)
    (hx : Assembly Ω k μ x.cash) (hy : Assembly Ω j ν y.cash)
    (e : IsoA (f x.src) (g y.src))
    (h : ∀ i, e.hom.push (f.sub (k i)) = g.sub (j i)) :
    (x.map (plaque n f).up).Visa (y.map (plaque n g).up) (n.up.map e.hom) := by
  obtain ⟨_,l⟩ := MedalLaw.scale (r := x) hx hf
  obtain ⟨_,r⟩ := MedalLaw.scale (r := y) hy hg
  let a : Row M N.C := ⟨f x.src, f x.tgt, fun i => f.map (x.cash i)⟩
  let b : Row M N.C := ⟨g y.src, g y.tgt, fun i => g.map (y.cash i)⟩
  exact (visa_mates (x := a) (y := b) l r e h).map n.up

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
