module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RackPie
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shuttle
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Stair

/-! Grid approximation to a matched cut -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type}
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}
open scoped Ac

namespace Motif

def root (p : ι → DyadRoot) := Site.ofDyad ∘ p

variable (m : Motif C ι) (v : Loom A.gen ι)

/-- Staircase cut, before matching. -/
def stage (t) :=
  ⨆ u : {u // (0:ℝ) ≤ u}, (v.base.age u).tensor (m.span (root 1) (t-u))

lemma stage_mono : Monotone (m.stage v) :=
  fun _ _ l => iSup_mono fun _ => Sb.tensor_mono le_rfl (m.mono_span _ (sub_le_sub_right l _))

lemma bill_stage {p q t} (r : ∀ u, Bill A (v.base.age u) p)
    (h : ∀ s ≤ t, Bill C (m.span (root 1) s) q) (pp : 0 ≤ p) (qq : 0 ≤ q) :
    Bill (A.tensor C) (m.stage v t) (p*C.rank + q*A.rank) := by
  have b := bill_stairs (fun (i j : {u // (0:ℝ) ≤ u}) l => v.base.mono l)
    (fun i j l => m.mono_span _ (sub_le_sub_left (show i.val ≤ _ from l) t))
    (fun _ => r _) (fun i => h _ (sub_le_self t i.property)) pp qq
  rw [Sb.rk_top,Sb.rk_top] at b
  exact b

def Rolls := ∀ p : ι → DyadRoot, ∃ g, C.Integral C g ∧
  ∀ t, g.push (m.span (root 1) t) = m.span (root p) t


end Motif

/-- Uniform stencil of dyadic roots. -/
structure Ringlet (α : Type) where
  node : α → DyadRoot
  inj : Function.Injective node

variable {α : Type}

namespace Ringlet
variable (g : Ringlet α)

def pt := Site.ofDyad ∘ g.node

lemma injective : Function.Injective g.pt := by
  intro i j h
  apply g.inj
  simpa [pt,Site.ofDyad] using h

lemma finite (i) : g.pt i ≠ Site.infinity := by simp [pt,Site.ofDyad]

variable [Fintype α] (v : Loom A.gen ι)

def depth (_ : Ringlet α) (v : Loom A.gen ι) i :=
  v.width i / Fintype.card α

def chip (j : ι → α) := v.shape (g.pt ∘ j) (g.depth v)

variable [Nonempty α]

lemma card_depth (i) : Fintype.card α * g.depth v i = v.width i :=
  mul_div_cancel₀ _ (by positivity)

def wheel (i) : Stencil (v.width i) α where
  pt := g.pt
  d _ := g.depth v i
  nn _ := (div_pos (v.ax i).pos (by positivity)).le
  sum := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,g.card_depth]
  inj := g.injective

variable [Fintype ι]

lemma split (u) : ⨆ j : ι → α, v.foot u (g.pt ∘ j) (g.depth v) = v.base.age u :=
  (v.facets (g.wheel v)).pieces (v.holds _ (v.holds_age u))

end Ringlet

namespace Motif
variable [Fintype ι] [Fintype α] [Nonempty α]
  {A' : B.R.Bundle} {v : Loom A.gen ι} {v' : Loom A'.gen ι} {m : Motif C ι}

open scoped Classical in
lemma transfer (g : Ringlet α) (h : m.Rolls)
    (d : Debit (A.tensor C)) (e : Debit (A'.tensor C)) (b : Bill C ⊤ 0)
    (cost : ∀ j, A.Rational (g.chip v j))
    {f} (hf : A.Integral A' f)
    (foot : ∀ u p y, f.push (v.foot u (root p) y) = v'.foot u (root p) y) :
    ∃ s : Shuttle (A.tensor C) (A'.tensor C),
      Audit.charge _ s.graph ≤ (∑ j, Audit.charge A (g.chip v j)) * C.rank ∧
      ∀ u j t, s.run ((v.foot u (g.pt ∘ j) (g.depth v)).tensor (m.span (root 1) t)) =
        (v'.foot u (g.pt ∘ j) (g.depth v)).tensor (m.span (g.pt ∘ j) t) := by
  let l := ambL A C
  let chip := g.chip v
  have full : ⨆ j, chip j = ⊤ := (v.facets (g.wheel v)).full
  have total : ⨆ j, l (chip j) = ⊤ := by rw [← l.map_iSup,full,map_top]
  have mass : ∑ j, rk (l (chip j)) ≤ rk (⊤ : (A.tensor C).Cut) := by
    have sum : rk (⨆ j, chip j) = ∑ j, rk (chip j) :=
      (v.facets (g.wheel v)).rk_iSup (fun _ => le_rfl)
    rw [← map_top l.toBoundedLatticeHom,← full,l.rk_apply,sum]
    simp only [l.rk_apply, Finset.mul_sum,le_refl]
  choose r int rot using fun j : ι → α => h (g.node ∘ j)
  have paid j : Bill (A.tensor C) (l (chip j)) (Audit.charge A (chip j) * C.rank) := by
    have p := (bill (cost j)).tensor b
    rw [← ambL_eq,Sb.rk_top,zero_mul,add_zero] at p
    exact p
  obtain ⟨s,k,w⟩ := Shuttle.assemble d e total mass (fun j => hf.tensor (int j)) paid
  rw [← Finset.sum_mul] at k
  refine ⟨s,k,fun u j t => ?_⟩
  rw [w j,Sb.push_tensor,rot]
  · exact congrArg (fun x => Sb.tensor x _) (foot u (g.node ∘ j) _)
  · unfold l; rw [ambL_eq]; exact Sb.tensor_mono inf_le_left le_top

lemma lap (g : Ringlet α) (k : m.Woven v')
    (wide : ∀ i, v'.width i + m.width i / v'.base.freq.lo < v.width i)
    (s : Shuttle (A.tensor C) (A'.tensor C))
    (turn : ∀ u j t, s.run ((v.foot u (g.pt ∘ j) (g.depth v)).tensor (m.span (root 1) t)) =
        (v'.foot u (g.pt ∘ j) (g.depth v)).tensor (m.span (g.pt ∘ j) t))
    {r} (small : v'.tax (g.depth v) < r) (t) :
    m.cut v' (t-r) ≤ s.run (m.stage v t) ∧ s.run (m.stage v t) ≤ m.cut v' (t+r) := by
  constructor
  · refine k.upper g.injective g.finite (d:=g.depth v)
      (fun i => (wide i).trans_eq (g.card_depth v i).symm) ?_
    intro u hu j z fee
    rw [← turn]
    exact s.gc.monotone_l (le_iSup_of_le ⟨u,hu⟩ (Sb.tensor_mono inf_le_right
      (m.mono_span _ (show z ≤ t-u by linarith only [fee,small]))))
  rw [stage,s.gc.l_iSup]
  refine iSup_le fun u => ?_
  rw [← g.split v,iSup_tensor,s.gc.l_iSup]
  refine iSup_le fun j => ?_
  rw [turn]
  exact m.add_cut v' u.property (fun _ => g.finite _) (by linarith only [small])

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif
