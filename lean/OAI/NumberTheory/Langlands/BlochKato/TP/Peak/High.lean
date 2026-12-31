module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Raw

/-!
# Amplified bids

Apply raw cost after replication.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Analysis.Langlands

open Tensor

variable {X I J A R : Type} [Ring A] [Algebra ℚ A] {D : Club}
  {x y : X} {p : Price X ℚ} {F : Table X I} {G : Table X J}
  {f : I → A} {g : J → A} {δ : ℝ} {n : ℕ} (a : Amplifier D A (Fin n))

@[expose] public section

abbrev repTable (F : Table X I) (n : ℕ) := Table.pi fun _ : Fin n => F

abbrev repOp (a : Amplifier D A (Fin n)) (f : I → A) : (Fin n → I) → a.dst :=
  fun i => a.run (f ∘ i)

def high (x y : X) (p : Price X ℚ) (a : Amplifier D A (Fin n))
    (F : Table X I) (f : I → A) :=
  raw x y p (repTable F n) (repOp a f)

end

private def powerWire (w : Wire x y F f G g δ R) :
    Wire x y (repTable F n) (repOp a f) (repTable G n) (repOp a g) (n * δ) (Fin n → R) where
  site := w.site
  menu j := Fintype.piFinset (fun i => w.menu (j i))
  pick j r i := w.pick (j i) (r i)
  coeff r := ∏ i, w.coeff (r i)
  left := repOp a w.left
  right := repOp a w.right
  local_menu _ _ h := congrArg _ (funext fun i => w.local_menu _ _ (h i))
  local_pick _ _ _ _ hr hs z h same i :=
    w.local_pick _ _ _ _ (Fintype.mem_piFinset.mp hr i) (Fintype.mem_piFinset.mp hs i)
      z (h i) (fun hz => congrFun (same hz) i)
  left_one hx r := by simp [repOp, Function.comp_def, w.left_one hx, a.one]
  right_one hy r := by simp [repOp, Function.comp_def, w.right_one hy, a.one]
  fee j r hr := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => w.fee _ _ (Fintype.mem_piFinset.mp hr i))
    simpa [Finset.sum_add_distrib] using h
  signal j := by
    simp only [repOp,Function.comp_def,w.signal,a.run.map_sum_finset,a.run.map_smul_univ,a.mul]

variable [Finite I] [Finite J] [ScoreAPI] (hp : p.Law .trivial)

include hp

omit [Finite I] in
public theorem high_wire [Finite R] (w : Wire x y F f G g δ R) :
    high x y p a G g ≤ high x y p a F f + ↑((n:ℝ) * δ) :=
  Raw.wire hp (powerWire a w)

private theorem quote_power (F : Table X I) (t : I → ℚ) (n : ℕ) :
    (repTable F n).quote p (fun j => ∏ i, t (j i)) = n • F.quote p t := by
  have h := hp.score.pi (fun _ : Fin n => F.fmt) (fun _ => t) (fun _ => F.s) (fun _ => F.valid)
  simpa [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype] using h

public theorem high_scalar (hD : D.Stable) (ha : Activates D p x y)
    (F : Table X I) (t : I → ℚ) :
    high x y p a F (scalar A t) = wExtend (n • F.quote p t) := by
  rw [high, show repOp a (scalar A t) = scalar _ (fun j => ∏ i, t (j i))
    from funext fun j => a.scalar (t ∘ j), Raw.scalar_eq hp hD ha a.ok,
    quote_power hp]

public theorem high_product (F : Table X I) (G : Table X J) (f : I → A) (t : J → ℚ)
    (s : ℝ) (hs : G.quote p t = s) :
    high x y p a (F.prod G) (times f t) = high x y p a F f + ↑((n:ℝ) * s) := by
  let u (j : Fin n → J) := ∏ i, t (j i)
  have e : (repTable G n).quote p u = ↑((n:ℝ) * s) := by
    rw [quote_power hp,hs,← WithBot.coe_nsmul,nsmul_eq_mul]
  rw [high,high,← Raw.product hp _ _ _ _ _ e]
  apply le_antisymm
  · refine Raw.copy hp (fun z => (fun i => (z i).1,fun i => (z i).2)) ?_ ?_ ?_
    · intro x j k h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · simp [Finset.sum_add_distrib]
    · intro z; exact a.run.map_smul_univ _ _
  · refine Raw.copy hp (fun z i => (z.1 i,z.2 i)) ?_ ?_ ?_
    · intro x j k h i; exact ⟨h.1 i,h.2 i⟩
    · simp [Finset.sum_add_distrib]
    · intro z; exact (a.run.map_smul_univ _ _).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
