module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob

/-!
# Arithmetic shtukas (field points)

Paper 5, def:shtuka.

Use any perfect field `k` of characteristic `p`, in particular an algebraic
closure of the prime field. Index the factors by `E`, with Frobenius permutation
`θ`; thus for the definition in the manuscript use the embeddings there.
`Ghost p k` is the ambient rational coefficient ring (there is just one
point of the spectrum, so this is canonically W(k)[1/p]).

The return isomorphism is recorded as a rational gauge carrying
the Frobenius pullback of the last lattice to the first one. As usual, an
isomorphism of lattices amounts to such a gauge since the inclusion exhibits
the ambient as scalar extension. The equivalence is ambient gauge change.

Cycles will use the **marked** version where the gauge is the identity
(and the space of marked chains has bounded pieces).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
variable {n : ℕ} {E : Type} (θ : Equiv.Perm E)

namespace Shtuka

def F (L : Lats p n E k) : Lats p n E k := fun σ =>
  (L (θ.symm σ)).map (pfrobPow k p 1)

def Fg : Gauge n E (Ghost p k) →* Gauge n E (Ghost p k) :=
  Gauge.shiftMap θ (Ghost.map (pfrobPow k p 1))

/-- A chain equipped with its return isomorphism. -/
@[ext]
structure Raw (w : List (Step n E)) where
  chain : Chain p w k
  clutch : Gauge n E (Ghost p k)
  returns : Lats.gauge clutch (F p k θ chain.tgt) = chain.src

lemma F_gauge (L : Lats p n E k) (g : Gauge n E (Ghost p k)) :
    F p k θ (Lats.gauge g L) = Lats.gauge (Fg p k θ g) (F p k θ L) :=
  funext fun _ => Lat.map_gauge ..

variable {p k θ} {w : List (Step n E)}

namespace Raw

def gauge (g : Gauge n E (Ghost p k)) (x : Raw p k θ w) : Raw p k θ w where
  chain := Chain.gauge g x.chain
  clutch := g * x.clutch * (Fg p k θ g)⁻¹
  returns := by
    rw [Chain.gauge_tgt, F_gauge, ← Lats.gauge_mul, inv_mul_cancel_right,
      Lats.gauge_mul, x.returns, Chain.gauge_src]

lemma gauge_one (x : Raw p k θ w) : gauge 1 x = x := by
  apply Raw.ext
  · exact Chain.gauge_one _
  · simp [gauge]

lemma gauge_mul (g h) (x : Raw p k θ w) : gauge (g * h) x = gauge g (gauge h x) := by
  apply Raw.ext
  · exact Chain.gauge_mul ..
  · simp [gauge, mul_assoc]

instance : MulAction (Gauge n E (Ghost p k)) (Raw p k θ w) where
  smul := gauge
  one_smul := gauge_one
  mul_smul := gauge_mul

end Raw
end Shtuka

/-- Arithmetic shtukas up to simultaneous coordinate changes respecting
the return isomorphism. -/
def Shtuka (w : List (Step n E)) :=
  Quotient (MulAction.orbitRel (Gauge n E (Ghost p k)) (Shtuka.Raw p k θ w))

namespace Shtuka

variable {p k θ} {w : List (Step n E)}

namespace Raw

variable (x : Raw p k θ w)

/-- Initial column frame from an end column frame (ambient coordinates).
The frame change formulas make sense on arbitrary rational frames. -/
def initialFrame (b : Gauge n E (Ghost p k)) :=
  x.clutch * Fg p k θ b

def matrix (b : Gauge n E (Ghost p k)) :=
  (x.initialFrame b)⁻¹ * b

lemma initialFrame_basis {b} (h : Lats.gauge b (Lats.std p n E k) = x.chain.tgt) :
    Lats.gauge (x.initialFrame b) (Lats.std p n E k) = x.chain.src := by
  have e : F p k θ (Lats.std p n E k) = Lats.std p n E k :=
    funext fun _ => Lat.map_std _
  rw [initialFrame, Lats.gauge_mul, ← e, ← F_gauge, h, x.returns]

lemma matrix_change (b a) :
    x.matrix (b * a⁻¹) = Fg p k θ a * x.matrix b * a⁻¹ := by
  simp [matrix, initialFrame, mul_assoc]

lemma matrix_gauge (b g) : (gauge g x).matrix (g * b) = x.matrix b := by
  simp [matrix, initialFrame, gauge, mul_assoc]

end Raw

/-- Identity clutch: literal return in the marked arena. -/
def identityReturn (c : Chain p w k) (h : c.src = F p k θ c.tgt) : Raw p k θ w where
  chain := c
  clutch := 1
  returns := (Lats.gauge_one _).trans h.symm

def forget (x : Raw p k θ w) : Shtuka p k θ w := Quotient.mk _ x

lemma forget_identityReturn_eq (c d : Chain p w k) (hc : c.src = F p k θ c.tgt)
    (hd : d.src = F p k θ d.tgt) :
    forget (identityReturn c hc) = forget (identityReturn d hd) ↔
    ∃ g, Fg p k θ g = g ∧ Chain.gauge g d = c := by
  unfold forget Shtuka
  rw [Quotient.eq]
  change (∃ g, Raw.gauge g (identityReturn d hd) = identityReturn c hc) ↔ _
  refine exists_congr (fun g => ?_)
  rw [Raw.ext_iff]
  simp only [Raw.gauge, identityReturn, mul_one, mul_inv_eq_one]
  exact and_comm.trans (and_congr eq_comm Iff.rfl)

end Shtuka

end OAI.NumberTheory.Langlands.ArithmeticShtukas
