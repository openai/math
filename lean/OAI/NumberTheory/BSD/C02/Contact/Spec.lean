module
public import OAI.NumberTheory.BSD.C02.Contact.Volume
public import OAI.NumberTheory.BSD.C02.Fixed.Ops
public import OAI.NumberTheory.BSD.C05.Sep.Request

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open BSD.Sep Real Filter
open Transcendence.Tensor (Plane)
open HeckeWeil.T

variable {D : Slot}

theorem _root_.OAI.NumberTheory.BSD.Sep.Gate.wide (g : Gate D) : Card.Wide g.mat := by
  intro k Y
  choose c hc using fun j : k => g.bij.2 (fun i => Y i j)
  exact ⟨Matrix.of (fun i j => c j i), Matrix.ext fun i j => congrFun (hc j) i⟩

def probe (x : CT D D) (g : Gate D) (s : ℝ) : CT (g.k * D) D :=
  (x.reps g.k).switch (((x.reps g.k).act g.mat g.wide).shift (-s))

structure Model (D : Slot) where
  v : ∀ {A : Slot}, CT A D → ℝ
  d : ∀ {A : Slot}, CT A D → CT A D → ℝ
  v_mono {A : Slot} : Monotone (@v A)
  v_sum {A B : Slot} (x : CT A D) (y : CT B D) :
    Fintype.card (A + B) * v (x.sum y) = Fintype.card A * v x + Fintype.card B * v y
  v_reps {A : Slot} (x : CT A D) (k : Slot) :
    v (x.reps k) = v x
  d_sum {A B : Slot} (x x' : CT A D) (y y' : CT B D) :
    Fintype.card (A + B) * d (x.sum y) (x'.sum y') ^ 2 =
      Fintype.card A * d x x' ^ 2 + Fintype.card B * d y y' ^ 2
  d_reps {A : Slot} (x y : CT A D) (k : Slot) :
    d (x.reps k) (y.reps k) = d x y
  d_sq_le {A : Slot} (x y : CT A D) (c : ℝ) (hc : 0 ≤ c) :
    x.shift (-c) ≤ y → y.shift (-c) ≤ x → d x y ^ 2 ≤ c ^ 2

structure ContactAt {A : Slot} (M : Model D) (p : Price Site (.cold ℚ)) (t : Plane)
    (P : CT A D) : Prop where
  vol_le {B : Slot} (x : CT B D) : x.volume t p ≤ M.v x
  contact : M.v P ≤ P.volume t p
  cube_lb (S : A ≃ A) (h : Function.Involutive S) (c : ℝ) :
    let Q := P.reix S (Equiv.refl D)
    (∀ᶠ n : ℕ in atTop,
      c * √((2:ℝ)^n) ≤ ((P.cube n).switch (Q.cube n)).volume t p -
        2^n * P.volume t p) → c ≤ M.d P Q

/-- Error envelope for a gate test. -/
def tail (C ε : ℝ) (g : Gate D) (s : ℝ) : ℝ :=
  C * (ε + g.err) * exp (-s / (C * (ε + g.err))) + ε

structure Verdict (M : Model D) (B : CT D D)
    (gates : Fin 6 → Gate D) (C κ H ε : ℝ) : Prop where
  upper (g : Gate D) (hg : g = Gate.swap D ∨ g ∈ Set.range gates)
      (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4 * H) :
    M.v (probe B g s) - M.v (B.reps g.k) ≤ tail C ε g s
  lower :
    let G : CT (D * D) D := probe B (Gate.swap D) H
    κ ≤ M.d G (G.reix (Equiv.prodComm D D) (Equiv.refl D)) ^ 2

class ContactAPI : Prop where
  exists_packet :
    ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧
      ∀ᶠ H : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ N : ℕ, ∀ D : Slot, N ≤ Fintype.card D →
        ∀ gates : Fin 6 → Gate D,
          ∃ (A : Slot) (P : CT A D) (B : CT D D) (h : ℝ), 0 < h ∧
            ∀ (M : Model D) (p : Price Site (.cold ℚ)) (t : Plane),
              ‖t‖ = h → ContactAt M p t P → Verdict M B gates C κ H ε

end OAI.NumberTheory.BSD.C02.Contact
