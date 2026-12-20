module
public import OAI.NumberTheory.BSD.RADCOM.C02.Continuation

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G Filter

variable {s : Scale} {P : Type} {ν : P → ℝ}

/-- Entropy construction, parametrized by admissibility conditions
on input and output stages. -/
def Builder (s : Scale) (ok final : Stage ν → Prop) : Prop :=
  ∀ ⦃T : Stage ν⦄, ok T → ∀ (a : Anchored s T),
    ∃ (S : Sys s ν) (U : Stage ν), final U ∧ S.FullEA ∧
      ∃ g : GaussianLift S U, g.Persistent ∧ Nonempty (Continuation a S)

/-- Convergence data carrying entropy points to centers in a limit stage.
Maps have arbitrary values on unbounded inputs. -/
structure Replay {ι : Type} (l : Filter ι) (S : ι → Sys s ν)
    {T : Stage ν} (a : Anchored s T) where
  gen {A : Reg s} : (∀ i, (S i).G A) → T.X (a.r A)
  loc (v) {A : Reg s} : (∀ i, (S i).L v A) → T.Y v (a.r A)
  gen_spec {A} {x : ∀ i, (S i).G A} {d : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = d) : Center (gen x) ∧ size (gen x) ^ 2 = d
  height {A} {x : ∀ i, (S i).G A} {d : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = d) {c : WithTop ℝ}
      (hc : ∀ᶠ i in l, (S i).h (x i) ≤ c) :
    T.h (gen x) ≤ c
  solar (v) {A} {x : ∀ i, (S i).G A} {d : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = d) (t : ℝ) :
    T.R v (dil t (gen x)) = loc v (fun i => (S i).R v (dil t (x i)))
  loc_center {v} {A} {x : ∀ i, (S i).L v A} {d : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = d) :
    Center (loc v x)
  loc_dist {v} {A} {x y : ∀ i, (S i).L v A} {dx dy d : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = dx)
      (hy : ∀ᶠ i in l, size (y i) ^ 2 = dy)
      (hd : ∀ᶠ i in l, dist (x i) (y i) ^ 2 = d) :
    dist (loc v x) (loc v y) ^ 2 = d
  loc_anchor {v} {A} {x : ∀ i, (S i).L v A} {t : ℝ} (ht : 0 ≤ t)
      (hx : ∀ᶠ i in l, x i = anchor t) : loc v x = a.loc v A t
  loc_act {v} {A B} (g : Gate A B) {x : ∀ i, (S i).L v A}
      {y : ∀ i, (S i).L v B} {dx : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = dx)
      (hy : ∀ᶠ i in l, y i = g.act (x i)) :
    loc v y = a.r.map g.up ▷ᵍ loc v x
  loc_tensor {v} {A B} {x : ∀ i, (S i).L v A} {y : ∀ i, (S i).L v B}
      {z : ∀ i, (S i).L v (A ×ₑ B)} {dx dy : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = dx)
      (hy : ∀ᶠ i in l, size (y i) ^ 2 = dy)
      (hz : ∀ᶠ i in l, z i = x i ⊗ₑ y i) :
    loc v z = a.r.zip A B ▷ᵍ (loc v x ⊗ᵍ loc v y)
  loc_emits {v} {A B} {x : ∀ i, (S i).L v A} {y : ∀ i, (S i).L v B} {dx dy : ℝ}
      (hx : ∀ᶠ i in l, size (x i) ^ 2 = dx)
      (hy : ∀ᶠ i in l, size (y i) ^ 2 = dy)
      {f : Value A B} (he : ∀ᶠ i in l, Emit (x i) f (y i)) :
    Emits a.r (loc v x) f (loc v y)

/-- Cycle: from a sequence of acceptable stages, hosting entropy systems,
to a single stage, again with assigned anchors.
We parameterize the acceptance condition on each input stage and
on the limit stage separately. -/
def Cycle (s : Scale) (ok : ℕ → Stage ν → Prop) (lim_ok : Stage ν → Prop) : Prop :=
  ∀ (S : ℕ → Sys s ν),
    (∀ i, ∃ T, ok i T ∧ ∃ g : GaussianLift (S i) T, g.Persistent) →
    ∃ T, lim_ok T ∧ ∃ a : Anchored s T, Nonempty (Replay atTop S a)

end OAI.NumberTheory.BSD.RADCOM.C02
