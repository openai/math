module

public import OAI.Geometry.Langlands.EF.Shrink.Views
public import OAI.Geometry.Langlands.EF.Shrink.Shape.Instance
public import OAI.Geometry.Langlands.EF.Shrink.Net
public import OAI.Geometry.Langlands.EF.Precision

/-!
# One-step Fusion identity with algebraic and locality guarantees

All contractions are integer networks directed with old rotation `oldRot`
and new rotation `rot`; so an incoming slot reads the outgoing slot obtained
by the inverse permutation. Alongside wirings, sites may carry *pins* of
any common type `P`; local tables may depend on the pin at that site.
New sites' pins are a vector indexed by `PinSlot` (see `Views`), allowing
them to carry pins of all old sites sending there.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

open scoped Classical

variable {d k d' s : ℕ} (S : Shape d k d' s)

namespace Shape

variable {G H : Base d k} {r : S.Rules} {P : Type}
variable {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ}

/-- Digit choices, up to cap `D`. -/
abbrev Indices (G : Base d k) (D : ℕ) := S.New G → Fin (D + 1)

variable {D : ℕ}

def digitSum (i : S.Indices G D) : ℕ := ∑ o, (i o).val

/-- Which record and digit tuples are used at precision `B` and input shift `j`. -/
def Accept (B : ℕ) (j : ℤ) (q : S.Recs r x) (i : S.Indices G D) : Prop :=
  |j| ≤ 2 * (B : ℤ) ∧ S.p q ≤ 3 * B ∧ S.n q ≤ 8 * B ∧ S.digitSum i ≤ B

/-- Output shift. -/
def nextShift (j : ℤ) (q : S.Recs r x) (i : S.Indices G D) : ℤ :=
  j + S.p q - S.n q + S.digitSum i

theorem nextShift_bound {B : ℕ} {j : ℤ} {q : S.Recs r x} {i : S.Indices G D}
    (h : S.Accept B j q i) :
    |S.nextShift j q i| ≤ 10 * (B : ℤ) := by
  rw [Accept, abs_le] at h
  rw [abs_le, nextShift]
  omega

def WidthAgree (x : G.OldArc → ℕ) (x' : H.OldArc → ℕ)
    (v : G.V) (v' : H.V) : Prop :=
  ∀ k a, x ((v, k), a) = x' ((v', k), a)

/-- Agreement of the extra inputs rooted at the two vertices. -/
structure FuseAgree (T : G.Old → P → Table d) (q : S.Recs r x)
    (T' : H.Old → P → Table d) (q' : S.Recs r x')
    (v : G.V) (v' : H.V) : Prop where
  width : WidthAgree x x' v v'
  table (c) : T (v, c) = T' (v', c)
  record (t) (t') :
    S.pat.events.root t = v → S.pat.events.root t' = v' →
    S.pat.events.key t = S.pat.events.key t' →
    (q t).val = (q' t').val

/-- Event key together with demand widths. -/
def demandSpec (x : G.OldArc → ℕ) (t : S.pat.events.Obj G) :
    Σ k, ((S.pat.tile k).Dem → ℕ) :=
  ⟨S.pat.events.key t, S.demand x t⟩

end Shape

/-- The fused tables are given for any base, inputs, placement and digit.
Their local determination and ternary property are unconditional. -/
structure Fusion where
  radius : ℕ
  /-- Multiplier for the digit cap. -/
  cap : ℕ
  table {G : Base d k} {P : Type} {r : S.Rules} {x : G.OldArc → ℕ}
    (T : G.Old → P → Table d) (q : S.Recs r x) (b : Bool) (o : S.New G)
    (digit : ℕ) : (S.PinSlot → P) → Table d'

  ternary {G : Base d k} {P : Type} {r : S.Rules} {x : G.OldArc → ℕ}
    (T : G.Old → P → Table d) (q : S.Recs r x) (b o i pins out inp) :
    |table T q b o i pins out inp| ≤ 1

  /-- Event demand is determined by a local view of widths. -/
  demand {G H : Base d k} {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ}
    {t : S.pat.events.Obj G} {t' : S.pat.events.Obj H}
    (h : S.pat.events.Near radius (Shape.WidthAgree x x') t t') :
    S.demandSpec x t = S.demandSpec x' t'

  /-- Output table (as a function of digit and pins) and widths are
  determined by the local view of all inputs. -/
  locality {G H : Base d k} {P : Type} {r : S.Rules} {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ}
    {T : G.Old → P → Table d} {T' : H.Old → P → Table d}
    {q : S.Recs r x} {q' : S.Recs r x'} {o : S.New G} {o' : S.New H} (b : Bool)
    (h : S.out.Near radius (S.FuseAgree T q T' q') o o') :
    table T q b o = table T' q' b o' ∧
    ∀ a, S.outWidth q b (o, a) = S.outWidth q' b (o', a)

  /-- The main identity: old network to sum of new ones.

  * The caps on widths and total volume below are prior to any acceptance
    test. Likewise the bound on the number of records.
  * Choice of placement may depend on the record tuple (not digit choices).
  * Pins must agree along assignment.
  * The input exponent itself is arbitrary. -/
  algebra {G : Base d k} {P : Type} {r : S.Rules} {x : G.OldArc → ℕ}
    {T : G.Old → P → Table d} {B D M Cr Br : ℕ}
    (hr : S.RulesOK r Cr Br)
    (hT : ∀ v pins out inp, |T v pins out inp| ≤ 1)
    (hx : ∀ a, x a ≤ M)
    (hy : ∀ (q : S.Recs r x) u, S.y q u ≤ M)
    (hvol : ∀ q : S.Recs r x, (s + 1) * (∑ a, x a) + S.width q ≤ B)
    (hc : Fintype.card (S.Recs r x) ≤ 2 ^ B)
    (hD : cap * M ≤ D)
    (b : S.Recs r x → Bool)
    (pins : G.Old → P)
    (pins' : Bool → S.New G → S.PinSlot → P)
    (hp : ∀ c v, pins' c (S.send c G v) (S.pinSlot c G v) = pins v)
    (j : ℤ) :
    Noise B (2 ^ j * (contract G.oldRot.symm x (fun v => T v (pins v)) : ℚ) -
      ∑ q : S.Recs r x, ∑ i : S.Indices G D,
        if S.Accept B j q i then
          2 ^ S.nextShift j q i *
            (contract (S.rot (b q) G).symm (S.outWidth q (b q))
              (fun o => table T q (b q) o (i o) (pins' (b q) o)) : ℚ)
        else 0)

def FusionAPI : Prop :=
  ∀ {d k d' s : ℕ} (S : Shape d k d' s), Nonempty (Fusion S)

end OAI.Geometry.Langlands.EF.Shrink
