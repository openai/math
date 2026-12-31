module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Cash

/-!
# Gears

Here is the basic tie we use between masks and arch movement: patching an edge
operator from its predicted behavior in detectable marked slots.

After marking both endpoints with laced buoys, it should agree with a mask; namely,
evaluate the coefficient on each pair of tags. We need this only when at least one of
the three cuts (the two marks and the seam) is redundant in the slot. We give the
condition for such charts in geometric terms `Duo.Charts`.

When a Fleet implements all Letters this way we say that the mask guides the Fleet.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale

open Filter Fabric

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]

namespace Duo

variable (p : Duo I K) (E : HS I K)

/-- One redundancy among the marks and edge cut. We give both orientations of the
grip condition for obvious symmetry. -/
inductive Charts : Prop where
  | forward : HEligible (seam p.x p.y E) p.A p.B → Charts
  | backward : HEligible (seam p.x p.y E) p.B p.A → Charts
  | grip : HGrip E p.a.pole p.b.pole → Charts
  | reverse : HGrip (turn E) p.b.pole p.a.pole → Charts

variable {p E}

theorem Charts.swap (h : p.Charts E) : p.swap.Charts (turn E) := by
  have e : seam p.swap.x p.swap.y (turn E) = (seam p.x p.y E : HD I K) :=
    seam_turn ..
  cases h with
  | forward h => exact .backward (by rw [e]; exact h)
  | backward h => exact .forward (by rw [e]; exact h)
  | grip h => exact .reverse (by rw [turn_turn]; exact h)
  | reverse h => exact .grip h

variable (p) in
/-- Array labels the chart according to the coefficient.
Only the values eventually matter. -/
def Labels (f : Hue I K) (z : Aqp p.cells) : Prop :=
  ∀ᶠ n in uf.f, ∀ j, z.val n j = f n j.1 (p.ζ j)

variable (p)
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

/-- Floating charts are labelable by any hue with cash. -/
theorem tx_budgeted (a : p.a.Floats) : Budgeted (I := p.cells) (fun _ => p.tx) :=
  a.tags p.u (J := p.cells) (fun _ j => j.1) (fun _ j => j.2.1)

theorem ty_budgeted (b : p.b.Floats) : Budgeted (I := p.cells) (fun _ => p.ty) :=
  b.tags p.u (J := p.cells) (fun _ j => j.1) (fun _ j => j.2.2)

theorem ζ_budgeted (a : p.a.Floats) (b : p.b.Floats) : Budgeted (I := p.cells) (fun _ => p.ζ) := by
  have h := (p.tx_budgeted a).div (p.ty_budgeted b)
  simp only [div_eq_mul_inv] at h
  exact h

def cashArray {f : Hue I K} (h : Cash f) (a : p.a.Floats) (b : p.b.Floats) : Aqp p.cells :=
  ⟨_, rowQP_iff.mp (h (J := p.cells) (fun _ j => j.1) (p.ζ_budgeted a b))⟩

theorem labels_cashArray {f : Hue I K} (h : Cash f) (a : p.a.Floats) (b : p.b.Floats) :
    p.Labels f (p.cashArray h a b) :=
  Eventually.of_forall fun _ _ => rfl

def singleArray (a : Buoy I K) (u : Mesh K) {f : Hue I K}
    (h : Cash f) (ha : a.Floats) : Aqp (single a u) :=
  ⟨fun n j => f n j.1 (label a u j),
    rowQP_iff.mp (h (J := single a u) (fun _ j => j.1)
      (ha.tags u (J := single a u) (fun _ j => j.1) (fun _ j => j.2)))⟩

end Duo

variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

namespace Mask

variable (m : Mask F)

/-- `o` realizes `f` at an edge. The mesh is refined first; then this
is a condition for any buoys at the endpoints (not necessarily floating)
for which the labels belong to `Aqp`. -/
structure Gear (f : Hue I K) (x y : ℕ) (E : HS I K)
    {r} (o : F.Op F {seam x y E} r) : Prop where
  fee : 0 ≤ r
  eval : ∀ᶠ u : Mesh K in atTop, ∀ p : Duo I K,
    p.u = u → p.x = x → p.y = y → p.Charts E →
      ∀ z, p.Labels f z → ∀ ⦃L⦄ (i : {seam x y E} ⊆ L) (j : p.cuts ⊆ L),
        o.cut i = ((m.map p z).cut j).pay fee

theorem Gear.pay {m : Mask F} {f : Hue I K} {x y E r s} {o : F.Op F {seam x y E} r}
    (h : m.Gear f x y E o) (k : r ≤ s) : m.Gear f x y E (o.pay k) := by
  refine ⟨h.fee.trans k,h.eval.mono ?_⟩
  intro u hu p hp hx hy chart z hz L i j
  refine (Op.restrict_pay o k _).trans ?_
  change (o.cut i).pay k = _
  rw [hu p hp hx hy chart z hz i j, Op.pay_pay]

/-- Acknowledgment of every queried letter across the service range. -/
def Guides (l : LieQuotient K) (S : Finset (Place ℚ)) (g : Fleet F) : Prop :=
  ∀ ⦃α x y E r⦄, Letter l α → Envoy S x y E r →
    m.Gear (fun _ _ => α) x y E (g.move α x y E r)

/-- Determinacy on this same range. -/
def Deterministic (l : LieQuotient K) (S : Finset (Place ℚ)) : Prop :=
  ∀ ⦃α x y E r⦄, Letter l α → Envoy S x y E r →
    ∀ ⦃o o' : F.Op F {seam x y E} r⦄, m.Gear (fun _ _ => α) x y E o →
      m.Gear (fun _ _ => α) x y E o' → o = o'

end Mask


/-- Mixing compatibility, for labelings that are common across the batch. -/
def Mask.Stirs {B : Batch} {G : Fabric R (HD B K)} (m : Mask G) (s : G.Spin) : Prop :=
  ∀ (α : TimeGroup K → ℝ) (p : Duo B K), p.a.Flat → p.b.Flat →
    ∀ z, p.Labels (fun _ _ => α) z → ∀ f, (m.map p z).Stirs s s f

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
