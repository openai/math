module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Backs.Together
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Leg

/-!
# Legs from the horizontal comparison

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric Scale CX CX.Stream

variable {I : Batch}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : Panel K} {e : Seam K}
  {R : Type} [Ring R] {F : Fabric R (HD I K)} {b : Dust F}
  {x y : ℕ} {S : Finset (Place ℚ)}

theorem one_pico_depth {m : ℕ} (hm : 0 < m) :
    (1 : HB I) ≪ₚ HB.natScale ^ m :=
  HB.one_pico_natScale.mono_right
    (by simpa using pow_le_pow_right₀ (HB.natScale_ge_one (I := I)) (show 1 ≤ m from hm))

variable [PaletteAPI K] [ForestTheorem] {aux : Place ℚ → Place ℚ}
  {J : Type} [Fintype J]

theorem Backs.to_leg (U : Backs p b)
    (xy : x ≠ y) (bx : p.b x = 1) (by' : p.b y = 1) (he : Postcard e)
    (hS : S.Nonempty) (aside : ∀ v ∈ S, v ≠ aux v)
    {ok : b.Good (edge x y e)} {M : Roll b.X J}
    {nx : J → Needle b.X S aux x} {ny : J → Needle b.X S aux y}
    (fx : ∀ i, (nx i).Fits) (fy : ∀ i, (ny i).Fits)
    (defect : ∀ i, Defect ok (M.move x y (HS.const I e) (toll S x) i) (nx i) ny)
    {i j s : HB I} (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : 1 ≪ₚ s)
    {r a} {f : b.X.Op b.X (edge x y e) r}
    (rel : f.Relay a) (paid : a ≤ pike S y j) :
    Leg S M x y e (-pike S x s) f
      (fun k => (nx k).tail i) (fun k => (ny k).tail j) := by
  refine U.together xy bx by' (he.trial I p.P).familiar hS aside
    (pow_nonneg HB.natScale_nonneg 4) fx fy defect hi hj hs ?_
  refine ⟨rel.nonneg.trans paid, rel.cost.trans paid, ?_⟩
  change f.pay (rel.cost.trans paid) = (Op.id ..).pay (rel.nonneg.trans paid)
  rw [← Op.pay_pay f rel.cost paid, rel.pay, Op.pay_pay]


end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
