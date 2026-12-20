module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open TopologicalSpace

namespace Label

/-- The labels jointly satisfy the equation `L * M = N`. Use for measurable multiplication. -/
def IsProd {R G : Type*} [Ring R] [MetricSpace R] [Mul G] [MeasurableSpace G]
    (L M N : Label R G) : Prop :=
  ∃ J : Label R (G × G), J.fst = L ∧ J.snd = M ∧ J.map (fun x => x.1 * x.2) = N

/-- Label of inverses. Use for measurable inversion. -/
def inv {R G : Type*} [Ring R] [MetricSpace R] [Inv G] [MeasurableSpace G]
    (L : Label R G) : Label R G := L.map (fun x => x⁻¹)

section
variable {R G : Type*} [Ring R] [MetricSpace R] [MeasurableSpace G]
variable {L M N : Label R G}

theorem IsProd.commutes [Mul G] (h : IsProd L M N) : L.Commutes M := by
  obtain ⟨J, rfl, rfl, _⟩ := h
  exact J.commutes_fst_snd

theorem IsProd.commutes_left [Mul G] (h : IsProd L M N) : L.Commutes N := by
  obtain ⟨J, rfl, -, rfl⟩ := h
  exact J.commutes_map _ _

theorem IsProd.commutes_right [Mul G] (h : IsProd L M N) : M.Commutes N := by
  obtain ⟨J, -, rfl, rfl⟩ := h
  exact J.commutes_map _ _

theorem isProd_map [Mul G] [MeasurableMul₂ G] {α : Type*} [MeasurableSpace α]
    (J : Label R α) {f g k : α → G} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, f x * g x = k x) :
    IsProd (J.map f) (J.map g) (J.map k) :=
  ⟨J.map (fun x => (f x, g x)),
   J.map_map measurable_fst (hf.prodMk hg),
   J.map_map measurable_snd (hf.prodMk hg),
   (J.map_map measurable_mul (hf.prodMk hg)).trans (congrArg J.map (funext h))⟩

theorem IsProd.map [Mul G] [MeasurableMul₂ G] {H : Type*} [MeasurableSpace H]
    [Mul H] [MeasurableMul₂ H] (h : IsProd L M N)
    {f g k : G → H} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (he : ∀ x y, f x * g y = k (x * y)) :
    IsProd (L.map f) (M.map g) (N.map k) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  rw [fst, snd, map_map _ hf measurable_fst, map_map _ hg measurable_snd,
    map_map _ hk measurable_mul]
  exact J.isProd_map (hf.comp measurable_fst) (hg.comp measurable_snd) (fun _ => he _ _)

theorem event_inv [Inv G] [MeasurableInv G] (L : Label R G) {s : Set G} (hs : MeasurableSet s) :
    L.inv.event s = L.event ((·⁻¹) ⁻¹' s) :=
  L.event_map measurable_inv hs

@[simp]
theorem inv_inv_label [InvolutiveInv G] [MeasurableInv G] (L : Label R G) : L.inv.inv = L := by
  unfold inv
  rw [map_map _ measurable_inv measurable_inv, Function.Involutive.comp_self inv_involutive, map_id]

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

/-- From `L * M = N`, deduce `L⁻¹ * N = M`. -/
theorem IsProd.inv_left (h : IsProd L M N) : IsProd L.inv N M := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  rw [inv, fst, map_map _ measurable_inv measurable_fst]
  exact J.isProd_map (measurable_inv.comp measurable_fst) measurable_mul
    (fun x => inv_mul_cancel_left _ _)

/-- From `L * M = N`, deduce `N * M⁻¹ = L`. -/
theorem IsProd.inv_right (h : IsProd L M N) : IsProd N M.inv L := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  rw [inv, snd, map_map _ measurable_inv measurable_snd]
  exact J.isProd_map measurable_mul (measurable_inv.comp measurable_snd)
    (fun x => mul_inv_cancel_right _ _)

theorem IsProd.inv_all (h : IsProd L M N) : IsProd M.inv L.inv N.inv :=
  h.inv_left.inv_right.inv_left

theorem isProd_inv_left_iff : IsProd L.inv M N ↔ IsProd L N M :=
  ⟨fun h => by simpa only [inv_inv_label] using h.inv_left, IsProd.inv_left⟩

theorem isProd_inv_right_iff : IsProd L M.inv N ↔ IsProd N M L :=
  ⟨fun h => by simpa only [inv_inv_label] using h.inv_right, IsProd.inv_right⟩

end

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob}
variable {G : Type*} [MeasurableSpace G]

/-- Insert a spectator by tensoring between factors. -/
def insertFactor [Nonempty G] (N : Label (X * Z).End G) (Y : C.Ob) :
    Label (X * Y * Z).End G :=
  (N.tensorRight Y).push _ (X.id * Z.swap Y)

variable [Group G]

/-- The directed edge labels satisfy the cocycle equation `L₁₂ * M₂₃ = N₁₃`. -/
def Triangle (L : Label (X * Y).End G) (M : Label (Y * Z).End G)
    (N : Label (X * Z).End G) : Prop :=
  IsProd (L.tensorRight Z) ((M.tensorLeft X).rehost _) (N.insertFactor Y)

/-- Cocycle condition. -/
def IsCocycle (L : Label (X * X).End G) : Prop :=
  L.Triangle L L

/-- `U` witnesses splitting of `L`: `U₁ * L₁₂ = U₂`. -/
def Splits (L : Label (X * X).End G) (U : Label X.End G) : Prop :=
  IsProd (U.tensorRight X) L (U.tensorLeft X)

theorem splits_iff [MeasurableMul₂ G] [MeasurableInv G]
    (L : Label (X * X).End G) (U : Label X.End G) :
    L.Splits U ↔ IsProd (U.tensorRight X).inv (U.tensorLeft X) L :=
  isProd_inv_left_iff.symm

end Label

/-- Splitting and quantitative descent on a rank category with tensor. -/
class Splitting (C : Sheet) [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] : Prop where
  splits {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] {X : C.Ob}
    (h : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U : Label X.End G, L.Splits U
  descent {X A : C.Ob} {u : C.Cut} (hu : u ≤ (X * A).full) :
    ∃ v : C.Cut, v ≤ X.full ∧
      dist u (v * A.full) * A.rk ≤
        dist (u * A.full) ((X.id * A.swap A).map (u * A.full))

end OAI.NumberTheory.BSD.RADCOM
