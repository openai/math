module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
public import Mathlib.Topology.MetricSpace.Completion


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GapCompletion

open UniformSpace

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

section

local instance : Min (Completion X) := ⟨Completion.map₂ (· ⊓ ·)⟩

local instance : Max (Completion X) := ⟨Completion.map₂ (· ⊔ ·)⟩

local instance : ContinuousInf (Completion X) :=
  ⟨UniformContinuous.continuous (Completion.uniformContinuous_map₂ (· ⊓ ·))⟩

local instance : ContinuousSup (Completion X) :=
  ⟨UniformContinuous.continuous (Completion.uniformContinuous_map₂ (· ⊔ ·))⟩

lemma inf_coe (x y : X) : (x : Completion X) ⊓ ↑y = ↑(x ⊓ y) :=
  Completion.map₂_coe_coe _ _ _ LengthLattice.lip_inf.uniformContinuous

lemma sup_coe (x y : X) : (x : Completion X) ⊔ ↑y = ↑(x ⊔ y) :=
  Completion.map₂_coe_coe _ _ _ LengthLattice.lip_sup.uniformContinuous

scoped instance : Lattice (Completion X) := by
  apply Lattice.mk'
  · refine fun x y => Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    rw [sup_coe, sup_coe, sup_comm x]
  · refine fun x y z => Completion.induction_on₃ x y z
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y z
    simp only [sup_coe, sup_assoc]
  · refine fun x y => Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    rw [inf_coe, inf_coe, inf_comm x]
  · refine fun x y z => Completion.induction_on₃ x y z
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y z
    simp only [inf_coe, inf_assoc]
  · refine fun x y => Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    rw [inf_coe, sup_coe, sup_inf_self]
  · refine fun x y => Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    rw [sup_coe, inf_coe, inf_sup_self]

scoped instance : BoundedOrder (Completion X) where
  top := (↑(⊤ : X))
  bot := (↑(⊥ : X))
  le_top x := inf_eq_left.mp (by
    change x ⊓ ↑(⊤ : X) = _
    refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    rw [inf_coe, inf_top_eq])
  bot_le x := sup_eq_right.mp (by
    change ↑(⊥ : X) ⊔ x = _
    refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    rw [sup_coe, bot_sup_eq])

def vol : Completion X → ℝ := Completion.extension size

lemma vol_coe (x : X) : vol (x : Completion X) = size x :=
  Completion.extension_coe lipschitzWith_size.uniformContinuous x

@[local fun_prop]
lemma continuous_vol : Continuous (vol : Completion X → ℝ) :=
  Completion.uniformContinuous_extension.continuous

lemma dist_eq (x y : Completion X) :
    dist x y = vol (x ⊔ y) - vol (x ⊓ y) := by
  refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x y
  rw [sup_coe, inf_coe, vol_coe, vol_coe, Completion.dist_eq, LengthLattice.dist_eq]

scoped instance : LengthLattice (Completion X) where
  size := vol
  dist_eq := dist_eq
  isSize := {
    bot := (vol_coe _).trans size_bot
    strictMono := fun {x y} h => by
      have k := dist_pos.mpr h.ne
      rw [dist_eq, sup_eq_right.mpr h.le, inf_eq_left.mpr h.le] at k
      exact sub_pos.mp k
    modular := fun x y => by
      refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro x y
      rw [sup_coe, inf_coe, vol_coe, vol_coe, vol_coe, vol_coe]
      exact LengthLattice.isSize.modular x y
  }

scoped instance : CompleteLattice (Completion X) :=
  LengthLattice.completeLattice

end

lemma coe_inf (x y : X) : (↑(x ⊓ y) : Completion X) = ↑x ⊓ ↑y :=
  (inf_coe ..).symm

lemma coe_sup (x y : X) : (↑(x ⊔ y) : Completion X) = ↑x ⊔ ↑y :=
  (sup_coe ..).symm

lemma coe_top : (↑(⊤ : X) : Completion X) = ⊤ := rfl

lemma coe_bot : (↑(⊥ : X) : Completion X) = ⊥ := rfl

lemma size_coe (x : X) : size (x : Completion X) = size x := vol_coe x

lemma coe_le_coe {x y : X} : (x : Completion X) ≤ ↑y ↔ x ≤ y := by
  rw [← inf_eq_left, ← coe_inf, (Completion.coe_injective X).eq_iff, inf_eq_left]

attribute [scoped simp] coe_inf coe_sup coe_top coe_bot size_coe coe_le_coe

variable (X) in
def coeHom : BoundedLatticeHom X (Completion X) where
  toFun x := ↑x
  map_inf' := coe_inf
  map_sup' := coe_sup
  map_top' := rfl
  map_bot' := rfl

open Filter Topology

variable {I : Type*} {L : I → Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
  [∀ i, MetricSpace (L i)] [∀ i, LengthLattice (L i)]
  {l : Filter I}

/-- Approximation by uncompleted families. -/
def Approx (l : Filter I) (a : ∀ i, Completion (L i)) (x : ∀ i, L i) : Prop :=
  Tendsto (fun i => dist (a i) (x i)) l (𝓝 0)

variable {a b : ∀ i, Completion (L i)} {x y : ∀ i, L i}

section
omit [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, LengthLattice (L i)]

lemma approx_coe (l : Filter I) (x : ∀ i, L i) : Approx l (fun i => x i) x := by
  simp [Approx, tendsto_const_nhds]

lemma Approx.near (h : Approx l a x) (g : Approx l a y) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) := by
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => ?_) (by simpa using h.add g)
  rw [← Completion.dist_eq, dist_comm (a i) (x i)]
  exact dist_triangle ..

lemma exists_approx {ε : I → ℝ} (pos : ∀ i, 0 < ε i) (lim : Tendsto ε l (𝓝 0))
    (a : ∀ i, Completion (L i)) : ∃ x, Approx l a x := by
  choose x hx using fun i => Completion.denseRange_coe.exists_dist_lt (a i) (pos i)
  exact ⟨x, squeeze_zero (fun _ => dist_nonneg) (fun i => (hx i).le) lim⟩

end

lemma Approx.inf (h : Approx l a x) (g : Approx l b y) : Approx l (a ⊓ b) (x ⊓ y) := by
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => ?_) (by simpa using h.add g)
  rw [Pi.inf_apply, Pi.inf_apply, coe_inf]
  exact dist_inf_le_add ..

lemma Approx.sup (h : Approx l a x) (g : Approx l b y) : Approx l (a ⊔ b) (x ⊔ y) := by
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => ?_) (by simpa using h.add g)
  rw [Pi.sup_apply, Pi.sup_apply, coe_sup]
  exact dist_sup_le_add ..

lemma Approx.tendsto_size (h : Approx l a x) {r : ℝ}
    (hx : Tendsto (fun i => size (x i)) l (𝓝 r)) :
    Tendsto (fun i => size (a i)) l (𝓝 r) := by
  unfold Approx at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hx.sub h) (by simpa using hx.add h)
    (fun i => ?_) (fun i => ?_)
  · change size (x i) - _ ≤ _
    rw [sub_le_comm, ← size_coe, dist_comm]
    exact size_sub_le_dist ..
  · change _ ≤ size (x i) + _
    rw [← sub_le_iff_le_add', ← size_coe (x i)]
    exact size_sub_le_dist ..

lemma exists_lift [l.NeBot]
    {ε : I → ℝ} (pos : ∀ i, 0 < ε i) (lim : Tendsto ε l (𝓝 0))
    (f : BoundedLatticeHom (∀ i, L i) X)
    (hf : ∀ x, Tendsto (fun i => size (x i)) l (𝓝 (size (f x)))) :
    ∃ g : BoundedLatticeHom (∀ i, Completion (L i)) X,
      (∀ a x, Approx l a x → g a = f x) ∧
      ∀ a, Tendsto (fun i => size (a i)) l (𝓝 (size (g a))) := by
  have hd (x y : ∀ i, L i) : Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist (f x) (f y))) := by
    simp only [LengthLattice.dist_eq]
    erw [← map_sup f, ← map_inf f]
    exact (hf (x ⊔ y)).sub (hf (x ⊓ y))
  choose p hp using exists_approx (L := L) pos lim
  have k (a x) (h : Approx l a x) : f (p a) = f x :=
    dist_eq_zero.mp (tendsto_nhds_unique (hd _ _) ((hp a).near h))
  exact ⟨{
    toFun a := f (p a)
    map_inf' a b := (k _ _ ((hp a).inf (hp b))).trans (map_inf ..)
    map_sup' a b := (k _ _ ((hp a).sup (hp b))).trans (map_sup ..)
    map_top' := (k ⊤ ⊤ (approx_coe l ⊤)).trans (map_top f)
    map_bot' := (k ⊥ ⊥ (approx_coe l ⊥)).trans (map_bot f)
  }, k, fun a => (hp a).tendsto_size (hf _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GapCompletion
