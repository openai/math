module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Dual cuts

Each ambient here is a neutral; its cuts are generic cuts of the neutral
in reverse order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

structure Glass (A : Arith) where
  obj : A.C
  [neutral : Neutral obj]
attribute [instance] Glass.neutral

variable {A : Arith} {U : Glass A}

def Cut (U : Glass A) := (H.Cut U.obj)ᵒᵈ

instance : CompleteLattice (Cut U) := inferInstanceAs (CompleteLattice (_ᵒᵈ))
instance : MetricSpace (Cut U) := inferInstanceAs (MetricSpace (_ᵒᵈ))
instance : CompleteSpace (Cut U) := inferInstanceAs (CompleteSpace (_ᵒᵈ))
instance : LengthLattice (Cut U) := inferInstanceAs (LengthLattice ((H.Cut U.obj)ᵒᵈ))

def pr (x : Cut U) : H.Cut U.obj := x
def du (U : Glass A) (x : H.Cut U.obj) : Cut U := x

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L] {x y z : L}

theorem size_mod (x y : L) : size (x ⊔ y) + size (x ⊓ y) = size x + size y :=
  (add_comm ..).trans (size_inf_add_size_sup ..)

theorem size_sup_le (x y : L) : size (x ⊔ y) ≤ size x + size y :=
  (size_mod x y).le.trans' (le_add_of_nonneg_right (size_nonneg _))

theorem dirDist_of_le (h : x ≤ y) : dirDist x y = 0 := by
  rw [dirDist, inf_of_le_left h, sub_self]

theorem dirDist_of_ge (h : y ≤ x) : dirDist x y = size x - size y := by
  rw [dirDist, inf_of_le_right h]

@[simp] theorem dirDist_nonpos : dirDist x y ≤ 0 ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => (dirDist_of_le h).le⟩
  have : x ⊓ y = x := eq_of_le_of_size_le inf_le_left (sub_nonpos.mp h)
  exact inf_eq_left.mp this

@[simp] theorem dirDist_self (x : L) : dirDist x x = 0 := dirDist_of_le le_rfl

@[simp] theorem dirDist_bot (x : L) : dirDist x ⊥ = size x := by simp [dirDist]

@[simp] theorem bot_dirDist (x : L) : dirDist ⊥ x = 0 := dirDist_of_le bot_le

@[simp] theorem dirDist_top (x : L) : dirDist x ⊤ = 0 := dirDist_of_le le_top

theorem size_le_add_dirDist (x y : L) : size x ≤ size y + dirDist x y :=
  sub_le_iff_le_add'.mp (size_sub_le_dirDist x y)

theorem dirDist_mono_left (h : x ≤ y) (z : L) : dirDist x z ≤ dirDist y z := by
  rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub]
  exact sub_le_sub_right (size_mono (sup_le_sup_right h z)) _

theorem dirDist_anti_right (x : L) (h : y ≤ z) : dirDist x z ≤ dirDist x y :=
  sub_le_sub_left (size_mono (inf_le_inf le_rfl h)) _

theorem dirDist_sup_of_le (x : L) (h : y ≤ z) : dirDist (x ⊔ y) z = dirDist x z := by
  rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, sup_assoc, sup_of_le_right h]

theorem dirDist_inf_of_le (h : x ≤ z) (y : L) : dirDist x (y ⊓ z) = dirDist x y := by
  rw [dirDist, dirDist, inf_comm y, ← inf_assoc, inf_of_le_left h]

@[simp] theorem sup_dirDist_right (x y : L) : dirDist (x ⊔ y) y = dirDist x y := dirDist_sup_of_le _ le_rfl

@[simp] theorem sup_dirDist_left (x y : L) : dirDist (x ⊔ y) x = dirDist y x := by
  rw [sup_comm, sup_dirDist_right]

@[simp] theorem dirDist_inf_self_right (x y : L) : dirDist y (x ⊓ y) = dirDist y x := dirDist_inf_of_le le_rfl _

@[simp] theorem dirDist_inf_self_left (x y : L) : dirDist x (x ⊓ y) = dirDist x y := by
  rw [inf_comm, dirDist_inf_self_right]

theorem dirDist_chain_left (h : x ≤ y) (z : L) :
    dirDist y z = dirDist y (x ⊔ z) + dirDist x z := by
  simp only [dirDist_eq_size_sup_sub, ← sup_assoc, sup_of_le_left h]
  rw [sub_add_sub_cancel]

theorem dirDist_chain_right (x : L) (h : y ≤ z) :
    dirDist x y = dirDist x z + dirDist (x ⊓ z) y := by
  simp only [dirDist, inf_assoc, inf_of_le_right h]
  rw [sub_add_sub_cancel]

theorem dirDist_sup (x z y w : L) :
    dirDist (x ⊔ z) (y ⊔ w) ≤ dirDist x y + dirDist z w :=
  (dirDist_triangle _ (y ⊔ z) _).trans (add_le_add (dirDist_sup_right_le ..) (dirDist_sup_left_le ..))

theorem dirDist_inf (x z y w : L) :
    dirDist (x ⊓ z) (y ⊓ w) ≤ dirDist x y + dirDist z w :=
  (dirDist_triangle _ (y ⊓ z) _).trans (add_le_add (dirDist_inf_right_le ..) (dirDist_inf_left_le ..))

theorem dirDist_sup_le (x y z : L) : dirDist (x ⊔ y) z ≤ dirDist x z + dirDist y z := by
  simpa only [sup_idem] using dirDist_sup x y z z

theorem dirDist_inf_le (x y z : L) : dirDist x (y ⊓ z) ≤ dirDist x y + dirDist x z := by
  simpa only [inf_idem] using dirDist_inf x x y z

theorem dirDist_mod (x y a b : L) :
    dirDist (x ⊔ y) (a ⊔ b) + dirDist (x ⊓ y) (a ⊓ b) ≤ dirDist x a + dirDist y b := by
  have h : (x ⊓ y) ⊓ (a ⊓ b) = (x ⊓ a) ⊓ (y ⊓ b) := by ac_rfl
  have h' : (x ⊓ a) ⊔ (y ⊓ b) ≤ (x ⊔ y) ⊓ (a ⊔ b) :=
    sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
  unfold dirDist
  rw [h]
  linarith only [size_mod x y, size_mod (x ⊓ a) (y ⊓ b), size_mono h']

section Finset

variable {ι : Type*}

theorem dirDist_fin_sup (s : Finset ι) (f g : ι → L) :
    dirDist (s.sup f) (s.sup g) ≤ ∑ i ∈ s, dirDist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert h]
    exact (dirDist_sup ..).trans (add_le_add le_rfl ih)

theorem dirDist_fin_sup_le (s : Finset ι) (f : ι → L) (z : L) :
    dirDist (s.sup f) z ≤ ∑ i ∈ s, dirDist (f i) z :=
  (dirDist_anti_right _ (Finset.sup_le fun _ _ => le_rfl)).trans (dirDist_fin_sup ..)

theorem size_fin_sup (s : Finset ι) (f : ι → L) :
    size (s.sup f) ≤ ∑ i ∈ s, size (f i) := by
  simpa only [dirDist_bot] using dirDist_fin_sup_le s f ⊥

theorem dirDist_shrink_eq (s : Finset ι) (f g : ι → L) (z : L)
    (h : ∀ i ∈ s, g i ≤ f i)
    (he : (∑ i ∈ s, dirDist (f i) z) ≤ dirDist (s.sup f) z) :
    dirDist (s.sup g) z = ∑ i ∈ s, dirDist (g i) z := by
  refine le_antisymm (dirDist_fin_sup_le ..) ?_
  have hsum : ∑ i ∈ s, dirDist (f i) z =
      (∑ i ∈ s, dirDist (f i) (g i ⊔ z)) + (∑ i ∈ s, dirDist (g i) z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => dirDist_chain_left (h i hi) _
  have hs : s.sup g ≤ s.sup f := Finset.sup_mono_fun h
  have hd : dirDist (s.sup f) (s.sup g ⊔ z) ≤ ∑ i ∈ s, dirDist (f i) (g i ⊔ z) :=
    (dirDist_anti_right _ (Finset.sup_le fun _ hi =>
      sup_le_sup_right (Finset.le_sup (f := g) hi) _)).trans (dirDist_fin_sup ..)
  linarith only [hsum,he,hd,dirDist_chain_left hs z]

theorem size_shrink_eq (s : Finset ι) (f g : ι → L)
    (h : ∀ i ∈ s, g i ≤ f i)
    (he : (∑ i ∈ s, size (f i)) ≤ size (s.sup f)) :
    size (s.sup g) = ∑ i ∈ s, size (g i) := by
  simpa only [dirDist_bot] using dirDist_shrink_eq s f g ⊥ h (by simpa only [dirDist_bot])

end Finset
end

def dim (U : Glass A) := size (⊤ : Cut U)

def cod (x : Cut U) := dim U - size x

theorem size_pr (x : Cut U) : size x = mass U.obj - size (pr x) := by
  exact (size_toDual (pr x)).trans (congrArg (· - _) (size_top _))

theorem dim_mass (U : Glass A) : dim U = mass U.obj := by
  rw [dim,size_pr]
  rw [show pr ⊤ = (⊥ : H.Cut U.obj) from rfl]
  simp

theorem cod_pr (x : Cut U) : cod x = size (pr x) := by
  rw [cod,dim_mass,size_pr,sub_sub_cancel]

theorem dirDist_pr (x y : Cut U) : dirDist x y = dirDist (pr y) (pr x) :=
  dirDist_toDual (pr x) (pr y)

theorem dim_nonneg (U : Glass A) : 0 ≤ dim U := size_nonneg _

theorem size_le (x : Cut U) : size x ≤ dim U := size_mono le_top

@[simp] theorem size_cut_top : size (⊤ : Cut U) = dim U := rfl

theorem size_add_cod (x : Cut U) : size x + cod x = dim U := add_sub_cancel ..

@[simp] theorem cod_bot : cod (⊥ : Cut U) = dim U := by simp [cod]

@[simp] theorem cod_top : cod (⊤ : Cut U) = 0 := by simp [cod]

@[simp] theorem top_dirDist (x : Cut U) : dirDist ⊤ x = cod x := dirDist_of_ge le_top

theorem cod_nonneg (x : Cut U) : 0 ≤ cod x := sub_nonneg.mpr (size_le x)

theorem cod_le (x : Cut U) : cod x ≤ dim U := sub_le_self _ (size_nonneg _)

variable {x y : Cut U}

theorem cod_anti (h : x ≤ y) : cod y ≤ cod x := sub_le_sub_left (size_mono h) _

@[simp] theorem cod_eq_zero : cod x = 0 ↔ x = ⊤ := by
  rw [← top_dirDist, dirDist_eq_zero, top_le_iff]

@[simp] theorem cod_eq_dim : cod x = dim U ↔ x = ⊥ := by
  rw [cod, sub_eq_self, size_eq_zero]

theorem cod_eq_of_le (h : x ≤ y) (g : cod x ≤ cod y) : x = y :=
  eq_of_le_of_size_le h (sub_le_sub_iff_left _ |>.mp g)

theorem dirDist_cod (x y : Cut U) : dirDist x y = cod y - cod (x ⊔ y) := by
  rw [dirDist_eq_size_sup_sub, cod, cod, sub_sub_sub_cancel_left]

theorem dirDist_cod' (x y : Cut U) : dirDist x y = cod (x ⊓ y) - cod x := by
  rw [dirDist, cod, cod, sub_sub_sub_cancel_left]


def Ratl (x : Cut U) := Rational (pr x)

def cost (x : Cut U) := -cutDeg (pr x)

lemma Ratl.primal (hx : Ratl x) : Rational (pr x) := hx

lemma Ratl.inf (hx : Ratl x) (hy : Ratl y) : Ratl (x ⊓ y) :=
  hx.primal.sup hy

lemma Ratl.sup (hx : Ratl x) (hy : Ratl y) : Ratl (x ⊔ y) :=
  hx.primal.inf hy

lemma cost_nonneg (x : Cut U) : 0 ≤ cost x :=
  neg_nonneg.mpr (cutDeg_nonpos _)

lemma Ratl.nonneg (_ : Ratl x) : 0 ≤ cost x := cost_nonneg _

theorem cost_submod (hx : Ratl x) (hy : Ratl y) :
    cost (x ⊔ y) + cost (x ⊓ y) ≤ cost x + cost y := by
  unfold cost
  rw [← neg_add, ← neg_add, neg_le_neg_iff]
  exact (hx.primal.supermodular hy).trans_eq (add_comm ..)

theorem cost_sup_le (hx : Ratl x) (hy : Ratl y) : cost (x ⊔ y) ≤ cost x + cost y :=
  (le_add_of_nonneg_right (hx.inf hy).nonneg).trans (cost_submod hx hy)

theorem cost_inf_le (hx : Ratl x) (hy : Ratl y) : cost (x ⊓ y) ≤ cost x + cost y :=
  (le_add_of_nonneg_left (hx.sup hy).nonneg).trans (cost_submod hx hy)

structure Free (x : Cut U) : Prop where
  rat : Ratl x
  cost_zero : cost x = 0

theorem free_pr : Free x ↔ Clear (pr x) :=
  ⟨fun h => ⟨h.rat, neg_eq_zero.mp h.cost_zero⟩,
    fun h => ⟨h.rational, neg_eq_zero.mpr h.cutDeg_zero⟩⟩

@[simp] lemma free_bot : Free (⊥ : Cut U) := free_pr.mpr (clear_top _)
@[simp] lemma free_top : Free (⊤ : Cut U) := free_pr.mpr (clear_bot _)
@[simp] lemma rat_bot : Ratl (⊥ : Cut U) := free_bot.rat
@[simp] lemma rat_top : Ratl (⊤ : Cut U) := free_top.rat
@[simp] lemma cost_bot : cost (⊥ : Cut U) = 0 := free_bot.cost_zero
@[simp] lemma cost_top : cost (⊤ : Cut U) = 0 := free_top.cost_zero

lemma cost_closed (r : ℝ) : IsClosed {x : Cut U | Ratl x ∧ cost x ≤ r} := by
  change IsClosed {x : H.Cut U.obj | Rational x ∧ -cutDeg x ≤ r}
  simpa only [neg_le] using isClosed_cutDeg U.obj (-r)

namespace Free

theorem sup_cost (hx : Free x) (hy : Ratl y) : cost (x ⊔ y) ≤ cost y := by
  simpa only [hx.cost_zero, zero_add] using cost_sup_le hx.rat hy

theorem inf_cost (hx : Free x) (hy : Ratl y) : cost (x ⊓ y) ≤ cost y := by
  simpa only [hx.cost_zero, zero_add] using cost_inf_le hx.rat hy

theorem sup (hx : Free x) (hy : Free y) : Free (x ⊔ y) :=
  ⟨hx.rat.sup hy.rat, le_antisymm ((hx.sup_cost hy.rat).trans hy.cost_zero.le)
    (hx.rat.sup hy.rat).nonneg⟩

theorem inf (hx : Free x) (hy : Free y) : Free (x ⊓ y) :=
  ⟨hx.rat.inf hy.rat, le_antisymm ((hx.inf_cost hy.rat).trans hy.cost_zero.le)
    (hx.rat.inf hy.rat).nonneg⟩

end Free

theorem cost_closed_epigraph : IsClosed {p : Cut U × ℝ | Ratl p.1 ∧ cost p.1 ≤ p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, p.2 < r ∧ p.1 ∉ {x | Ratl x ∧ cost x ≤ r} := by
    by_cases hx : Ratl p.1
    · have h : p.2 < cost p.1 := lt_of_not_ge fun h => hp ⟨hx,h⟩
      obtain ⟨r,hr,hr'⟩ := exists_between h
      exact ⟨r,hr,fun h => hr'.not_ge h.2⟩
    · exact ⟨_, lt_add_one _, fun h => hx h.1⟩
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hr),
    continuous_fst.continuousAt.eventually ((cost_closed _).isOpen_compl.mem_nhds hr')]
    with q h h'
  exact fun k => h' ⟨k.1, k.2.trans h.le⟩

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
