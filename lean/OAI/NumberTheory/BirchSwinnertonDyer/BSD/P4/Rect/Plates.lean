module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open P3.Stars

/-- Displayed log-frequency slab. -/
@[ext]
structure Slab where
  lo : ℝ
  hi : ℝ


namespace Slab
variable {I J : Slab}

instance : PartialOrder Slab where
  le I J := I.lo ≤ J.lo ∧ J.hi ≤ I.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩
  le_antisymm _ _ h k := Slab.ext (le_antisymm h.1 k.1) (le_antisymm k.2 h.2)

theorem le_def : I ≤ J ↔ I.lo ≤ J.lo ∧ J.hi ≤ I.hi := Iff.rfl

instance : Lattice Slab where
  sup I J := ⟨max I.lo J.lo, min I.hi J.hi⟩
  le_sup_left _ _ := ⟨le_max_left .., min_le_left ..⟩
  le_sup_right _ _ := ⟨le_max_right .., min_le_right ..⟩
  sup_le _ _ _ h k := ⟨max_le h.1 k.1, le_min h.2 k.2⟩
  inf I J := ⟨min I.lo J.lo, max I.hi J.hi⟩
  inf_le_left _ _ := ⟨min_le_left .., le_max_left ..⟩
  inf_le_right _ _ := ⟨min_le_right .., le_max_right ..⟩
  le_inf _ _ _ h k := ⟨le_min h.1 k.1, max_le h.2 k.2⟩

variable (I J)

@[simp] theorem sup_lo : (I ⊔ J).lo = max I.lo J.lo := rfl
@[simp] theorem sup_hi : (I ⊔ J).hi = min I.hi J.hi := rfl
@[simp] theorem inf_lo : (I ⊓ J).lo = min I.lo J.lo := rfl
@[simp] theorem inf_hi : (I ⊓ J).hi = max I.hi J.hi := rfl

/-- The actual log frequencies in this slab. -/
def set := Set.Ico I.lo I.hi

theorem set_anti : Antitone set := fun _ _ h ↦ Set.Ico_subset_Ico h.1 h.2

@[simp] theorem sup_set : (I ⊔ J).set = I.set ∩ J.set := Set.Ico_inter_Ico.symm

@[simp] theorem set_eq_empty : I.set = ∅ ↔ I.hi ≤ I.lo := Set.Ico_eq_empty_iff.trans not_lt

def left (c : ℝ) : Slab := ⟨I.lo, min I.hi c⟩
def right (c : ℝ) : Slab := ⟨max I.lo c, I.hi⟩

@[simp] theorem left_lo (c) : (I.left c).lo = I.lo := rfl
@[simp] theorem left_hi (c) : (I.left c).hi = min I.hi c := rfl
@[simp] theorem right_lo (c) : (I.right c).lo = max I.lo c := rfl
@[simp] theorem right_hi (c) : (I.right c).hi = I.hi := rfl

theorem le_left (c) : I ≤ I.left c := ⟨le_rfl, min_le_left ..⟩
theorem le_right (c) : I ≤ I.right c := ⟨le_max_left .., le_rfl⟩

end Slab

@[ext]
structure Plate where
  face : Finset ℝ
  nonempty : face.Nonempty
  slab : ℝ → Slab

namespace Plate
variable {A B : Plate}

instance : Preorder Plate where
  le A B := A.face ⊆ B.face ∧ ∀ i ∈ A.face, A.slab i ≤ B.slab i
  le_refl _ := ⟨le_rfl, fun _ _ ↦ le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun i hi ↦ (h.2 i hi).trans (k.2 i (h.1 hi))⟩

theorem le_def : A ≤ B ↔ A.face ⊆ B.face ∧ ∀ i ∈ A.face, A.slab i ≤ B.slab i := Iff.rfl

variable (A)

def single (i : ℝ) (I : Slab) : Plate := ⟨{i}, by simp, fun _ ↦ I⟩
def set := {u : ℝ → ℝ | ∀ i ∈ A.face, u i ∈ (A.slab i).set}

def Live := ∀ i ∈ A.face, (A.slab i).lo < (A.slab i).hi
def Above (f : ℝ → ℝ) := ∀ i ∈ A.face, f i ≤ (A.slab i).lo
def Small (r : ℝ) := ∀ i ∈ A.face, (A.slab i).hi - (A.slab i).lo ≤ r

@[simp] theorem set_nonempty : A.set.Nonempty ↔ A.Live := by
  constructor
  · rintro ⟨u, hu⟩ i hi
    exact (hu i hi).1.trans_lt (hu i hi).2
  · intro h
    exact ⟨fun i ↦ (A.slab i).lo, fun i hi ↦ ⟨le_rfl, h i hi⟩⟩

theorem set_anti : Antitone set :=
  fun _ _ h _ hu i hi ↦ Slab.set_anti (h.2 i hi) (hu i (h.1 hi))

def replace (i : ℝ) (I : Slab) : Plate :=
  { A with slab := Function.update A.slab i I }

@[simp] theorem replace_face (i I) : (A.replace i I).face = A.face := rfl

@[simp] theorem replace_slab_same (i I) : (A.replace i I).slab i = I :=
  Function.update_self ..

theorem replace_slab_ne {i j} (h : j ≠ i) (I) :
    (A.replace i I).slab j = A.slab j :=
  Function.update_of_ne h ..

@[simp] theorem replace_self (i) : A.replace i (A.slab i) = A := by simp [replace]

@[simp] theorem replace_replace (i I J) :
    (A.replace i I).replace i J = A.replace i J := by simp [replace]

theorem le_replace {i I} (h : A.slab i ≤ I) : A ≤ A.replace i I := by
  refine ⟨le_rfl, fun j _ ↦ ?_⟩
  obtain rfl|hj := eq_or_ne j i
  · simpa
  simp [replace_slab_ne _ hj]

def left (i c : ℝ) := A.replace i ((A.slab i).left c)
def right (i c : ℝ) := A.replace i ((A.slab i).right c)

@[simp] theorem left_face (i c) : (A.left i c).face = A.face := rfl
@[simp] theorem right_face (i c) : (A.right i c).face = A.face := rfl

theorem le_left (i c) : A ≤ A.left i c := A.le_replace (Slab.le_left _ _)
theorem le_right (i c) : A ≤ A.right i c := A.le_replace (Slab.le_right _ _)

variable {A}

theorem Live.of_le (h : B.Live) (le : A ≤ B) : A.Live := by
  rw [← set_nonempty] at *
  exact h.mono (set_anti le)

theorem Above.mono {f} (h : A.Above f) (le : A ≤ B) (e : A.face = B.face) : B.Above f :=
  fun i hi ↦ (h i (e.symm ▸ hi)).trans (le.2 i (e.symm ▸ hi)).1

theorem Small.mono {r} (h : A.Small r) (le : A ≤ B) (e : A.face = B.face) : B.Small r :=
  fun i hi ↦
    let hi' : i ∈ A.face := e.symm ▸ hi
    (sub_le_sub (le.2 i hi').2 (le.2 i hi').1).trans (h i hi')

end Plate

abbrev Scene := Aster ℝ Unit

/-- Thickness on the closed box, tested edge by edge. -/
structure Thick (n : ℕ) (s : Scene) (B : Plate) : Prop where
  face : s.face = B.face
  lt : ∀ i, s.Leaf i →
    ∀ u ∈ Set.Icc (B.slab s.root).lo (B.slab s.root).hi,
    ∀ v ∈ Set.Icc (B.slab i).lo (B.slab i).hi,
    2 * (n : ℝ) * Real.exp v < s.wind i () (u - v)

/-- Everywhere below the centre frequency corresponding to log-frequency `a`. -/
def Thin (s : Scene) (a : ℝ) : Prop :=
  ∀ i, s.Leaf i → ∀ x, Real.exp x * s.wind i () x < Real.exp a

/-- Generosity: on the entire support of the window, the leaf log frequencies
matched to the endpoints of `I` are strictly inside `J` (for reversed slabs,
only the one-sided bounds are tested). -/
def Room (w : Window) (I J : Slab) : Prop :=
  ∀ x ∈ tsupport (w : ℝ → ℝ), J.lo < I.lo - x ∧ I.hi - x < J.hi

/-- The thin regime with generous leaf bands. -/
structure Gen (s : Scene) (B : Plate) : Prop where
  face : s.face = B.face
  thin : Thin s (B.slab s.root).lo
  generous : ∀ i, s.Leaf i → Room (s.wind i ()) (B.slab s.root) (B.slab i)

/-- Sufficient criterion for a direct transfer arrow on slab steps. For
among others the elementary restrictions this is available in every band,
not only in the eventual tail. Not used as a transitive relation. -/
structure Pass (s t : Scene) (I J : Slab) : Prop where
  le : s ≤ t
  narrow : s.root = t.root → I ≤ J
  move : s.root ≠ t.root → Thin s I.lo ∧ Thin t J.lo ∧ Room (t.wind s.root ()) J I

/-- A star over an old star, with the same centre. -/
structure Elem (s t : Scene) : Prop where
  le : s ≤ t
  root : s.root = t.root

variable {A B : Plate} {s t : Scene} {I J : Slab}

theorem Elem.pass (e : Elem s t) (ij : I ≤ J) : Pass s t I J :=
  ⟨e.le, fun _ ↦ ij, fun ne ↦ (ne e.root).elim⟩

theorem Pass.self (s : Scene) (ij : I ≤ J) : Pass s s I J :=
  Elem.pass ⟨le_rfl, rfl⟩ ij

theorem Thin.mono {a b} (h : Thin s a) (ab : a ≤ b) : Thin s b :=
  fun i hi x ↦ (h i hi x).trans_le (Real.exp_le_exp.mpr ab)

variable {n m : ℕ}

theorem Thick.weaken (h : Thick n s A) (le : m ≤ n) : Thick m s A :=
  ⟨h.face, fun i hi u hu v hv ↦ lt_of_le_of_lt (by gcongr) (h.lt i hi u hu v hv)⟩

theorem Thick.mono (h : Thick n s A) (le : A ≤ B) (e : A.face = B.face) : Thick n s B :=
  ⟨h.face.trans e, fun i hi u hu v hv ↦
    let hr := le.2 s.root (h.face ▸ s.root_mem)
    let hi' := le.2 i (h.face ▸ hi.1)
    h.lt i hi u ⟨hr.1.trans hu.1, hu.2.trans hr.2⟩ v ⟨hi'.1.trans hv.1, hv.2.trans hi'.2⟩⟩

theorem Room.mono {w} (h : Room w I J) {I' J'} (i : I ≤ I') (j : J' ≤ J) :
    Room w I' J' :=
  fun x hx ↦ ⟨j.1.trans_lt ((h x hx).1.trans_le (sub_le_sub i.1 le_rfl)),
    (sub_le_sub i.2 le_rfl).trans_lt ((h x hx).2.trans_le j.2)⟩

theorem Gen.pass (a : Gen s A) (b : Gen t B) (st : s ≤ t) (ab : A ≤ B) :
    Pass s t (A.slab s.root) (B.slab t.root) := by
  have ar := ab.2 s.root (a.face ▸ s.root_mem)
  refine ⟨st, fun e ↦ ?_, fun ne ↦ ⟨a.thin, b.thin,
    (b.generous s.root ⟨st.1 s.root_mem, ne⟩).mono le_rfl ar⟩⟩
  rwa [← e]

theorem Pass.mono (h : Pass s t I J) {K} (jk : J ≤ K) : Pass s t I K :=
  ⟨h.le, fun e ↦ (h.narrow e).trans jk, fun ne ↦
    let r := h.move ne
    ⟨r.1, r.2.1.mono jk.1, r.2.2.mono jk le_rfl⟩⟩

/-- Above the indicated log frequency all slabs may be taken thin even
respecting floor `f`. No star-size hypotheses. -/
structure Clear (f : ℝ → ℝ) (s : Scene) (a : ℝ) : Prop where
  le : f s.root ≤ a
  thin : Thin s a
  leaf : ∀ i, s.Leaf i → ∀ x ∈ tsupport (s.wind i () : ℝ → ℝ), f i < a - x

/-- Tail analogue of `Pass`, assuming `Clear` at both ends. -/
structure PassTail (s t : Scene) (a b : ℝ) : Prop where
  le : s ≤ t
  narrow : s.root = t.root → a ≤ b
  move : s.root ≠ t.root → ∀ x ∈ tsupport (t.wind s.root () : ℝ → ℝ), a < b - x

variable {f : ℝ → ℝ} {a b : ℝ}

theorem Clear.mono (h : Clear f s a) (ab : a ≤ b) : Clear f s b :=
  ⟨h.le.trans ab, h.thin.mono ab,
    fun i hi x hx ↦ (h.leaf i hi x hx).trans_le (sub_le_sub ab le_rfl)⟩

theorem PassTail.mono (h : PassTail s t a b) {a' b'} (aa : a' ≤ a) (bb : b ≤ b') :
    PassTail s t a' b' :=
  ⟨h.le, fun e ↦ aa.trans ((h.narrow e).trans bb),
    fun ne x hx ↦ aa.trans_lt ((h.move ne x hx).trans_le (sub_le_sub bb le_rfl))⟩

theorem Elem.passTail (e : Elem s t) (ab : a ≤ b) : PassTail s t a b :=
  ⟨e.le, fun _ ↦ ab, fun ne ↦ (ne e.root).elim⟩

theorem PassTail.self (s : Scene) (ab : a ≤ b) : PassTail s s a b :=
  Elem.passTail ⟨le_rfl, rfl⟩ ab

theorem Pass.tail (h : Pass s t I J) : PassTail s t I.lo J.lo :=
  ⟨h.le, fun e ↦ (h.narrow e).1, fun ne x hx ↦ ((h.move ne).2.2 x hx).1⟩

/-- Parameters affecting which stars are used and which Laurent
punctures are in the port construction. -/
structure Cfg where
  height : ℕ
  T : ℝ
  bound : 10 ≤ T
  V : Type
  [finite : Finite V]
  [nontrivial : Nontrivial V]

attribute [instance] Cfg.finite Cfg.nontrivial

def base : Base ℝ Unit where
  axes := Set.univ
  palette := Palette.mono Unit

theorem base_valid (s : Scene) : base.Valid s :=
  ⟨Set.subset_univ _, fun i ↦ ⟨s.wind i (), rfl⟩⟩

namespace Cfg
variable (p : Cfg)

def Ok := base.Short (200 * p.T)

def Brief := base.Short (5 * p.T)

abbrev Plays := Subtype p.Ok

abbrev Beats := Subtype p.Brief

theorem T_pos : 0 < p.T := lt_of_lt_of_le (by norm_num) p.bound

theorem brief_ok : p.Brief ≤ p.Ok :=
  fun _ h ↦ ⟨h.1, fun i hi ↦
    (h.2 i hi).mono (mul_le_mul_of_nonneg_right (by norm_num) p.T_pos.le)⟩

def big (s : p.Beats) : p.Plays := ⟨s.val, p.brief_ok _ s.property⟩

def floor : ℝ := 100 * p.T

theorem brief_single (i : ℝ) : p.Brief (Aster.single i) := by
  refine ⟨base_valid _, ?_⟩
  rintro j ⟨hj, ne⟩
  exact (ne (Finset.mem_singleton.mp hj)).elim

def single (i : ℝ) : p.Plays := ⟨_, p.brief_ok _ (p.brief_single i)⟩

end Cfg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
