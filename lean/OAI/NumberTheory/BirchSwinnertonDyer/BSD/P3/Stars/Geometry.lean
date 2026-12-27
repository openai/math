module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open scoped ContDiff

/-- A window profile. -/
@[ext]
structure Window where
  toFun : ℝ → ℝ
  nonneg' : ∀ t, 0 ≤ toFun t
  smooth' : ContDiff ℝ ∞ toFun
  compact' : HasCompactSupport toFun

namespace Window
instance : CoeFun Window (fun _ => ℝ → ℝ) := ⟨toFun⟩

theorem nonneg (w : Window) (t) : 0 ≤ w t := w.nonneg' t
theorem smooth (w : Window) : ContDiff ℝ ∞ (w : ℝ → ℝ) := w.smooth'
theorem compact (w : Window) : HasCompactSupport (w : ℝ → ℝ) := w.compact'

instance : Zero Window where
  zero := ⟨0, fun _ => le_rfl, contDiff_const, HasCompactSupport.zero⟩

@[simp]
theorem zero_apply (t) : (0 : Window) t = 0 := rfl

instance : PartialOrder Window :=
  PartialOrder.lift toFun (fun _ _ => Window.ext)

theorem le_def {v w : Window} : v ≤ w ↔ ∀ t, v t ≤ w t := Iff.rfl

@[simp]
theorem zero_le (w : Window) : 0 ≤ w := w.nonneg

end Window

variable {ι G : Type}

/-- A class of allowed colourings. Typical examples: all maps factoring
through an allowed level; only constant maps. -/
structure Palette (G : Type) where
  good : (G → Window) → Prop
  const : ∀ w, good (fun _ => w)
  zip {u v} : good u → good v → ∀ f : Window → Window → Window,
    good (fun g => f (u g) (v g))
  finite {u} : good u → (Set.range u).Finite

namespace Palette

theorem map (p : Palette G) {u} (h : p.good u) (f : Window → Window) :
    p.good (fun g => f (u g)) :=
  p.zip h h (fun x _ => f x)

/-- Only constant windows allowed. -/
def mono (G : Type) : Palette G where
  good u := ∃ w, u = fun _ => w
  const w := ⟨w, rfl⟩
  zip := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ f; exact ⟨f x y, rfl⟩
  finite := by
    rintro _ ⟨w,rfl⟩
    exact (Set.finite_singleton w).subset (by rintro _ ⟨_,rfl⟩; rfl)

end Palette

/-- A star. Only the leaf windows matter geometrically; total windows on `ι`
facilitate updates and attachments. No assumptions on them in this definition;
the admissibility predicate `Base.Valid` imposes finite palette. -/
@[ext]
structure Aster (ι G : Type) where
  face : Finset ι
  root : ι
  root_mem : root ∈ face
  wind : ι → G → Window

/-- A tuple of times, depths, and colours. -/
@[ext]
structure Box (ι G : Type) where
  t : ι → ℝ
  a : ι → ℝ
  g : ι → G

namespace Aster

def Leaf (A : Aster ι G) (i : ι) : Prop := i ∈ A.face ∧ i ≠ A.root

theorem nonempty (A : Aster ι G) : A.face.Nonempty := ⟨_, A.root_mem⟩

def single (i : ι) : Aster ι G := ⟨{i}, i, Finset.mem_singleton_self _, fun _ _ => 0⟩

/-- Replace one window (the face is unchanged). -/
def setWind (A : Aster ι G) (i : ι) (w : G → Window) : Aster ι G := by
  classical
  exact {A with wind := Function.update A.wind i w}

@[simp] theorem setWind_face (A : Aster ι G) (i w) : (A.setWind i w).face = A.face := rfl
@[simp] theorem setWind_root (A : Aster ι G) (i w) : (A.setWind i w).root = A.root := rfl
@[simp] theorem setWind_wind_self (A : Aster ι G) (i w) : (A.setWind i w).wind i = w := by
  simp [setWind]
theorem setWind_wind_of_ne (A : Aster ι G) {i j} (h : j ≠ i) (w) :
    (A.setWind i w).wind j = A.wind j := by simp [setWind,h]

@[simp] theorem setWind_self (A : Aster ι G) (i : ι) : A.setWind i (A.wind i) = A := by
  classical
  simp [setWind]

variable [Group G]

def mask (A : Aster ι G) : Set (Box ι G) :=
  {b | (∀ i ∈ A.face, 0 < b.a i) ∧
        ∀ i, A.Leaf i →
          b.a i + Real.exp (b.t A.root - b.t i) * b.a A.root <
            A.wind i (b.g i * (b.g A.root)⁻¹) (b.t i - b.t A.root)}

/-- The preorder reads left to right: `A ≤ B` admits the
restriction map **from** `A` **to** `B`. -/
instance : Preorder (Aster ι G) where
  le A B := A.face ⊆ B.face ∧ B.mask ⊆ A.mask
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem le_def (A B : Aster ι G) : A ≤ B ↔ A.face ⊆ B.face ∧ B.mask ⊆ A.mask := Iff.rfl

theorem le_root {A B : Aster ι G} (h : A.face ⊆ B.face) (r : A.root = B.root)
    (w : ∀ i, A.Leaf i → B.wind i ≤ A.wind i) : A ≤ B := by
  refine ⟨h, ?_⟩
  rintro b ⟨pos, hb⟩
  refine ⟨fun i hi => pos i (h hi), fun i hi => ?_⟩
  rw [r]
  exact (hb i ⟨h hi.1, by rw [←r]; exact hi.2⟩).trans_le (w i hi _ _)

theorem setWind_antitone (A : Aster ι G) (i : ι) : Antitone (A.setWind i) := by
  intro u v h
  refine le_root Finset.Subset.rfl rfl (fun j _ => ?_)
  obtain rfl|n := eq_or_ne j i
  · simpa only [setWind_wind_self]
  · simp only [setWind_wind_of_ne _ n, le_refl]

/-- Lower bound on mask delay. -/
def Delay (d : ℝ) (A B : Aster ι G) : Prop :=
  ∀ x ∈ B.mask, d ≤ x.t A.root - x.t B.root

end Aster

/-- A colour-dependent window supported in a closed interval of length < ℓ. -/
def ShortWind (ℓ : ℝ) (w : G → Window) : Prop :=
  ∃ a b, b - a < ℓ ∧ ∀ g t, 0 < w g t → t ∈ Set.Icc a b

theorem ShortWind.of_le {ℓ} {v w : G → Window} (h : ShortWind ℓ w) (e : v ≤ w) :
    ShortWind ℓ v := by
  obtain ⟨a,b,l,k⟩ := h
  exact ⟨a,b,l, fun g t p => k g t (p.trans_le (e g t))⟩

theorem ShortWind.mono {ℓ ℓ'} {w : G → Window} (h : ShortWind ℓ w) (e : ℓ ≤ ℓ') :
    ShortWind ℓ' w := by
  obtain ⟨a,b,l,k⟩ := h; exact ⟨a,b,l.trans_le e,k⟩

/-- Ambient axes and palette for a star system. -/
structure Base (ι G : Type) where
  axes : Set ι
  palette : Palette G

namespace Base
def Valid (b : Base ι G) (A : Aster ι G) : Prop :=
  (↑A.face : Set ι) ⊆ b.axes ∧ ∀ i, b.palette.good (A.wind i)

def Short (b : Base ι G) (ℓ : ℝ) (A : Aster ι G) : Prop :=
  b.Valid A ∧ ∀ i, A.Leaf i → ShortWind ℓ (A.wind i)

variable {b : Base ι G} {ℓ : ℝ} {A : Aster ι G}

theorem Valid.setWind (h : b.Valid A) (i) {w} (k : b.palette.good w) :
    b.Valid (A.setWind i w) := by
  refine ⟨h.1, fun j => ?_⟩
  obtain rfl|n := eq_or_ne j i
  · simpa
  · rw [A.setWind_wind_of_ne n]; exact h.2 j

theorem Short.setWind (h : b.Short ℓ A) (i) {w} (k : b.palette.good w) (s : ShortWind ℓ w) :
    b.Short ℓ (A.setWind i w) := by
  refine ⟨h.1.setWind _ k, fun j hj => ?_⟩
  obtain rfl|n := eq_or_ne j i
  · simpa
  · rw [A.setWind_wind_of_ne n]; exact h.2 j hj

end Base

/-- Strict loci positively separated **in each colour**.
Colour decompositions are allowed. -/
def Separated (u v : G → Window) : Prop :=
  ∃ d > (0:ℝ), ∀ g t s, u g t < v g t → v g s < u g s → d ≤ |t - s|

/-- A binary subdivision (including colour splits). -/
structure BinaryCut (ι G : Type) where
  parent : Aster ι G
  i : ι
  leaf : parent.Leaf i
  u : G → Window
  v : G → Window
  both : G → Window
  hi : ∀ g t, parent.wind i g t = max (u g t) (v g t)
  lo : ∀ g t, both g t = min (u g t) (v g t)
  sep : Separated u v

namespace BinaryCut
variable (c : BinaryCut ι G)

def left := c.parent.setWind c.i c.u
def right := c.parent.setWind c.i c.v
def meet := c.parent.setWind c.i c.both

theorem u_le : c.u ≤ c.parent.wind c.i := fun g t => by rw [c.hi]; exact le_max_left ..
theorem v_le : c.v ≤ c.parent.wind c.i := fun g t => by rw [c.hi]; exact le_max_right ..
theorem both_u : c.both ≤ c.u := fun g t => by rw [c.lo]; exact min_le_left ..
theorem both_v : c.both ≤ c.v := fun g t => by rw [c.lo]; exact min_le_right ..

structure Within (p : Aster ι G → Prop) : Prop where
  parent : p c.parent
  left : p c.left
  right : p c.right
  meet : p c.meet

variable [Group G]

theorem toLeft : c.parent ≤ c.left := by
  unfold left
  simpa only [Aster.setWind_self] using c.parent.setWind_antitone c.i c.u_le

theorem toRight : c.parent ≤ c.right := by
  unfold right
  simpa only [Aster.setWind_self] using c.parent.setWind_antitone c.i c.v_le

theorem leftMeet : c.left ≤ c.meet := c.parent.setWind_antitone c.i c.both_u
theorem rightMeet : c.right ≤ c.meet := c.parent.setWind_antitone c.i c.both_v

end BinaryCut

namespace Aster

/-- Shrink on the set `s` of axes. -/
def shrink (A : Aster ι G) (v : ι → G → Window) (s : Finset ι) : Aster ι G := by
  classical
  exact {A with wind := fun i => if i ∈ s then v i else A.wind i}

/-- Activate the axes in `s`, using the windows *already stored* there. -/
def grow (A : Aster ι G) (s : Finset ι) : Aster ι G := by
  classical
  exact {A with face := A.face ∪ s, root_mem := Finset.mem_union_left _ A.root_mem}

variable (A : Aster ι G) (v : ι → G → Window) (s : Finset ι)

@[simp] theorem shrink_face : (A.shrink v s).face = A.face := rfl
@[simp] theorem shrink_root : (A.shrink v s).root = A.root := rfl
theorem shrink_wind [DecidableEq ι] (i) :
    (A.shrink v s).wind i = if i ∈ s then v i else A.wind i := by
  unfold shrink; split <;> simp_all

@[simp] theorem grow_root : (A.grow s).root = A.root := rfl
@[simp] theorem grow_wind : (A.grow s).wind = A.wind := rfl

@[simp] theorem mem_grow (i) : i ∈ (A.grow s).face ↔ i ∈ A.face ∨ i ∈ s := by
  simp [grow]

@[simp] theorem shrink_empty : A.shrink v ∅ = A := by simp [shrink]
@[simp] theorem grow_empty : A.grow ∅ = A := by simp [grow]

variable [Group G]

theorem shrink_mono {v} (hv : v ≤ A.wind) : Monotone (A.shrink v) := by
  classical
  intro s t h
  refine le_root Finset.Subset.rfl rfl ?_
  intro i _
  rw [shrink_wind, shrink_wind]
  by_cases hi : i ∈ s
  · rw [_root_.ite_eq_left hi, _root_.ite_eq_left (h hi)]
  · rw [_root_.ite_eq_right hi]; split
    · exact hv i
    · exact le_rfl

theorem grow_mono : Monotone A.grow := by
  intro s t h
  refine le_root ?_ rfl (fun _ _ => le_refl _)
  intro i
  simpa only [mem_grow] using Or.imp (id (α := i ∈ A.face)) (@h i)

end Aster

/-- A time interval with a height. -/
structure Bar where
  lo : ℝ
  hi : ℝ
  height : ℝ
  lt : lo < hi
  pos : 0 < height

def Bar.times (r : Bar) := Set.Ioo r.lo r.hi
def Bar.area (r : Bar) := (r.hi - r.lo) * r.height
def Bar.large (ℓ bw : ℝ) (r : Bar) := r.hi - r.lo < ℓ ∧ bw < r.area

def Super (ℓ bw : ℝ) (w : G → Window) : Prop :=
  ShortWind ℓ w ∧ ∃ r : Bar, r.large ℓ bw ∧ ∀ g t, t ∈ r.times → r.height ≤ w g t

/-- Face index (abbreviation; same as `SharedCat.Faces`). -/
abbrev FaceIx (J : Finset ι) := {s : Finset ι // s ⊆ J ∧ s.Nonempty}

def liftFace {J K : Finset ι} (h : K ⊆ J) (s : FaceIx K) : FaceIx J :=
  ⟨s.1,s.2.1.trans h,s.2.2⟩

structure Mesh (J : Finset ι) (G : Type) [Group G] where
  star : FaceIx J → Aster ι G
  face : ∀ s, (star s).face = s.val
  mono : Monotone star

namespace Mesh
variable [Group G] {J K : Finset ι}

instance : Preorder (Mesh J G) := Preorder.lift star

def Within (p : Aster ι G → Prop) (M : Mesh J G) := ∀ s, p (M.star s)

def res (M : Mesh J G) (h : K ⊆ J) : Mesh K G where
  star s := M.star (liftFace h s)
  face s := M.face (liftFace h s)
  mono _ _ h := M.mono h

def HasTile (M : Mesh J G) (ℓ : ℝ) (bw : ι → ℝ) (r : ι → Bar) : Prop :=
  (∀ i ∈ J, (r i).large ℓ (bw i)) ∧
  ∀ (s : FaceIx J) (x : Box ι G),
    (∀ i ∈ s.val, x.t i ∈ (r i).times ∧ x.a i ∈ Set.Ioo 0 (r i).height) →
      x ∈ (M.star s).mask

def Firm (M : Mesh J G) (ℓ : ℝ) (bw : ι → ℝ) : Prop := ∃ r, M.HasTile ℓ bw r

end Mesh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
