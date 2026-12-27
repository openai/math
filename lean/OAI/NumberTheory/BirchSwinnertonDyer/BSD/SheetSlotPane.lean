module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.LabelLab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lens

/-!
# Single-place slot calculus

Here we standardize the critical lenses at a single rational place `v`.
An adjustment (if needed) is conventionally made at ∞ (or at 2 for the
archimedean slots). This amounts to a canonical presentation of any
slot whose depth is supported at `v`.

Among other things:

* `Pane.Below` and `Pane.Fits` (the latter is enough for evaluation)
* `Pane.read`, evaluation, defined unconditionally
* `Pane.CanMove` and `Sat.onPane`, the effect of shifts, with the usual laws

The `band v a b` panes have uniform endpoints at `v`; with the increasing-date
coordinate they correspond to functions on `[a,b)`. Reversed bands are treated
as `[a,a)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

open P2 Rect

/-- A pair of poles supported over `v`, with a region containing the support
of the slot (useful to track the sector over which a pole shift is known to be affordable). -/
@[ext (iff := false)]
structure Pane (v : Place ℚ) where
  lo : Pole
  hi : Pole
  le : lo ≤ hi
  lo_off : ∀ ⦃x⦄, x ∉ Label.baseSet v → lo x = 0
  hi_off : ∀ ⦃x⦄, x ∉ Label.baseSet v → hi x = 0
  region : Set (PlaceOver v) := Set.univ
  mem_region : ∀ x : PlaceOver v, lo x.lab < hi x.lab → x ∈ region := by intro; intro; trivial
  closed : IsClosed region := by exact isClosed_univ

namespace Pane

/-- Auxiliary place used to adjust to a critical presentation. -/
def aux : Place ℚ → Place ℚ
  | .finite _ => .infinite ratInf
  | .infinite _ => .finite (ratPlace ⟨2, Nat.prime_two⟩)

lemma ne_aux (v : Place ℚ) : v ≠ aux v := by cases v <;> simp [aux]

variable {v : Place ℚ} (S : Pane v)

/-- Critical presentation wire. -/
def τ : Pole := S.hi - S.lo.width • Pole.atBase (aux v)

/-- Slot depth. -/
def depth : Pole := S.hi - S.lo

lemma depth_nonneg : 0 ≤ S.depth := sub_nonneg.mpr S.le

lemma depth_off {x} (h : x ∉ Label.baseSet v) : S.depth x = 0 := by
  simp [depth, S.hi_off h, S.lo_off h]

@[simp] lemma width_τ : S.τ.width = S.depth.width := by simp [τ, depth]

@[simp] lemma τ_lab (x : PlaceOver v) : S.τ x.lab = S.hi x.lab := by
  simp [τ, x.atBase_lab_of_ne (ne_aux v)]

/-- As lens. -/
def lens : Lens Pole := ⟨S.τ, S.depth, S.depth_nonneg, S.width_τ⟩

@[simp] lemma lens_top : S.lens.top = S.τ := rfl

@[simp] lemma lens_depth : S.lens.depth = S.depth := rfl

@[simp] lemma base_lab (x : PlaceOver v) : S.lens.base x.lab = S.lo x.lab := by
  simp [Lens.base, depth]

/-- Uniform-date band (depth zero for `b < a`). -/
def band (v : Place ℚ) (a b : ℝ) : Pane v where
  lo := (-max a b) • Pole.atBase v
  hi := (-a) • Pole.atBase v
  le := smul_le_smul_of_nonneg_right (neg_le_neg (le_max_left a b)) (Pole.atBase_nonneg v)
  lo_off _ h := by simp [Pole.atBase_apply, h]
  hi_off _ h := by simp [Pole.atBase_apply, h]

section
variable (v) (a b : ℝ)

@[simp] lemma band_hi : (band v a b).hi = -a • Pole.atBase v := rfl
@[simp] lemma band_lo : (band v a b).lo = (-max a b) • Pole.atBase v := rfl

@[simp] lemma band_region : (band v a b).region = Set.univ := rfl

lemma band_τ : (band v a b).τ =
    -a • Pole.atBase v + max a b • Pole.atBase (aux v) := by simp [τ]

lemma band_depth : (band v a b).depth = (b-a)⁺ • Pole.atBase v := by
  rw [depth, band_hi, band_lo, ← sub_smul, sub_neg_eq_add,
    add_comm, ← sub_eq_add_neg, sup_sub, sub_self, sup_comm, posPart_def]

@[simp] lemma width_band_depth : (band v a b).depth.width = (b-a)⁺ := by
  simp [band_depth]

end

/-- `p ≤ hi` in the region. -/
def Below (p : Pole) : Prop := ∀ x ∈ S.region, p x.lab ≤ S.hi x.lab

/-- `p ≤ hi` where the slot is nonempty. -/
def Fits (p : Pole) : Prop :=
  ∀ x : PlaceOver v, S.lo x.lab < S.hi x.lab → p x.lab ≤ S.hi x.lab

/-- `p ≤ lo` where nonempty. -/
def Blind (p : Pole) : Prop :=
  ∀ x : PlaceOver v, S.lo x.lab < S.hi x.lab → p x.lab ≤ S.lo x.lab

/-- `p = hi` where nonempty. -/
def Matches (p : Pole) : Prop :=
  ∀ x : PlaceOver v, S.lo x.lab < S.hi x.lab → p x.lab = S.hi x.lab

lemma below_τ : S.Below S.τ := fun x _ => (S.τ_lab x).le

lemma matches_τ : S.Matches S.τ := fun x _ => S.τ_lab x

lemma orthogonal (p : Pole) (h : ∀ x : PlaceOver v, S.lo x.lab < S.hi x.lab → p x.lab ≤ 0) :
    p⁺ ⊓ S.depth = 0 := by
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    rcases lt_or_eq_of_le (S.le x.lab) with hlt | he
    · rw [Pole.inf_apply, Pole.posPart_apply, posPart_eq_zero.mpr (h x hlt)]
      exact inf_eq_left.mpr (S.depth_nonneg x.lab)
    · simp [depth, he]
  | off x hx => simp [S.depth_off hx]

variable {S} {p q : Pole}

lemma Below.fits (h : S.Below p) : S.Fits p := fun x hx => h x (S.mem_region x hx)

lemma Matches.fits (h : S.Matches p) : S.Fits p := fun x hx => (h x hx).le

lemma Blind.fits (h : S.Blind p) : S.Fits p := fun x hx => (h x hx).trans hx.le

lemma Fits.blind (h : S.Fits p) : S.Blind (p - S.depth) := by
  intro x hx
  simp only [Pole.sub_apply, depth, sub_le_iff_le_add, add_sub_cancel]
  exact h x hx

lemma Below.mono (h : S.Below q) (le : p ≤ q) : S.Below p := fun x hx => (le _).trans (h x hx)

lemma Fits.mono (h : S.Fits q) (le : p ≤ q) : S.Fits p := fun x hx => (le _).trans (h x hx)

lemma Blind.mono (h : S.Blind q) (le : p ≤ q) : S.Blind p := fun x hx => (le _).trans (h x hx)

lemma Fits.lens (h : S.Fits p) : S.lens.Fits p := by
  apply orthogonal
  intro x hx
  simpa using h x hx

lemma Blind.lens (h : S.Blind p) : S.lens.Blind p := by
  apply Fits.lens
  intro x hx
  simpa [depth] using add_le_add_left (h x hx) (S.depth x.lab)

lemma Matches.lens (h : S.Matches p) : S.lens.Matches p := by
  refine ⟨h.fits.lens, ?_⟩
  apply orthogonal
  intro x hx
  simp [h x hx]

variable {C : Type*} [Category* C]

/-- The slot. -/
abbrev obj (S : Pane v) (W : Pole ⥤ C) := W.obj S.τ

variable [Preadditive C]

/-- Evaluation of an arbitrary wire to the slot. Only specified if `Fits`. -/
def read (S : Pane v) (W : Pole ⥤ C) (p : Pole) : W.obj p ⟶ S.obj W :=
  S.lens.read W p

variable {W : Pole ⥤ C} (hW : Binary 0 W)
include hW

lemma read_τ (S : Pane v) : S.read W S.τ = 𝟙 _ := Lens.read_top hW S.lens

@[reassoc]
lemma go_read (h : S.Fits q) (le : p ≤ q) : W.go le ≫ S.read W q = S.read W p :=
  Lens.go_read hW h.lens le

lemma read_zero (h : S.Blind p) : S.read W p = 0 := Lens.read_zero hW h.lens

lemma read_eq_go (le : p ≤ S.τ) : S.read W p = W.go le := by
  rw [← go_read hW S.below_τ.fits le, read_τ hW, Category.comp_id]

/-- The slot is isomorphic to any critical wire agreeing at the slot. -/
def readIso (h : S.Matches p) (hw : p.width = S.depth.width) :
    W.obj p ≅ S.obj W :=
  Lens.readIso hW h.lens hw

@[simp] lemma readIso_hom (h : S.Matches p) (hw) :
    (readIso hW h hw).hom = S.read W p := rfl

end Pane

namespace Pane

variable {v : Place ℚ}

/-- Shift condition over the (possibly shrinking) region. -/
structure CanMove (S : Pane v) (k : Pole) (T : Pane v) : Prop where
  sub : T.region ⊆ S.region
  hi : ∀ x ∈ T.region, S.hi x.lab + k x.lab ≤ T.hi x.lab
  lo : ∀ x ∈ T.region, S.lo x.lab + k x.lab ≤ T.lo x.lab

namespace CanMove

lemma refl (S : Pane v) : S.CanMove 0 S := by constructor <;> simp

variable {S T U : Pane v} {k l p : Pole}

lemma trans (h : S.CanMove k T) (g : T.CanMove l U) : S.CanMove (k+l) U where
  sub := g.sub.trans h.sub
  hi x hx := by
    rw [Pole.add_apply, ← add_assoc]
    exact (add_le_add_left (h.hi x (g.sub hx)) _).trans (g.hi x hx)
  lo x hx := by
    rw [Pole.add_apply, ← add_assoc]
    exact (add_le_add_left (h.lo x (g.sub hx)) _).trans (g.lo x hx)

lemma mono (h : S.CanMove l T) (le : k ≤ l) : S.CanMove k T where
  sub := h.sub
  hi x hx := (add_le_add_right (le _) _).trans (h.hi x hx)
  lo x hx := (add_le_add_right (le _) _).trans (h.lo x hx)

lemma sup (h : S.CanMove k T) (g : S.CanMove l T) : S.CanMove (k ⊔ l) T where
  sub := h.sub
  hi x hx := by rw [Pole.sup_apply, add_sup]; exact sup_le (h.hi x hx) (g.hi x hx)
  lo x hx := by rw [Pole.sup_apply, add_sup]; exact sup_le (h.lo x hx) (g.lo x hx)

lemma below (h : S.CanMove k T) (hp : S.Below p) : T.Below (p+k) :=
  fun x hx => (add_le_add_left (hp x (h.sub hx)) _).trans (h.hi x hx)

lemma blind (h : S.CanMove k T) (hp : S.Below p) : T.Blind (p - S.depth + k) := by
  intro x lt
  have hx := T.mem_region x lt
  rw [Pole.add_apply]
  refine (add_le_add_left ?_ _).trans (h.lo x hx)
  simpa [depth] using hp x (h.sub hx)

lemma lens (h : S.CanMove k T) : S.lens.CanAct T.lens k :=
  ⟨(h.below S.below_τ).fits.lens, (h.blind S.below_τ).lens⟩

lemma below' (h : S.CanMove 0 T) (hp : S.Below p) : T.Below p := by
  simpa using h.below hp

lemma blind' (h : S.CanMove 0 T) (hp : S.Below p) : T.Blind (p - S.depth) := by
  simpa using h.blind hp

end CanMove

variable {C : Type*} [Category* C] [Preadditive C]

/-- Natural move of slots. Used under `S.CanMove 0 T`. -/
def move (S T : Pane v) (W : Pole ⥤ C) : S.obj W ⟶ T.obj W :=
  T.read W S.τ

variable {S T U : Pane v} {p : Pole}
variable {W : Pole ⥤ C} (hW : Binary 0 W)
include hW

lemma move_self (S : Pane v) : S.move S W = 𝟙 _ := read_τ hW S

@[reassoc]
lemma read_move (h : S.CanMove 0 T) (hp : S.Below p) :
    S.read W p ≫ S.move T W = T.read W p :=
  Lens.read_read hW (h.below' S.below_τ).fits.lens (h.blind' S.below_τ).lens
    hp.fits.lens (h.below' hp).fits.lens (h.blind' hp).lens

@[reassoc]
lemma move_move (h : S.CanMove 0 T) (g : T.CanMove 0 U) :
    S.move T W ≫ T.move U W = S.move U W :=
  read_move hW g (h.below' S.below_τ)

end Pane

end BSD.P3

namespace BSD.SharedCat.Sat

open P2 Rect P3

variable {v : Place ℚ}
variable {C : Type*} [Category* C] [Preadditive C]
variable {U V W : Pole ⥤ C} {k l : Pole}

/-- Action on slots, under the `CanMove` condition. -/
def onPane (f : Sat V W k) (S T : Pane v) : S.obj V ⟶ T.obj W :=
  f.app S.τ (S.τ+k) le_rfl ≫ T.read W _

variable {S T R : Pane v} {p q : Pole}

@[simp] lemma onPane_zero : (0 : Sat V W k).onPane S T = 0 := by simp [onPane]

@[simp] lemma onPane_add (f g : Sat V W k) :
    (f+g).onPane S T = f.onPane S T + g.onPane S T := by
  simp [onPane, Preadditive.add_comp]

@[simp] lemma onPane_neg (f : Sat V W k) : (-f).onPane S T = -f.onPane S T := by
  simp [onPane]

variable (hV : Binary 0 V) (hW : Binary 0 W)

include hW

lemma onPane_eq (f : Sat V W k) (le : S.τ+k ≤ q) (hq : T.Fits q) :
    f.onPane S T = f.app S.τ q le ≫ T.read W q :=
  Lens.send_eq hW f le hq.lens

lemma onPane_relax (f : Sat V W k) (le : k ≤ l) (h : S.CanMove l T) :
    (f.relax le).onPane S T = f.onPane S T :=
  (onPane_eq hW f (add_le_add_right le _) (h.below S.below_τ).fits).symm

omit hW in
lemma onPane_id : (id W).onPane S T = S.move T W := by
  suffices ∀ q, q = S.τ → ∀ h : S.τ ≤ q,
      W.map (homOfLE h) ≫ T.read W q = S.move T W from
    this _ (add_zero _) _
  rintro q rfl h
  simp [Pane.move]

@[reassoc]
lemma onPane_move (f : Sat V W k) (h : S.CanMove k T) (g : T.CanMove 0 R) :
    f.onPane S T ≫ T.move R W = f.onPane S R := by
  rw [onPane, onPane, Category.assoc, Pane.read_move hW g (h.below S.below_τ)]

include hV

/-- Naturality of reads. -/
@[reassoc]
lemma read_onPane (f : Sat V W k) (h : S.CanMove k T) (hp : S.Below p)
    (le : p+k ≤ q) (hq : T.Fits q) :
    S.read V p ≫ f.onPane S T = f.app p q le ≫ T.read W q :=
  (Lens.read_act hV hW f h.lens hp.fits.lens (h.below hp).fits.lens (h.blind hp).lens).trans
    (Lens.send_eq hW f le hq.lens)

@[reassoc]
lemma move_onPane (f : Sat V W k) (h : R.CanMove 0 S) (g : S.CanMove k T) :
    R.move S V ≫ f.onPane S T = f.onPane R T :=
  read_onPane hV hW f g (h.below' R.below_τ) le_rfl (g.below (h.below' R.below_τ)).fits

lemma onPane_comp (f : Sat U V k) (g : Sat V W l)
    (h : S.CanMove k T) (h' : T.CanMove l R) :
    (f.comp g).onPane S R = f.onPane S T ≫ g.onPane T R := by
  have le : (S.τ + k) + l ≤ S.τ + (k+l) := (add_assoc ..).le
  rw [onPane, comp_app', Category.assoc, onPane, Category.assoc,
    read_onPane hV hW g h' (h.below S.below_τ) le ((h.trans h').below S.below_τ).fits]

end BSD.SharedCat.Sat

end OAI.NumberTheory.BirchSwinnertonDyer
