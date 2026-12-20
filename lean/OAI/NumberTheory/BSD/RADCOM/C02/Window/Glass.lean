module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
public import OAI.NumberTheory.HeckeWeil.AR.Idempotent

/-!
# Exact models of scalar windows

`Band`: a scalar interval.
`bandCell`: cell on slots in the scalar window.
`Glass`: exact model of that cell, available given Win and Corner.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

/-- A scalar interval. -/
structure Band where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

def Band.unit : Band := ⟨0, 1, zero_le_one⟩

variable {F : Frame} {A B : F}

section
variable {X : Type*} [ShiftLat X] {d : Band}

/-- Point in a window. -/
@[ext]
structure Pane (X : Type*) [ShiftLat X] (d : Band) where
  val : X
  cap : InCap d.lo d.hi val

namespace Pane

def equiv : Pane X d ≃ Set.Icc (anchor d.lo : X) (anchor d.hi) :=
  ⟨fun x => ⟨x.val, x.cap⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Lattice (Pane X d) := equiv.lattice

instance : BoundedOrder (Pane X d) where
  bot := ⟨anchor d.lo, le_rfl, anchor_mono d.le⟩
  top := ⟨anchor d.hi, anchor_mono d.le, le_rfl⟩
  bot_le x := x.cap.1
  le_top x := x.cap.2

lemma val_injective : Function.Injective (val (X := X) (d := d)) := fun _ _ => Pane.ext

@[simp] lemma val_le (x y : Pane X d) : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
@[simp] lemma val_bot : (⊥ : Pane X d).val = anchor d.lo := rfl
@[simp] lemma val_top : (⊤ : Pane X d).val = anchor d.hi := rfl
@[simp] lemma val_inf (x y : Pane X d) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_sup (x y : Pane X d) : (x ⊔ y).val = x.val ⊔ y.val := rfl

end Pane
end

namespace Pane
variable {W : Web F} [Lat W] {d : Band}

def act (g : A ⟶ᵍ B) (x : Pane (W A) d) : Pane (W B) d :=
  ⟨g ▷ᵍ x.val, x.cap.gact g⟩

@[simp] lemma val_act (g : A ⟶ᵍ B) (x : Pane (W A) d) :
    (act g x).val = g ▷ᵍ x.val := rfl

variable [Copies F] [Blocks W]

def stack (I : Slots) (x : I → Pane (W A) d) : Pane (W (F.copy I ▣ A)) d :=
  ⟨G.stack I (fun i => (x i).val), inCap_stack I (fun i => (x i).cap)⟩

@[simp] lemma val_stack (I : Slots) (x : I → Pane (W A) d) :
    (stack I x).val = G.stack I (fun i => (x i).val) := rfl

def mix (I : Slots) (g : I.GLQ) (x : Pane (W (F.copy I ▣ A)) d) :
    Pane (W (F.copy I ▣ A)) d :=
  ⟨G.mix I g x.val, by simpa using (mix_le_iff I g _ _).mpr x.cap.1,
    by simpa using (mix_le_iff I g _ _).mpr x.cap.2⟩

end Pane

variable [Copies F] (W : Web F) [Lat W] [Blocks W]

/-- Cell of a scalar window. -/
def bandCell (A : F) (d : Band) :
    Cell (fun I => Pane (W (F.copy I ▣ A)) d) where
  stack K I x := Pane.act (F.rowsFuse A K I) (Pane.stack K x)
  perm I J e := Pane.act (F.rowsPerm A I J e)
  mix I g := Pane.mix I g

abbrev Glass (A : F) (d : Band) := Cell.Model (bandCell W A d)

variable {W} {d : Band}

lemma val_band_pad (K I : Slots) (k : K) (x) :
    ((bandCell W A d).pad K I k x).val =
      F.rowsFuse A K I ▷ᵍ stack K (K.only k x.val (anchor d.lo)) := by
  unfold Cell.pad bandCell
  dsimp only
  rw [Pane.val_act, Pane.val_stack]
  congr 1
  apply stack_congr
  intro i
  unfold Slots.only
  split <;> rfl

lemma win_band (w : W.Windows) (A : F) (d : Band) : (bandCell W A d).Win ⊥ ⊤ := by
  have h : (W.cell A).Win (fun _ => anchor d.lo) (fun _ => anchor d.hi) := by
    simpa only [stack_anchor] using w (A := A) _ _ (anchor_mono d.le)
  obtain ⟨V, _, _, ⟨c⟩⟩ := h
  exact ⟨V, _, _, ⟨{
    rel x := c.rel x.val
    total x _ _ := c.total x.val x.cap.1 x.cap.2
    uniq hx hy := Pane.ext (c.uniq hx hy)
    bot := c.bot
    top := c.top
    inf := c.inf
    sup := c.sup
    stack _ _ := c.stack _ _
    perm I J e := c.perm I J e
    mix I g := c.mix I g
  }⟩⟩

lemma corner_band (w : W.Corner) (A : F) (d : Band) :
    (bandCell W A d).Corner where
  injective K I k x y h := by
    have e := congrArg Pane.val h
    rw [val_band_pad, val_band_pad] at e
    have t := (stack_eq_iff ..).mp
      ((Web.ord (W := W) (F.rowsFuse A K I)).injective e) k
    exact Pane.ext (by simpa [Slots.only] using t)
  fill K I k y hy := by
    rw [← Pane.val_le, val_band_pad, Pane.val_top] at hy
    let g := F.rowsFuse A K I
    obtain ⟨x, hx, hx', eq⟩ :=
      w d.le K k (g⁻¹ᵍ ▷ᵍ y.val) (y.cap.gact _).1 ((Web.ord (W := W) g).symm_apply_le.mpr hy)
    refine ⟨⟨x, hx, hx'⟩, Pane.ext ?_⟩
    rw [val_band_pad, Web.act_eq_iff]
    exact eq.symm

lemma has_glass [Cell.ExactTheory] (w : W.Windows) (k : W.Corner) (A : F) (d : Band) :
    Nonempty (Glass W A d) :=
  Cell.ExactTheory.model (win_band w A d) (corner_band k A d)

/-! ## Preserving unary properties by matrix operations -/

/-- Predicate compatible with window operations. We use this on all
registers and require invariance under gates, mix, and a stack iff. -/
structure Invariant (d : Band) (p : ∀ A, W A → Prop) : Prop where
  lo (A : F) : p A (anchor d.lo)
  hi (A : F) : p A (anchor d.hi)
  inf {A : F} {x y} : p A x → p A y → p A (x ⊓ y)
  sup {A : F} {x y} : p A x → p A y → p A (x ⊔ y)
  act {A B : F} (g : A ⟶ᵍ B) {x} : p A x → p B (g ▷ᵍ x)
  mix {A : F} (I : Slots) (g : I.GLQ) {x} : p (F.copy I ▣ A) x → p _ (mix I g x)
  stack_iff {A : F} (I : Slots) (x : I → W A) : p _ (stack I x) ↔ ∀ i, p A (x i)

namespace Invariant

variable {p : ∀ A, W A → Prop} (h : Invariant d p)
include h

lemma act_iff (g : A ⟶ᵍ B) (x) : p B (g ▷ᵍ x) ↔ p A x :=
  ⟨fun hx => by simpa using h.act g⁻¹ᵍ hx, h.act g⟩

lemma sync (A) : Cell.Sync (bandCell W A d) (bandCell W A d) (fun _ x _ => p _ x.val) where
  bot _ := h.lo _
  top _ := h.hi _
  inf := h.inf
  sup := h.sup
  stack K I _ _ hx := h.act _ ((h.stack_iff K _).mpr hx)
  perm _ _ _ := h.act _
  mix I g := h.mix I g
  reflect K I k := by
    intro x _ hx
    rw [val_band_pad, h.act_iff, h.stack_iff] at hx
    simpa [Slots.only] using hx k

variable [Cell.ExactTheory] {I J : Slots}

lemma map (m : Glass W A d) (f : Cell.Route I J) (x) (hx : p _ x.val) :
    p _ (m.map f x).val :=
  (Cell.ExactTheory.sync m m (h.sync A)).map f (x := x) (y := x) hx

lemma comap (m : Glass W A d) (f : Cell.Route I J) (x) (hx : p _ x.val) :
    p _ (m.comap f x).val :=
  (Cell.ExactTheory.sync m m (h.sync A)).comap f (x := x) (y := x) hx

end Invariant

lemma inCap_stack_iff (I : Slots) (x : I → W A) (l h : ℝ) :
    InCap l h (stack I x) ↔ ∀ i, InCap l h (x i) := by
  simp only [InCap]
  rw [← stack_anchor (A := A) I l, ← stack_anchor (A := A) I h,
    stack_le_iff, stack_le_iff, forall_and]

lemma ind_stack_iff [AllTight W] [Conic W] (I : Slots) (x : I → W A) :
    IsInd (stack I x) ↔ ∀ i, IsInd (x i) := by
  constructor
  · intro hx i
    have h := (inCap_stack_iff ..).mp hx.cap
    refine ⟨by simpa using (h i).1, (h i).2, ?_⟩
    have e := sub_eq_zero.mpr hx.2.2.symm
    rw [len_stack, size_sq_stack, ← Finset.expect_sub_distrib,
      Finset.expect_eq_zero_iff_of_nonneg] at e
    · exact (sub_eq_zero.mp (e i (Finset.mem_univ i))).symm
    · exact fun i _ => sub_nonneg.mpr (h i).size_sq_le_len
  · intro hx
    have h := inCap_stack I (fun i => (hx i).cap)
    refine ⟨by simpa using h.1, h.2, ?_⟩
    simp only [size_sq_stack, len_stack, fun i => (hx i).2.2]

lemma ind_invariant (W : Web F) [Lat W] [Blocks W] [AllTight W] [Conic W] :
    Invariant Band.unit (fun A => @IsInd (W A) _) where
  lo _ := by simpa [Band.unit] using isInd_zero
  hi _ := isInd_one
  inf := IsInd.inf
  sup := IsInd.sup
  act g _ hx := by
    refine ⟨by simpa using (hx.cap.gact g).1, (hx.cap.gact g).2, ?_⟩
    rw [Web.size_act, len_act]
    exact hx.2.2
  mix I g _ hx := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using (mix_le_iff I g _ _).mpr hx.cap.1
    · simpa using (mix_le_iff I g _ _).mpr hx.cap.2
    · rw [size_mix, len_mix]
      exact hx.2.2
  stack_iff := ind_stack_iff

lemma clean_invariant {P : Type} {ν : P → ℝ} (S : Stage ν) (d : Band) :
    Invariant d (fun A (x : S.X A) => S.h x = 0) where
  lo _ := S.h_anchor _
  hi _ := S.h_anchor _
  inf hx hy := le_antisymm ((S.h_inf_le ..).trans (by simp [hx, hy])) (S.h_nonneg _)
  sup hx hy := le_antisymm ((S.h_sup_le ..).trans (by simp [hx, hy])) (S.h_nonneg _)
  act g _ hx := (S.h_act g _).trans hx
  mix I g _ hx := (S.h_mix I g _).trans hx
  stack_iff I x := by
    rw [S.h_stack, mul_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => S.h_nonneg (x i))]
    simp

end OAI.NumberTheory.BSD.RADCOM.C02
