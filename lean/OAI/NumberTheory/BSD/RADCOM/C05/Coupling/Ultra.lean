module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Eventual
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Frame
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ultra
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag

/-!
# Rank ultraproduct for padded systems

* `UData`: input of boundedness and eventual laws **apart from**
  multiplicativity of marker.
* `UData.ultra_laws`: transfer with multiplicativity up to rank zero.
* `ELaws.ultra`: the ordinary case of eventual laws.
* `EStandard`: obtaining coherence, laws and covers for tensor walls.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Filter

variable {ι : Type*} {C : ι → Sheet} [∀ i, (C i).Length]
variable {T : Tower}

section

variable [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)

def TensorWalls.ultra (Y : ∀ i, TensorWalls (C i)) : TensorWalls (UP U C) where
  wall s := WallRep.ultra U (fun i => (Y i).wall s)
  mul s t A B := UP.arr U (fun i => (Y i).mul s t A B)

def C05.Padded.ultra (W : ∀ i, C05.Padded T (C i)) : C05.Padded T (UP U C) where
  toTensorWalls := TensorWalls.ultra U (fun i => (W i).toTensorWalls)
  mark s := MarkMap.ultra U (fun i => (W i).mark s)

end

namespace C05.Padded

variable (U : Ultrafilter ι) (W : ∀ i, Padded T (C i))
variable (pool : Set ℕ) (D E : Finset ℕ → WallDom) (P : Finset ℕ → HMat ℕ → Prop)
  (Y : ∀ i, TensorWalls (C i))

def Bounded : Prop :=
  ∀ ⦃s : Finset ℕ⦄ ⦃A⦄, ↑s ⊆ pool → (D s).Valid A → UP.Fits U (fun i => (W i).X s A)

structure PadFits : Prop where
  ob {s : Finset ℕ} {A} :
    ↑s ⊆ pool → (E s).Valid A → UP.Fits U (fun i => (Y i).X s A)
  d {s : Finset ℕ} {A} {p : Wall ℤ} :
    ↑s ⊆ pool → (E s).Valid A → (E s).Step p → UP.FitsArr U (fun i => (Y i).d s p A)
  mul {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (E s).Valid A → (E t).Valid B →
    UP.FitsArr U (fun i => (Y i).mul s t A B)

theorem PadFits.const {C₀ : Sheet} [C₀.Length] (Y₀ : TensorWalls C₀) :
    PadFits U pool E (fun _ => Y₀) where
  ob _ _ := .const ..
  d _ _ _ := .const ..
  mul _ _ _ _ _ := .const ..

variable [∀ i, (C i).Tensor] [∀ i, (C i).Linear KB]

structure UData : Prop extends ECore U W pool D E P Y where
  frame : Frame D E P
  fits : Bounded U W pool D
  pad : PadFits U pool E Y
  add {s : Finset ℕ} : ↑s ⊆ pool →
    WallRep.EMarkAdd U (fun i => (W i).wall s) (D s) (P s) (fun i => (W i).mark s)

variable {U W pool D E P Y} {s t : Finset ℕ} {A B : HMat ℕ}

theorem ELaws.data (h : ELaws U W pool D E P Y) (fr : Frame D E P)
    (fit : Bounded U W pool D) (pd : PadFits U pool E Y) :
    UData U W pool D E P Y :=
  ⟨h.toECore, fr, fit, pd, fun hs => (h.markLaws hs).toEMarkAdd⟩

theorem UData.wall (h : UData U W pool D E P Y) (hs : ↑s ⊆ pool) :
    WallRep.UAdd U (fun i => (W i).wall s) (D s) (P s) (fun i => (W i).mark s) where
  toELaws := h.laws hs
  closed := h.frame.base.closed s
  fits a := h.fits hs a
  markClosed := h.frame.markClosed s
  markAdd := h.add hs

private theorem un (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) : ↑(s ∪ t : Finset ℕ) ⊆ pool := by
  push_cast
  exact Set.union_subset hs ht

variable [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

theorem UData.fits_mul (h : UData U W pool D E P Y)
    (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (st : Disjoint s t) (a : (D s).Valid A) (b : (E t).Valid B) :
    UP.FitsArr U (fun i => (W i).mul s t A B) :=
  .of_on ((h.fits hs a).mul (h.pad.ob ht b)) (h.fits (un hs ht) (h.frame.add_union a b))
    (h.action.on hs ht st a b)

theorem EStandard.data (h : EStandard U W pool D P) (fr : Frame D D P)
    (fit : Bounded U W pool D) :
    UData U W pool D D P (fun i => (W i).toTensorWalls) :=
  h.toELaws.data fr fit {
    ob hs a := fit hs a
    d hs a p := .of_on (fit hs a) (fit hs (fr.base.step a p)) ((h.laws hs).on a p)
    mul hs ht st a b := .of_on ((fit hs a).mul (fit ht b))
      (fit (un hs ht) (fr.add_union a b)) (h.action.on hs ht st a b)
  }

variable [∀ i, (C i).Reg] [Small.{1} ι] [UPTheory]

section

omit [∀ i, (C i).Linear KB]
variable {f g : ∀ i, (C i).Arr} {X : ∀ i, (C i).Ob}

private theorem left (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) (hx : UP.Fits U X) :
    UP.arr U (fun i => f i ⊚ g i * (X i).id) =
      UP.arr U f ⊚ UP.arr U g * (UP.ob U X).id := by
  rw [UP.arr_comp hf (hg.mul hx.id), UP.arr_mul hg hx.id, UP.arr_id hx]

private theorem right (hf : UP.FitsArr U f) (hx : UP.Fits U X) (hg : UP.FitsArr U g) :
    UP.arr U (fun i => f i ⊚ (X i).id * g i) =
      UP.arr U f ⊚ (UP.ob U X).id * UP.arr U g := by
  rw [UP.arr_comp hf (hx.id.mul hg), UP.arr_mul hx.id hg, UP.arr_id hx]

end

namespace UData

variable (h : UData U W pool D E P Y)
include h

theorem ultra_action :
    (ultra U W).toTensorWalls.RightAction pool D E (TensorWalls.ultra U Y) where
  on hs ht st a b := by
    have q := UP.arr_on (h.action.on hs ht st a b)
    rw [UP.ob_mul (h.fits hs a) (h.pad.ob ht b)] at q
    exact q
  iso hs ht st a b := UP.arr_iso (h.fits_mul hs ht st a b) (h.action.iso hs ht st a b)
  mul_unit hs a := (UP.arr_congr (h.action.mul_unit hs a)).trans (UP.arr_id (h.fits hs a))
  assoc hs ht hu st su tu a b c := by
    have hl := left
      (h.fits_mul (un hs ht) hu (Finset.disjoint_union_left.mpr ⟨su,tu⟩) (h.frame.add_union a b) c)
      (h.fits_mul hs ht st a b) (h.pad.ob hu c)
    have hr := right
      (h.fits_mul hs (un ht hu) (Finset.disjoint_union_right.mpr ⟨st,su⟩) a (h.frame.pad.add_union b c))
      (h.fits hs a) (h.pad.mul ht hu tu b c)
    exact hl.symm.trans ((UP.arr_congr (h.action.assoc hs ht hu st su tu a b c)).trans hr)
  d_left hs ht st a b p := by
    have hl := left (h.fits_mul hs ht st (h.frame.base.step a p) b)
      ((h.wall hs).fits_d a p) (h.pad.ob ht b)
    have hr := UP.arr_comp ((h.wall (un hs ht)).fits_d (h.frame.add_union a b)
      (h.frame.step_left p)) (h.fits_mul hs ht st a b)
    exact hl.symm.trans ((UP.arr_congr (h.action.d_left hs ht st a b p)).trans hr)
  d_right hs ht st a b p := by
    have hl := right (h.fits_mul hs ht st a (h.frame.pad.step b p))
      (h.fits hs a) (h.pad.d ht b p)
    have hr := UP.arr_comp ((h.wall (un hs ht)).fits_d (h.frame.add_union a b)
      (h.frame.step_right p)) (h.fits_mul hs ht st a b)
    exact hl.symm.trans ((UP.arr_congr (h.action.d_right hs ht st a b p)).trans hr)

theorem ultra_compat :
    (ultra U W).MarkCompat pool D E P (TensorWalls.ultra U Y) := by
  intro s t A B H u hs ht st a b g x
  have hl := left (h.fits_mul hs ht st (h.frame.mark a g) b)
    ((h.wall hs).fits_mark a g x) (h.pad.ob ht b)
  have hr := UP.arr_comp ((h.wall (un hs ht)).fits_mark (h.frame.add_union a b)
    (h.frame.grade_left g) x) (h.fits_mul hs ht st a b)
  exact hl.symm.trans ((UP.arr_congr (h.compat hs ht st a b g x)).trans hr)

theorem ultra_laws
    (g : ∀ ⦃s : Finset ℕ⦄, ↑s ⊆ pool →
      WallRep.MarkMulAtLimit U (D s) (P s) (fun i => (W i).mark s)) :
    (ultra U W).Laws pool D E P (TensorWalls.ultra U Y) where
  action := h.ultra_action
  compat := h.ultra_compat
  laws hs := (h.wall hs).laws
  markLaws hs := (h.wall hs).markLaws (g hs)
  linear hs := (h.wall hs).markLinear (h.linear hs)

end UData

theorem ELaws.ultra (h : ELaws U W pool D E P Y) (fr : Frame D E P)
    (fit : Bounded U W pool D) (pd : PadFits U pool E Y) :
    (ultra U W).Laws pool D E P (TensorWalls.ultra U Y) :=
  (h.data fr fit pd).ultra_laws fun _ hs => (h.markLaws hs).markMulAtLimit

theorem ultra_lex (h : ∀ᶠ i in (U : Filter ι), (W i).LexLaws pool D E P (Y i))
    (fr : Frame D E P) (fit : Bounded U W pool D) (pd : PadFits U pool E Y) :
    (ultra U W).LexLaws pool D E P (TensorWalls.ultra U Y) := by
  have g := ELaws.of_eventually (h.mono fun _ => LexLaws.toLaws)
  have d := g.data fr fit pd
  exact {
    toLaws := g.ultra fr fit pd
    lex hs := (d.wall hs).lex (.of_eventually (h.mono fun _ j => j.lex hs))
    markLex hs := (d.wall hs).markLex (.of_eventually (h.mono fun _ j => j.markLex hs))
  }

namespace EStandard

variable (h : EStandard U W pool D P) (fr : Frame D D P)
    (fit : Bounded U W pool D)
include h fr fit

theorem coverLaws :
    (ultra U W).CoverLaws pool D D P (ultra U W).toTensorWalls := by
  have d := h.data fr fit
  exact {
    toLaws := h.toELaws.ultra fr fit d.pad
    cover hs := (d.wall hs).cover (h.cover hs)
    markCover hs := (d.wall hs).markCover (h.markCover hs)
  }

theorem coherent :
    (ultra U W).toTensorWalls.Coherent pool D where
  toRightAction := (h.data fr fit).ultra_action
  unit := (UP.ob_congr h.sym.unit).trans (UP.ob_one U C)
  comm hs ht st a b := by
    have d := h.data fr fit
    have hl := UP.arr_comp (d.fits_mul ht hs st.symm b a) ((fit hs a).swap (fit ht b))
    rw [UP.arr_swap (fit hs a) (fit ht b)] at hl
    exact hl.symm.trans (UP.arr_congr (h.sym.comm hs ht st a b))

end EStandard
end C05.Padded
end OAI.NumberTheory.BSD.RADCOM
