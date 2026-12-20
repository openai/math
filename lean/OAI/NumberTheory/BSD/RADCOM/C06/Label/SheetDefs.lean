module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable (L : Label X.End α)

/-- Arrow projecting to an event. -/
def proj (s : Set α) : C.Arr := (L.event s).arr

/-- Image of the event projector. -/
def cut (s : Set α) : C.Cut := (L.proj s).im

/-- Cut stable by all event projectors. -/
structure Stable (U : C.Cut) : Prop where
  le_full : U ≤ X.full
  map_le (s) : (L.proj s).map U ≤ U

/-- Arrow intertwines all event projectors. -/
structure Intertwines (M : Label Y.End α) (f : C.Arr) : Prop where
  on : f :ₒ X ⟶ Y
  comm (s) : f ⊚ L.proj s = M.proj s ⊚ f

/-- Heterogeneous equality (across object index). -/
structure Same (M : Label Y.End α) : Prop where
  obj : X = Y
  proj_eq (s) : L.proj s = M.proj s

section Ops
variable [Nonempty α]

/-- Transfer along equality X = Y, otherwise unspecified. -/
def rehost (Y : C.Ob) : Label Y.End α :=
  pick (fun J ↦ L.Same J) (fun _ ↦ inferInstance)

/-- Pull back along a mono with stable image, otherwise unspecified. -/
def pull (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J ↦ J.Intertwines L f) (fun _ ↦ inferInstance)

/-- Push along an epi with stable kernel, otherwise unspecified.
Also use this to transport by an iso. -/
def push (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J ↦ L.Intertwines J f) (fun _ ↦ inferInstance)

/-- Restrict to stable cut. -/
def sub [C.Reg] (U : C.Cut) : Label (X.sub U).End α :=
  L.pull _ (X.incl U)

/-- Induce modulo stable cut. -/
def quot [C.Coker] (U : C.Cut) : Label (X.quot U).End α :=
  L.push _ (X.proj U)

/-- Induce on a cell with stable endpoints. -/
def cell [C.Ab] (lo hi : C.Cut) : Label (X.cell lo hi).End α :=
  (L.sub hi).quot ((X.incl hi).comap lo)

/-- Cylinder on tensor product, appending a factor on the right.
Use with multiplicative length. -/
def tensorRight [C.Tensor] (Y : C.Ob) : Label (X * Y).End α :=
  pick (fun J ↦ ∀ s, J.proj s = L.proj s * Y.id) (fun _ ↦ inferInstance)

/-- Cylinder on tensor product, appending a factor on the left.
Use with multiplicative length. -/
def tensorLeft [C.Tensor] (Y : C.Ob) : Label (Y * X).End α :=
  pick (fun J ↦ ∀ s, J.proj s = Y.id * L.proj s) (fun _ ↦ inferInstance)

/-- Pair of cylinder labels, one from each factor.
Use with multiplicative length and assuming completeness and standard Borel. -/
def tensor [C.Tensor] [Nonempty β] (M : Label Y.End β) : Label (X * Y).End (α × β) :=
  (L.tensorRight Y).pair (M.tensorLeft X)

end Ops

@[simp] lemma arr_event (s) : (L.event s).arr = L.proj s := rfl
lemma on_proj (s) : L.proj s :ₒ X ⟶ X := (L.event s).on
@[simp] lemma src_proj (s) : (L.proj s).src = X := (L.on_proj s).src
@[simp] lemma tgt_proj (s) : (L.proj s).tgt = X := (L.on_proj s).tgt
@[simp] lemma im_proj (s) : (L.proj s).im = L.cut s := rfl

lemma ext_proj {L M : Label X.End α}
    (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L = M :=
  ext fun s hs ↦ Ob.Hom.ext (h s hs)

lemma ext_proj' {L M : Label X.End α}
    (h : ∀ s, L.proj s = M.proj s) : L = M :=
  ext_proj fun s _ ↦ h s

namespace Same

@[refl] lemma refl : L.Same L := ⟨rfl, fun _ ↦ rfl⟩

variable {L} {M : Label Y.End α} {N : Label Z.End α}

@[symm] lemma symm (h : L.Same M) : M.Same L :=
  ⟨h.obj.symm, fun _ ↦ (h.proj_eq _).symm⟩

lemma trans (h : L.Same M) (h' : M.Same N) : L.Same N :=
  ⟨h.obj.trans h'.obj, fun _ ↦ (h.proj_eq _).trans (h'.proj_eq _)⟩

instance : Trans (Same (X := X) (Y := Y) (α := α)) (Same (Y := Z)) Same := ⟨trans⟩

lemma eq {M : Label X.End α} (h : L.Same M) : L = M := ext_proj' h.proj_eq

lemma of_eq {M : Label X.End α} (h : L = M) : L.Same M := h ▸ refl _

@[simp] lemma iff_eq {M : Label X.End α} : L.Same M ↔ L = M :=
  ⟨eq, of_eq⟩

lemma mk' (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L.Same M := by
  have : X = Y := by simpa using congrArg Arr.src (h _ .univ)
  subst Y
  exact of_eq (ext_proj h)

lemma cut_eq (h : L.Same M) (s) : L.cut s = M.cut s :=
  congrArg Arr.im (h.proj_eq _)

lemma law_eq (h : L.Same M) : L.law = M.law := by
  cases h.obj
  rw [h.eq]

@[elab_as_elim] lemma recRefl
    {motive : (Y : C.Ob) → (M : Label Y.End α) → L.Same M → Prop}
    (refl : motive X L (.refl _)) (h : L.Same M) : motive Y M h := by
  cases h.obj
  cases h.eq
  exact refl

end Same

variable [Nonempty α]

lemma rehost_same (h : X = Y) : (L.rehost Y).Same L := by
  subst Y
  apply Same.symm
  exact pick_spec ⟨L, .refl _⟩

lemma proj_rehost (h : X = Y) (s) : (L.rehost Y).proj s = L.proj s :=
  (L.rehost_same h).proj_eq s

@[simp] lemma rehost_self : L.rehost X = L := (L.rehost_same rfl).eq

end Label
end OAI.NumberTheory.BSD.RADCOM
