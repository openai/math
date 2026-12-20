module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Block-diagonal calculus

`s.BlockDiag t f a` certifies that `a` is a typed block-diagonal
arrow, with blocks `f`. Compose such certificates, then use
`ha.eq hb` to prove equality from the component equations.

If composing such that intermediate stacks agree but aren't
syntactically identical, `ha.comp_of_eq hb e` takes the stack equality
as an extra argument. If comparing results between such stacks use
`ha.eq_of_eq hb es et`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

variable {C : Sheet} {ι : Type*} [Finite ι]
  {s t u v : C.Stack ι} {f g : ι → C.Arr} {a b : C.Arr}

/-- Typed block-diagonal arrow between stacks. -/
structure BlockDiag (s t : C.Stack ι) (f : ι → C.Arr) (a : C.Arr) : Prop where
  part (i) : f i :ₒ s.part i ⟶ t.part i
  diag : a = s.diag t f

theorem blockDiag (s t : C.Stack ι) (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    s.BlockDiag t f (s.diag t f) := ⟨hf, rfl⟩

namespace BlockDiag

@[wt_fwd] theorem on (ha : s.BlockDiag t f a) :
    a :ₒ s.total ⟶ t.total :=
  ha.diag.symm ▸ s.diag_on t f

attribute [wt_fwd] part

theorem inc (ha : s.BlockDiag t f a) (i : ι) : a ⊚ s.inc i = t.inc i ⊚ f i := by
  rw [ha.diag, diag_inc s t ha.part]

theorem pr (ha : s.BlockDiag t f a) (i : ι) : t.pr i ⊚ a = f i ⊚ s.pr i := by
  rw [ha.diag, pr_diag s t ha.part]

theorem of_inc (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (ha : a :ₒ s.total ⟶ t.total) (e : ∀ i, a ⊚ s.inc i = t.inc i ⊚ f i) :
    s.BlockDiag t f a :=
  ⟨hf, s.inc_ext ha (by wt) (fun i => by rw [e, diag_inc s t hf])⟩

theorem of_pr (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (ha : a :ₒ s.total ⟶ t.total) (e : ∀ i, t.pr i ⊚ a = f i ⊚ s.pr i) :
    s.BlockDiag t f a :=
  ⟨hf, t.pr_ext ha (by wt) (fun i => by rw [e, pr_diag s t hf])⟩

theorem eq (ha : s.BlockDiag t f a) (hb : s.BlockDiag t g b)
    (e : ∀ i, f i = g i) : a = b := by
  rw [ha.diag, hb.diag, funext e]

theorem eq_of_eq (ha : s.BlockDiag t f a) (hb : u.BlockDiag v g b)
    (es : s = u) (et : t = v) (e : ∀ i, f i = g i) : a = b := by
  subst u v
  exact ha.eq hb e

theorem id (s : C.Stack ι) :
    s.BlockDiag s (fun i => (s.part i).id) s.total.id :=
  ⟨by wt, s.diag_id.symm⟩

theorem comp (hb : t.BlockDiag u g b) (ha : s.BlockDiag t f a) :
    s.BlockDiag u (fun i => g i ⊚ f i) (b ⊚ a) :=
  ⟨by wt, by rw [ha.diag, hb.diag, diag_comp_diag s t u ha.part]⟩

theorem comp_of_eq (hb : v.BlockDiag u g b) (ha : s.BlockDiag t f a)
    (e : v = t) : s.BlockDiag u (fun i => g i ⊚ f i) (b ⊚ a) := by
  subst v
  exact hb.comp ha

theorem zero (s t : C.Stack ι) :
    s.BlockDiag t (fun i => (s.part i).zero (t.part i)) (s.total.zero t.total) :=
  ⟨by wt, (s.diag_zero t).symm⟩

theorem add (ha : s.BlockDiag t f a) (hb : s.BlockDiag t g b) :
    s.BlockDiag t (fun i => f i + g i) (a + b) := by
  refine ⟨by wt, ?_⟩
  rwₒ [diag_add, ha.diag, hb.diag]

theorem neg (ha : s.BlockDiag t f a) :
    s.BlockDiag t (fun i => -f i) (-a) :=
  ⟨by wt, by rw [ha.diag, diag_neg]⟩

theorem sub (ha : s.BlockDiag t f a) (hb : s.BlockDiag t g b) :
    s.BlockDiag t (fun i => f i - g i) (a - b) := ha.add hb.neg

theorem mono_iff (ha : s.BlockDiag t f a) :
    a.Mono ↔ ∀ i, (f i).Mono := by rw [ha.diag, mono_diag_iff s t ha.part]

theorem mono (ha : s.BlockDiag t f a) (h : ∀ i, (f i).Mono) : a.Mono := ha.mono_iff.mpr h

theorem epi_iff (ha : s.BlockDiag t f a) :
    a.Epi ↔ ∀ i, (f i).Epi := by rw [ha.diag, epi_diag_iff s t ha.part]

theorem epi (ha : s.BlockDiag t f a) (h : ∀ i, (f i).Epi) : a.Epi := ha.epi_iff.mpr h

theorem iso_iff (ha : s.BlockDiag t f a) :
    a.Iso ↔ ∀ i, (f i).Iso := by rw [ha.diag, iso_diag_iff s t ha.part]

theorem iso (ha : s.BlockDiag t f a) (h : ∀ i, (f i).Iso) : a.Iso := ha.iso_iff.mpr h

theorem exact_iff (ha : s.BlockDiag t f a) (hb : t.BlockDiag u g b) :
    Exact a b ↔ ∀ i, Exact (f i) (g i) := by
  rw [ha.diag, hb.diag, exact_diag_iff s t u ha.part hb.part]

theorem exact (ha : s.BlockDiag t f a) (hb : t.BlockDiag u g b)
    (h : ∀ i, Exact (f i) (g i)) : Exact a b := (ha.exact_iff hb).mpr h

theorem map (ha : s.BlockDiag t f a) (U : ι → C.Cut) :
    a.map (s.box U) = t.box (fun i => (f i).map (U i)) := by
  rw [ha.diag, map_diag_box s t ha.part]

theorem comap (ha : s.BlockDiag t f a) (U : ι → C.Cut) :
    a.comap (t.box U) = s.box (fun i => (f i).comap (U i)) := by
  rw [ha.diag, comap_diag_box s t ha.part]

variable [C.Tensor] {X Y : C.Ob}

theorem tensorRight (ha : s.BlockDiag t f a) (hb : b :ₒ X ⟶ Y) :
    (s.tensorRight X).BlockDiag (t.tensorRight Y) (fun i => f i * b) (a * b) :=
  ⟨by wt, by rw [tensorRight_diag s t ha.part hb, ha.diag]⟩

theorem tensorRight_id (ha : s.BlockDiag t f a) (X : C.Ob) :
    (s.tensorRight X).BlockDiag (t.tensorRight X) (fun i => f i * X.id) (a * X.id) :=
  ha.tensorRight (by wt)

theorem tensorLeft (ha : s.BlockDiag t f a) (hb : b :ₒ X ⟶ Y) :
    (s.tensorLeft X).BlockDiag (t.tensorLeft Y) (fun i => b * f i) (b * a) :=
  ⟨by wt, by rw [tensorLeft_diag s t ha.part hb, ha.diag]⟩

theorem tensorLeft_id (ha : s.BlockDiag t f a) (X : C.Ob) :
    (s.tensorLeft X).BlockDiag (t.tensorLeft X) (fun i => X.id * f i) (X.id * a) :=
  ha.tensorLeft (by wt)

end BlockDiag
end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
