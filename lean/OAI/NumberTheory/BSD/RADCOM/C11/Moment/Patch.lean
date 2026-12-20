module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Ribbon
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.BlockDiag

/-!
# Pasting ribbons

Given a selector on each frame of a shell, we can split into
components simultaneously in all charts with suitable naturality.
Then we can patch together ribbons by taking direct sums along
these components. This preserves all the laws (tightness, mono, epi,
commuting squares) and preserves constant frames and arrows literally.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet
open scoped Classical

variable {C : Sheet}

structure Patch (S : Shell C) (ι : Type) where
  sel (A : S.F) : Selector (S.η A).End ι
  q : S.Shapes

namespace Patch
variable [C.Ab] {S : Shell C} {ι : Type}
variable (P : Patch S ι)

structure Law (d : Chart S ℝ) : Prop where
  law : d.Law
  full : d.Full P.q
  integral {A} (h : S.Ok A) (E) : d.Integral A A ((P.sel A) E).arr
  natural {A B f} (hf : d.Rational A B f) : (P.sel A).Intertwines (P.sel B) f

def piece (A : S.F) (i : ι) : S.F :=
  P.q.sub A ((P.sel A).cut {i})

variable [Finite ι] {d : Chart S ℝ} {P}

theorem Law.split (h : P.Law d) {A} (ha : S.Ok A) :
    d.Stable (P.sel A).stack (P.piece A) A := by
  have inc (i) : d.Tight (P.piece A i) A ((P.sel A).stack.inc i) := by
    rw [Selector.stack_inc]
    exact h.full.incl ((h.integral ha {i}).im h.law)
  refine ⟨ha, rfl, fun i => (inc i).toIntegral, fun i => ?_⟩
  apply ((inc i).integral_post h.law ((P.sel A).stack.mono_inc i) ?_).mp
  · rw [Selector.stack_inc_pr]
    exact h.integral ha _
  · rw [← (inc i).on.src]; wt

variable [Nonempty ι] (P)


def pile (a : ι → S.F) : C.Stack ι :=
  if a = fun _ => a Classical.ofNonempty then (P.sel (a Classical.ofNonempty)).stack
  else stack (fun i => (P.sel (a i)).stack.part i)

def obj (a : ι → S.F) : S.F :=
  if a = fun _ => a Classical.ofNonempty then a Classical.ofNonempty
  else P.q.total (a Classical.ofNonempty) (P.pile a) (fun i => P.piece (a i) i)

@[simp] theorem pile_const (A : S.F) : P.pile (fun _ => A) = (P.sel A).stack := ite_eq_left rfl
@[simp] theorem obj_const (A : S.F) : P.obj (fun _ => A) = A := ite_eq_left rfl

@[wt] theorem pile_part (a : ι → S.F) (i) :
    (P.pile a).part i = (P.sel (a i)).stack.part i := by
  rw [pile]
  split_ifs with h
  · rw [h]
  · rfl

variable {P}
theorem Law.paste (h : P.Law d) {a : ι → S.F} (ha : ∀ i, S.Ok (a i)) :
    d.Stable (P.pile a) (fun i => P.piece (a i) i) (P.obj a) := by
  rw [obj]
  split_ifs with e
  · rw [e,pile_const]
    exact h.split (ha _)
  · refine h.full.total h.law (ha _) (fun i => (h.split (ha i)).ok_part i) (fun i => ?_)
    exact (P.pile_part _ _).trans ((h.split (ha i)).part i)

variable (P)

/-- Selector component of a map. -/
def part (A B : S.F) (f : C.Arr) (i : ι) : C.Arr :=
  (P.sel B).stack.pr i ⊚ f ⊚ (P.sel A).stack.inc i

def map (a b : ι → S.F) (f : ι → C.Arr) : C.Arr :=
  (P.pile a).diag (P.pile b) (fun i => P.part (a i) (b i) (f i) i)

namespace Law
variable {P} (h : P.Law d)
include h

omit [Nonempty ι] in
theorem part {A B f} (hf : d.Rational A B f) :
    (P.sel A).stack.BlockDiag (P.sel B).stack (P.part A B f) f where
  part i := by unfold Patch.part; have := hf.on; wt
  diag := (Stack.diag_of_intertwines _ _ (by
    simp only [Selector.selector_stack]
    exact h.natural hf)).symm

omit [Nonempty ι] in
theorem part_comp {A B E g f} (hg : d.Rational B E g) (hf : d.Rational A B f) (i) :
    P.part A E (g ⊚ f) i = P.part B E g i ⊚ P.part A B f i := by
  have both := (h.part hg).comp (h.part hf)
  rw [Patch.part, both.inc, ← Arr.comp_assoc, Stack.pr_inc]
  exact Arr.id_comp (both.part i).tgt

theorem map_const {A B f} (hf : d.Rational A B f) :
    P.map (fun _ => A) (fun _ => B) (fun _ => f) = f := by
  rw [Patch.map, pile_const, pile_const]
  exact (h.part hf).diag.symm

variable {a b e : ι → S.F} {f g : ι → C.Arr}

section
variable (hf : ∀ i, d.Rational (a i) (b i) (f i))
include hf

theorem diag :
    (P.pile a).BlockDiag (P.pile b)
      (fun i => P.part (a i) (b i) (f i) i) (P.map a b f) where
  part i := by rw [pile_part, pile_part]; exact (h.part (hf i)).part i
  diag := rfl

theorem map_on : P.map a b f :ₒ S.η (P.obj a) ⟶ S.η (P.obj b) := by
  rw [← (h.paste (fun i => (hf i).ok_src)).total,
      ← (h.paste (fun i => (hf i).ok_tgt)).total]
  exact (h.diag hf).on

theorem mono (hm : ∀ i, (f i).Mono) : (P.map a b f).Mono :=
  (h.diag hf).mono fun i => (h.part (hf i)).mono_iff.mp (hm i) i

theorem epi (hm : ∀ i, (f i).Epi) : (P.map a b f).Epi :=
  (h.diag hf).epi fun i => (h.part (hf i)).epi_iff.mp (hm i) i

end

theorem comp (hg : ∀ i, d.Rational (b i) (e i) (g i))
    (hf : ∀ i, d.Rational (a i) (b i) (f i)) :
    P.map b e g ⊚ P.map a b f = P.map a e (fun i => g i ⊚ f i) :=
  ((h.diag hg).comp (h.diag hf)).eq
    (h.diag (fun i => (hg i).comp h.law (hf i)))
    (fun i => (h.part_comp (hg i) (hf i) i).symm)

theorem tight (hf : ∀ i, d.Tight (a i) (b i) (f i)) :
    d.Tight (P.obj a) (P.obj b) (P.map a b f) := by
  refine (h.paste (fun i => (hf i).ok_src)).tight_diag h.law
    (h.paste (fun i => (hf i).ok_tgt)) (fun i => ?_)
  let bd := h.part (hf i).toRational
  refine ((h.split (hf i).ok_src).tight_diag_iff h.law (h.split (hf i).ok_tgt)
    bd.part).mp ?_ i
  rw [← bd.diag]
  exact hf i


theorem im_glue {A : S.F} (hb : ∀ i, b i = A)
    (hf : ∀ i, d.Rational (a i) (b i) (f i)) :
    (P.map a b f).im = (P.sel A).glue (fun i => (f i).im) := by
  obtain rfl := funext hb
  have bd := h.diag hf
  rw [bd.diag, Stack.im_diag _ _ bd.part, pile_const, Selector.glue_eq_box]
  refine congrArg _ (funext fun i => ?_)
  have piece := h.part (hf i)
  have whole := (congrArg Arr.im piece.diag).trans (Stack.im_diag _ _ piece.part)
  rw [whole, Stack.map_pr_box]
  intro j
  rw [← (piece.part j).tgt]
  exact Arr.im_le_full _

theorem ker_glue {A : S.F} (ha : ∀ i, a i = A)
    (hf : ∀ i, d.Rational (a i) (b i) (f i)) :
    (P.map a b f).ker = (P.sel A).glue (fun i => (f i).ker) := by
  obtain rfl := funext ha
  have bd := h.diag hf
  rw [bd.diag, Stack.ker_diag _ _ bd.part, pile_const, Selector.glue_eq_box]
  refine congrArg _ (funext fun i => ?_)
  have piece := h.part (hf i)
  have whole := (congrArg Arr.ker piece.diag).trans (Stack.ker_diag _ _ piece.part)
  rw [whole, Stack.map_pr_box]
  intro j
  rw [← (piece.part j).src]
  exact Arr.ker_le_full _

theorem const {A B : S.F} {F : C.Arr} (ha : ∀ i, a i = A) (hb : ∀ i, b i = B)
    (hf : ∀ i, f i = F) (hr : d.Rational A B F) :
    P.map a b f = F := by
  rw [funext ha, funext hb, funext hf]
  exact h.map_const hr

end Law

theorem obj_const' {a : ι → S.F} {A} (ha : ∀ i, a i = A) : P.obj a = A := by
  rw [funext ha, obj_const]

/-- Paste a ribbon family. -/
def ribbon (r : ι → Ribbon C S.F) : Ribbon C S.F where
  Y := P.obj fun i => (r i).Y
  P p := P.obj fun i => (r i).P p
  N n := P.obj fun i => (r i).N n
  S p := P.obj fun i => (r i).S p
  Q n := P.obj fun i => (r i).Q n
  a p := P.map (fun i => (r i).S p) (fun i => (r i).P p) (fun i => (r i).a p)
  f p := P.map (fun i => (r i).S p) (fun i => (r i).Y) (fun i => (r i).f p)
  g n := P.map (fun i => (r i).Y) (fun i => (r i).Q n) (fun i => (r i).g n)
  b n := P.map (fun i => (r i).N n) (fun i => (r i).Q n) (fun i => (r i).b n)
  c p n := P.map (fun i => (r i).P p) (fun i => (r i).N n) (fun i => (r i).c p n)

theorem Law.exact {P : Patch S ι} (h : P.Law d) {r : ι → Ribbon C S.F}
    (hr : ∀ i, (r i).Exact d)
    (hc : ∀ p n i, d.Rational ((r i).P p) ((r i).N n) ((r i).c p n)) :
    (P.ribbon r).Exact d where
  mono_a p := h.mono (fun i => ((hr i).tight_a p).toRational) (fun i => (hr i).mono_a p)
  epi_f p := h.epi (fun i => ((hr i).tight_f p).toRational) (fun i => (hr i).epi_f p)
  mono_g n := h.mono (fun i => ((hr i).tight_g n).toRational) (fun i => (hr i).mono_g n)
  epi_b n := h.epi (fun i => ((hr i).tight_b n).toRational) (fun i => (hr i).epi_b n)
  tight_a p := h.tight (fun i => (hr i).tight_a p)
  tight_f p := h.tight (fun i => (hr i).tight_f p)
  tight_g n := h.tight (fun i => (hr i).tight_g n)
  tight_b n := h.tight (fun i => (hr i).tight_b n)
  on_c p n := h.map_on (hc p n)
  eq p n := by
    have ha i := ((hr i).tight_a p).toRational
    dsimp only [ribbon]
    rw [h.comp (fun i => ((hr i).tight_g n).toRational)
          (fun i => ((hr i).tight_f p).toRational), h.comp (hc p n) ha,
        h.comp (fun i => ((hr i).tight_b n).toRational)
          (fun i => (hc p n i).comp h.law (ha i))]
    exact congrArg _ (funext fun i => (hr i).eq p n)

end Patch
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
