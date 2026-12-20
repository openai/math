module
public import OAI.NumberTheory.BSD.RADCOM.Selector.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Sel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {I J Λ : Type} {D : Sheet} {W : D.Ob}


def pack (W : D.Ob) (S : Finset I) (f : I → D.El) : D.El :=
  (W.colsStack S).pack fun i => f i

lemma sel_pack (W : D.Ob) (f : I → D.El) (g : J → I) {T : Finset J}
    {S : Finset I} (h : ∀ i ∈ T, g i ∈ S) :
    (W.sel (fun i : T => (⟨_, h i i.prop⟩ : S))) (pack W S f) =
      pack W T (fun i => f (g i)) :=
  W.sel_pack _ _

lemma res_pack (W : D.Ob) (f : I → D.El) {S T : Finset I} (h : S ⊆ T) :
    W.colsRes h (pack W T f) = pack W S f :=
  W.sel_pack _ _

lemma cols_pack (p : W.End) (f : I → D.El) (S : Finset I) :
    (p.cols S).arr (pack W S f) = pack W S (fun i => p.arr (f i)) :=
  (W.colsStack S).diag_pack _ (fun _ => p.on) _


section
variable (W : D.Ob) (S : Finset I) (f g : I → D.El)

lemma pack_mem : pack W S f ∈ (W.cols S).full :=
  (W.colsStack S).pack_mem _

lemma pack_zero : pack W S 0 = 0 := (W.colsStack S).pack_zero

lemma pack_add : pack W S (f + g) = pack W S f + pack W S g :=
  (W.colsStack S).pack_add _ _

lemma pack_sub : pack W S (f - g) = pack W S f - pack W S g :=
  (W.colsStack S).pack_sub _ _

variable {W S f g}

lemma pack_congr (h : ∀ i ∈ S, f i = g i) : pack W S f = pack W S g :=
  congrArg (W.colsStack S).pack (funext fun i => h i i.prop)

lemma pack_pr (h : ∀ i, f i ∈ W.full) (i : S) :
    (W.colsStack S).pr i (pack W S f) = f i :=
  (W.colsStack S).pr_pack_of_mem (fun i => h i) i

lemma pack_ext (hf : ∀ i, f i ∈ W.full) (hg : ∀ i, g i ∈ W.full)
    (h : pack W S f = pack W S g) (i : I) (hi : i ∈ S) : f i = g i :=
  (pack_pr hf (⟨i, hi⟩ : S)).symm.trans (h ▸ pack_pr hg _)

lemma pack_ext_zero (hf : ∀ i, f i ∈ W.full) (h : pack W S f = 0) :
    ∀ i ∈ S, f i = 0 :=
  pack_ext (g := 0) hf (fun _ => Cut.zero_mem _) (h.trans (pack_zero W S).symm)

end

section
variable (sel : Selector W.End Λ) (K : Finset I → D.Cut) (t : Λ)

/-- Finite test passes (on one label). -/
structure Here (S : Finset I) (f : I → D.El) : Prop where
  fixed (i : I) : f i ∈ sel.cut {t}
  mem : pack W S f ∈ K S

/-- Global tuple on one label. -/
def Tuple (f : I → D.El) : Prop := ∀ S, Here sel K t S f

/-- Global tuple valued in endomorphisms. -/
def OpTuple (x : I → W.End) : Prop :=
  ∀ z : D.El, Tuple sel K t (fun i => (x i).arr z)

def piece (S : Finset I) : D.Cut :=
  K S ⊓ (sel.cols S).cut {t}

lemma piece_le (S : Finset I) : piece sel K t S ≤ (W.cols S).full :=
  inf_le_right.trans ((sel.cols S).cut_le_full _)

lemma map_piece (S : Finset I) (h : (sel.cols S).Stable (K S)) :
    ((sel {t}).cols S).arr.map (K S) = piece sel K t S :=
  h.map_eq _

end
variable {sel : Selector W.End Λ} {K : Finset I → D.Cut} {t : Λ}
variable {S : Finset I} {f g : I → D.El}

lemma pack_fixed (hf : ∀ i, f i ∈ sel.cut {t}) :
    pack W S f ∈ (sel.cols S).cut {t} := by
  rw [sel.cut_cols S]
  exact Stack.pack_mem_box _ (fun _ => hf _)

lemma Here.piece_mem (hf : Here sel K t S f) :
    pack W S f ∈ piece sel K t S :=
  ⟨hf.mem, pack_fixed hf.fixed⟩

lemma piece_unpack {x : D.El} (hx : x ∈ piece sel K t S) :
    ∃ f, Here sel K t S f ∧ pack W S f = x := by
  have hx₂ : x ∈ (sel.cols S).cut {t} := hx.2
  rw [sel.cut_cols S, Stack.mem_box] at hx₂
  let f (i) := if hi : i ∈ S then (W.colsStack S).pr ⟨i,hi⟩ x else 0
  have peq : pack W S f = x := by
    unfold pack
    exact (congrArg (W.colsStack S).pack
      (funext fun i => show f i = (W.colsStack S).pr i x from dite_eq_left i.prop)).trans
      ((W.colsStack S).pack_pr_of_mem hx₂.1)
  refine ⟨f, ⟨fun i => ?_, peq.symm ▸ hx.1⟩, peq⟩
  dsimp [f]
  split
  · exact hx₂.2 _
  · exact Cut.zero_mem _

lemma Here.full (hf : Here sel K t S f) (i) : f i ∈ W.full :=
  sel.cut_le_full _ (hf.fixed i)

lemma Tuple.fixed (hf : Tuple sel K t f) (i) : f i ∈ sel.cut {t} :=
  (hf ∅).fixed i

lemma Tuple.full (hf : Tuple sel K t f) (i) : f i ∈ W.full :=
  (hf ∅).full i

lemma Here.zero : Here sel K t S 0 where
  fixed _ := Cut.zero_mem _
  mem := by rw [pack_zero]; exact Cut.zero_mem _

lemma Tuple.zero : Tuple sel K t 0 :=
  fun _ => Here.zero

lemma Here.add (hf : Here sel K t S f) (hg : Here sel K t S g) :
    Here sel K t S (f + g) where
  fixed i := Cut.add_mem _ (hf.fixed i) (hg.fixed i)
  mem := by rw [pack_add]; exact Cut.add_mem _ hf.mem hg.mem

lemma Here.sub (hf : Here sel K t S f) (hg : Here sel K t S g) :
    Here sel K t S (f - g) where
  fixed i := Cut.sub_mem _ (hf.fixed i) (hg.fixed i)
  mem := by rw [pack_sub]; exact Cut.sub_mem _ hf.mem hg.mem

lemma Tuple.add (hf : Tuple sel K t f) (hg : Tuple sel K t g) :
    Tuple sel K t (f + g) :=
  fun S => (hf S).add (hg S)

lemma Tuple.sub (hf : Tuple sel K t f) (hg : Tuple sel K t g) :
    Tuple sel K t (f - g) :=
  fun S => (hf S).sub (hg S)

def Separates (sel : Selector W.End Λ) (K : Finset I → D.Cut) (t : Λ)
    (S : Finset I) : Prop :=
  ∀ ⦃f⦄, Tuple sel K t f → (∀ i ∈ S, f i = 0) → ∀ i, f i = 0

lemma Separates.ext (h : Separates sel K t S)
    (hf : Tuple sel K t f) (hg : Tuple sel K t g) (he : ∀ i ∈ S, f i = g i) (i) :
    f i = g i :=
  sub_eq_zero.mp (h (hf.sub hg) (fun j hj => sub_eq_zero.mpr (he j hj)) i)


lemma end_ext {p q : W.End} (h : ∀ z, p.arr z = q.arr z) : p = q :=
  Ob.Hom.ext <| Arr.ext (p.on.src.trans q.on.src.symm)
    (p.on.tgt.trans q.on.tgt.symm) h

variable {x y : I → W.End}

lemma Separates.op_ext (h : Separates sel K t S)
    (hx : OpTuple sel K t x) (hy : OpTuple sel K t y) (he : ∀ i ∈ S, x i = y i) (i) :
    x i = y i :=
  end_ext fun z => h.ext (hx z) (hy z) (fun j hj => by rw [he j hj]) i

lemma OpTuple.fixed (hx : OpTuple sel K t x) (i) :
    sel {t} * x i = x i := by
  refine end_ext fun z => ?_
  rw [Ob.Hom.arr_mul]
  exact sel.mem_cut.mp ((hx z).fixed i)

end OAI.NumberTheory.BSD.RADCOM.C11.XY
