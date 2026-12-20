module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Grid morphisms and stable cuts

The underlying grid is a graph of vertices and active edges in the domain,
so this closely parallels the `Sheet.Table` API. We adapt those proofs directly
(using unbundled domain predicates and no closure hypothesis where irrelevant).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {D : GridDom}
  {W V : Grid T C} {f g : Face → HMat ℕ → C.Arr}
  {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T} {p : Wall ℤ}

namespace Grid
open Sheet.Arr Sheet.Ob

variable {Z : Grid T C}

/-! ## Working edgewise -/

theorem Hom.src (h : W.Hom D V f) (s : D.Active e) :
    f e.srcF e.srcA :ₒ W.X e.srcF e.srcA ⟶ V.X e.srcF e.srcA :=
  h.on s.srcF s.srcA

theorem Hom.tgt (h : W.Hom D V f) (d : D.Closed) (s : D.Active e) :
    f e.tgtF e.tgtA :ₒ W.X e.tgtF e.tgtA ⟶ V.X e.tgtF e.tgtA :=
  h.on s.tgtF (s.tgtA d)

theorem Hom.d (h : W.Hom D V f) (n : D.Node F) (a : D.Valid A) (s : D.Step p) :
    f F (A + p.wt) ⊚ W.d F p A = V.d F p A ⊚ f F A :=
  h.comm (.wall n a s)

theorem Hom.mark (h : W.Hom D V f) {t} (n : D.Node F) (a : D.Valid A)
    (b : D.Allows B) (ht : t ∈ T.H B) :
    f F (A + B) ⊚ W.mark F B A t = V.mark F B A t ⊚ f F A :=
  h.comm (.mark n a b ht)

theorem Hom.res (h : W.Hom D V f) (n : D.Node F) (m : D.Node G) (r : G.Refines F)
    (a : D.Valid A) :
    f G A ⊚ W.res F G A = V.res F G A ⊚ f F A :=
  h.comm (.res n m r a)

theorem Hom.wall (h : W.Hom D V f) (n : D.Node F) :
    (W.wall F).Hom D.toWallDom (V.wall F) (f F) where
  on := h.on n
  comm := h.d n

theorem Iso.wall (h : W.Iso D V f) (n : D.Node F) :
    (W.wall F).Iso D.toWallDom (V.wall F) (f F) where
  toHom := h.toHom.wall n
  iso := h.iso n

theorem Hom.intertwine (h : W.Hom D V f) (n : D.Node F) :
    MarkMap.Intertwine (T := T) (W.mark F) D.toWallDom D.Allows (V.mark F) (f F) :=
  fun _ _ _ => h.mark n

/-! ## Hom arithmetic -/

theorem Hom.congr (h : W.Hom D V f) (d : D.Closed)
    (k : ∀ ⦃F A⦄, D.Node F → D.Valid A → f F A = g F A) :
    W.Hom D V g where
  on n a := k n a ▸ h.on n a
  comm s := by rw [← k s.srcF s.srcA, ← k s.tgtF (s.tgtA d)]; exact h.comm s

theorem Iso.congr (h : W.Iso D V f) (d : D.Closed)
    (k : ∀ ⦃F A⦄, D.Node F → D.Valid A → f F A = g F A) :
    W.Iso D V g where
  toHom := h.toHom.congr d k
  iso n a := k n a ▸ h.iso n a

theorem Hom.id (w : W.Typed D) :
    W.Hom D W (fun F A => (W.X F A).id) where
  on _ _ := by wt
  comm s := by rw [id_comp (w s).tgt, comp_id (w s).src]

theorem Iso.refl (w : W.Typed D) :
    W.Iso D W (fun F A => (W.X F A).id) where
  toHom := .id w
  iso _ _ := by wt

theorem Hom.comp (g' : V.Hom D Z g) (f' : W.Hom D V f) :
    W.Hom D Z (fun F A => g F A ⊚ f F A) where
  on n a := (g'.on n a).comp (f'.on n a)
  comm s := by rw [comp_assoc, f'.comm s, ← comp_assoc, g'.comm s, comp_assoc]

theorem Iso.trans (h : W.Iso D V f) (k : V.Iso D Z g) :
    W.Iso D Z (fun F A => g F A ⊚ f F A) where
  toHom := k.toHom.comp h.toHom
  iso n a := (k.iso n a).comp (h.iso n a) ((h.on n a).tgt.trans (k.on n a).src.symm)

theorem Iso.symm (h : W.Iso D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D) :
    V.Iso D W (fun F A => (f F A).inv) where
  on n a := by have := h.on n a; wt
  comm s := by
    apply WallRep.inv_square (h.iso s.srcF s.srcA) (h.iso s.tgtF (s.tgtA d)) (h.comm s)
    · exact (w s).tgt.trans (h.tgt d s).src.symm
    · exact (v s).src.trans (h.src s).tgt.symm
  iso n a := (h.iso n a).inv

theorem Hom.zero (w : W.Typed D) (v : V.Typed D) :
    W.Hom D V (fun F A => (W.X F A).zero (V.X F A)) where
  on _ _ := by wt
  comm s := by rw [zero_comp, comp_zero, (w s).src, (v s).tgt]

theorem Hom.par (h : W.Hom D V f) (k : W.Hom D V g) (n : D.Node F) (a : D.Valid A) :
    (f F A).Par (g F A) := by
  have := h.on n a
  have := k.on n a
  wt

theorem Hom.neg (h : W.Hom D V f) : W.Hom D V (fun F A => -f F A) where
  on n a := by have := h.on n a; wt
  comm s := by rw [neg_comp, comp_neg, h.comm s]

theorem Hom.add (h : W.Hom D V f) (k : W.Hom D V g) (d : D.Closed) :
    W.Hom D V (fun F A => f F A + g F A) where
  on n a := ⟨(h.on n a).src, (h.on n a).tgt⟩
  comm s := by
    rw [add_comp (h.par k s.tgtF (s.tgtA d)), comp_add _ (h.par k s.srcF s.srcA),
      h.comm s, k.comm s]

theorem Hom.sub (h : W.Hom D V f) (k : W.Hom D V g) (d : D.Closed) :
    W.Hom D V (fun F A => f F A - g F A) :=
  h.add k.neg d

/-! ## Cancellation -/

theorem Hom.cancel_mono (g' : V.Hom D Z g) (d : D.Closed) (v : V.Typed D)
    (m : ∀ ⦃F A⦄, D.Node F → D.Valid A → (g F A).Mono)
    (t : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A :ₒ W.X F A ⟶ V.X F A))
    (h : W.Hom D Z (fun F A => g F A ⊚ f F A)) :
    W.Hom D V f where
  on n a := t n a
  comm s := by
    have := t s.tgtF (s.tgtA d)
    have := g'.tgt d s
    have := v s
    apply (m s.tgtF (s.tgtA d)).cancel (by wt) (by wt)
    rw [← comp_assoc, h.comm s, ← comp_assoc, ← g'.comm s, comp_assoc]

theorem Hom.cancel_epi (f' : W.Hom D V f) (v : V.Typed D)
    (m : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A).Epi)
    (t : ∀ ⦃F A⦄, D.Node F → D.Valid A → (g F A :ₒ V.X F A ⟶ Z.X F A))
    (h : W.Hom D Z (fun F A => g F A ⊚ f F A)) :
    V.Hom D Z g where
  on n a := t n a
  comm s := by
    have := t s.srcF s.srcA
    have := f'.src s
    have := v s
    apply (m s.srcF s.srcA).cancel (by wt) (by wt)
    rw [comp_assoc, ← f'.comm s, ← comp_assoc, h.comm s, comp_assoc]

theorem Hom.into (f' : W.Hom D Z f) (g' : V.Hom D Z g) (d : D.Closed) (v : V.Typed D)
    (m : ∀ ⦃F A⦄, D.Node F → D.Valid A → (g F A).Mono)
    (le : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A).im ≤ (g F A).im) :
    W.Hom D V (fun F A => (f F A).into (g F A)) := by
  refine g'.cancel_mono d v m ?_ (f'.congr d ?_)
  · intro F A n a
    have := f'.on n a
    have := g'.on n a
    wt
  · intro F A n a
    have := f'.on n a
    have := g'.on n a
    exact (comp_into (m n a) (by wt) (le n a)).symm

theorem Hom.outOf (g' : W.Hom D Z g) (f' : W.Hom D V f) (d : D.Closed) (v : V.Typed D)
    (m : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A).Epi)
    (le : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A).ker ≤ (g F A).ker) :
    V.Hom D Z (fun F A => (g F A).outOf (f F A)) := by
  refine f'.cancel_epi v m ?_ (g'.congr d ?_)
  · intro F A n a
    have := f'.on n a
    have := g'.on n a
    wt
  · intro F A n a
    have := f'.on n a
    have := g'.on n a
    exact (outOf_comp (m n a) (by wt) (le n a)).symm

/-! ## Stable cuts -/

variable {U P : Face → HMat ℕ → C.Cut}

theorem Stable.congr (h : W.Stable D U) (d : D.Closed)
    (k : ∀ ⦃F A⦄, D.Node F → D.Valid A → U F A = P F A) :
    W.Stable D P where
  le n a := k n a ▸ h.le n a
  map s := by rw [← k s.srcF s.srcA, ← k s.tgtF (s.tgtA d)]; exact h.map s

theorem Stable.bot (W : Grid T C) (D : GridDom) : W.Stable D (fun _ _ => ⊥) where
  le _ _ := bot_le
  map _ := by rw [map_bot]

theorem Stable.full (w : W.Typed D) : W.Stable D (fun F A => (W.X F A).full) where
  le _ _ := le_rfl
  map s := by have := w s; wt

theorem Stable.inf (u : W.Stable D U) (p : W.Stable D P) :
    W.Stable D (fun F A => U F A ⊓ P F A) where
  le n a := inf_le_left.trans (u.le n a)
  map s := le_inf ((map_mono _ inf_le_left).trans (u.map s))
    ((map_mono _ inf_le_right).trans (p.map s))

theorem Stable.sup (u : W.Stable D U) (p : W.Stable D P) :
    W.Stable D (fun F A => U F A ⊔ P F A) where
  le n a := sup_le (u.le n a) (p.le n a)
  map s := by rw [map_sup]; exact sup_le_sup (u.map s) (p.map s)

theorem Hom.map (h : W.Hom D V f) (u : W.Stable D U) :
    V.Stable D (fun F A => (f F A).map (U F A)) where
  le n a := by have := h.on n a; wt
  map s := by
    rw [← map_comp, ← h.comm s, map_comp]
    exact map_mono _ (u.map s)

theorem Hom.comap (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) (u : V.Stable D U) :
    W.Stable D (fun F A => (f F A).comap (U F A)) where
  le n a := by have := h.on n a; wt
  map s := by
    have := w s
    have := h.tgt d s
    rwₒ [← map_le_iff_le_comap, ← map_comp, h.comm s, map_comp, map_comap]
    exact (map_mono _ inf_le_right).trans (u.map s)

theorem Hom.ker (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) :
    W.Stable D (fun F A => (f F A).ker) :=
  h.comap d w (.bot ..)

theorem Hom.im (h : W.Hom D V f) : V.Stable D (fun F A => (f F A).im) where
  le n a := by have := h.on n a; wt
  map s := by rw [← im_comp, ← h.comm s, im_comp]; exact map_le_im ..

/-! ## Stable subobjects and quotients -/

section
variable [C.Reg]

theorem Typed.sub (w : W.Typed D) (U) : (W.sub U).Typed D := by
  intro e s
  rw [sub_arrow]
  exact (w s).subMap _ _

theorem incl_mono (W : Grid T C) (U F A) : (W.incl U F A).Mono :=
  Ob.mono_incl ..

theorem Stable.incl (u : W.Stable D U) (w : W.Typed D) :
    (W.sub U).Hom D W (W.incl U) where
  on _ _ := by rw [Grid.incl, sub_X]; wt
  comm s := by rw [sub_arrow]; exact (w s).incl_subMap (u.map s)

theorem Hom.subMap (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D)
    (u : W.Stable D U) (p : V.Stable D P)
    (le : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A).map (U F A) ≤ P F A) :
    (W.sub U).Hom D (V.sub P) (fun F A => (f F A).subMap (U F A) (P F A)) := by
  refine (p.incl v).cancel_mono d (v.sub P) (fun _ _ _ _ => incl_mono ..)
    (fun _ _ n a => (h.on n a).subMap ..) ?_
  apply (h.comp (u.incl w)).congr d
  intro F A n a
  exact ((h.on n a).incl_subMap (le n a)).symm

end

section
variable [C.Coker]

theorem Typed.quot (w : W.Typed D) (U) : (W.quot U).Typed D := by
  intro e s
  rw [quot_arrow]
  exact (w s).quotMap _ _

theorem proj_epi (W : Grid T C) (U F A) : (W.proj U F A).Epi :=
  Ob.epi_proj ..

theorem Stable.proj (u : W.Stable D U) (w : W.Typed D) :
    W.Hom D (W.quot U) (W.proj U) where
  on _ _ := by rw [Grid.proj, quot_X]; wt
  comm s := by rw [quot_arrow]; exact ((w s).quotMap_proj (u.map s)).symm

theorem Hom.quotMap (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D)
    (u : W.Stable D U) (p : V.Stable D P)
    (le : ∀ ⦃F A⦄, D.Node F → D.Valid A → (f F A).map (U F A) ≤ P F A) :
    (W.quot U).Hom D (V.quot P) (fun F A => (f F A).quotMap (U F A) (P F A)) := by
  refine (u.proj w).cancel_epi (w.quot U) (fun _ _ _ _ => proj_epi ..)
    (fun _ _ n a => (h.on n a).quotMap ..) ?_
  apply ((p.proj v).comp h).congr d
  intro F A n a
  exact ((h.on n a).quotMap_proj (le n a)).symm

end

/-! ## Tensoring with a fixed object -/

section
variable [C.Tensor] {X Y : C.Ob} {r : C.Arr}

theorem Typed.tensorLeft (w : W.Typed D) (X) : (W.tensorLeft X).Typed D := by
  intro e s
  rw [tensorLeft_arrow, tensorLeft_X, tensorLeft_X]
  have := w s
  wt

theorem Hom.tensorLeft (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D)
    (hr : r :ₒ X ⟶ Y) :
    (W.tensorLeft X).Hom D (V.tensorLeft Y) (fun F A => r * f F A) where
  on n a := by
    rw [tensorLeft_X, tensorLeft_X]
    have := h.on n a
    wt
  comm s := by
    have := w s
    have := v s
    have := h.src s
    have := h.tgt d s
    rwₒ [tensorLeft_arrow, tensorLeft_arrow, ← comp_mul_comp, ← comp_mul_comp,
      h.comm s, comp_id, id_comp]

theorem Iso.tensorLeft (h : W.Iso D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D)
    (hr : r :ₒ X ⟶ Y) (ir : r.Iso) :
    (W.tensorLeft X).Iso D (V.tensorLeft Y) (fun F A => r * f F A) where
  toHom := h.toHom.tensorLeft d w v hr
  iso n a := ir.mul (h.iso n a)

theorem Iso.swapLeft (w : W.Typed D) (X : C.Ob) :
    (W.tensorLeft X).Iso D (W.tensorRight X) (fun F A => X.swap (W.X F A)) where
  on _ _ := swap_on ..
  comm s := by
    rw [tensorLeft_arrow, tensorRight_arrow]
    exact swap_nat_on (by wt) (w s)
  iso _ _ := iso_swap ..

theorem tensorLeft_freeze (W : Grid T C) (X F A) :
    (W.tensorLeft X).freeze F A = (W.freeze F A).tensorLeft X := rfl

theorem tensorLeft_shift (W : Grid T C) (X A) :
    (W.tensorLeft X).shift A = (W.shift A).tensorLeft X := rfl

theorem tensorLeft_tensorLeft (W : Grid T C) (X Y) :
    (W.tensorLeft Y).tensorLeft X = W.tensorLeft (X * Y) := by
  apply ext
  · funext F A
    simp only [tensorLeft_X, mul_assoc]
  · funext e
    simp only [tensorLeft_arrow, Ob.id_mul, mul_assoc]

theorem tensorLeft_one (W : Grid T C) : W.tensorLeft 1 = W := by
  apply ext
  · funext F A
    simp
  · funext e
    simp [tensorLeft_arrow, id_one]

theorem Typed.tensorRight (w : W.Typed D) (X) : (W.tensorRight X).Typed D := by
  intro e s
  rw [tensorRight_arrow, tensorRight_X, tensorRight_X]
  have := w s
  wt

theorem Hom.tensorRight (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D)
    (hr : r :ₒ X ⟶ Y) :
    (W.tensorRight X).Hom D (V.tensorRight Y) (fun F A => f F A * r) where
  on n a := by
    rw [tensorRight_X, tensorRight_X]
    have := h.on n a
    wt
  comm s := by
    have := w s
    have := v s
    have := h.src s
    have := h.tgt d s
    rwₒ [tensorRight_arrow, tensorRight_arrow, ← comp_mul_comp, ← comp_mul_comp,
      h.comm s, comp_id, id_comp]

theorem Iso.tensorRight (h : W.Iso D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D)
    (hr : r :ₒ X ⟶ Y) (ir : r.Iso) :
    (W.tensorRight X).Iso D (V.tensorRight Y) (fun F A => f F A * r) where
  toHom := h.toHom.tensorRight d w v hr
  iso n a := (h.iso n a).mul ir

theorem Iso.swapRight (w : W.Typed D) (X : C.Ob) :
    (W.tensorRight X).Iso D (W.tensorLeft X) (fun F A => (W.X F A).swap X) where
  on _ _ := swap_on ..
  comm s := by
    rw [tensorRight_arrow, tensorLeft_arrow]
    exact swap_nat_on (w s) (by wt)
  iso _ _ := iso_swap ..

theorem tensorRight_freeze (W : Grid T C) (X F A) :
    (W.tensorRight X).freeze F A = (W.freeze F A).tensorRight X := rfl

theorem tensorRight_shift (W : Grid T C) (X A) :
    (W.tensorRight X).shift A = (W.shift A).tensorRight X := rfl

theorem tensorRight_tensorRight (W : Grid T C) (X Y) :
    (W.tensorRight X).tensorRight Y = W.tensorRight (X * Y) := by
  apply ext
  · funext F A
    simp only [tensorRight_X, mul_assoc]
  · funext e
    simp only [tensorRight_arrow, Ob.id_mul, mul_assoc]

theorem tensorRight_one (W : Grid T C) : W.tensorRight 1 = W := by
  apply ext
  · funext F A
    simp
  · funext e
    simp [tensorRight_arrow, id_one]

theorem tensorLeft_tensorRight (W : Grid T C) (X Y) :
    (W.tensorLeft X).tensorRight Y = (W.tensorRight Y).tensorLeft X := by
  apply ext
  · funext F A
    simp only [tensorLeft_X, tensorRight_X, mul_assoc]
  · funext e
    simp only [tensorLeft_arrow, tensorRight_arrow, mul_assoc]

end

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
