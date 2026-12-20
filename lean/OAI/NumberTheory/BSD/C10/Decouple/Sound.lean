module
public import OAI.NumberTheory.BSD.C10.Decouple.Peel
public import OAI.NumberTheory.BSD.C10.Loss.Batch
public import OAI.NumberTheory.BSD.C10.Project.Grow
public import OAI.NumberTheory.BSD.C10.DSL.Elimination
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Transport Function
open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.C10.Decoupling

open C09 QHerm

section General
variable (e : Engine) [e.Coherent]
variable {A B C : Cfg} {P Q R : Pack palette} {f : Face A B P} {g : Face B C Q}
  {h : Face A C R} {i : P.Hom R} {j : Q.Hom R}

private theorem compose (s : f.Composite g h i j) (x : Exit R) :
    len (e.exit h x).lim.ker ≤ len (e.exit f (x.res i)).lim.ker * (e.out (x.res j)).lim.vol +
      len (e.exit g (x.res j)).lim.ker := by
  have t := e.len_pull_le g (x.res j) (e.pull f (x.res i) (E := e.L.unit) ⊥)
  rwa [← e.pull_composite s, e.len_pull_bot, e.len_pull_bot, TensorVol.vol_unit,
    mul_one, mul_one, mul_one] at t

private theorem cost_step (s : f.Composite g h i j) (x : Exit R) {a b c l r : ℝ}
    (first : len (e.exit f (x.res i)).lim.ker ≤ r * a)
    (next : len (e.exit g (x.res j)).lim.ker ≤ r * b)
    (weight : (x.res j).weight e.a = l) (hr : 0 ≤ r) (le : b + l * a ≤ c) :
    len (e.exit h x).lim.ker ≤ r * c :=
  (compose e s x).trans <|
    calc
      _ ≤ (r*a) * l + r*b :=
        add_le_add (mul_le_mul first ((e.out_lim_vol_le _).trans weight.le)
          (Obj.vol_nonneg _) ((Obj.Cut.len_nonneg _).trans first)) next
      _ = r * (b + l * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left le hr

private theorem cost_nil (f : Face A B P) (x : Exit P)
    (hv : IsEmpty P.Vert) (ha : IsEmpty P.aux.ix) {c r : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) :
    len (e.exit f x).lim.ker ≤ r * c := by
  have eq : x = .full e.a P := Exit.ext (funext isEmptyElim) (funext isEmptyElim)
  rw [eq, Obj.Hom.ker_eq_bot.mpr (e.full_lim_inj f), Obj.Cut.len_bot]
  exact mul_nonneg hr hc

private theorem Drops.partition {α β : Type} {v : α ↪ β} {k : β}
    (d : Drops v k) : Partition v (Batch.single k) where
  disjoint i _ := d.avoids i
  cover b := by
    by_cases h : b = k
    · exact .inr ⟨(),h.symm⟩
    · exact .inl (d.covers b h)

end General

section Ordinary

open Batch

private theorem mixed_batch (N : Numerics) [N.CenterBasic] (I : Idx) (D : ℝ)
    (H : QHerm (pack I D).Row) :
    N.mixedV (pack I D).bg H = N.V 0 (H.submatrix (row I D)) := by
  let := isEmpty_aux I D
  rw [N.mixedV_empty, bg_pack, ← N.V_reindex _ _ (vert I D)]
  rfl

variable [EliminationLaws] (e : Engine) [e.Good] [e.N.CenterBasic]
    (p : PConfig) (I : Idx) (u : I ↪ p.A) {D : ℝ} (hD : 0 < D)
include hD

theorem vol_batch :
    (e.sec (Batch.add p.cfg I u D)).lim.vol = (e.sec p.cfg).lim.vol *
      e.N.V 0 (D • (1 : QHerm I) - p.floor.submatrix u) := by
  rw [e.sec_elim p (face p.cfg I u D), mixed_batch, face_res_row _ _ _ hD]

private theorem ordinary_peel (b : I) {C : Cfg}
    (g : Face C (Batch.add p.cfg I u D) (pack .unit D))
    (hg : g.rest = (push .unit I D (single b)).trans (face p.cfg I u D).rest)
    {l : ℝ} (hl : 0 ≤ l) :
    len (e.exit g (Batch.exit .unit D l)).lim.ker =
    (e.sec p.cfg).lim.vol * e.N.V 0
      (D • (1 : QHerm I) - p.floor.submatrix u - spike b (l/e.a)) := by
  rw [e.ker_ord_elim p _ g _ hg.symm _ (vert .unit D ()) (fun _ => rfl) (isEmpty_aux ..),
    mixed_batch, submatrix_sub, face_res_row _ _ _ hD, exit_ord_len _ _ hl]
  rw [show Sum.inl ((push _ _ D (single b)).vert (vert .unit D ())) = row I D b from rfl,
    submatrix_spike b _ (row I D).injective]

theorem OrdCost.sound
    {H : QHerm I} {l : I → ℝ} {c : ℝ} (cost : OrdCost e.N I H l c)
    (hH : D • (1 : QHerm I) - p.floor.submatrix u = H) (hl : ∀ i, 0 ≤ l i) :
    len (e.exit (face p.cfg I u D) (exitPi I D l)).lim.ker ≤
      (e.sec p.cfg).lim.vol * c := by
  induction cost with
  | @nil I _ _ _ empty le =>
    exact cost_nil e _ _ (vert I D).surjective.isEmpty (isEmpty_aux ..) (Obj.vol_nonneg _) le
  | @step I H l c b J f drop d rest le ih =>
    subst H
    have s := composite p.cfg J .unit I u D f (single b) drop.partition
    refine cost_step e s _ ?_ ?_ ?_ (Obj.vol_nonneg _) le
    · rw [res_exitPi]
      refine ih _ ?_ (fun x => hl _)
      rw [submatrix_sub, submatrix_smul, submatrix_one _ f.injective]; rfl
    · exact (ordinary_peel e p I u hD b _ s.right (hl b)).le
    · change (Batch.exit .unit D (l b)).weight _ = _
      rw [exit_weight _ _ (hl b), show Fintype.card Idx.unit = 1 from rfl, pow_one]

end Ordinary

/-!
## Axial batches

Scalar pivot ε independently on each axis of an auxiliary list with
scalar diagonal c > 1 and unit queries at the given anchors.
-/

namespace Axis

variable (C : Cfg) (I : Idx) (v : I ↪ C.A) {c ε : ℝ}

@[implicit_reducible] def pack (hc : 1 < c) : Pack palette :=
  (AuxList.axial I hc).pack

def exit (hc : 1 < c) (hε : ε ∈ Set.Ioc (0:ℝ) c) : Exit (pack I hc) :=
  .ofAux _ (fun _ => ε) (fun _ => hε)

@[implicit_reducible] def list (I : Idx) {A : Idx} (v : I ↪ A) (hc : 1 < c) : AuxList A :=
  (AuxList.axial I hc).push _ v

@[implicit_reducible] def add (hc : 1 < c) : Cfg :=
  C.addAux (list I v hc).aux (list I v hc).emb

@[implicit_reducible] def face (hc : 1 < c) :
    Face C (add C I v hc) (pack I hc) :=
  C.addAuxFace _ _

theorem isEmpty_vert (hc : 1 < c) : IsEmpty (pack I hc).Vert :=
  ⟨fun j => Empty.elim j.1⟩

theorem fits (hc : 1 < c) (hε : ε ∈ Set.Ioc (0:ℝ) c) (a : ℕ) :
    (exit I hc hε).Fits a := Exit.ofAux_fits _ _ _ _

theorem weight (hc : 1 < c) (hε : ε ∈ Set.Ioc (0:ℝ) c) (a : ℕ) :
    (exit I hc hε).weight a = ε ^ (a * Fintype.card I) := by
  rw [exit, Exit.ofAux_weight, Finset.prod_const, Finset.card_univ, pow_mul]
  rfl

section Split
variable (C : Cfg) (I J K : Idx) (v : K ↪ C.A) (f : I ↪ K) (g : J ↪ K)

def push (hc : 1 < c) : (pack I hc).Hom (pack K hc) where
  aux := .mk f (fun _ => rfl)
  ord := .mk (.refl _) (fun _ => rfl)

theorem res_exit (hc : 1 < c) (hε : ε ∈ Set.Ioc (0:ℝ) c) :
    (exit K hc hε).res (push I K f hc) = exit I hc hε := by
  let := isEmpty_vert I hc
  exact Exit.ext (funext isEmptyElim) rfl

def second (hc : 1 < c) (h : Partition f g) :
    Face (add C I (f.trans v) hc) (add C K v hc) (pack J hc) where
  aux := C.aux.id.add (push I K f hc).aux
  ord := C.ord.id
  anc := .refl _
  auxEmb := by rintro (_|_) <;> exact HEq.rfl
  ordEmb _ := HEq.rfl
  surj i := ⟨i, rfl⟩
  rest := (push J K g hc).trans (face C K v hc).rest
  auxPartition := Face.sumRight_partition h
  ordPartition := @Partition.refl_left Empty _ _ _

theorem composite (hc : 1 < c) (h : Partition f g) :
    (face C I (f.trans v) hc).Composite (second C I J K v f g hc h) (face C K v hc)
      (push I K f hc) (push J K g hc) where
  comm := rfl
  left := rfl
  right := rfl

end Split
end Axis

/-!
## Joint ordinary/auxiliary residual
-/

open Sum

def residue (M I : Idx) {A : Type} (u : M → A) (v : I → A)
    (D c : ℝ) (X : QHerm A) : QHerm (M ⊕ I) :=
  (D • (1 : QHerm M) - X.submatrix u).block (-X.off u v)
    (c • (1 : QHerm I) - X.submatrix v)

theorem residue_submatrix (M I J : Idx) {A : Type} (u : M → A) (v : I → A)
    (D c : ℝ) (X : QHerm A) (f : J ↪ I) :
    (residue M I u v D c X).submatrix (Sum.map id f) =
      residue M J u (v ∘ f) D c X := by
  have aux : (c • (1 : QHerm I) - X.submatrix v).submatrix f =
      c • (1 : QHerm J) - X.submatrix (v ∘ f) := by
    rw [submatrix_sub, submatrix_smul, submatrix_one _ f.injective]; rfl
  unfold residue
  rw [← aux]
  ext (_|_) (_|_) : 2 <;> rfl

theorem residue_diag (M I : Idx) {A : Type} [Fintype A] (u : M → A) (v : I → A)
    (D c : ℝ) (X : QHerm A) :
    (diagonal (Sum.elim (fun _ => D) (fun _ => c)) - X.cong (qpush (Sum.elim u v))ᴴ) =
      residue M I u v D c X := by
  classical
  have hh : X.cong (qpush (Sum.elim u v))ᴴ = X.submatrix (Sum.elim u v) := by
    apply QHerm.ext
    rw [cong_m, Matrix.conjTranspose_conjTranspose, submatrix_m, submatrix_eq_qpush]
  rw [residue, hh, ← diagonal_const, ← diagonal_const]
  ext (_|_) (_|_) : 2 <;> simp [Matrix.diagonal_apply, off]

namespace Joint
variable (C : Cfg) (M I : Idx) (u : M ↪ C.A) (v : I ↪ C.A)
  (D : ℝ) {c : ℝ}

@[implicit_reducible] def pack (hc : 1 < c) : Pack palette :=
  ⟨(Axis.pack I hc).aux, (Batch.pack M D).ord⟩

theorem bg (hc : 1 < c) : (pack M I D hc).bg = 0 := Batch.bg_pack M D

@[implicit_reducible] def face (hc : 1 < c) :
    Face C (Axis.add (Batch.add C M u D) I v hc) (pack M I D hc) :=
  C.addFace (pack M I D hc) (Axis.list I v hc).emb (fun i => Batch.single (u i))

def row (hc : 1 < c) : (M ⊕ I) ↪ (pack M I D hc).Row :=
  (Batch.vert M D).toEmbedding.sumMap (.refl _)

theorem axis_queries (hc : 1 < c) :
    (Axis.face C I v hc).queries.submatrix id inr = qpush v := by
  refine (C.addAuxFace_queries (Axis.list I v hc)).trans ?_
  refine ((AuxList.axial I hc).push_R (B := C.A) v).trans ?_
  rw [AuxList.axial_R, Matrix.mul_one]

theorem queries_row (hc : 1 < c) :
    (face C M I u v D hc).queries.submatrix id (row M I D hc) =
    qpush (Sum.elim u v) := by
  ext a (m|i) : 1
  · exact congrArg (fun t => t a m) (Batch.face_queries_row C M u D)
  · exact congrArg (fun t => t a i) (axis_queries C I v hc)

theorem res_row {D : ℝ} (hD : 0 < D) (hc : 1 < c) (X : QHerm C.A) :
    ((face C M I u v D hc).res X).submatrix (row M I D hc) =
    residue M I u v D c X := by
  have dg : (pack M I D hc).diag ∘ (row M I D hc) =
      Sum.elim (fun _ => D) (fun _ => c) := by
    apply funext
    rintro (m|i)
    · exact Batch.ordDiag_pack M hD (Batch.vert M D m)
    · rfl
  rw [Face.res_submatrix, queries_row, dg, residue_diag]

def axis (hc : 1 < c) : (Axis.pack I hc).Hom (pack M I D hc) where
  aux := (pack M I D hc).aux.id
  ord := (pack M I D hc).ord.fromNil

theorem axis_rest (hc : 1 < c) :
    (axis M I D hc).trans (face C M I u v D hc).rest =
    (Axis.face (Batch.add C M u D) I v hc).rest := by
  refine Pack.Hom.ext rfl ?_
  ext i; exact Empty.elim i

theorem bound (N : Numerics) [N.CenterBasic] {D : ℝ} (hD : 0 < D)
    (hc : 1 < c) (X : QHerm C.A) (b : I) (ε t : ℝ) :
    N.exitBound (pack M I D hc).bg ((face C M I u v D hc).res X) b ε t =
      N.exitBound 0 (residue M I u v D c X) b ε t := by
  rw [bg, ← res_row C M I u v hD hc]
  exact (N.exitBound_reindex 0 ((face C M I u v D hc).res X)
    (Batch.vert M D) (Equiv.refl I) b ε t).symm

end Joint

section Auxiliary

open Axis
variable [EliminationLaws] (e : Engine) [e.Good] [e.N.CenterBasic]
    (p : PConfig) (M I : Idx) (u : M ↪ p.A) (v : I ↪ p.A)
    {D c ε : ℝ} (hD : 0 < D) (hc : 1 < c) (hε : ε ∈ Set.Ioc (0:ℝ) c)
include hD

private theorem auxiliary_peel (b : I) {C : Cfg}
    (g : Face C (Axis.add (Batch.add p.cfg M u D) I v hc) (pack .unit hc))
    (hg : g.rest = (push .unit I (Batch.single b) hc).trans
      (face (Batch.add p.cfg M u D) I v hc).rest) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      len (e.exit g (Axis.exit .unit hc hε)).lim.ker ≤
      (e.sec p.cfg).lim.vol * e.N.exitBound 0 (residue M I u v D c p.floor) b ε t := by
  rw [← Joint.axis_rest, ← Pack.Hom.trans_assoc] at hg
  obtain ⟨t,ht,h⟩ := e.ker_aux_elim p _ g _ hg.symm (Axis.exit .unit hc hε)
    () (fun _ => rfl) (isEmpty_vert ..)
  refine ⟨t,ht,?_⟩
  rw [← Joint.bound p.cfg M I u v e.N hD hc]
  exact h

theorem AuxCost.sound
    {H : QHerm (M ⊕ I)} {k : ℝ} (cost : AuxCost e.N M ε I H k)
    (hH : residue M I u v D c p.floor = H) :
    len (e.exit (face (Batch.add p.cfg M u D) I v hc) (Axis.exit I hc hε)).lim.ker ≤
      (e.sec p.cfg).lim.vol * k := by
  induction cost with
  | nil empty le =>
      exact cost_nil e _ _ (isEmpty_vert ..) empty (Obj.vol_nonneg _) le
  | @step I H k b J f drop d rest le ih =>
    subst H
    have s := composite (Batch.add p.cfg M u D) J .unit I v f (Batch.single b) hc drop.partition
    obtain ⟨t,ht,h⟩ := auxiliary_peel e p M I u v hD hc hε b _ s.right
    refine cost_step e s _ ?_ ?_ ?_ (Obj.vol_nonneg _) (le t ht)
    · rw [res_exit]
      exact ih (f.trans v) (residue_submatrix _ _ _ _ _ _ _ _ f).symm
    · rw [res_exit]
      exact h
    · rw [res_exit, Axis.weight, show Fintype.card Idx.unit = 1 from rfl, mul_one]

end Auxiliary

end OAI.NumberTheory.BSD.C10.Decoupling
