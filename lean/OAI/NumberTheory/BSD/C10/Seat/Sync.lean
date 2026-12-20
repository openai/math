module

public import OAI.NumberTheory.BSD.C10.Seat.Ops
public import OAI.NumberTheory.BSD.C10.Seat.Reads
public import OAI.NumberTheory.BSD.C10.Reactor.Good
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct

/-!
# Seat synchronization

Commuting subquotient identification across braid of axes and
change of coefficient by isomorphism, with matching center. This
notion tracks changes of seat along sheet/word operations.
Synchronization identifies readings of any good profile.

Internal to seat proof.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {L M : Stage} [L.Tensor] [M.Tensor] {P : Carrier L M}
  {I J : Idx} {X Y : M.Obj}

structure Sync (S : P.Seat I X) (T : P.Seat J Y)
    (e : I ≃ J) (i : X ≅ₒ Y) : Prop where
  sq : ∃ k, S.sub.SqIso T.sub (P.braid I J e k) i
  q (x : QCol J) : T.q.eval x = S.q.eval (x.submatrix e _root_.id)

abbrev Same (S T : P.Seat I X) :=
  S.Sync T (.refl _) (.refl _)

variable (S : P.Seat I X) (T : P.Seat J Y)

private lemma same_of (op : P.Ops) (R : P.Seat I X) (k : S.coeff ≅ₒ R.coeff)
    (h : S.sub.SqIso R.sub (P.mapIso I k) (.refl _)) (q : R.q = S.q) : S.Same R where
  sq := ⟨k, by rw [op.braid_refl]; exact h⟩
  q x := by rw [q]; rfl

private lemma same_of_rev (op : P.Ops) (R : P.Seat I X) (k : S.coeff ≅ₒ R.coeff)
    (h : S.sub.SqIso R.sub (P.mapIso I k) (.refl _)) (q : S.q = R.q) : R.Same S where
  sq := by
    rw [← op.braid_refl] at h
    have k := h.symm
    rw [op.braid_symm, Iso.symm_refl] at k
    exact ⟨_, k⟩
  q x := by rw [q]; rfl

section Sheet

variable (s : Sheet X)

lemma r_sheet (a x) :
    (S.sheet s).sub.r a x ↔
      ∀ i, S.sub.r (P.map I (eval (fun _ => S.coeff) i) a) (s.coord i x) := by
  rw [S.sqIso_sheet s a x, Subquot.r_pi]
  rfl

lemma sq_coord (i : s.idx) :
    (S.sheet s).sub.Sq S.sub (P.map I (eval (fun _ => S.coeff) i)) (s.coord i) :=
  fun _ _ h => (S.r_sheet s ..).mp h i

lemma sq_single [DecidableEq s.idx] (i : s.idx) :
    S.sub.Sq (S.sheet s).sub (P.map I (single (fun _ => S.coeff) i))
      (s.repr.symm.hom ∘ₒ single (fun _ => X) i) := by
  intro a x h
  apply (S.r_sheet s ..).mpr
  intro j
  simp only [Sheet.coord_apply, Hom.comp_apply, Iso.hom_apply, Iso.apply_symm_apply]
  rw [← Hom.comp_apply, ← P.map_comp]
  by_cases e : j = i
  · subst j
    simpa only [eval_single, P.map_id, id_apply, single_apply_same] using h
  · rw [eval_single_of_ne _ e, P.map_zero]
    simp [e]

lemma same_sheet_one (op : P.Ops) : S.Same (S.sheet (.one _)) := by
  refine same_of_rev _ op _ (S.coeff.copiesUnique Unit) (fun a x => ?_) rfl
  rw [r_sheet]
  simp only [Sheet.coord_one]
  exact ⟨fun h => h (), fun h _ => h⟩

variable {S T}

lemma Sync.sheet {e : I ≃ J} {j : X ≅ₒ Y} (h : S.Sync T e j)
    (op : P.Ops) (s : Sheet X) :
    (S.sheet s).Sync (T.sheet (s.along j)) e (.refl _) where
  q := h.q
  sq := by
    obtain ⟨k, hk⟩ := h.sq
    refine ⟨Iso.pi (fun _ => k), fun a x => ?_⟩
    rw [r_sheet, r_sheet]
    refine forall_congr' fun i => ?_
    have p := op.braid_natural I J e (Iso.pi (fun _ => k)) k
      (eval (fun _ => S.coeff) i) (eval (fun _ => T.coeff) i) rfl
    have t := DFunLike.congr_fun p a
    simp only [Hom.comp_apply, Iso.hom_apply] at t
    rw [hk, ← t]
    rfl

lemma Same.sheet {R : P.Seat I X} (h : S.Same R) (op : P.Ops) (s : Sheet X) :
    (S.sheet s).Same (R.sheet s) :=
  Sync.sheet h op s

end Sheet

variable [M.TensorFlat]

private lemma r_block (a x) :
    (S.tens T).sub.r ((P.block I J S.coeff T.coeff) a) x ↔ (S.sub.tens T.sub).r a x := by
  rw [S.sqIso_tens T _ _, Iso.symm_apply_apply]
  rfl

private lemma r_weave (w : C11.Word X I) (a x) :
    (S.word w).sub.r ((P.weave I w S.coeff) a) x ↔
      (Subquot.tensor (fun _ => S.sub)).r a (w.repr x) := by
  rw [S.sqIso_word w _ _, Iso.symm_apply_apply]

section Word

open C11

omit [M.TensorFlat] in
private lemma weave_one (op : P.Ops) (a) :
    let w := Word.one X I
    (P.mapIso I (tensorOne (fun _ => S.coeff))) ((P.weave I w S.coeff) a) =
      tensorOne (fun _ => P.cube I S.coeff) a :=
  congrArg (fun e => (e : _ ≅ₒ _) a) (op.weave_one I S.coeff)

lemma same_word_one (op : P.Ops) : S.Same (S.word (.one _ _)) := by
  let w := Word.one X I
  refine same_of_rev (S.word w) op S (tensorOne (fun _ : Unit => S.coeff)) (fun a x => ?_) ?_
  · obtain ⟨a,rfl⟩ := (P.weave I w S.coeff).surjective a
    rw [S.r_weave, Subquot.sqIso_tensorOne _ a _, S.weave_one op a]
    change S.sub.r _ (tensorOne (fun _ : Unit => X) ((tensorOne (fun _ : Unit => X)).symm x)) ↔ _
    rw [Iso.apply_symm_apply]
    rfl
  · refine QHerm.ext_eval fun x => ?_
    rw [S.eval_word_q w]
    change (∑ _ : Unit, S.q.eval x) = _
    simp

variable (u v : Word X I)

lemma sync_word_perm (op : P.Ops) (e : u.idx ≃ v.idx) :
    (S.word u).Sync (S.word v) (u.permAxis v e) (u.permObj v e) where
  sq := by
    refine ⟨tensorEquiv e (fun _ => S.coeff), fun a x => ?_⟩
    obtain ⟨a,rfl⟩ := (P.weave I u S.coeff).surjective a
    have h := congrArg (fun i => (i : _ ≅ₒ _) a) (op.weave_perm I u v e S.coeff)
    simp only [Iso.trans_apply] at h
    rw [S.r_weave, Subquot.sqIso_tensorEquiv e (fun _ => S.sub) a _]
    rw [h, S.r_weave, Word.permObj, Word.permRepr, Iso.trans_apply, Iso.trans_apply,
      Iso.apply_symm_apply]
  q x := by
    rw [S.eval_word_q v, S.eval_word_q u, ← e.sum_comp]
    simp only [Shape.localize_perm]

private lemma r_weave₂ (a x) :
    ((S.word u).sub.tens (S.word v).sub).r
        (((P.weave I u S.coeff).tens (P.weave I v S.coeff)) a) x ↔
      ((Subquot.tensor (fun _ => S.sub)).tens (Subquot.tensor (fun _ => S.sub))).r
        a ((u.repr.tens v.repr) x) := by
  rw [((S.sqIso_word u).tens (S.sqIso_word v)) _ _, ← Iso.tens_symm, Iso.symm_apply_apply]

private lemma add_q :
    (S.word (u.add v)).q = ((S.word u).tens (S.word v)).q := by
  refine QHerm.ext_eval fun x => ?_
  change QCol (u.axis ⊕ v.axis) at x
  conv_rhs => rw [← Matrix.fromRows_toRows x]
  rw [eval_tens_q, eval_word_q, eval_word_q, eval_word_q]
  exact Fintype.sum_sum_type _

lemma same_add (op : P.Ops) :
    ((S.word u).tens (S.word v)).Same (S.word (u.add v)) := by
  refine same_of_rev _ op _ (tensorSum (fun _ : u.idx ⊕ v.idx => S.coeff)) (fun a x => ?_)
    (S.add_q u v)
  obtain ⟨a,rfl⟩ := (P.weave I (u.add v) S.coeff).surjective a
  have h := congrArg (fun i => (i : _ ≅ₒ _) a) (op.weave_add I u v S.coeff)
  simp only [Iso.trans_apply] at h
  rw [S.r_weave, Subquot.sqIso_tensorSum (fun _ : u.idx ⊕ v.idx => S.sub) a _]
  have g : tensorSum (fun _ : u.idx ⊕ v.idx => X) ((u.add v).repr x) = (u.repr.tens v.repr) x :=
    Iso.apply_symm_apply _ _
  rw [g, h]
  exact (((S.word u).r_block (S.word v) _ x).trans (S.r_weave₂ _ _ _ _)).symm

end Word

section Interchange

-- Relation on tensor with two finite products can be tested on
-- component pairs. No hypothesis of decomposability for elements of tensors.
private lemma r_pi_tens_pi {ι κ : Type} [Finite ι] [Finite κ]
    {A B : ι → M.Obj} {C D : κ → M.Obj}
    (p : ∀ i, (A i).Subquot (B i)) (q : ∀ j, (C j).Subquot (D j))
    (a x) :
    ((Subquot.pi p).tens (Subquot.pi q)).r a x ↔
      ∀ i j, ((p i).tens (q j)).r ((eval A i ⊗ₕ eval C j) a) ((eval B i ⊗ₕ eval D j) x) := by
  rw [Subquot.sqIso_piTens p _ a x, Subquot.r_pi]
  refine forall_congr' fun i => ?_
  rw [Subquot.sqIso_tensPi (p i) q _ _, Subquot.r_pi]
  refine forall_congr' fun j => ?_
  change ((p i).tens (q j)).r
    (((A i).id ⊗ₕ eval C j) ((eval A i ⊗ₕ (M.pi C).id) a))
    (((B i).id ⊗ₕ eval D j) ((eval B i ⊗ₕ (M.pi D).id) x)) ↔ _
  simp only [Hom.tens_tens_apply, Hom.id_comp, Hom.comp_id]

variable (s : Sheet X) (t : Sheet Y)

private lemma r_sheet_tens (a x) :
    ((S.sheet s).sub.tens (T.sheet t).sub).r a x ↔
      ∀ i j, (S.sub.tens T.sub).r
        ((P.map I (eval (fun _ => S.coeff) i) ⊗ₕ P.map J (eval (fun _ => T.coeff) j)) a)
        ((s.coord i ⊗ₕ t.coord j) x) := by
  rw [((S.sqIso_sheet s).tens (T.sqIso_sheet t)) a x, r_pi_tens_pi]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Iso.tens_apply, Iso.tens_apply, Hom.tens_tens_apply, Hom.tens_tens_apply]
  rfl

omit [M.TensorFlat] in
private lemma map_block (op : P.Ops) {ι κ : Type} [Finite ι] [Finite κ]
    (A : ι → L.Obj) (B : κ → L.Obj) (a) (i : ι) (j : κ) :
    P.map (I.sum J) (eval _ (i,j))
      (P.mapIso (I.sum J) (piTensPi A B)
        ((P.block I J (L.pi A) (L.pi B)) a)) =
    P.block I J _ _ ((P.map I (eval A i) ⊗ₕ P.map J (eval B j)) a) := by
  rw [← Iso.hom_apply, P.mapIso_hom, ← Hom.comp_apply, ← P.map_comp, eval_piTensPi]
  exact DFunLike.congr_fun (op.block_natural I J (eval A i) (eval B j)) a

lemma same_interchange (op : P.Ops) :
    ((S.sheet s).tens (T.sheet t)).Same ((S.tens T).sheet (s.tens t (.refl _))) := by
  let A : s.idx → L.Obj := fun _ => S.coeff
  let B : t.idx → L.Obj := fun _ => T.coeff
  let k := piTensPi A B
  refine same_of _ op _ k (fun a x => ?_) rfl
  obtain ⟨a,rfl⟩ := (P.block I J (S.sheet s).coeff (T.sheet t).coeff).surjective a
  rw [r_block, r_sheet_tens, r_sheet]
  symm
  change (∀ ij : s.idx × t.idx, (S.tens T).sub.r
    (P.map (I.sum J) (eval _ ij) (P.mapIso _ (piTensPi A B)
      ((P.block I J (L.pi A) (L.pi B)) a)))
    ((s.tens t (.refl _)).coord ij x)) ↔ _
  rw [Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [map_block op, Sheet.coord_tens]
  exact S.r_block T _ _

end Interchange
end OAI.NumberTheory.BSD.C10.Carrier.Seat

/-! ## Synchronization of readings -/

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat
open ShaFiniteness ShaFiniteness.Stage Obj

variable {L M : Stage} [L.Tensor] [M.Tensor] {P : Carrier L M}
  [L.Full] [M.Full] [M.TensorFlat] [M.TensorVol] [P.Good]
  {I J : Idx} [Nonempty I] [Nonempty J] {X Y : M.Obj} {π : P.Profile}

namespace Sync

variable {S : P.Seat I X} {T : P.Seat J Y} {e : I ≃ J} {i : X ≅ₒ Y}
  (h : S.Sync T e i) (pg : π.Good)
include h pg

lemma reg (u) :
    (π.D J T.coeff).reg (T.sub.pull (i.cut u)) ↔ (π.D I S.coeff).reg (S.sub.pull u) := by
  obtain ⟨k, hk⟩ := h.sq
  rw [← hk.cut_pull]
  exact pg.reg_braid ..

lemma d (x : QCol J) (u) :
    ((π.D J T.coeff).d (T.sub.pull (i.cut u))).eval x =
      ((π.D I S.coeff).d (S.sub.pull u)).eval (x.submatrix e id) := by
  obtain ⟨k, hk⟩ := h.sq
  rw [← hk.cut_pull]
  exact pg.d_braid ..

lemma ready (s : S.Ready π) : T.Ready π where
  bot := by simpa only [map_bot] using (h.reg pg _).mpr s.bot
  top := by simpa only [map_top] using (h.reg pg _).mpr s.top
  centered := QHerm.ext_eval fun x => by
    rw [← map_top i.cut, ← map_bot i.cut, QHerm.eval_sub, h.d pg, h.d pg,
      ← QHerm.eval_sub, s.centered, i.vol_eq, QHerm.eval_smul, QHerm.eval_smul, h.q]

variable {D : QDegree I X.Cut} {V : QCol I → ℝ → Penalty X.Cut → ℝ}

lemma law (s : S.Agrees π D V) (x : QCol J)
    {a b} (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    T.law π x (i.cut a) (i.cut b) = S.law π (x.submatrix e id) a b := by
  obtain ⟨k, hk⟩ := h.sq
  rw [Seat.law, Seat.law, ← hk.cut_pull, ← hk.cut_pull, h.q]
  congr 1
  exact pg.spectrum_braid I J e k x (S.sub.pull_mono hab) ((s.reg _).mp ha)
      ((s.reg _).mp hb)

-- On sheets along i, same underlying object both sides.
omit h pg
lemma probe_eq {T : P.Seat J X} (h : S.Sync T e (.refl _)) (pg : π.Good)
    {E : QDegree J X.Cut} {Z : QCol J → ℝ → Penalty X.Cut → ℝ}
    (s : S.Agrees π D V) (t : T.Agrees π E Z) (x : QCol J) :
    E.probe x = D.probe (x.submatrix e id) := by
  have hr u : E.reg u ↔ D.reg u := by
    rw [s.reg, t.reg]
    simpa only [Iso.cut_refl, OrderIso.refl_apply] using h.reg pg u
  refine Degree.ext _ _ hr fun u hu => ?_
  have hd := h.d pg x u
  have hd0 := h.d pg x ⊥
  rw [Iso.cut_refl, OrderIso.refl_apply] at hd hd0
  rw [QDegree.d_probe, QDegree.d_probe, t.d hu, s.d ((hr u).mp hu)]
  simp only [QHerm.eval_sub, hd, hd0, QHerm.eval_smul, h.q]

end Sync

namespace Same

variable {S T : P.Seat I X} (h : S.Same T) (pg : π.Good)
include h pg

lemma agrees {D : QDegree I X.Cut} {V : QCol I → ℝ → Penalty X.Cut → ℝ}
    (t : T.Agrees π D V) : S.Agrees π D V := by
  have reg u : D.reg u ↔ (π.D I S.coeff).reg (S.sub.pull u) := by
    rw [t.reg]
    simpa only [Iso.cut_refl, OrderIso.refl_apply] using h.reg pg u
  have q : T.q = S.q := QHerm.ext_eval fun x => h.q x
  have d u :
      (π.D I T.coeff).d (T.sub.pull u) = (π.D I S.coeff).d (S.sub.pull u) :=
    QHerm.ext_eval fun x => by
      have hd := h.d pg x u
      rw [Iso.cut_refl, OrderIso.refl_apply] at hd
      exact hd
  have bot := (reg _).mp D.reg_bot
  have top := (reg _).mp D.reg_top
  refine { bot := bot, top := top, reg := reg
           centered := by rw [← d ⊤, ← d ⊥, t.centered, q]
           d := fun hu => by rw [t.d hu, d, d, q]
           pressure := fun x t' p hp => ?_ }
  rw [t.pressure _ _ _ hp, W, W, q]
  obtain ⟨k, hk⟩ := h.sq
  let f := (P.braid I I (.refl _) k).cut
  have he u : f (S.sub.pull u) = T.sub.pull u := by
    simpa only [Iso.cut_refl, OrderIso.refl_apply] using hk.cut_pull u
  have he' : (p.push S.sub.pull).push f = p.push T.sub.pull := by
    rw [Penalty.push_push]
    exact p.push_congr fun u _ => he u
  rw [← he', ← he, ← he]
  refine pg.WOn_braid I I (.refl _) k x (S.sub.pull_mono bot_le) bot top _ _
    (fun u hu => ?_)
  obtain ⟨v, hv, rfl⟩ := (p.mem_push ..).mp hu
  exact (reg _).mp (hp _ hv)

end Same
end OAI.NumberTheory.BSD.C10.Carrier.Seat
