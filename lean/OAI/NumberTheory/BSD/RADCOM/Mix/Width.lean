module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerWidth
import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask

/-!
# Mixed-width arithmetic
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {a : ℕ} {Q R d e : HMat ℕ}

namespace Frame

variable {b c : Frame a} {s : Finset (Lane a)} {I : Finset ℕ}

lemma ok_mk_aux : OK ⟨∅,s⟩ Q ↔ Q.Width (μsupp s) := by
  simp [ok_iff, mem_dom]
  intro _ x hx hne
  apply False.elim; apply hne
  exact QMat.ext fun _ _ => of_not_not fun hn => Finset.notMem_empty _ (hx hn)

lemma ok_mk_mark : OK ⟨I, (∅ : Finset (Lane a))⟩ Q ↔
    (∀ i ∈ I, color i = .E) ∧ Q.Width I ∧ Q.PosDefOn I := by
  simp [ok_iff, mem_dom]

lemma OK.bot : OK (⊥ : Frame a) 0 :=
  ok_mk_aux.mpr .zero

lemma Valid.ok_diag (hb : b.Valid) :
    b.OK (.diagId b.mark) :=
  ⟨hb, (.diagId _ : HMat.Width _ _).mono b.mark_sub, HMat.posDefOn_diagId _⟩

lemma OK.rat_smul (h : b.OK Q) {r : ℚ} (hr : 0 < r) : b.OK (r • Q) :=
  ⟨h.valid, h.width.rat_smul _, h.pd.rat_smul hr⟩

lemma OK.of_le (h : b.OK Q) (hw : R.Width b.axes) (hle : Q ≤ R) :
    b.OK R :=
  ⟨h.valid, hw, h.pd.of_le hle⟩

lemma OK.add_nonneg (h : b.OK Q) (hw : R.Width b.axes) (hr : 0 ≤ R) :
    b.OK (Q+R) :=
  h.of_le (h.width.add hw) (le_add_of_nonneg_right hr)

lemma OK.pd_mark (h : b.OK Q) : (Q.onSet b.mark).PosDefOn b.mark :=
  (HMat.posDefOn_onSet _ _ subset_rfl).mpr h.pd

lemma OK.width_mark (h : b.OK Q) : (Q.onSet b.mark).Width b.mark :=
  ⟨h.allowed.onSet _, HMat.on_onSet_coe ..⟩

lemma OK.mark (h : b.OK Q) :
    OK (a := a) ⟨b.mark,∅⟩ (Q.onSet b.mark) :=
  ok_mk_mark.mpr ⟨h.valid.color_mark,h.width_mark,h.pd_mark⟩

lemma OK.width_aux (h : b.OK Q) : (Q.onSet b.aux).Width b.aux :=
  ⟨h.allowed.onSet _, HMat.on_onSet_coe ..⟩

lemma OK.aux (h : b.OK Q) :
    OK ⟨∅,b.slots⟩ (Q.onSet b.aux) :=
  ok_mk_aux.mpr h.width_aux

lemma OK.of_mark_le (h : b.OK Q) (hw : R.Width b.axes)
    (hle : Q.onSet b.mark ≤ R.onSet b.mark) : b.OK R :=
  ⟨h.valid, hw, (HMat.posDefOn_onSet _ _ subset_rfl).mp (h.pd_mark.of_le hle)⟩

lemma OK.add_zero_mark (h : b.OK Q) (hw : R.Width b.axes) (hz : R.onSet b.mark = 0) :
    b.OK (Q+R) :=
  h.of_mark_le (h.width.add hw) (by rw [HMat.onSet_add, hz, add_zero])

lemma OK.add_aux (h : b.OK Q) (hw : R.Width b.aux) : b.OK (Q+R) :=
  h.add_zero_mark (hw.mono b.aux_sub) (hw.on.onSet_eq_zero h.valid.disj.symm)

lemma OK.sub_aux (h : b.OK Q) (hw : R.Width b.aux) : b.OK (Q-R) := by
  rw [sub_eq_add_neg]
  exact h.add_aux hw.neg

lemma Fits.trans (hd : b.Fits Q d) (he : b.Fits (Q-d) e) : b.Fits Q (d+e) :=
  ⟨hd.ok, by rw [← sub_sub]; exact he.sub, hd.on.add he.on⟩

lemma OK.fits_add (h : b.OK Q) (hw : d.Width b.mark) (hd : 0 ≤ d) :
    b.Fits (Q+d) d :=
  ⟨h.add_nonneg (hw.mono b.mark_sub) hd, by simpa, hw.on⟩

lemma Fits.mono (hd : b.Fits Q d) (hw : e.Width b.mark) (hle : e ≤ d) : b.Fits Q e :=
  ⟨hd.ok, hd.sub.of_le (hd.ok.width.sub (hw.mono b.mark_sub))
    (sub_le_sub_left hle _), hw.on⟩

lemma Fits.mark_sub (hd : b.Fits Q d) :
    (Q-d).onSet b.mark = Q.onSet b.mark - d := by
  rw [HMat.onSet_sub, hd.on.onSet_eq]

lemma Fits.mark (hd : b.Fits Q d) :
    Fits (a := a) ⟨b.mark,∅⟩ (Q.onSet b.mark) d :=
  ⟨hd.ok.mark, hd.mark_sub ▸ hd.sub.mark, hd.on⟩

lemma Fits.of_mark_le (hd : b.Fits Q d) (hw : R.Width b.axes)
    (hle : Q.onSet b.mark ≤ R.onSet b.mark) : b.Fits R d :=
  ⟨hd.ok.of_mark_le hw hle,
    hd.sub.of_mark_le (hw.sub (hd.width.mono b.mark_sub))
      (by rw [HMat.onSet_sub, HMat.onSet_sub]; exact sub_le_sub hle le_rfl),
    hd.on⟩

lemma Fits.of_le (hd : b.Fits Q d) (hw : R.Width b.axes) (hle : Q ≤ R) :
    b.Fits R d :=
  hd.of_mark_le hw (HMat.onSet_mono _ hle)

lemma Fits.add_nonneg (hd : b.Fits Q d) (hw : R.Width b.axes) (hr : 0 ≤ R) :
    b.Fits (Q+R) d :=
  hd.of_le (hd.ok.width.add hw) (le_add_of_nonneg_right hr)

lemma Fits.add_zero_mark (hd : b.Fits Q d) (hw : R.Width b.axes) (hz : R.onSet b.mark = 0) :
    b.Fits (Q+R) d :=
  hd.of_mark_le (hd.ok.width.add hw) (by rw [HMat.onSet_add, hz, add_zero])

lemma Fits.add_aux (hd : b.Fits Q d) (hw : R.Width b.aux) :
    b.Fits (Q+R) d :=
  hd.add_zero_mark (hw.mono b.aux_sub) (hw.on.onSet_eq_zero hd.valid.disj.symm)

section Apart

private lemma onSet_union_eq_left (h : Q.On b.axes)
    (I : Finset ℕ) {J : Finset ℕ} (hd : Disjoint b.axes J) :
    Q.onSet ((I ∪ J : Finset ℕ) : Set ℕ) = Q.onSet I := by
  rw [← h.onSet_eq, HMat.onSet_onSet, HMat.onSet_onSet,
    Finset.coe_union, Set.inter_union_distrib_left,
    Set.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_coe.mpr hd), Set.union_empty]

lemma Apart.mark_sup_left (hd : b.Apart c) (h : Q.On b.axes) :
    Q.onSet (b⊔c).mark = Q.onSet b.mark :=
  onSet_union_eq_left h _ (hd.disj.mono_right c.mark_sub)

lemma Apart.mark_sup (hd : b.Apart c) (h : Q.On b.axes) (k : R.On c.axes) :
    (Q + R).onSet (b⊔c).mark = Q.onSet b.mark + R.onSet c.mark := by
  rw [HMat.onSet_add, hd.mark_sup_left h, sup_comm, hd.symm.mark_sup_left k]

lemma Apart.aux_sup_left (hd : b.Apart c) (h : Q.On b.axes) :
    Q.onSet (b⊔c).aux = Q.onSet b.aux := by
  rw [Frame.aux_sup]
  exact onSet_union_eq_left h _ (hd.disj.mono_right c.aux_sub)

lemma Apart.aux_sup (hd : b.Apart c) (h : Q.On b.axes) (k : R.On c.axes) :
    (Q + R).onSet (b⊔c).aux = Q.onSet b.aux + R.onSet c.aux := by
  rw [HMat.onSet_add, hd.aux_sup_left h, sup_comm, hd.symm.aux_sup_left k]

lemma OK.add (h : b.OK Q) (k : c.OK R) (hd : b.Apart c) :
    (b⊔c).OK (Q+R) := by
  refine ⟨hd.valid, (h.width.mono (axes_mono le_sup_left)).add
    (k.width.mono (axes_mono le_sup_right)), ?_⟩
  rw [← HMat.posDefOn_onSet _ _ subset_rfl, hd.mark_sup h.on k.on]
  intro x hx hne
  rw [HMat.add_quad]
  obtain ⟨i,j,hn⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra! hz
    exact hne (QMat.ext hz)
  rcases Finset.mem_union.mp (hx hn) with hi|hi
  · apply add_pos_of_pos_of_nonneg _ (HMat.nonneg_iff.mp (k.pd_mark.nonneg k.width_mark.on) _)
    rw [HMat.quad_onSet]
    refine h.pd (QMat.rows_rowsOn_coe ..) fun he => ?_
    exact (QMat.rowsOn_ne_zero_iff (b.mark : Set ℕ) ..).mpr ⟨hi,hn⟩ (by rw [he]; rfl)
  · apply add_pos_of_nonneg_of_pos (HMat.nonneg_iff.mp (h.pd_mark.nonneg h.width_mark.on) _) _
    rw [HMat.quad_onSet]
    refine k.pd (QMat.rows_rowsOn_coe ..) fun he => ?_
    exact (QMat.rowsOn_ne_zero_iff (c.mark : Set ℕ) ..).mpr ⟨hi,hn⟩ (by rw [he]; rfl)

lemma Fits.add (h : b.Fits Q d) (k : c.Fits R e) (hd : b.Apart c) :
    (b⊔c).Fits (Q+R) (d+e) :=
  ⟨h.ok.add k.ok hd, by rw [add_sub_add_comm]; exact h.sub.add k.sub hd,
    (h.on.mono Finset.subset_union_left).add (k.on.mono Finset.subset_union_right)⟩

lemma Fits.add_right (h : b.Fits Q d) (k : c.OK R) (hd : b.Apart c) :
    (b⊔c).Fits (Q+R) d := by
  simpa only [add_zero] using h.add k.fits_zero hd

lemma Fits.add_left (k : c.Fits R e) (h : b.OK Q) (hd : b.Apart c) :
    (b⊔c).Fits (Q+R) e := by
  simpa only [zero_add] using h.fits_zero.add k hd

section
variable {ι : Type*} {s : Finset ι} {f : ι → Frame a} {q : ι → HMat ℕ}

lemma OK.sum (h : ∀ i ∈ s, (f i).OK (q i))
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (s.sup f).OK (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using OK.bot
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (hd.mono (Finset.subset_insert ..))
    apply (h i (Finset.mem_insert_self ..)).add ih
    apply apart_finset_sup (h i (Finset.mem_insert_self ..)).valid _
      (hd.mono (Finset.subset_insert ..))
    exact fun j hj => hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
      (ne_of_mem_of_not_mem hj hi).symm

lemma Fits.sum {d : ι → HMat ℕ} (h : ∀ i ∈ s, (f i).Fits (q i) (d i))
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (s.sup f).Fits (∑ i ∈ s, q i) (∑ i ∈ s, d i) := by
  refine ⟨OK.sum (fun i hi => (h i hi).ok) hd, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact OK.sum (fun i hi => (h i hi).sub) hd
  · exact (HMat.Width.sum (fun i hi =>
      (h i hi).width.mono (Finset.le_sup (f := f) hi).1)).on

lemma OK.mark_finset_sup (h : ∀ i ∈ s, (f i).OK (q i))
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ s, q i).onSet (s.sup f).mark =
      ∑ i ∈ s, (q i).onSet (f i).mark := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hs := hd.mono (show (s : Set ι) ⊆ ↑(insert i s) from Finset.subset_insert ..)
    have hi' := h i (Finset.mem_insert_self ..)
    have hr : ∀ j ∈ s, (f j).OK (q j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hd' : (f i).Apart (s.sup f) :=
      apart_finset_sup hi'.valid (fun j hj =>
        hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj hi).symm) hs
    rw [Finset.sup_insert, Finset.sum_insert hi, Finset.sum_insert hi,
      hd'.mark_sup hi'.on (OK.sum hr hs).on, ih hr hs]

end

end Apart
end Frame

namespace Post

variable (p : Post a)

lemma sq_eq : p.sq = HMat.diagId p.fr.mark := QMat.sq_unitRow _

lemma width_sq : p.sq.Width p.fr.mark := p.sq_eq ▸ HMat.Width.diagId _

lemma step_sq : p.sq.Step := p.sq_eq ▸ HMat.Step.axis _

lemma sq_nonneg : 0 ≤ p.sq := p.step_sq.nonneg

lemma pd_sq : p.sq.PosDefOn p.fr.mark := p.sq_eq ▸ HMat.posDefOn_diagId _

lemma step_ray (c) : (p.ray c).Step := by
  have hz : (QMat.unitRow p.z).Ray .E := p.color_z ▸ QMat.Graded.unitRow _
  have hu : (QMat.unitRow p.u).Ray .E := p.color_u ▸ QMat.Graded.unitRow _
  exact HMat.Step.sq (hz.sub (hu.rat_smul c))

lemma ray_nonneg (c) : 0 ≤ p.ray c := (p.step_ray c).nonneg

lemma width_ray (c) : (p.ray c).Width p.fr.axes := by
  apply (p.step_ray c).width
  rw [← HMat.onSet_eq_self_coe]
  simp [ray, HMat.onSet_sq, QMat.colsOn_unitRow]

lemma mark_ray (c) : (p.ray c).onSet p.fr.mark = p.sq := by
  simp [ray, HMat.onSet_sq, QMat.colsOn_unitRow, sq]

lemma ok {w : ℚ} (hw : Q.Width p.fr.axes) (hm : Q.onSet p.fr.mark = w • p.sq)
    (hp : 0 < w) : p.OK Q w := by
  refine ⟨⟨p.valid, hw, (HMat.posDefOn_onSet _ _ subset_rfl).mp ?_⟩, hp, hm⟩
  rw [hm]
  exact p.pd_sq.rat_smul hp

lemma ok_ray (c) {w : ℚ} (h : 0 < w) : p.OK (w • p.ray c) w :=
  p.ok ((p.width_ray c).rat_smul w)
    (by rw [HMat.onSet_rat_smul, p.mark_ray]) h

lemma ok_sq {w : ℚ} (h : 0 < w) : p.OK (w • p.sq) w := by
  simpa only [ray_zero] using p.ok_ray 0 h

variable {p} {w w' r : ℚ}

lemma OK.rat_smul (h : p.OK Q w) (hr : 0 < r) : p.OK (r • Q) (r*w) :=
  p.ok (h.ok.width.rat_smul r)
    (by rw [HMat.onSet_rat_smul, h.mark, smul_smul])
    (mul_pos hr h.pos)

lemma OK.add (h : p.OK Q w) (k : p.OK R w') : p.OK (Q+R) (w+w') :=
  p.ok (h.ok.width.add k.ok.width)
    (by rw [HMat.onSet_add, h.mark, k.mark, add_smul])
    (add_pos h.pos k.pos)

lemma OK.sub (h : p.OK Q w) (k : p.OK R w') (hw : w' < w) : p.OK (Q-R) (w-w') :=
  p.ok (h.ok.width.sub k.ok.width)
    (by rw [HMat.onSet_sub, h.mark, k.mark, sub_smul])
    (sub_pos.mpr hw)

lemma OK.sub_ray (h : p.OK Q w) (c) (hr : r < w) : p.OK (Q-r • p.ray c) (w-r) :=
  p.ok (h.ok.width.sub ((p.width_ray c).rat_smul _))
    (by rw [HMat.onSet_sub, HMat.onSet_rat_smul, h.mark, p.mark_ray, sub_smul])
    (sub_pos.mpr hr)

lemma OK.sub_sq (h : p.OK Q w) (hr : r < w) : p.OK (Q-r • p.sq) (w-r) := by
  simpa only [ray_zero] using h.sub_ray 0 hr

lemma OK.fits (h : p.OK Q w) (hr : r < w) : p.fr.Fits Q (r • p.sq) :=
  ⟨h.ok, (h.sub_sq hr).ok, (p.width_sq.rat_smul _).on⟩

lemma OK.add_zero_mark (h : p.OK Q w) (hw : R.Width p.fr.axes) (hz : R.onSet p.fr.mark = 0) :
    p.OK (Q+R) w :=
  p.ok (h.ok.width.add hw) (by rw [HMat.onSet_add, hz, add_zero, h.mark]) h.pos

lemma OK.add_aux (h : p.OK Q w) (hw : R.Width p.fr.aux) : p.OK (Q+R) w :=
  h.add_zero_mark (hw.mono p.fr.aux_sub) (hw.on.onSet_eq_zero p.valid.disj.symm)

end Post

end OAI.NumberTheory.BSD.RADCOM.Mix
