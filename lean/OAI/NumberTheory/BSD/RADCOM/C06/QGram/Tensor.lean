module

public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Basic
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Weight

/-!
# Tensorial systems: basic rules

* Split rule with derivatives.
* Stability under binding fresh edges (adding to base),
  taking derivatives, etc.
* Positivity.
* Automatic test weight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Eul
open scoped Quaternion

variable {s : Finset ℕ} {P J : PSys}
variable {W U : HMat ℕ} {S T : Finset Edge} {e : Edge}

variable {P' : PSys}

namespace PSys

/-- Append tests to the base. -/
def bind (P : PSys) (S : Finset Edge) : PSys := fun T => P (S ∪ T)

/-- Translate. -/
def shift (P : PSys) (U : HMat ℕ) : PSys := fun T => Poly.shift U (P T)

@[simp] lemma bind_apply (P : PSys) (S T) : P.bind S T = P (S ∪ T) := rfl

@[simp] lemma bind_empty (P : PSys) : P.bind ∅ = P := funext fun _ => by simp

lemma bind_bind (P : PSys) (S T) : (P.bind S).bind T = P.bind (S ∪ T) :=
  funext fun _ => by simp [Finset.union_assoc]

@[simp] lemma shift_apply (P : PSys) (U T) : P.shift U T = Poly.shift U (P T) := rfl

@[simp] lemma shift_zero (P : PSys) : P.shift 0 = P := funext fun _ => by simp

end PSys

namespace Tensorial
variable {A B : DiffOp (HMat ℕ)} (h : Tensorial J s P)
include h

lemma shell_base : (P ∅).Shell s := by simpa using h.shell (.empty s)

lemma shell_single (he : Disjoint s e.supp) : (P {e}).Shell (s ∪ e.supp) := by
  simpa using h.shell (Fresh.singleton.mpr he)

lemma split_op (hs : Fresh s S) (ht : Fresh (s ∪ footprint S) T)
    (ha : A.On (s ∪ footprint S)) (hb : B.On (footprint T))
    (hw : W.On (s ∪ footprint S)) (hu : U.On (footprint T)) :
    ((A*B) • P (S ∪ T)) (W+U) = (A • P S) W * (B • J T) U :=
  Poly.split_on (fun _ _ => h.split hs ht) ha hb hw hu

lemma split_base (ht : Fresh s T) (hw : W.On s) (hu : U.On (footprint T)) :
    P T (W+U) = P ∅ W * J T U := by
  simpa using h.split (.empty s) (T := T) (by simpa) (W := W) (by simpa) hu

lemma split_single (he : Disjoint s e.supp) (hw : W.On s) (hu : U.On e.supp) :
    P {e} (W+U) = P ∅ W * J {e} U :=
  h.split_base (Fresh.singleton.mpr he) hw (by simpa)

lemma split_base_op (ht : Fresh s T) (ha : A.On s) (hb : B.On (footprint T))
    (hw : W.On s) (hu : U.On (footprint T)) :
    ((A*B) • P T) (W+U) = (A • P ∅) W * (B • J T) U :=
  Poly.split_on (fun _ _ => h.split_base ht) ha hb hw hu

lemma split_single_op (he : Disjoint s e.supp) (ha : A.On s) (hb : B.On e.supp)
    (hw : W.On s) (hu : U.On e.supp) :
    ((A*B) • P {e}) (W+U) = (A • P ∅) W * (B • J {e}) U :=
  Poly.split_on (fun _ _ => h.split_single he) ha hb hw hu

lemma congr (heq : ∀ S, Fresh s S → P S = P' S) : Tensorial J s P' where
  shell hs := heq _ hs ▸ h.shell hs
  split hs ht hw hu := by
    rw [← heq _ (hs.append ht), ← heq _ hs, h.split hs ht hw hu]

lemma bind (hs : Fresh s S) : Tensorial J (s ∪ footprint S) (P.bind S) where
  shell ht := by simpa [Finset.union_assoc] using h.shell (hs.append ht)
  split ht hv hw hu := by
    rw [PSys.bind_apply, ← Finset.union_assoc]
    exact h.split (hs.append ht) (by rwa [footprint_union, ← Finset.union_assoc])
      (by rwa [footprint_union, ← Finset.union_assoc]) hu

lemma bind_single (he : Disjoint s e.supp) : Tensorial J (s ∪ e.supp) (P.bind {e}) := by
  simpa using h.bind (Fresh.singleton.mpr he)

lemma shift (hu : U.On s) : Tensorial J s (P.shift U) where
  shell ht := (h.shell ht).shift _
  split hs ht hw hv := by
    simp only [PSys.shift_apply, Poly.shift_apply]
    rw [add_right_comm]
    exact h.split hs ht (hw.add (hu.mono Finset.subset_union_left)) hv

lemma op (ha : A.On s) : Tensorial J s (A • P) where
  shell ht := (h.shell ht).op _
  split hs ht hw hu :=
    Poly.split_left (fun _ _ => h.split hs ht) (ha.mono Finset.subset_union_left) hw hu

lemma sub (h' : Tensorial J s P') : Tensorial J s (P-P') where
  shell ht := (h.shell ht).sub (h'.shell ht)
  split hs ht hw hu := by
    simp only [Pi.sub_apply, Poly.sub_apply, h.split hs ht hw hu, h'.split hs ht hw hu, sub_mul]

lemma add (h' : Tensorial J s P') : Tensorial J s (P+P') where
  shell ht := (h.shell ht).add (h'.shell ht)
  split hs ht hw hu := by
    simp only [Pi.add_apply, Poly.add_apply, h.split hs ht hw hu, h'.split hs ht hw hu, add_mul]

lemma smul (r : ℝ) : Tensorial J s (r • P) where
  shell ht := (h.shell ht).smul _
  split hs ht hw hu := by
    simp only [Pi.smul_apply, Poly.smul_apply, h.split hs ht hw hu, mul_assoc]

end Tensorial

namespace PositiveAt
variable (h : PositiveAt s P W)
include h

lemma mono (hu : U.On s) (hle : W ≤ U) : PositiveAt s P U :=
  ⟨hu, fun hs => (h.sunny hs).mono hle⟩

lemma congr (heq : ∀ S, Fresh s S → P S = P' S) : PositiveAt s P' W :=
  ⟨h.on, fun hs => heq _ hs ▸ h.sunny hs⟩

lemma bind (hs : Fresh s S) : PositiveAt (s ∪ footprint S) (P.bind S) W :=
  ⟨h.on.mono Finset.subset_union_left, fun ht => h.sunny (hs.append ht)⟩

lemma bind_single (he : Disjoint s e.supp) : PositiveAt (s ∪ e.supp) (P.bind {e}) W := by
  simpa using h.bind (Fresh.singleton.mpr he)

lemma add (h' : PositiveAt s P' W) : PositiveAt s (P+P') W :=
  ⟨h.on, fun hs => (h.sunny hs).add (h'.sunny hs)⟩

lemma smul {r : ℝ} (hr : 0 ≤ r) : PositiveAt s (r • P) W :=
  ⟨h.on, fun hs => (h.sunny hs).smul hr⟩

variable (hp : Tensorial J s P)
include hp

lemma d (hu : 0 ≤ U) : PositiveAt s (d U • P) W :=
  ⟨h.on, fun hs => (h.sunny hs).d (hp.shell hs) hu⟩

lemma ux (x : QRow ℕ) : PositiveAt s (ux x • P) W := h.d hp x.sq_nonneg

lemma shift_sub (hu : 0 ≤ U) : PositiveAt s (P.shift U - P) W :=
  ⟨h.on, fun hs => (h.sunny hs).shift_sub (hp.shell hs) hu⟩

end PositiveAt

namespace Test
variable (h : Test J)
include h

lemma tensorial : Tensorial J ∅ J := h.toTensorial
lemma moments : Moments J := h.toMoments

lemma zero (e : Edge) : J {e} 0 = 0 := by simpa using h.diag e 0 0

lemma diagId (e : Edge) (r : ℝ) : J {e} (r • HMat.diagId e.supp) = 2 * r := by
  rw [Edge.supp, ← Finset.singleton_union, HMat.diagId_union (by simp [e.ne]),
    smul_add, h.diag, two_mul]

lemma shell_batch (hs : Batch S) : (J S).Shell (footprint S) := by
  simpa using h.shell hs.fresh

lemma shell_edge (e : Edge) : (J {e}).Shell e.supp := by
  simpa using h.shell_batch (.singleton e)

lemma u_a (e : Edge) : (ux (QMat.unitRow e.a) • J {e}) 0 = 1 := by
  have hh := ((h.shell_edge e).eval_add_sq (.unitRow e.a) 0).symm
  rw [h.zero, zero_add, zero_add, QMat.sq_unitRow] at hh
  rw [hh]
  simpa using h.diag e 1 0

lemma u_b (e : Edge) : (ux (QMat.unitRow e.b) • J {e}) 0 = 1 := by
  have hh := ((h.shell_edge e).eval_add_sq (.unitRow e.b) 0).symm
  rw [h.zero, zero_add, zero_add, QMat.sq_unitRow] at hh
  rw [hh]
  simpa using h.diag e 0 1

end Test

namespace Tensorial
variable (h : Tensorial J s P)
include h

lemma weight_single (hj : Test J) (hw : PositiveAt s P W) (he : Disjoint s e.supp) :
    (P {e}).Weight e.supp 2 := by
  refine (hw.sunny (Fresh.singleton.mpr he)).weight_diag (k := 1)
    (h.shell_single he) hw.on he (fun u _ =>
      ⟨P ∅ (W + u • HMat.diagId s) * 2, fun v _ => ?_⟩)
  rw [h.split_single he (hw.on.add ((HMat.on_diagId s).rat_smul _))
    ((HMat.on_diagId e.supp).rat_smul _),
    ← Rat.cast_smul_eq_qsmul ℝ v, hj.diagId, mul_assoc, pow_one]

lemma weight (hj : Test J) (hw : PositiveAt s P W) (hs : Fresh s S) (he : e ∈ S) :
    (P S).Weight e.supp 2 := by
  let R := S.erase e
  have un : R ∪ {e} = S := by
    rw [Finset.union_comm, Finset.singleton_union]; exact Finset.insert_erase he
  have hsr : Fresh s R := hs.subset (Finset.erase_subset ..)
  have hd : Disjoint (s ∪ footprint R) e.supp :=
    Fresh.singleton.mp ((un.symm ▸ hs).tail (by simp [R]))
  rw [← un]
  exact (h.bind hsr).weight_single hj (hw.bind hsr) hd

variable (hj : Test J) (hw : PositiveAt s P W) (he : Disjoint s e.supp)
include hj hw he

lemma d_single (hu : U.On e.supp) :
    d U • P {e} = ((d U • J {e}) 0) • P ∅ := by
  refine ((h.shell_single he).pins.op _).ext_on
    ((h.shell_base.pins.mono Finset.subset_union_left).smul _) (fun V hv => ?_)
  rw [← (h.weight_single hj hw he).op_clip (.d_in hu) V, Poly.smul_apply,
    ← (h.shell_base.pins.weight_disjoint he).clip V,
    hv.onSet_compl he]
  simpa [mul_comm] using h.split_single_op he .one (.d hu) (V.on_onSet_coe s)
    (HMat.on_zero _)

lemma u_a : ux (QMat.unitRow e.a) • P {e} = P ∅ := by
  unfold ux
  rw [h.d_single hj hw he (QMat.cols_unitRow e.a_mem).sq, ← ux, hj.u_a, one_smul]

lemma u_b : ux (QMat.unitRow e.b) • P {e} = P ∅ := by
  unfold ux
  rw [h.d_single hj hw he (QMat.cols_unitRow e.b_mem).sq, ← ux, hj.u_b, one_smul]

lemma diagonal_shift (V : HMat ℕ) (c : ℝ) :
    P {e} (V + c • (HMat.diagId {e.b} - HMat.diagId {e.a})) = P {e} V := by
  apply Poly.eval_add_of_d_zero
  rw [← QMat.sq_unitRow, ← QMat.sq_unitRow, map_smul, map_sub, ← ux, ← ux,
    smul_assoc, sub_smul, h.u_b hj hw he, h.u_a hj hw he, sub_self, smul_zero]

end Tensorial

open QMat (unitRow)

variable {x : QRow ℕ}

/-- Attach an edge and link its tail to row x by a square derivative. -/
def PSys.link (P : PSys) (e : Edge) (x : QRow ℕ) : PSys :=
  ux (x - unitRow e.a) • P.bind {e}

@[simp] lemma PSys.link_apply (P : PSys) (e x T) :
    P.link e x T = ux (x - unitRow e.a) • P (insert e T) := by
  simp [PSys.link]

lemma PositiveAt.link (hw : PositiveAt s P W) (hp : Tensorial J s P)
    (he : Disjoint s e.supp) (x : QRow ℕ) :
    PositiveAt (s ∪ e.supp) (P.link e x) W :=
  (hw.bind_single he).ux (hp.bind_single he) _

lemma gram_shift (s : Finset ℕ) (P : PSys) (W U : HMat ℕ) :
    gram s (P.shift U) W = gram s P (W + U) := by
  simp [gram, GramAux.raw, Poly.smul_shift]

namespace Tensorial
variable (h : Tensorial J s P)
include h

lemma link (he : Disjoint s e.supp) (hx : x.Cols s) :
    Tensorial J (s ∪ e.supp) (P.link e x) :=
  (h.bind_single he).op (ux_on ((hx.mono Finset.subset_union_left).sub
    ((QMat.cols_unitRow e.a_mem).mono Finset.subset_union_right)))

lemma link_base (hj : Test J) (hw : PositiveAt s P W) (he : Disjoint s e.supp)
    (hx : x.Cols s) (hu : U.On s) :
    (ux (x - unitRow e.a) • P {e}) U = P ∅ U := by
  have w := h.weight_single hj hw he
  rw [ux_sub, add_smul, add_smul, Poly.add_apply, Poly.add_apply,
    w.op_apply_zero ((ux_on hx).weight he) (by decide) hu he,
    h.u_a hj hw he,
    w.op_apply_zero (.bra_right hx (QMat.cols_unitRow e.a_mem) he)
      (by decide) hu he, add_zero, zero_add]

lemma link_ray (hj : Test J) (hw : PositiveAt s P W) (he : Disjoint s e.supp)
    (hx : x.Cols s) (hc : x.TintRay (color e.a)) (hu : U.On s) (c t : ℝ) :
    P {e} (U + c • (HMat.diagId {e.b} - HMat.diagId {e.a})
      + t • (x - unitRow e.a).sq) = t * P ∅ U := by
  have hz : P {e} U = 0 := by
    simpa [hj.zero] using h.split_single he hu (HMat.on_zero _)
  rw [add_right_comm, h.diagonal_shift hj hw he,
    (h.shell_single he).eval_add_smul_sq (hc.sub (.unitRow _)),
    hz, zero_add, h.link_base hj hw he hx hu]

lemma gram_along {c} (hx : x.TintRay c) (W : HMat ℕ) (t : ℝ) :
    gram s P (W + t • x.sq) = gram s P W + t • gram s (ux x • P) W := by
  rw [← gram_shift]
  conv_rhs =>
    rw [← gramLinear_apply, ← gramLinear_apply, ← map_smul, ← map_add, gramLinear_apply]
  refine gram_congr (fun _ hs => ?_) _
  ext U
  simpa using (h.shell hs).eval_add_smul_sq hx U t

lemma gram_link_along (he : Disjoint s e.supp)
    (hx : x.TintRay (color e.a)) (W : HMat ℕ) (t : ℝ) :
    gram (s ∪ e.supp) (P.bind {e}) (W + t • (x - unitRow e.a).sq)
    = gram (s ∪ e.supp) (P.bind {e}) W + t • gram (s ∪ e.supp) (P.link e x) W :=
  (h.bind_single he).gram_along (hx.sub (.unitRow _)) W t

end Tensorial

end OAI.NumberTheory.BSD.RADCOM.Eul
