module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Elementary congruences

* `QMat.IsFrame`: invertible in the graded ring on given axes.
* `QMat.shear`: add one row to identity.
* `QMat.Graded.exists_normalize`: normalize a row by invertible graded substitution.
* `HMat.Graded.exists_isolate`: isolate one row when the pivot divides.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ C S : Type} [SetLike S ℍ] {s : Finset ι}

namespace QMat

/-- A unit of the graded ring on `s`. -/
structure IsFrame (P : QMat ι ι) (K : C → S) (c : ι → C) (s : Finset ι) : Prop where
  graded : P.Graded K c c
  «on» : P.On s
  inverse : ∃ R : QMat ι ι, R.Graded K c c ∧ R.On s ∧ P * R = diagId s ∧ R * P = diagId s

namespace IsFrame

variable {P Q : QMat ι ι} {K : C → S} {c : ι → C}

lemma symm (h : P.IsFrame K c s) :
    ∃ R : QMat ι ι, R.IsFrame K c s ∧ P * R = diagId s ∧ R * P = diagId s := by
  obtain ⟨R,g,t,r,l⟩ := h.inverse
  exact ⟨R,⟨g,t,P,h.graded,h.on,l,r⟩,r,l⟩

variable [SubringClass S ℍ]

lemma mul (hp : P.IsFrame K c s) (hq : Q.IsFrame K c s) : (P*Q).IsFrame K c s := by
  obtain ⟨R,gR,tR,rR,lR⟩ := hp.inverse
  obtain ⟨T,gT,tT,rT,lT⟩ := hq.inverse
  refine ⟨hp.graded.mul hq.graded, hp.on.mul hq.on, T*R, gT.mul gR, tT.mul tR, ?_, ?_⟩
  · rw [mul_assoc,← mul_assoc Q,rT,tR.1.diagId_mul,rR]
  · rw [mul_assoc,← mul_assoc R,lR,hq.on.1.diagId_mul,lT]

lemma diagId (s : Finset ι) : (diagId s).IsFrame K c s :=
  ⟨.diagId _, on_diagId _, _, .diagId _, on_diagId _, diagId_self _, diagId_self _⟩

end IsFrame

/-- Identity on `s` plus `v` on row `i`. -/
def shear (s : Finset ι) (i : ι) (v : QRow ι) : QMat ι ι :=
  diagId s + unitCol i * v

variable {i : ι} {v w : QRow ι}

lemma on_shear (hi : i ∈ s) (hv : v.Cols s) : (shear s i v).On s :=
  (on_diagId s).add ⟨(rows_unitCol hi).mul _, hv.mul _⟩

lemma mul_shear_apply {A : QMat κ ι} (h : A.Cols s) (i : ι) (v : QRow ι) (k j) :
    (A * shear s i v) k j = A k j + A k i * v () j := by
  rw [shear,mul_add,h.mul_diagId,← mul_assoc,add_apply,col_mul_row_apply,mul_unitCol_apply]

lemma adj_shear_mul_apply {A : QMat ι κ} (h : A.Rows s) (i : ι) (v : QRow ι) (k j) :
    ((shear s i v).adj * A) k j = A k j + star (v () k) * A i j := by
  rw [shear,adj_add,adj_diagId,adj_mul,adj_unitCol,add_mul,h.diagId_mul,mul_assoc,add_apply,
    col_mul_row_apply,unitRow_mul_apply,adj_apply]

lemma unitRow_mul_shear (hi : i ∈ s) (v : QRow ι) :
    unitRow i * shear s i v = unitRow i + v := by
  rw [shear,mul_add,(cols_unitRow hi).mul_diagId,← mul_assoc,unitRow_mul_unitCol_self,one_mul]

lemma unitRow_mul_shear_of_ne {j} (hj : j ∈ s) (hne : j ≠ i) (v : QRow ι) :
    unitRow j * shear s i v = unitRow j := by
  classical
  rw [shear,mul_add,(cols_unitRow hj).mul_diagId,← mul_assoc,unitRow_mul_unitCol,
    ite_eq_right hne,zero_mul,add_zero]

lemma shear_mul_eq (hi : i ∈ s) (hv : v.Cols s)
    (h : ∀ j, v () j + (1+v () i) * w () j = 0) :
    shear s i v * shear s i w = diagId s := by
  classical
  refine ext fun k j => ?_
  rw [mul_shear_apply (on_shear hi hv).2]
  by_cases he : k = i
  · subst k
    simp only [shear,add_apply,col_mul_row_apply,unitCol_apply,↓reduceIte,_root_.one_mul]
    have : diagId s i i = 1 := by simp [diagId_apply,hi]
    rw [this,add_assoc,h,add_zero]
  · simp [shear,col_mul_row_apply,unitCol_apply,diagId_apply,he]

variable [SubringClass S ℍ] {K : C → S} {c : ι → C}

lemma Graded.shear (h : v.Graded K (fun _ => c i) c) (s : Finset ι) :
    (shear s i v).Graded K c c :=
  (.add (.diagId _) (.mul (.unitCol _) h))

lemma isFrame_shear (hi : i ∈ s) (hg : v.Graded K (fun _ => c i) c) (hs : v.Cols s)
    (hz : 1+v () i ≠ 0) (hm : (1+v () i)⁻¹ ∈ K (c i)) :
    (shear s i v).IsFrame K c s := by
  let d := (1+v () i)⁻¹
  let w := scalar (-d) * v
  have gw : w.Graded K (fun _ => c i) c := (.mul (.scalar (neg_mem hm)) hg)
  have sw : w.Cols s := hs.mul _
  have e : 1+w () i = d := by
    rw [show w () i = -d * v () i from scalar_mul_apply _ _ _ _, _root_.neg_mul]
    have : d * (1+v () i) = 1 := inv_mul_cancel₀ hz
    rw [_root_.mul_add,_root_.mul_one] at this
    exact (congrArg (· + -(d * v () i)) this.symm).trans (by abel)
  refine ⟨hg.shear s, on_shear hi hs, shear s i w, gw.shear s, on_shear hi sw,
    shear_mul_eq hi hs (fun j => ?_), shear_mul_eq hi sw (fun j => ?_)⟩
  · simp [w,d,mul_inv_cancel_left₀ hz]
  · rw [e]; simp [w]

lemma isFrame_shear_of_zero (hi : i ∈ s) (hg : v.Graded K (fun _ => c i) c) (hs : v.Cols s)
    (hz : v () i = 0) : (shear s i v).IsFrame K c s := by
  apply isFrame_shear hi hg hs
  · simp [hz]
  · simp [hz]

lemma Graded.exists_normalize {F : C → QField} {k : C}
    (hg : v.Graded F (fun _ => k) c) (hs : v.Cols s) (hz : v () i ≠ 0) :
    ∃ P : QMat ι ι, P.IsFrame F c s ∧ v * P = QMat.unitRow i := by
  classical
  have he : k = c i := hg.color hz
  subst k
  have hi := hs hz
  let w := v - QMat.unitRow i
  have hw : 1+w () i = v () i := by simp [w,unitRow_apply]
  have hf := isFrame_shear hi (v := w) (hg.sub (.unitRow i))
    (hs.sub (cols_unitRow hi)) (hw.symm ▸ hz) (by rw [hw]; exact inv_mem (hg.mem () i))
  obtain ⟨P,hP,hL,_⟩ := hf.symm
  have e : QMat.unitRow i * QMat.shear s i w = v := by rw [unitRow_mul_shear hi]; unfold w; abel
  exact ⟨P,hP,by rw [← e,mul_assoc,hL,(cols_unitRow hi).mul_diagId]⟩

end QMat

namespace HMat

variable {A : HMat ι} {i j : ι} {v : QRow ι}

/-- Row has all off-diagonal entries zero. -/
def Lone (A : HMat ι) (i : ι) : Prop :=
  ∀ ⦃j⦄, i ≠ j → A i j = 0

lemma Lone.flip (h : A.Lone i) (hne : j ≠ i) : A j i = 0 := by
  rw [← star_apply, h hne.symm, star_zero]

lemma On.lone (hs : A.On s) (hi : i ∉ s) : A.Lone i :=
  fun j _ => hs.1.eq_zero hi j

lemma On.pull_shear (hs : A.On s) (i : ι) (v : QRow ι) (j k) :
    A.pull (.shear s i v) j k =
      A j k + A j i * v () k + star (v () j) * (A i k + A i i * v () k) := by
  rw [mat_pull,QMat.mul_assoc,QMat.adj_shear_mul_apply (hs.1.mul _),
    QMat.mul_shear_apply hs.2,QMat.mul_shear_apply hs.2]

lemma Lone.pull_shear (h : A.Lone j) (hs : A.On s) (hne : j ≠ i) (hv : v () j = 0) :
    (A.pull (.shear s i v)).Lone j := by
  intro k hk
  rw [hs.pull_shear,h hk,h hne,hv]
  simp

variable [SubringClass S ℍ] {K : C → S} {c : ι → C}

/-- Clear row `i` by congruence when its diagonal divides the other entries.
Doesn't disturb any other already clear rows; only changes one coordinate
function. -/
lemma Graded.exists_isolate (hA : A.Graded K c) (hs : A.On s) (hi : i ∈ s)
    (hd : ∀ j, i ≠ j → A i j ≠ 0 → ∃ x ∈ K (c i), A i i * x = A i j) :
    ∃ P : QMat ι ι, P.IsFrame K c s ∧ (A.pull P).Lone i ∧
      (∀ j, A.Lone j → (A.pull P).Lone j) ∧
      ∀ j ∈ s, j ≠ i → QMat.unitRow j * P = QMat.unitRow j := by
  have h (j : ι) : ∃ x ∈ K (c i), (x ≠ 0 → i ≠ j ∧ A i j ≠ 0) ∧
      (i ≠ j → A i j + A i i * x = 0) := by
    by_cases e : i ≠ j ∧ A i j ≠ 0
    · obtain ⟨x,hx,he⟩ := hd j e.1 e.2
      exact ⟨-x, neg_mem hx, fun _ => e, fun _ => by simp [he]⟩
    · exact ⟨0, zero_mem _, fun hz => (hz rfl).elim, fun hij => by
        simpa using not_ne_iff.mp (fun hz => e ⟨hij,hz⟩)⟩
  choose x xm xn xe using h
  let v : QRow ι := QMat.of (fun _ j => x j)
    ⟨Finset.univ,s,fun _ j hz => ⟨Finset.mem_univ _, hs.2 (xn j hz).2⟩⟩
  have gv : v.Graded K (fun _ => c i) c :=
    ⟨fun _ j hz => hA.color (xn j hz).2, fun _ j => xm j⟩
  have sv : v.Cols s := fun _ j hz => hs.2 (xn j hz).2
  have vi : v () i = 0 := not_ne_iff.mp (fun hz => (xn i hz).1 rfl)
  have hl : (A.pull (.shear s i v)).Lone i := by
    intro j hij
    rw [hs.pull_shear,vi,star_zero,zero_mul,add_zero]
    exact xe j hij
  refine ⟨.shear s i v, QMat.isFrame_shear_of_zero hi gv sv vi, hl, ?_,
    fun j hj hji => QMat.unitRow_mul_shear_of_ne hj hji v⟩
  intro j hj
  by_cases hji : j = i
  · exact hji.symm ▸ hl
  · exact hj.pull_shear hs hji (not_ne_iff.mp fun hz => (xn j hz).2 (hj.flip (Ne.symm hji)))

end HMat
end OAI.NumberTheory.BSD.RADCOM
