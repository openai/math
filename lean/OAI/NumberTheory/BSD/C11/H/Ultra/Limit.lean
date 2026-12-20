module

public import OAI.NumberTheory.BSD.C11.H.Ultra.AirWord
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.H.Ultra.Scalar
public import OAI.NumberTheory.BSD.C11.B.Limit
import OAI.NumberTheory.BSD.Cat.Ultra.Wiring

/-!
# Ultralimits for scripts

`Script.IsLimit` asks for convergence of the quaternionic degrees
on each word and sheet. Existence, uniqueness, covariance of this
limit provided existence of limits of individual quaternionic
degrees and covariance at the stages (and Word.Coherence).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped Quaternion Matrix RealInnerProductSpace

/-! ## Words along transport -/

section AirOps
variable {I : Type*} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Tensor] [D.Tensor]
  {X : ∀ i, (C i).Obj} {x : D.Obj} {ι : Type}

namespace OAI.NumberTheory.BSD.C11.AirWord

variable (X x ι) in
abbrev one [Fintype ι] [DecidableEq ι] : AirWord X x ι where
  toShape := .one ι
  hiObj := X
  loObj := x
  hiRepr i := Word.oneRepr (X i)
  loRepr := Word.oneRepr x

abbrev add (w v : AirWord X x ι) : AirWord X x ι where
  toShape := w.toShape.add v.toShape
  hiObj i := w.hiObj i ⊗ₒ v.hiObj i
  loObj := w.loObj ⊗ₒ v.loObj
  hiRepr i := Word.addRepr (w.hiRepr i) (v.hiRepr i)
  loRepr := Word.addRepr w.loRepr v.loRepr

abbrev bind (w : AirWord X x ι) (v : AirWord w.hiObj w.loObj w.axis) :
    AirWord X x ι where
  toShape := w.toShape.bind v.toShape
  hiObj := v.hiObj
  loObj := v.loObj
  hiRepr i := Word.bindRepr (w.hiRepr i) (v.hiRepr i)
  loRepr := Word.bindRepr w.loRepr v.loRepr

abbrev rebase (w : AirWord X x ι) (κ : Type) [Fintype κ] [DecidableEq κ] :
    AirWord X x κ where
  toShape := w.toShape.rebase κ
  hiObj := w.hiObj
  loObj := w.loObj
  hiRepr := w.hiRepr
  loRepr := w.loRepr

end OAI.NumberTheory.BSD.C11.AirWord

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD.C11

variable {P : Transport C D} [P.Monoidal]
variable (l : P.Link X x)

theorem air_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    l.air (.one X x ι) = l :=
  (l.eq_air (.one X x ι) (rel_tensorOne (fun _ : Unit => l)).symm).symm

theorem air_add (w v : AirWord X x ι) :
    l.air (w.add v) = (l.air w).tens (l.air v) :=
  (l.eq_air (w.add v) <|
    ((l.rel_air_repr w).tens (l.rel_air_repr v)).trans
      (rel_tensorSum (fun _ : w.idx ⊕ v.idx => l)).symm).symm

theorem air_bind (w : AirWord X x ι) (v : AirWord w.hiObj w.loObj w.axis) :
    l.air (w.bind v) = (l.air w).air v :=
  (l.eq_air (w.bind v) <|
    ((l.air w).rel_air_repr v).trans <|
      (rel_tensor_iso (fun _ : v.idx => l.rel_air_repr w)).trans
        (rel_tensorProd (fun _ : v.idx × w.idx => l)).symm).symm

theorem air_rebase (w : AirWord X x ι) (κ : Type) [Fintype κ] [DecidableEq κ] :
    l.air (w.rebase κ) = l.air w := rfl

@[xfer]
theorem rel_air_perm (w v : AirWord X x ι) (e : w.idx ≃ v.idx) :
    (l.air w).relIso (l.air v)
      (fun i => (w.hi i).permObj (v.hi i) e) (w.lo.permObj v.lo e) :=
  (l.rel_air_repr w).trans <|
    (rel_tensorEquiv e (fun _ => l)).trans (l.rel_air_repr v).symm

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
end AirOps

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## Positive definites detect equality -/

open QHerm in
lemma QHerm.bot_ext_pd {m n : WithBot (QHerm ι)}
    (h : ∀ A : QHerm ι, A.PD → A.botScalar m = A.botScalar n) :
    m = n := by
  classical
  have hu := h 1 pd_one
  cases m <;> cases n <;>
    simp only [botScalar_bot, botScalar_coe, WithBot.coe_eq_coe, WithBot.coe_ne_bot,
      WithBot.bot_ne_coe] at hu ⊢
  apply ext_eval
  intro z
  have hp := h (1 + rankOne z) (pd_one.mono (le_add_of_nonneg_right (rankOne_nonneg z)))
  simpa only [botScalar_coe, WithBot.coe_eq_coe, inner_add_right, hu,
    add_right_inj, inner_rankOne] using hp

open HeckeWeil.AR in
lemma QDegree.ext_pd {L : Type*} [RankLat L] (d e : QDegree ι L)
    (h : ∀ A : QHerm ι, ∀ hA : A.PD, d.scalar A hA.nonneg = e.scalar A hA.nonneg) :
    d = e :=
  d.extd_ext e fun _ => QHerm.bot_ext_pd fun A hA => by
    rw [← d.extd_scalar A hA.nonneg, ← e.extd_scalar A hA.nonneg, h A hA]

namespace QColumn

section
variable {C : Stage} [C.Full] {x : C.Obj}

lemma valid_of_pd {d : ∀ s : Sheet x, QDegree ι s.obj.Cut}
    (h : ∀ A : QHerm ι, ∀ hA : A.PD,
      IsColumnChart fun s => (d s).scalar A hA.nonneg)
    (z : QCol ι) :
    IsColumnChart fun s => (d s).probe z where
  add s t u v := by
    have e :
        (d (s.pair t)).extd (u.prod v) = (d s).extd u + (d t).extd v :=
      QHerm.bot_ext_pd fun A hA => by
        simpa only [map_add, QDegree.extd_scalar] using (h A hA).add s t u v
    simp only [QDegree.extd_probe, e, map_add]
  diag s := by
    have e : (d (s.pair s)).extd s.obj.id.graph = (d s).extd ⊤ :=
      QHerm.bot_ext_pd fun A hA => by
        simpa only [QDegree.extd_scalar] using (h A hA).diag s
    simp only [QDegree.extd_probe, e]
  perm s t e u := by
    have eq : (d t).extd ((s.perm t e).cut u) = (d s).extd u :=
      QHerm.bot_ext_pd fun A hA => by
        simpa only [QDegree.extd_scalar] using (h A hA).perm s t e u
    simp only [QDegree.extd_probe, eq]

lemma integral_of_pd {d : QColumn ι x} {f : x ⟶ₒ x}
    (h : ∀ A : QHerm ι, ∀ hA : A.PD, (d.scalar A hA.nonneg).Integral f) :
    d.Integral f := by
  apply (d.chart.integral_iff (.one x) (.one x) f).mpr
  refine QHerm.bot_ext_pd fun A hA => ?_
  rw [← QDegree.extd_scalar _ A hA.nonneg, ← QDegree.extd_scalar _ A hA.nonneg]
  exact h A hA

end

variable {I : Type} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Full] [D.Full]
  {P : Transport C D} [P.Exact] {U : Ultrafilter I}
  {X Y : ∀ i, (C i).Obj} {x y : D.Obj}

/-- Relaxation on the positive definite tests (for columns). -/
def RelaxPD (l : P.Link X x) (h : P.Ultra U)
    (S : ∀ i, QColumn ι (X i)) (s : QColumn ι x) : Prop :=
  ∀ A : QHerm ι, ∀ hA : A.PD,
    ColumnChart.Relax l h (fun i => (S i).scalar A hA.nonneg) (s.scalar A hA.nonneg).d

variable {l : P.Link X x} {m : P.Link Y y} {h : P.Ultra U}
  {S : ∀ i, QColumn ι (X i)} {s : QColumn ι x}

namespace RelaxPD

variable (hs : RelaxPD l h S s)
include hs

lemma integral {f : ∀ i, X i ⟶ₒ X i} {g : x ⟶ₒ x}
    (hr : l.relHom l f g) (hf : ∀ i, (S i).Integral (f i)) :
    s.Integral g :=
  integral_of_pd fun A hA =>
    (hs A hA).integral hr (fun i => (hf i).scalar A hA.nonneg)

lemma rebase [DecidableEq ι] {M : Matrix ι κ ℍ} (N : Matrix κ ι ℍ)
    (hN : M * N = 1) :
    RelaxPD l h (fun i => (S i).rebase M) (s.rebase M) := by
  intro A hA
  simp only [scalar_rebase]
  exact hs _ (hA.cong_of_rightInverse N hN)

lemma follows {T : ∀ i, QColumn ι (Y i)} {t : QColumn ι y}
    (ht : RelaxPD m h T t)
    {f : ∀ i, X i ≅ₒ Y i} {g : x ≅ₒ y}
    (hr : l.relIso m f g)
    (hf : ∀ i z, ((S i).probe z).Follows ((T i).probe z) (f i))
    (z : QCol ι) :
    (s.probe z).Follows (t.probe z) g := by
  intro a
  simp only [d_probe]
  suffices t.d (a.along g) = s.d a by rw [this]
  refine QDegree.ext_pd _ _ fun A hA => ?_
  refine (hs A hA).follows (ht A hA) hr (fun i b => ?_) a
  have eq : (T i).d (b.along (f i)) = (S i).d b :=
    QDegree.ext_probe _ _ fun v => hf i v b
  simp only [d_scalar, eq]

lemma follows_inj {T : ∀ i, QColumn κ (Y i)} {t : QColumn κ y}
    (ht : RelaxPD m h T t)
    {f : ∀ i, X i ≅ₒ Y i} {g : x ≅ₒ y}
    (hr : l.relIso m f g)
    {e : ι → κ} (he : Function.Injective e)
    (hf : ∀ i (z : QCol κ),
      ((S i).probe (z.submatrix e id)).Follows ((T i).probe z) (f i))
    (z : QCol κ) :
    (s.probe (z.submatrix e id)).Follows (t.probe z) g := by
  classical
  let M : Matrix ι κ ℍ := Matrix.submatrix 1 e id
  let N : Matrix κ ι ℍ := Matrix.submatrix 1 id e
  have hN : M * N = 1 := by
    rw [← Matrix.submatrix_mul 1 1 e id e Function.bijective_id, one_mul,
      Matrix.submatrix_one e he]
  have eq (v : QCol κ) : M * v = v.submatrix e id :=
    Matrix.one_submatrix_mul e (Equiv.refl _) _
  rw [← eq, ← probe_rebase]
  refine (hs.rebase N hN).follows ht hr (fun i v => ?_) z
  rw [probe_rebase, eq]
  exact hf i v

end RelaxPD

/-- Limit of columns along a link: the degrees converge on every page. -/
def IsLimit (l : P.Link X x) (h : P.Ultra U)
    (S : ∀ i, QColumn ι (X i)) (s : QColumn ι x) (β : Set.Ioc (0:ℝ) 1) : Prop :=
  ∀ p : Page X x, QDegree.IsLimit ((l.page p).rLim h)
    (fun i => (S i).d (p.hi i)) (s.d p.lo) β

variable {β : Set.Ioc (0:ℝ) 1}

lemma IsLimit.relaxPD (hs : IsLimit l h S s β) : RelaxPD l h S s :=
  fun _ hA p => (hs p).scalar_relax hA

lemma IsLimit.base (hs : IsLimit l h S s β) :
    QDegree.IsLimit (l.rLim h) (fun i => (S i).base) s.base β := by
  have g := hs (.one X x)
  rw [l.page_one] at g
  exact g

lemma IsLimit.copies (hs : IsLimit l h S s β) (j : Type) [Finite j] :
    QDegree.IsLimit ((Transport.Link.pi (fun _ : j => l)).rLim h)
      (fun i => (S i).copies j) (s.copies j) β := by
  have g := hs (.copies X x j)
  rw [l.page_copies] at g
  exact g

lemma IsLimit.closed (hs : IsLimit l h S s β) : s.Closed :=
  fun a => (hs (a.page X)).closed

lemma IsLimit.unique {t : QColumn ι x} {β' : Set.Ioc (0:ℝ) 1}
    (hs : IsLimit l h S s β) (ht : IsLimit l h S t β') :
    s = t :=
  ext _ _ fun a => (hs (a.page X)).unique (ht (a.page X))

lemma exists_limit (hex : ∀ p : Page X x, ∃ d,
    QDegree.IsLimit ((l.page p).rLim h) (fun i => (S i).d (p.hi i)) d β) :
    ∃ s, IsLimit l h S s β := by
  choose d hd using hex
  let e (a : Sheet x) : QDegree ι a.obj.Cut := d (a.page X)
  have he (p : Page X x) : QDegree.IsLimit ((l.page p).rLim h)
      (fun i => (S i).d (p.hi i)) (e p.lo) β := by
    suffices e p.lo = d p by rw [this]; exact hd p
    let q := p.lo.page X
    have hr := l.rel_page_perm p q (.refl _)
    rw [p.lo.perm_eq q.lo (.refl _) (.refl _) (fun _ _ => rfl)] at hr
    refine QDegree.ext_pd _ _ fun A hA => Degree.extd_ext _ _ fun u => ?_
    simpa using ((hd p).scalar_relax hA).iso_extd ((hd q).scalar_relax hA) hr
      (.of_forall fun i =>
        ((S i).scalar A hA.nonneg).valid.perm (p.hi i) (q.hi i) (.refl _)) u
  refine ⟨⟨e, valid_of_pd ?_⟩, he⟩
  intro A hA
  apply ColumnChart.Relax.valid (l := l) (h := h) (D := fun i => (S i).scalar A hA.nonneg)
  exact fun p => (he p).scalar_relax hA

end QColumn
end OAI.NumberTheory.BSD

/-! ## Limits of scripts -/

namespace OAI.NumberTheory.BSD.C11.Script

variable {I : Type} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Full] [D.Full] [∀ i, (C i).Tensor] [D.Tensor]
  {P : Transport C D} [P.Exact] [P.Monoidal]
  {X : ∀ i, (C i).Obj} {x : D.Obj} {U : Ultrafilter I} {ι : Type}

/-- Limit of scripts along a link: the columns converge on every AirWord. -/
def IsLimit (l : P.Link X x) (h : P.Ultra U)
    (S : ∀ i, Script (X i) ι) (s : Script x ι) (β : Set.Ioc (0:ℝ) 1) : Prop :=
  ∀ w : AirWord X x ι,
    QColumn.IsLimit (l.air w) h (fun i => (S i).col (w.hi i)) (s.col w.lo) β

variable {l : P.Link X x} {h : P.Ultra U} {S : ∀ i, Script (X i) ι}
  {s : Script x ι} {β : Set.Ioc (0:ℝ) 1}

namespace IsLimit

variable (hs : IsLimit l h S s β)
include hs

lemma base [Fintype ι] [DecidableEq ι] :
    QColumn.IsLimit l h (fun i => (S i).base) s.base β := by
  have g := hs (.one X x ι)
  rw [l.air_one] at g
  exact g

lemma shape (w : Shape ι) :
    QColumn.IsLimit (Transport.Link.tensor (fun _ : w.idx => l)) h
      (fun i => (S i).col (w.word (X i))) (s.col (w.word x)) β := by
  have g := hs (w.air X x)
  rw [l.air_shape] at g
  exact g

lemma col_of [Fintype ι] [DecidableEq ι]
    (j : Type) [Fintype j] [DecidableEq j] [Nonempty j] :
    QColumn.IsLimit (Transport.Link.tensor (fun _ : j => l)) h
      (fun i => (S i).col (.of (X i) ι j)) (s.col (.of x ι j)) β :=
  hs.shape (.of ι j)

lemma closed (w : Word x ι) : (s.col w).Closed :=
  (hs (w.air X)).closed

lemma unique {t : Script x ι} {β' : Set.Ioc (0:ℝ) 1} (ht : IsLimit l h S t β') :
    s = t :=
  ext _ _ fun w => (hs (w.air X)).unique (ht (w.air X))

lemma covariant (hst : ∀ i, (S i).Covariant) : s.Covariant where
  perm w v e :=
    (hs (w.air X)).relaxPD.follows_inj (hs (v.air X)).relaxPD
      (l.rel_air_perm (w.air X) (v.air X) e) (w.permAxis v e).injective
      (fun i => (hst i).perm ((w.air X).hi i) ((v.air X).hi i) e)

lemma group (w : AirWord X x ι) :
    IsLimit (l.air w) h (fun i => (S i).group (w.hi i)) (s.group w.lo) β := by
  intro v
  have g := hs (w.bind v)
  rw [l.air_bind] at g
  exact g

end IsLimit

lemma exists_limit [Word.Coherence] (hst : ∀ i, (S i).Covariant)
    (hex : ∀ (w : AirWord X x ι) (p : Page w.hiObj w.loObj),
      ∃ d : QDegree w.axis p.loObj.Cut, QDegree.IsLimit (((l.air w).page p).rLim h)
        (fun i => ((S i).col (w.hi i)).d (p.hi i)) d β) :
    ∃ s, IsLimit l h S s β := by
  choose d hd using fun (w : AirWord X x ι) =>
    QColumn.exists_limit (ι := w.axis) (S := fun i => (S i).col (w.hi i)) (hex w)
  refine ⟨⟨fun w => d (w.air X)⟩, fun w => ?_⟩
  let v := w.lo.air X
  change QColumn.IsLimit _ _ _ (d v) _
  suffices d v = d w by rw [this]; exact hd w
  have hr := l.rel_air_perm w v (.refl _)
  have hp : w.lo.permObj v.lo (.refl _) = Iso.refl _ := w.lo.permObj_refl
  rw [hp] at hr
  exact QColumn.ext_probe _ _ fun z =>
    ColumnChart.ext _ _ ((hd w).relaxPD.follows (hd v).relaxPD hr
      (fun i _ => (hst i).perm_of_localize (w.hi i) (v.hi i) (.refl _) (fun _ => rfl)) z)

end OAI.NumberTheory.BSD.C11.Script
