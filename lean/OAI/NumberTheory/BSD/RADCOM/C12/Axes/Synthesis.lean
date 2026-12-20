module
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Diary
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Embed
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Axes
open scoped Quaternion RealInnerProductSpace
variable {T : Tower} {W : Coh} [W.Linear KB]
  {a : ℕ} {Y : Tests T W.N} (H : Oven T W PUnit)
  (D : Diary T W Y) (o : Fin a → D.L)

/-- Horizontal realization using the fixed diary and frame, including
oven evidence (kept baked horizontal diagrams). -/
structure Exhibits (F : Pen T W.C) (v : ℕ → Fin a → ℍ) : Prop where
  diag : D.Diagonal F
  axis : ∀ i ∈ F.supp, color i = .E
  kept : H.Kept (fun _ => F)
  value : ∀ i ∈ F.supp, D.vec F i = eval o (v i)

def spectrum : Spectrum T W a := ⟨Exhibits H D o⟩

variable [D.Laws] {F G : Pen T W.C} {v : ℕ → Fin a → ℍ}

namespace Exhibits

variable {H D o}

lemma gram (hf : Exhibits H D o F v) (ho : Ortho o) :
    F.gram Y.c W.d 0 = (Spectrum.matrix F.supp v).cov := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [← hf.diag.H]

  rw [HMat.mat_cov, QMat.mul_apply_fintype]
  by_cases hi : i ∈ F.supp
  · by_cases hj : j ∈ F.supp
    · simp [hf.value i hi, hf.value j hj, ho.eval_pair, hi,hj]
    · simp [hf.diag.off hj, hj]
  · simp [hf.diag.off hi, hi]

variable [H.Laws]

lemma iso (hf : Exhibits H D o F v) {f} (he : F.Iso G f)
    (hg : G.Family) (eq : G.supp = F.supp) : Exhibits H D o G v where
  diag := hf.diag.iso he hg eq
  axis := eq.symm ▸ hf.axis
  kept := hf.kept.iso (fun _ => eq)
    (fun _ => by rw [hg.dom, hf.diag.family.dom, eq]) (fun _ => ⟨_,he⟩)
  value i hi := by rw [hf.diag.vec_iso he hg eq, hf.value i (eq ▸ hi)]

lemma prod (hf : Exhibits H D o F v) (hg : Exhibits H D o G v)
    (hd : Disjoint F.supp G.supp) : Exhibits H D o (F.prod G) v where
  diag := hf.diag.prod hg.diag hd
  axis i hi := (Finset.mem_union.mp hi).elim (hf.axis i) (hg.axis i)
  kept := hf.kept.prod hg.kept (fun _ => hf.diag.family.sound)
    (fun _ => hg.diag.family.sound) hd
  value i hi := by
    rcases Finset.mem_union.mp hi with h | h
    · rw [hf.diag.vec_prod_left hg.diag hd h, hf.value i h]
    · rw [hf.diag.vec_prod_right hg.diag hd h, hg.value i h]

omit [H.Laws] in
lemma empty (hh : Hot Y H) (v) : Exhibits H D o (Y.c ∅) v where
  diag := D.of_one hh.emp
  axis := by simp [hh.emp.supp]
  kept := hh.kept .empty
  value := by simp [hh.emp.supp]

lemma rich (hh : Hot Y H) (hor : ∀ v, Shows H D (fun _ => eval o v))
    {s : Finset ℕ} (he : ∀ i ∈ s, color i = .E) (v) :
    ∃ F, Exhibits H D o F v ∧ F.supp = s := by
  induction s using Finset.induction with
  | empty => exact ⟨_, empty hh _, hh.emp.supp⟩
  | @insert i s hi ih =>
    obtain ⟨G,hg,rfl⟩ := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
    have ci := he i (Finset.mem_insert_self ..)
    obtain ⟨f,k,d,s,vf⟩ := hor (v i) i ci
    have hf : Exhibits H D o (f .unit) v :=
      ⟨d _, by simpa [s], k, by simpa [s] using vf .unit⟩
    exact ⟨_, hf.prod hg (by simpa [s]), by simp [s]⟩

lemma of_one [T.Laws] [Pen.Laws] (hh : Hot Y H) (hf : F.IsOne) :
    Exhibits H D o F v := by
  have d := (D.of_one hh.emp).family
  have g := (D.of_one hf).family
  obtain ⟨_, he, _⟩ := (hf.joint_right d.act d.linear).compare
    (hh.emp.joint_left g.act g.linear) d.lex g.lex d.fine.board g.fine.board
  exact (empty hh v).iso he g (by rw [hf.supp, hh.emp.supp])

end Exhibits

lemma calibrated (ho : Ortho o) : (spectrum H D o).Calibrated Y.c :=
  ⟨fun hf => Exhibits.gram hf ho⟩

lemma laws [T.Laws] [Pen.Laws] [Pen.FamilyAPI T W] [H.Laws]
    (hh : Hot Y H) (ho : Ortho o) (hor : ∀ v, Shows H D (fun _ => eval o v)) :
    (spectrum H D o).Laws where
  family hf := (Exhibits.diag hf).family
  axis hf := Exhibits.axis hf
  rank hf _ hu :=
    let d := Exhibits.diag hf
    (d.family.r hu).trans d.rk
  neutral hf := (Exhibits.diag hf).neutral
  semi hf _ hu := by
    rw [← Exhibits.gram hf ho]
    exact (Exhibits.diag hf).semi_E (Exhibits.axis hf) hu
  congr hf eq := by
    obtain ⟨d,h,k,f⟩ := hf
    exact ⟨d, h, k, fun i hi => by rw [f i hi, eq i hi]⟩
  iso hf := Exhibits.iso hf
  prod hf := Exhibits.prod hf
  joint hf hg j hk := by
    have f := (Exhibits.diag hf).family
    have g := (Exhibits.diag hg).family
    have p := Exhibits.prod hf hg j.disjoint
    obtain ⟨_, he, _⟩ := (f.product g j.disjoint).toJoint.compare j
      p.diag.family.lex hk.lex f.fine.board g.fine.board
    exact p.iso he hk j.supp
  slice hf sub := by
    obtain ⟨d,h,k,f⟩ := hf
    exact ⟨d.slice sub, fun i hi => h i (sub hi), k.slice,
      fun i hi => (d.vec_slice sub hi).trans (f i (sub hi))⟩
  ren {F v s e} hf he sub := by
    obtain ⟨d,h,k,f⟩ := hf
    have ce : ∀ i ∈ s, color (e i) = color i :=
      fun i hi => (h _ (sub i hi)).trans (he i hi).symm
    exact ⟨d.ren ce sub, he, k.ren ce,
      fun i hi => (d.vec_ren ce sub hi).trans (f _ (sub i hi))⟩
  of_one hf := Exhibits.of_one hh hf
  exists_shows := Exhibits.rich hh hor

lemma unary_gram {K : Pen T W.C} (d : D.Diagonal K)
    {x : ℕ} (hs : K.supp = {x}) (hk : D.L.H (D.vec K x) (D.vec K x) = 1) :
    K.gram Y.c W.d 0 = HMat.diagId {x} := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [← d.H, HMat.mat_diagId, QMat.diagId_apply]
  have off (i) (h : i ≠ x) : D.vec K i = 0 := d.off (by simp [hs,h])
  by_cases hi : i = x
  · subst i
    by_cases hj : j = x
    · simp [hj,hk]
    · simp [off j hj,Ne.symm hj]
  · simp [off i hi,hi]

variable {Z : Type 1} [One Z] {s : Z → ℍ} {V : Oven T W Z}

lemma ground (hs : Span s) (ho : Ortho o)
    (h : ∀ j, Shows V D (fun z => s z • o j)) :
    (spectrum H D o).Ground H V s where
  hor hf := Exhibits.kept hf
  vert j x hx := by
    obtain ⟨K,k,d,hk,vk⟩ := h j x hx
    dsimp only at vk
    refine ⟨K, k, fun z => (d z).family, hk, (d 1).rk, ?_, ?_⟩
    · intro u hu
      have semi := (d 1).semi_E (by simp [hk,hx]) hu
      rw [unary_gram D (d 1) (hk 1) (by rw [vk, hs.one, one_smul, ho, ite_eq_left rfl]),
        ← QMat.cov_unitCol, HMat.inner_cov, HMat.quad_unitCol] at semi
      exact semi
    · rintro F v y q ⟨df,c,_,vf⟩ hf hxy hv z
      have hd : Disjoint (K z).supp F.supp := by simp [hk,hf,hxy]
      have hy : y ∈ F.supp := by simp [hf]
      rw [((d z).prod df hd).degree_sum (by simp [hk]) (by simp [hy]) (by rw [hx,c y hy]),
        (d z).vec_prod_left df hd (by simp [hk]),
        (d z).vec_prod_right df hd hy, vk, vf y hy, hv, eval_single, ← add_smul,
        D.L.norm_smul, ho.norm, mul_one]

variable [W.Metric] [W.TensorCompat]

omit [One Z] in
lemma hot {V : Oven T W Z} (hy : Y.Good) (h : V.Heat (Y.push W.NIncl)) : Hot Y V where
  toHeat := h
  supp := hy.valid_c.supp
  sound hb := (hy.valid_c.fine hb).sound (fun _ _ => (Y.neutral ..).bundle)
  emp := hy.valid_c.emp

public theorem synthesis [DiagonalTheory] [Pen.Laws] [Pen.FamilyService] :
    Synthesis where
  build _ _ _ _ hs _ hy _ _ _ _ hh hv st _ _ _ hc := by
    obtain ⟨d,hD⟩ := DiagonalTheory.diary hy
    obtain ⟨o,ho,hor,vert⟩ := realized_frame d (hot hy hh) (hot hy hv) st hs hc
    exact ⟨_, laws _ d o (hot hy hh) ho hor,
      calibrated _ d o ho, ground _ d o hs ho vert⟩

end OAI.NumberTheory.BSD.RADCOM.C12.Axes
