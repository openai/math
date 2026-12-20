module

public import OAI.NumberTheory.BSD.C03.Coord.Initial
import OAI.NumberTheory.BSD.C03.Coord.Models
import OAI.NumberTheory.BSD.C03.Form.TwistMaps
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.Cat.Arrow.Tensor

namespace OAI.NumberTheory.BSD.C02.CoGraphs
open ShaFiniteness Stage Obj Function HeckeWeil.AR Filter
open AC Graphs Lit Space
open scoped Classical

noncomputable section

variable {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place} {c : CoGraphs F v}
  {X Y Z X' Y' : Space} {i j k i' j' k' : ℕ} {B D E B' D' : A.Bundle}

private lemma sum_bilin {P Q R : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]
    (b : P → Q → R)
    (hl : ∀ x x' y, b (x+x') y = b x y + b x' y)
    (hr : ∀ x y y', b x (y+y') = b x y + b x y')
    {I J : Type} [Fintype I] [Fintype J] (x : I → P) (y : J → Q) :
    ∑ a : I × J, b (x a.1) (y a.2) = b (∑ i, x i) (∑ j, y j) := by
  rw [Fintype.sum_prod_type]
  let l y : P →+ R := .mk' (fun x => b x y) (fun x x' => hl x x' y)
  let r x : Q →+ R := .mk' (b x) (hr x)
  symm
  refine (map_sum (l _) x _).trans (Finset.sum_congr rfl fun i _ => map_sum (r _) y _)

private lemma int_tens {f : B.fiber ⟶ₒ B'.fiber} {g : D.fiber ⟶ₒ D'.fiber}
    (hf : B.form.Integral B'.form f) (hg : D.form.Integral D'.form g) :
    (B ⊗ᵦ D).form.Integral (B' ⊗ᵦ D').form (f ⊗ₕ g) := by
  rw [Bundle.tens_form, Bundle.tens_form]
  exact hf.tens hg

def Model.tens (x : c.Model i X B) (y : c.Model j Y D) (e : i + j = k) :
    c.Model k (X.tens Y) (B ⊗ᵦ D) where
  grade := by rw [Space.grade_tens, x.grade, y.grade, e]
  I := x.I × y.I
  p a := mboth e * (x.p a.1).tens (y.p a.2)
  s a := (x.s a.1).tens (y.s a.2) * mparts e
  pc a := by simpa using
    (Mat.Cost.reindex (Y := box k) (append e)).mul ((x.pc a.1).tens (y.pc a.2))
  sc a := by simpa using
    ((x.sc a.1).tens (y.sc a.2)).mul (Mat.Cost.reindex (X := box k) (fun n => (append e n).symm))
  res := by
    simp only [Mat.mul_assoc _ (mparts _), ← Mat.mul_assoc (mparts _), mparts_both,
      Mat.one_mul, Mat.tens_mul_tens]
    rw [sum_bilin Mat.tens Mat.add_tens Mat.tens_add
      (fun a => x.s a * x.p a) (fun b => y.s b * y.p b)]
    filter_upwards [x.res,y.res] with n hx hy
    rw [Mat.tens_apply, hx, hy, ← Mat.tens_apply, Mat.one_tens_one]
  pr a := (c.tensIso e).fiber.symm.hom ∘ₒ x.pr a.1 ⊗ₕ y.pr a.2
  inc a := x.inc a.1 ⊗ₕ y.inc a.2 ∘ₒ (c.tensIso e).fiber.hom
  ipr a := (c.tensIso e).symm.hom.formIntegral.comp (int_tens (x.ipr _) (y.ipr _))
  iinc a := (int_tens (x.iinc _) (y.iinc _)).comp (c.tensIso e).hom.formIntegral
  res' := by
    simp only [Hom.assoc _ (c.tensIso e).fiber.hom, ← Hom.assoc (c.tensIso e).fiber.hom,
      Iso.hom_symm_comp, Hom.id_comp, ← Hom.tens_comp]
    rw [sum_bilin Hom.tens Hom.add_tens Hom.tens_add
      (fun a => x.inc a ∘ₒ x.pr a) (fun b => y.inc b ∘ₒ y.pr b),
      x.res', y.res']
    exact id_tens_id ..
  read a b := by
    rw [Mat.mul_assoc, ← Mat.mul_assoc _ _ (mparts _), Mat.tens_mul_tens]
    erw [Hom.assoc, ← Hom.assoc _ _ (c.tensIso e).fiber.hom, ← Hom.tens_comp]
    exact (x.read a.1 b.1).tens (y.read a.2 b.2) e

private theorem test_tens
    {x : c.Model i X B} {x' : c.Model i X' B'}
    {y : c.Model j Y D} {y' : c.Model j Y' D'}
    {M : X.Mat X'} {N : Y.Mat Y'} {f : B.fiber ⟶ₒ B'.fiber} {g : D.fiber ⟶ₒ D'.fiber}
    (m : Match x x' M f) (n : Match y y' N g)
    (e : i + j = k) :
    Match (x.tens y e) (x'.tens y' e) (M.tens N) (f ⊗ₕ g) := by
  refine Match.of_test ?_
  rintro ⟨a,b⟩ ⟨u,v⟩
  dsimp only [Model.tens]
  have h := (m.test a u).tens (n.test b v) e
  simpa only [← Mat.tens_mul_tens, Hom.tens_comp, Hom.assoc, Mat.mul_assoc] using h

theorem Match.tens
    {x : c.Model i X B} {x' : c.Model i' X' B'}
    {y : c.Model j Y D} {y' : c.Model j' Y' D'}
    {M : X.Mat X'} {N : Y.Mat Y'} {f : B.fiber ⟶ₒ B'.fiber} {g : D.fiber ⟶ₒ D'.fiber}
    (m : Match x x' M f) (n : Match y y' N g)
    (e : i + j = k) (e' : i' + j' = k') :
    Match (x.tens y e) (x'.tens y' e') (M.tens N) (f ⊗ₕ g) := by
  cases m.1
  cases n.1
  subst k k'
  exact test_tens m n rfl

/-! Structural isos -/

variable (x : c.Model i X B) (y : c.Model j Y D) (z : c.Model k Z E)

private theorem of_legs {y : c.Model i Y D} {M : X.Mat Y} {f : B.fiber ⟶ₒ D.fiber}
    (h : ∀ a, ∃ b, M * x.s a = y.s b ∧ f ∘ₒ x.inc a = y.inc b) :
    Match x y M f := by
  refine Match.of_test fun t a => ?_
  obtain ⟨b,hm,hf⟩ := h a
  rw [hm,hf]
  exact y.read _ _

private theorem mt_assoc {r s t t'}
    (e₁ : i+j=r) (e₂ : r+k=t) (e₃ : j+k=s) (e₄ : i+s=t') :
    Match ((x.tens y e₁).tens z e₂) (x.tens (y.tens z e₃) e₄)
      (.assoc _ _ _) (Obj.assoc _ _ _).hom := by
  obtain rfl : t = t' := by omega
  apply of_legs
  rintro ⟨⟨a,b⟩,d⟩
  refine ⟨⟨a,b,d⟩, ?_, ?_⟩
  · dsimp only [Model.tens]
    refine Mat.ext fun n => Matrix.ext fun u q => ?_
    obtain ⟨⟨q,k₀⟩,rfl⟩ := (append e₂ n).surjective q
    obtain ⟨⟨i₀,j₀⟩,rfl⟩ := (append e₁ n).surjective q
    rw [Mat.reindex_mul, Mat.mul_reindex, Equiv.symm_apply_apply,
      Mat.tens_apply_apply, Mat.mul_reindex, Equiv.symm_apply_apply, Mat.tens_apply_apply,
      append_assoc e₁ e₂ e₃ e₄, Mat.mul_reindex, Equiv.symm_apply_apply, Mat.tens_apply_apply,
      Mat.mul_reindex, Equiv.symm_apply_apply, Mat.tens_apply_apply]
    exact mul_assoc ..
  · dsimp only [Model.tens]
    have hu := Hom.tens_comp (x.inc a ⊗ₕ y.inc b) (c.tensIso e₁).fiber.hom (z.inc d)
      (c.B k).fiber.id
    have hv := Hom.tens_comp (x.inc a) (c.B i).fiber.id (y.inc b ⊗ₕ z.inc d)
      (c.tensIso e₃).fiber.hom
    rw [Hom.comp_id] at hu hv
    erw [hu, hv, Hom.assoc ((_ ⊗ₕ _) ⊗ₕ _), ← Hom.assoc (Obj.assoc _ _ _).hom,
      assoc_nat, Hom.assoc, ← c.assoc e₁ e₂ e₃ e₄, Hom.assoc]

theorem match_assoc :
    Match ((x.tens y rfl).tens z rfl) (x.tens (y.tens z rfl) rfl)
      (.assoc _ _ _) (Obj.assoc _ _ _).hom :=
  mt_assoc x y z _ _ _ _

private theorem of_legs_map {y : c.Model i Y D} {M : X.Mat Y} {f : B.fiber ⟶ₒ D.fiber}
    {N : MatrixAt i} {g : c.Arrow i} (hr : c.Read N g)
    (h : ∀ a, ∃ b, M * x.s a = y.s b * N ∧ f ∘ₒ x.inc a = y.inc b ∘ₒ g) :
    Match x y M f := by
  refine Match.of_test fun t a => ?_
  obtain ⟨b,hm,hf⟩ := h a
  rw [hm,hf,← Mat.mul_assoc,← Hom.assoc]
  exact (y.read _ _).mul hr

private theorem mt_braid (e : i+j=k) (e' : j+i=k') :
    Match (x.tens y e) (y.tens x e') (.braid _ _) (Obj.braid _ _).hom := by
  obtain rfl : k = k' := by omega
  have hr : c.Read (.reindex (swap e e')) (c.map k (Sq.braid F e e')) := by
    apply c.read_sq
    refine .of_forall fun n => Matrix.ext fun a b => ?_
    rw [Mat.reindex_apply_apply]
    change _ = F.field.val.toRingHom (Sq.braid F e e' n a b)
    rw [Sq.braid_def F e e' n a b, apply_ite F.field.val.toRingHom, map_one, map_zero]
    congr 1
  apply of_legs_map _ hr
  rintro ⟨a,b⟩
  refine ⟨⟨b,a⟩,?_,?_⟩
  · dsimp only [Model.tens]
    refine Mat.ext fun n => Matrix.ext fun u q => ?_
    rw [Mat.reindex_mul, Mat.mul_reindex, Mat.tens_apply_apply,
      Mat.mul_reindex, Mat.mul_reindex]
    rw [Graphs.swap, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Mat.tens_apply_apply]
    exact mul_comm ..
  · dsimp only [Model.tens]
    erw [← Hom.assoc, braid_nat, Hom.assoc, ← c.braid e e', Hom.assoc]

theorem match_braid :
    Match (x.tens y rfl) (y.tens x rfl) (.braid _ _) (Obj.braid _ _).hom :=
  mt_braid x y _ _

/-! Unit model -/

private def trivialEq (n) : Idx 0 n ≃ Unit :=
  ⟨fun _ => (),fun _ i => Fin.elim0 i,fun _ => funext (fun i => Fin.elim0 i),fun _ => rfl⟩

def unitModel (c : CoGraphs F v) : c.Model 0 .unit A.unit where
  grade := rfl
  I := Unit
  p _ := .reindex fun n => (trivialEq n).symm
  s _ := .reindex trivialEq
  pc _ := Mat.Cost.reindex _
  sc _ := Mat.Cost.reindex _
  res := .of_forall fun n => by
    rw [Fintype.sum_unique, Mat.reindex_mul_reindex_symm]
  pr _ := c.unitIso.fiber.symm.hom
  inc _ := c.unitIso.fiber.hom
  ipr _ := c.unitIso.symm.hom.formIntegral
  iinc _ := c.unitIso.hom.formIntegral
  res' := by rw [Fintype.sum_unique, Iso.hom_symm_comp]
  read _ _ := by
    rw [Mat.reindex_symm_mul_reindex, Iso.symm_hom_comp]
    exact Read.one

private theorem mt_left (e : 0 + i = k) :
    Match (c.unitModel.tens x e) x (.unitLeft _) (Obj.unitLeft _).hom := by
  obtain rfl : i = k := by omega
  apply of_legs
  rintro ⟨_,a⟩
  refine ⟨a,?_,?_⟩
  · dsimp only [Model.tens, unitModel]
    refine Mat.ext fun n => Matrix.ext fun u q => ?_
    obtain ⟨⟨t,q⟩,rfl⟩ := (append e n).surjective q
    rw [Mat.reindex_mul, Mat.mul_reindex, Equiv.symm_apply_apply,
      Mat.tens_apply_apply, Mat.reindex_apply_apply, ite_eq_left (by rfl), one_mul, append_unit_left]
    rfl
  · dsimp only [Model.tens, unitModel]
    have h := Hom.tens_comp A.G.unit.id c.unitIso.fiber.hom (x.inc a) (c.B i).fiber.id
    rw [Hom.id_comp, Hom.comp_id] at h
    erw [h, Hom.assoc (A.G.unit.id ⊗ₕ _), ← Hom.assoc, unitLeft_nat,
      Hom.assoc, ← c.unitLeft i, Hom.comp_id]

theorem match_left :
    Match (c.unitModel.tens x rfl) x (.unitLeft _) (Obj.unitLeft _).hom :=
  mt_left x _

theorem match_right :
    Match (x.tens c.unitModel rfl) x (.unitRight _) (Obj.unitRight _).hom := by
  apply of_legs
  rintro ⟨a,_⟩
  refine ⟨a,?_,?_⟩
  · dsimp only [Model.tens, unitModel]
    refine Mat.ext fun n => Matrix.ext fun u q => ?_
    obtain ⟨⟨q,t⟩,rfl⟩ := (append (Nat.add_zero i) n).surjective q
    rw [Mat.reindex_mul, Mat.mul_reindex, Equiv.symm_apply_apply,
      Mat.tens_apply_apply, Mat.reindex_apply_apply, ite_eq_left (by rfl), mul_one, append_unit_right]
    rfl
  · dsimp only [Model.tens, unitModel]
    have h := Hom.tens_comp (x.inc a) (c.B i).fiber.id A.G.unit.id c.unitIso.fiber.hom
    rw [Hom.id_comp, Hom.comp_id] at h
    erw [h, Hom.assoc (_ ⊗ₕ A.G.unit.id), ← Hom.assoc, unitRight_nat,
      Hom.assoc, ← c.unitRight i, Hom.comp_id]

/-! Rank via slicing -/

private def origin (c : CoGraphs F v) (i : ℕ) : c.Model i (box i) (c.B i) where
  grade := rfl
  I := Unit
  p _ := 1
  s _ := 1
  pc _ := .one
  sc _ := .one
  res := .of_forall fun n => by rw [Fintype.sum_unique, Mat.one_mul]
  pr _ := (c.B i).fiber.id
  inc _ := (c.B i).fiber.id
  ipr _ := Form.Integral.id _
  iinc _ := Form.Integral.id _
  res' := by rw [Fintype.sum_unique, Hom.id_comp]
  read _ _ := by rw [Mat.one_mul, Hom.id_comp]; exact Read.one

private theorem rank_origin {M : MatrixAt i} {f : c.Arrow i}
    (m : Match (origin c i) (origin c i) M f) : f.rk = M.rank c.U := by
  have hm := m.test () ()
  dsimp only [origin] at hm
  rw [Mat.mul_one, Mat.one_mul, Hom.comp_id, Hom.id_comp] at hm
  exact hm.rk

private def Fits (X : Space) : Prop :=
  ∀ᶠ n in dlarge, Fintype.card (X.idx n) ≤ K n ^ X.grade

private theorem packInto (hx : Fits X) :
    ∃ (P : X.Mat (box i)) (p : B.fiber ⟶ₒ (c.B i).fiber)
      (S : (box i).Mat X) (s : (c.B i).fiber ⟶ₒ B.fiber),
      Match x (origin c i) P p ∧ Match (origin c i) x S s ∧
      (∀ᶠ n in dlarge, (S * P) n = (1 : X.Mat X) n) ∧ Injective p ∧ Surjective s := by
  obtain ⟨P,S,hP,hS,res⟩ := cardinal_resolution F (I := Unit) (X := X) (Y := box i)
    (by simpa [Fits,box,x.grade] using hx)
  rw [Fintype.sum_unique] at res
  obtain ⟨p,hp⟩ := exists_match x (origin c i) ((hP ()).good x.grade)
  obtain ⟨s,hs⟩ := exists_match (origin c i) x ((hS ()).good x.grade.symm)
  have e : LeftInverse s p :=
    DFunLike.congr_fun (((hs.mul hp).congr res).unique (.one _))
  exact ⟨P (),p,S (),s,hp,hs,res,e.injective,fun a => ⟨_,e a⟩⟩

variable {x y} {M : X.Mat Y} {f : B.fiber ⟶ₒ D.fiber}

private theorem rank_fits (m : Match x y M f) (hx : Fits X) (hy : Fits Y) :
    f.rk = M.rank c.U := by
  cases m.1
  obtain ⟨P,p,S,s,_,hs,ex,_,es⟩ := packInto x hx
  obtain ⟨Q,q,T,t,hq,_,ey,eq,_⟩ := packInto y hy
  have h := rank_origin (hq.mul (m.mul hs))
  rw [Hom.rk_comp_of_injective eq, Hom.rk_comp_of_surjective f es] at h
  refine h.trans (Mat.rank_congr x.grade.symm ?_)
  filter_upwards [c.large ex,c.large ey] with n exn eyn
  rw [Mat.mul_apply, Mat.mul_apply]
  have en : T n * ((Q n * (M n * S n)) * P n) = M n := by
    rw [Mat.mul_apply,Mat.one_apply] at exn eyn
    rw [Matrix.mul_assoc (Q n), ← Matrix.mul_assoc, eyn, Matrix.one_mul,
      Matrix.mul_assoc, exn, Matrix.mul_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)
  · exact (congrArg Matrix.rank en).symm.trans_le
      ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..))

/-- Tensoring by a small positive-rank space reduces us to
the previous case. -/
private theorem slice (c : CoGraphs F v) (X Y : Space) :
    ∃ Z : Space, Fits Z ∧ Fits (X.tens Z) ∧ Fits (Y.tens Z) ∧ Z.rank c.U ≠ 0 := by
  obtain ⟨a,hx⟩ := X.bound
  obtain ⟨b,hy⟩ := Y.bound
  let r := max a b + 1
  have hr : 0 < r := Nat.succ_pos _
  have hz : ∀ᶠ n in dlarge, r * (K n / r) = K n := by
    filter_upwards [dlarge_dvd hr] with n hn
    exact Nat.mul_div_cancel' (dvd_pow hn (by decide : (2:ℕ) ≠ 0))

  let Z : Space :=
    { idx := fun n => Fin (K n / r)
      grade := 1
      bound := ⟨1,.of_forall fun n => by
        rw [Fintype.card_fin, pow_one, one_mul]
        exact Nat.div_le_self ..⟩ }
  have fit (W : Space) (u : ℕ) (hu : u ≤ r)
      (hw : ∀ᶠ n in dlarge, Fintype.card (W.idx n) ≤ u * K n ^ W.grade) :
      Fits (W.tens Z) := by
    filter_upwards [hw,hz] with n hn en
    simp only [Space.tens, Z, Fintype.card_prod, Fintype.card_fin, pow_succ]
    refine (Nat.mul_le_mul_right _ (hn.trans (Nat.mul_le_mul_right _ hu))).trans ?_
    rw [mul_comm r, mul_assoc, en]

  refine ⟨Z, ?_, fit X a (by unfold r; omega) hx, fit Y b (by unfold r; omega) hy, ?_⟩
  · exact .of_forall fun n => by
      simp only [Z, Fintype.card_fin, pow_one]
      exact Nat.div_le_self ..
  · have rank : (r : ℝ) * Z.rank c.U = 1 := by
      refine tendsto_nhds_unique_of_eventuallyEq ((Z.tendsto_rank c.large).const_mul (r : ℝ))
        tendsto_const_nhds ?_
      filter_upwards [c.large hz] with n en
      have hK : (K n : ℝ) ≠ 0 := by exact_mod_cast (K_pos n).ne'
      simp only [Z, Fintype.card_fin, pow_one]
      rw [← mul_div_assoc, ← Nat.cast_mul, en, div_self hK]
    intro h; rw [h, mul_zero] at rank; exact zero_ne_one rank

theorem Match.rk (m : Match x y M f) : f.rk = M.rank c.U := by
  obtain ⟨W,h,hx,hy,hn⟩ := slice c X Y
  obtain ⟨G,_,⟨w⟩⟩ := c.exists_model W
  have e := rank_fits (.one w) h h
  have e' : (f ⊗ₕ G.fiber.id).rk = (M.tens (1 : W.Mat W)).rank c.U := by
    exact (rank_fits (m.tens (.one w) rfl rfl) hx hy : _)
  rw [Hom.rk_tens, e, Mat.rank_tens _ _ c.large, Mat.rank_one] at e'
  exact mul_right_cancel₀ hn e'


/-! Assembly -/

theorem Match.equal {P : X.Mat Y} {g : B.fiber ⟶ₒ D.fiber}
    (m : Match x y M f) (n : Match x y P g) (h : M = P) : f = g := by
  cases h
  exact m.unique n

variable (c)

def bundle (X : Space) : A.Bundle := (c.exists_model X).choose

def standard (X : Space) : c.Model X.grade X (c.bundle X) :=
  (c.exists_model X).choose_spec.2.some

def realize (M : X.Mat Y) : (c.bundle X).fiber ⟶ₒ (c.bundle Y).fiber :=
  if h : M.Good F.field then (exists_match (c.standard X) (c.standard Y) h).choose else 0

theorem matched (h : M.Good F.field) :
    Match (c.standard X) (c.standard Y) M (c.realize M) := by
  rw [realize, dite_eq_left h]
  exact (exists_match _ _ h).choose_spec

def toOne : c.bundle .unit ≅ᵦ A.unit :=
  (match_id (c.standard .unit) c.unitModel).choose

def toTensor (X Y : Space) : c.bundle (X.tens Y) ≅ᵦ c.bundle X ⊗ᵦ c.bundle Y :=
  (match_id (c.standard _) ((c.standard X).tens (c.standard Y) rfl)).choose

theorem oneOk : Match (c.standard .unit) c.unitModel 1 c.toOne.fiber.hom :=
  (match_id (c.standard .unit) c.unitModel).choose_spec

theorem tensOk (X Y : Space) :
    Match (c.standard (X.tens Y)) ((c.standard X).tens (c.standard Y) rfl) 1
      (c.toTensor X Y).fiber.hom :=
  (match_id (c.standard _) ((c.standard X).tens (c.standard Y) rfl)).choose_spec

def initial : A.Coord F.field where
  U := c.U
  large := c.large
  obj := c.bundle
  map := c.realize
  neutral X := (c.exists_model X).choose_spec.1
  map_one X := (c.matched .one).unique (.one _)
  map_add hm hn := (c.matched (hm.add hn)).unique ((c.matched hm).add (c.matched hn))
  map_mul hm hn := (c.matched (hm.mul hn)).unique ((c.matched hm).mul (c.matched hn))
  len_range hm := (c.matched hm).rk
  unitIso := c.toOne
  tensIso := c.toTensor
  tens_nat hm hn :=
    ((c.tensOk _ _).mul (c.matched (hm.tens hn))).equal
      (((c.matched hm).tens (c.matched hn) rfl rfl).mul (c.tensOk _ _))
      (by simp)
  assoc X Y Z := by
    have m := ((Match.one (c.standard X)).tens (c.tensOk Y Z) rfl rfl).mul
      ((c.tensOk _ _).mul (c.matched .assoc))
    have n := (match_assoc (c.standard X) (c.standard Y) (c.standard Z)).mul
      (((c.tensOk _ _).tens (.one _) rfl rfl).mul (c.tensOk _ _))
    exact m.equal n (by simp)
  braid X Y := by
    have m := (c.tensOk Y X).mul (c.matched .braid)
    have n := (match_braid (c.standard X) (c.standard Y)).mul (c.tensOk _ _)
    exact m.equal n (by simp)
  unitLeft X := by
    have n := (match_left (c.standard X)).mul
      ((c.oneOk.tens (.one _) rfl rfl).mul (c.tensOk _ _))
    exact (c.matched .unitLeft).equal n (by simp)
  unitRight X := by
    have n := (match_right (c.standard X)).mul
      (((Match.one _).tens c.oneOk rfl rfl).mul (c.tensOk _ _))
    exact (c.matched .unitRight).equal n (by simp)
  line := c.line
  line_mono := c.line_mono
  line_zero := c.line_zero
  line_add := c.line_add
  mass_line := c.mass_line
  line_join h := c.line_join h
  integral hg hm := by
    rw [← Bundle.form_integral, Form.form_tw]
    exact (c.matched (hm.good hg)).integral hm

end

public theorem coordAPI : CoordAPI where
  exists_coord c := ⟨c.initial,rfl,c.line_measured⟩

end OAI.NumberTheory.BSD.C02.CoGraphs
