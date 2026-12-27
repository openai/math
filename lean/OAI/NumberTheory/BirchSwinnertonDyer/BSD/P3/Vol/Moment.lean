module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Polynomial


section

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] {A B : C}

namespace Formal

/-- Weight the transform by a polynomial in time. -/
def tint (f : Series A B) (p : ℝ[X]) : Series A B :=
  moment.symm ((moment f).comp (LinearMap.mulRight ℝ p))

lemma moment_tint (f : Series A B) (p q : ℝ[X]) :
    moment (tint f p) q = moment f (q * p) := by
  rw [tint, LinearEquiv.apply_symm_apply]; rfl

private lemma ratio (j k : ℕ) :
    ((-1 : ℝ)^k * k.factorial)⁻¹ * ((-1)^(k+j) * (k+j).factorial) =
      ((-1)^j * j.factorial) * ((k+j).choose j) := by
  have h : (((k+j).choose j) : ℝ) * j.factorial * k.factorial = (k+j).factorial := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k))
  rw [← h, pow_add, inv_mul_eq_iff_eq_mul₀ (by simp [Nat.factorial_ne_zero])]
  ring

variable [CostCat C] [CostLinear ℝ C]

private lemma hasSum_moment_center_pow {f : Series A B} (hf : IsEntire f) (z : ℝ)
    (j : ℕ) :
    HasSum (fun k => z ^ k • tint f (X^j) k)
      (moment (center f z 1) (X^j)) := by
  have h := (hasSum_nat_add_iff' j).mpr (hf.hasSum_center z 1 j)
  rw [Finset.sum_eq_zero, sub_zero] at h
  · rw [moment_X_pow]
    refine (h.const_smul _).congr_fun (fun k => ?_)
    rw [← moment_to_coeff (tint f (X^j)) k, moment_tint, ← pow_add, moment_X_pow,
      smul_smul _ _ (f _), ratio, smul_smul, smul_smul]
    simp only [bin, Nat.add_sub_cancel, one_pow, mul_one]
    ring_nf
  · intro n hn
    simp [bin,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)]

lemma moment_center {f : Series A B} (hf : IsEntire f) (z : ℝ)
    (p : ℝ[X]) :
    moment (center f z 1) p = eval (tint f p) z := by
  rw [moment_eq_sum]
  refine (HasSum.tsum_eq ?_).symm
  conv =>
    enter [2,2,n]
    rw [mul_smul, ← moment_X_pow]
  refine (hasSum_sum fun n _ => (hasSum_moment_center_pow hf z n).const_smul _).congr_fun
     (fun k => ?_)
  simp only [← moment_to_coeff (tint f _)]
  conv_lhs =>
    rw [moment_tint,p.as_sum_range_C_mul_X_pow]
  simp only [Finset.mul_sum, ← smul_eq_C_mul, mul_smul_comm, map_sum,map_smul,
    Finset.smul_sum,moment_tint]
  congr 1
  funext n
  rw [smul_comm _ (p.coeff n), smul_comm _ (p.coeff n)]

lemma center_Exp (s : End A) (h : IsEntire (Exp s)) (z : ℝ) :
    center (Exp s) z 1 = const (eval (Exp s) z) ≫ Exp s := by
  refine moment_ext (fun p => ?_)
  have e : tint (Exp s) p = Exp s ≫ const (aeval s p) := by
    refine moment_ext (fun q => ?_)
    rw [moment_tint,moment_comp_const,moment_Exp,moment_Exp,mul_comm q p,map_mul]
    rfl
  rw [moment_center h,e,moment_const_comp,moment_Exp]
  unfold eval
  simpa only [comp_const_apply, Linear.smul_comp, Formal.eval] using
    ((h.hasSum_eval z).post (aeval s p)).tsum_eq

end Formal
end

section
variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  {A B : ∀ i, C i}
  {u w a b : I → ℝ} {F : ∀ i, Series (A i) (B i)}

lemma PMWeight.tint (hf : PMWeight u a b w F)
    {p : I → ℝ[X]} (hp : ∀ i, IsTest (a i) (b i) (p i))
    (hn : Moderate u (fun i => (p i).natDegree)) :
    PMWeight u a b w (fun i => Formal.tint (F i) (p i)) := by
  apply of_test
  intro J v r hr q hq hm
  refine (((hf.reindex r).mono hr).test (fun j => (hq j).mul (hp _)) ?_).congr
    (fun _ => (Formal.moment_tint ..).symm)
  refine (hm.add ((hn.comp r).mono hr)).of_le' (fun j => ?_)
  rw [Nat.abs_cast]
  exact_mod_cast natDegree_mul_le

lemma PMWeight.translate [∀ i, CostLinear ℝ (C i)] (hf : PMWeight u a b w F)
    (ha : Poly u a) (hb : Poly u b) (z : ℝ) :
    PMWeight u a b w (fun i => Formal.center (F i) z 1) := by
  apply of_test
  intro J v r hr p hp hn
  have g := ((hf.reindex r).mono hr).tint hp hn
  exact ((g.entire (hr.trans (ha.comp r)) (hr.trans (hb.comp r))).eval z).congr
    (fun _ => (Formal.moment_center (hf.isEntire _) _ _).symm)

end

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C] {W : C}

lemma Formal.center_support {S : Subalgebra ℝ (End W)} (hs : IsClosed (S : Set (End W)))
    {f : End (Formal.of W)} (hf : IsEntire f) (h : f ∈ Formal.support S) (z r : ℝ) :
    Formal.center f z r ∈ Formal.support S :=
  fun n => hs.mem_of_tendsto (hf.hasSum_center _ _ n)
    (Filter.Eventually.of_forall (fun _ => S.sum_mem (fun _ _ => S.smul_mem (h _) _)))

namespace PMBase
open Log Proj

variable {I : Type*} {m n k : I → Shape}

abbrev translateMF (z : ℝ) (f : PMMF W m n) : PMMF W m n :=
  fun i => (f i).map (fun a => Formal.center a z 1)

omit [CostLinear ℝ C] in
lemma translateMF_apply (z : ℝ) (f : PMMF W m n) (i x y) :
    translateMF z f i x y = Formal.center (f i x y) z 1 := rfl

structure Translates (A : PMBase W I) : Prop where
  neg : Poly A.u A.neg
  pos : Poly A.u A.pos
  closed : ∀ i, IsClosed ((A.S i) : Set (End W))

variable {A : PMBase W I} {f : PMMF W m n}

lemma entireEntry (hf : A.Good f) (i x y) : IsEntire (f i x y) := by
  obtain ⟨_,_,h⟩ := hf.wt
  exact PMWeight.isEntire h ⟨i,x,y⟩

lemma translateMF_sub {g : PMMF W m n} (hf : A.Good f) (hg : A.Good g) (z : ℝ) :
    translateMF z (f - g) = translateMF z f - translateMF z g := by
  ext i x y : 3
  have h := (entireEntry (A.good_sub hf hg) i x y).center_add (entireEntry hg i x y) z 1
  exact eq_sub_iff_add_eq.mpr (h.symm.trans
    (congrArg (fun a => Formal.center a z 1) (sub_add_cancel (f i x y) (g i x y))))

lemma translateMF_mul {g : PMMF W n k} (hf : A.Good f) (hg : A.Good g) (z : ℝ) :
    translateMF z (f * g) = translateMF z f * translateMF z g := by
  ext i x y : 3
  simp only [translateMF_apply, MF.mul_apply, Matrix.mul_apply]
  erw [IsEntire.center_sum (F := fun a => f i x a * g i a y)
    (fun a _ => (entireEntry hg i a y).comp (entireEntry hf i x a))]
  exact Finset.sum_congr rfl (fun a _ => (entireEntry hg i a y).center_comp (entireEntry hf i x a) z 1)

lemma Envelope.translate {w : I → ℝ} (hf : Envelope A.u A.neg A.pos w f)
    (h : A.Translates) (z : ℝ) :
    Envelope A.u A.neg A.pos w (translateMF z f) := by
  obtain ⟨B,hB,hf⟩ := hf
  exact ⟨B,hB,PMWeight.translate hf
    (((Poly.const _ _).mul h.neg).comp _) (((Poly.const _ _).mul h.pos).comp _) z⟩

namespace Translates
variable (h : A.Translates) (z : ℝ)
include h

lemma good (hf : A.Good f) : A.Good (translateMF z f) :=
  ⟨hf.row,hf.col,
    fun i x y => Formal.center_support (h.closed i)
      (entireEntry hf i x y) (hf.mem _ _ _) _ _,
    hf.wt.translate h z⟩

lemma small (hf : A.Small f) : A.Small (translateMF z f) := by
  obtain ⟨c,hc,e⟩ := hf.wt
  exact ⟨h.good z hf.good, c, hc, e.translate h z⟩

@[instance_reducible] def transform : Transform A.ctrl A.ctrl where
  shape m := m
  map := translateMF z
  map_good := h.good z
  map_small := h.small z
  map_sub hf hg := .of_eq hf.row hf.col (translateMF_sub hf hg z)
  map_mul hf hg := .of_eq hf.row hg.col (translateMF_mul hf hg z)

abbrev functor : A.Cat ⥤ A.Cat := (h.transform z).functor

/-- Static object re-identification. -/
def fix (X : A.arch.Cat) :
    Relabel ((h.functor z).obj (A.static.functor.obj X)) (A.static.functor.obj X) where
  e _ := Equiv.refl _
  natural _ _ _ := (Formal.center_const ..).symm

def fixStatic : A.static.functor ⋙ h.functor z ≅ A.static.functor :=
  NatIso.ofComponents (fun X => (h.fix z X).iso) (by
    intro X Y f
    induction f using Proj.Hom.induction
    simp only [Functor.comp_map,Transform.map_arrow]
    exact (h.fix z X).square (h.fix z Y) _ _ (fun _ _ _ => (Formal.center_const ..).symm))

abbrev thaw (X : A.arch.Cat) :
    (h.functor z).obj (A.static.functor.obj X) ≅ A.static.functor.obj X :=
  (h.fixStatic z).app X

variable {X Y Z : A.arch.Cat}

def shift (f : A.static.functor.obj X ⟶ A.static.functor.obj Y) :
    A.static.functor.obj X ⟶ A.static.functor.obj Y :=
  (h.thaw z _).inv ≫ (h.functor z).map f ≫ (h.thaw z _).hom

lemma shift_comp (f : A.static.functor.obj X ⟶ A.static.functor.obj Y)
    (g : A.static.functor.obj Y ⟶ A.static.functor.obj Z) :
    h.shift z (f ≫ g) = h.shift z f ≫ h.shift z g := by
  simp only [shift,Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

lemma shift_static (f : X ⟶ Y) :
    h.shift z (A.static.functor.map f) = A.static.functor.map f := by
  unfold shift
  erw [(h.fixStatic z).hom.naturality f, Iso.inv_hom_id_assoc]

lemma shift_eq {f g : A.static.functor.obj X ⟶ A.static.functor.obj Y}
    (e : (h.functor z).map f ≫ (h.thaw z _).hom =
      (h.thaw z _).hom ≫ g) :
    h.shift z f = g := by rw [shift, e,Iso.inv_hom_id_assoc]

lemma shift_eq_rep (f g : Rep (A.static.functor.obj X) (A.static.functor.obj Y))
    (e : ∀ i x y, Formal.center (f.mat i x y) z 1 = g.mat i x y) :
    h.shift z f.arrow = g.arrow := by
  apply h.shift_eq
  rw [Transform.map_arrow]
  exact (h.fix z X).square (h.fix z Y) _ _ (fun i x y => (e i x y).symm)

end Translates
end PMBase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
