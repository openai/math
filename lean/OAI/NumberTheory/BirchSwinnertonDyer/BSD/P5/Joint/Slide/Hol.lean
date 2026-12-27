module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Translation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Slide.Divide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Variable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Substitute
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Bin

/-! Scalar holomorphic functions acting on germs; tame constants. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

namespace Slide

open Germ Precision Filter Limits

variable {S : Probe} [S.Saturated] {d : Disk}
variable (i : Index) (x : Ban ℂ S) (X : Entire (Ban ℂ S))

open hol TopologicalSpace ArcCat Finset

variable {U : Opens ℂ}

def arc (f : hol U) : (ofEntire U).obj X ⟶ (ofEntire U).obj X :=
  (pull (an f)).map ((ofEntire ⊤).map X.variableMap)

lemma column_arc (f : hol U) : Column (arc X f) :=
  (column_ofEntire ⊤ X.variableMap).pull (an f) (fun _ _ => trivial)

lemma eval_arc (f : hol U) (z : ℂ) (hz : z ∈ U) :
    (eval z hz).map (arc X f) = f.val z • 𝟙 X.base := by
  rw [arc, eval_pull, eval_ofEntire, Entire.eval_variableMap]
  rfl

lemma arc_entire (f : hol U) (t : X ⟶ X)
    (ht : ∀ z ∈ U, (Entire.eval z).map t = f.val z • 𝟙 X.base) :
    arc X f = (ofEntire U).map t :=
  (column_arc X f).ext (column_ofEntire U t) (fun z hz => by
    rw [eval_arc,eval_ofEntire,ht z hz])

lemma arc_raw (f : hol U) (z : U) (n : ℕ) :
    (arc X f).raw z n = (iteratedDeriv n f.val z.val / n.factorial) • 𝟙 X.base := by
  cases n with
  | zero => simpa using! eval_arc X f z.val z.prop
  | succ n =>
    rw [arc,pull_coeff,ofEntire_raw]
    dsimp only [Entire.variableMap]
    simp_rw [Formal.center_monomial]
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · simp [Formal.bin,tcoef,iteratedDeriv_succ']
    · intro k _ hk
      cases k with
      | zero => simp [tcoef_zero]
      | succ k => rw [Formal.bin_of_lt _ _ (show 1 < k+1 by omega),zero_smul,smul_zero]

-- As in ArcCat.tcoef_add.
private lemma ac {f g : ℂ → ℂ} {z} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (n : ℕ) :
    iteratedDeriv n (fun w => f w * g w) z / n.factorial =
      ∑ p ∈ antidiagonal n, (iteratedDeriv p.1 f z / p.1.factorial) *
        (iteratedDeriv p.2 g z / p.2.factorial) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,div_eq_mul_inv,sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have eq : (n.choose k : ℂ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  have ne (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  dsimp only
  rw [← div_eq_mul_inv,div_mul_div_comm,div_eq_div_iff (ne n) (mul_ne_zero (ne _) (ne _))]
  rw [← eq]; ring

lemma arc_mul (f g : hol U) : arc X (f*g) = arc X f ≫ arc X g := by
  refine ArcCat.ext (funext fun z => Formal.ext (fun n => ?_))
  erw [comp_raw,arc_raw,ac (an f _ z.prop) (an g _ z.prop) n,sum_smul]
  beta_reduce
  rw [Formal.comp_apply]
  refine sum_congr rfl (fun j _ => ?_)
  erw [arc_raw,arc_raw,mul_smul,Linear.smul_comp,Linear.comp_smul,Category.id_comp]

def arcRing : hol U →+* End ((ofEntire U).obj X) where
  toFun := arc X
  map_one' := (column_arc X 1).ext (column_id _) (fun _ _ => by simp [eval_arc]; rfl)
  map_zero' := (column_arc X 0).ext column_zero (fun _ _ => by simp [eval_arc])
  map_add' f g := (column_arc X (f+g)).ext ((column_arc X f).add (column_arc X g))
    (fun _ _ => by erw [Functor.map_add]; simp [eval_arc,add_smul])
  map_mul' f g := by rw [mul_comm,arc_mul]; rfl

def θ (h : d.set ⊆ U) : hol U →+* End (G i X d) :=
  ((PV.sheaf i d h).mapEndRingHom ((ofEntire U).obj X)).comp (arcRing X)

lemma θ_apply (h : d.set ⊆ U) (f : hol U) :
    (θ i X h f).coeHom = (PV.sheaf i d h).map (arc X f) := rfl

lemma θ_entire (h : d.set ⊆ U) (f : hol U) (t : X ⟶ X)
    (ht : ∀ z ∈ U, (Entire.eval z).map t = f.val z • 𝟙 X.base) :
    (θ i X h f).coeHom = (O i d).map t := by
  rw [θ_apply,arc_entire X f t ht,PV.sheaf_ofEntire]

lemma θ_ext (h : d.set ⊆ U) (f g : hol U) (e : Set.EqOn f.val g.val U) :
    θ i X h f = θ i X h g :=
  congrArg (a₁ := arc X f) (a₂ := arc X g) (PV.sheaf i d h).map ((column_arc X f).ext (column_arc X g)
    (fun z hz => by rw [eval_arc,eval_arc,e hz]))

lemma chart_scalar (t : X ⟶ X) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (e : ∀ z, (Entire.eval z).map t = g z • 𝟙 X.base) (d : Disk) (n) :
    chart d t n = (iteratedDeriv n g d.c / n.factorial) • 𝟙 X.base := by
  let f : hol ⊤ := ⟨g,hg.differentiableOn.analyticOnNhd isOpen_univ⟩
  have h := arc_raw X f ⟨d.c,trivial⟩ n
  rw [arc_entire X _ t (fun z _ => e z)] at h
  exact h

lemma d_scalar (t v : X ⟶ X) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (e : ∀ z, (Entire.eval z).map t = g z • 𝟙 X.base)
    (e' : ∀ z, (Entire.eval z).map v = deriv g z • 𝟙 X.base) :
    (O i d).map t ≫ derivative i X d - (derivative i X d ≫ (O i d).map t) =
      (O i d).map v := by
  apply derivative_rule
  intro n
  rw [chart_scalar X t hg e,chart_scalar X v hg.deriv e',smul_smul,
    iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  field_simp

/-- Tame constant coefficient algebra. -/
def desk (x : Ban ℂ S) : Subalgebra ℂ (End x) where
  carrier := {b | Tame b.coeHom}
  add_mem' := Tame.add
  mul_mem' := Tame.mul
  algebraMap_mem' z := (Tame.id x).smul z

def track : desk X.base →ₐ[ℂ] End X where
  toFun b := Entire.const b.prop
  map_one' := rfl
  map_zero' := Entire.const_zero _
  map_add' b c := Entire.const_add b.prop c.prop
  map_mul' b c := Entire.const_comp c.prop b.prop
  commutes' z := Entire.const_smul (Tame.id _) z

def tell (d : Disk) : desk X.base →+* End (G i X d) :=
  ((O i d).mapEndRingHom X).comp (track X).toRingHom

def atDesk : desk x →+* End ((asFunctor i).obj x) :=
  ((asFunctor i).mapEndRingHom x).comp (desk x).val.toRingHom

def var (d : Disk) : End (G i X d) :=
  (O i d).map X.variableMap

def affine (a : ℂ) : X ⟶ X := X.variableMap - a • 𝟙 _

lemma eval_affine (a z : ℂ) :
    (Entire.eval z).map (affine X a) = (z-a) • 𝟙 X.base := by
  simp [affine,sub_smul]

lemma linear (a : ℂ) : LinearAt d a (affine X a) := by
  intro n
  rw [chart_scalar X _ (differentiable_id.sub_const a) (eval_affine X a)]
  match n with
  | 0 => simp
  | 1 => simp
  | _+2 => simp [iteratedDeriv_succ']

def read {a : ℂ} (ha : a ∈ d.set) := LinearAt.eval i (affine X a) ha

variable {a : ℂ} (ha : a ∈ d.set)

lemma reads (h : d.set ⊆ U) :
    ReadsZero (θ i X h) a (read i X ha) (Germ.const i d X) := by
  have e : (θ i X h (hol.var - con a)).coeHom = _ :=
    θ_entire i X h (hol.var - con a) (affine X a) (fun z _ => eval_affine X a z)
  constructor
  · rw [e]
    exact (linear X a).kill i ha
  · exact LinearAt.const_eval ..
  · rw [e]
    exact mono_of_mono_fac (linear X a |>.section_eq i ha)
  · intro y hy
    refine ⟨End.coeEnd (y.coeHom ≫ (down ha).slide i X), End.coeHom_injective ?_⟩
    rw [End.coeHom_mul, End.coeHom_coeEnd, e, Category.assoc]
    have t : y.coeHom ≫ LinearAt.eval i (affine X a) ha ≫ Germ.const i d X = 0 := by
      change y.coeHom ≫ read _ _ _ ≫ _ = _
      rw [← Category.assoc,hy,zero_comp]
    rwa [(linear X a).remainder, Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at t

lemma read_coeff (b : desk X.base) :
    (tell i X d b).coeHom ≫ read i X ha = read i X ha ≫ (atDesk i X.base b).coeHom := by
  have c : affine X a ≫ Entire.const b.prop = Entire.const b.prop ≫ affine X a := by
    rw [affine,Preadditive.sub_comp,Preadditive.comp_sub,Entire.variableMap_naturality,
      Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]
  rw [← (linear X a).only_const i ha ((tell i X d b).coeHom ≫ read _ _ ha)]
  · erw [Germ.const_nat_assoc _ _ b.prop,LinearAt.const_eval,Category.comp_id]
    rfl
  · change _ ≫ (O i d).map (Entire.const b.prop) ≫ _ = _
    rw [← Functor.map_comp_assoc,c,Functor.map_comp,Category.assoc,
      show (O i d).map (affine X a) ≫ read i X ha = 0 from (linear X a).kill i ha,comp_zero]

lemma tell_scalar (x : ℂ) :
    (tell i X d (algebraMap ℂ _ x)).coeHom = (O i d).map (x • 𝟙 _) :=
  congrArg (O i d).map ((track X).commutes x)

lemma read_var :
    (var i X d).coeHom ≫ read i X ha =
      read i X ha ≫ (atDesk i X.base (algebraMap ℂ _ a)).coeHom := by
  rw [← read_coeff,tell_scalar]
  change (O i d).map _ ≫ _ = _
  rw [← sub_eq_zero,← Preadditive.sub_comp,← Functor.map_sub]
  exact (linear X a).kill i ha

lemma residues {κ : Type} [Fintype κ] {a : κ → ℂ} (s : ∀ k, a k ∈ d.set)
    (h : d.set ⊆ U) {f : hol U} (z : Zeros f a)
    {t : X ⟶ X} (ht : ∀ x ∈ U, (Entire.eval x).map t = f.val x • 𝟙 X.base) :
    Nonempty (Residues ((O i d).map t) (fun k => read i X (s k))) := by
  rw [← θ_entire i X h f t ht]
  exact ⟨z.residues (fun k => reads i X (s k) h) (θ_ext i X h)⟩

end Slide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
