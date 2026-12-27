module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Wheel.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Repair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.PairExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Module
open scoped Topology TensorProduct

namespace Gap

variable (p : Nat.Primes) (k : ℤ) (n : ℕ)

def jetAction : Act (Gp p) (Jet p n) where
  a g := {
    toFun := fun x => chiQp p g ^ k • (g • x)
    map_zero' := by simp
    map_add' := by intros; rw [smul_add,smul_add] }
  one x := by simp
  mul g h x := by
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [smul_comm g,map_mul,mul_zpow,mul_smul,mul_smul]
  continuous := ((continuous_chiQp p).comp continuous_fst |>.zpow₀ k
    (fun _ => Or.inl (chiQp_ne_zero _))).smul (continuous_fst.smul continuous_snd)



def raw (g : Gp p) : Jet p n →L[ℚ_[p]] Jet p n where
  toFun := (jetAction p k n).a g
  map_add' := map_add _
  map_smul' a x := by
    change chiQp p g ^ k • (g • (a • x)) = a • (chiQp p g ^ k • (g • x))
    rw [smul_comm g,smul_comm _ a]
  cont := by change Continuous (fun x : Jet p n => chiQp p g ^ k • g • x); fun_prop

/-- Invariant jet interval `[k,k+n)`. -/
def Slit : Submodule ℚ_[p] (Jet p n) where
  carrier := {x | ∀ g ∈ H' p, raw p k n g x = x}
  add_mem' hx hy g hg := by rw [map_add,hx g hg,hy g hg]
  zero_mem' _ _ := map_zero _
  smul_mem' a _ hx g hg := by rw [map_smul,hx g hg]

instance : CompleteSpace (Slit p k n) := by
  refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
  change IsClosed {x | ∀ g ∈ H' p, raw p k n g x = x}
  simp_rw [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (raw p k n g).continuous continuous_id

lemma raw_apply (g x) : raw p k n g x = chiQp p g ^ k • g • x := rfl

lemma raw_mul (g h x) :
    raw p k n (g*h) x = raw p k n g (raw p k n h x) := (jetAction p k n).mul g h x

def slip (g : Gp p) : Slit p k n →L[ℚ_[p]] Slit p k n :=
  ((raw p k n g).comp (Slit p k n).subtypeL).codRestrict _ fun x h hh => by
    have hh' : g⁻¹ * h * g ∈ H' p :=
      (inferInstance : (H' p).Normal).conj_mem' h hh g
    change raw p k n h (raw p k n g x) = raw p k n g x
    rw [← raw_mul, show h*g = g*(g⁻¹*h*g) by group, raw_mul, x.property _ hh']

def step := slip p k n (gamma p)

def lo : Jet p (n+1) →L[ℚ_[p]] Jet p n :=
  ⟨((Jet.trunc (Nat.le_succ n)).restrictScalars _).toLinearMap,
    Jet.continuous_trunc p (Nat.le_succ n)⟩

lemma lo_algebraMap (x : BDRPlus p) :
    lo p n (algebraMap _ _ x) = algebraMap _ _ x :=
  (Jet.trunc (Nat.le_succ n)).commutes x

lemma lo_raw (g x) : lo p n (raw p k (n+1) g x) = raw p k n g (lo p n x) := by
  obtain ⟨x,rfl⟩ := Jet.surjective _ _ x
  rw [raw_apply,raw_apply,lo_algebraMap,map_smul,← Jet.algebraMap_smul,
    lo_algebraMap, Jet.algebraMap_smul]

def cut : Slit p k (n+1) →L[ℚ_[p]] Slit p k n :=
  ((lo p n).comp (Slit p k _).subtypeL).codRestrict _ fun x g hg => by
    change raw p k n g (lo p n x) = lo p n x
    rw [←lo_raw,x.property _ hg]

lemma cut_step (x) :
    cut p k n (step p k (n+1) x) = step p k n (cut p k n x) :=
  Subtype.ext (lo_raw p k n _ _)

def hi : Cp p →L[ℚ_[p]] Jet p (n+1) :=
  ⟨(Jet.last p n).restrictScalars _, Jet.continuous_last ..⟩

lemma hi_raw (g x) :
    hi p n ((Wheel.action p (k+n)).a g x) = raw p k (n+1) g (hi p n x) := by
  rw [raw_apply]
  change hi p n (chiQp p g ^ (k+n) • g • x) = _ • (g • Jet.last p n x)
  rw [map_smul,Jet.smul_last, ← mul_smul,
    zpow_add₀ (chiQp_ne_zero _), zpow_natCast]
  rfl

lemma lo_exact : Function.Exact (hi p n) (lo p n) :=
  fun x => (Jet.mem_range_last p n x).symm

lemma cut_surj : Function.Surjective (cut p k n) := by
  intro y
  obtain ⟨x,e⟩ : ∃ x, lo p n x = y.val := by
    obtain ⟨z,h⟩ := Jet.surjective p n y.val
    exact ⟨_, (lo_algebraMap p n z).trans h⟩
  obtain ⟨_,⟨s⟩⟩ := Wheel.soft p (k+n)
  have defect (g) (hg : g ∈ H' p) : ∃ z, hi p n z = raw p k (n+1) g x - x :=
    (lo_exact p n _).mp (by rw [map_sub,lo_raw,e,y.property _ hg,sub_self])
  obtain ⟨z,hz⟩ := Act.correct _ (jetAction p k (n+1)) s
    (hi p n).toLinearMap.toAddMonoidHom (Jet.isClosedEmbedding_last p n).isEmbedding
    (hi_raw p k n) x defect
  refine ⟨⟨x - hi p n z,hz⟩,Subtype.ext ?_⟩
  change lo p n (x - hi p n z) = y.val
  rw [map_sub,e,(lo_exact p n _).mpr ⟨z,rfl⟩,sub_zero]

lemma stalk :
    ∃ f : Wheel.Space p →L[ℚ_[p]] Slit p k (n+1),
      PairExact f (cut p k n) ∧
      ∀ x, f ((1 + q p : ℚ_[p])^(k+n) • Wheel.S p x) = step p k (n+1) (f x) := by
  obtain ⟨z,nz,hg,h⟩ := Wheel.ruby p (k+n)
  let F : Wheel.Space p →L[ℚ_[p]] Jet p (n+1) :=
    (hi p n).comp ((z • (Wheel.Space p).subtypeL))
  have hf (x : Wheel.Space p) : F x ∈ Slit p k (n+1) := by
    intro g ha
    change raw p k (n+1) g (hi p n (z * x.val)) = _
    rw [←hi_raw]
    change hi p n (chiQp p g ^ (k+n) • g • (z * x.val)) = hi p n (z * x.val)
    rw [smul_mul',x.property g ha, ← smul_mul_assoc,h g ha]
  have inj : Function.Injective (hi p n) := Jet.last_injective ..
  refine ⟨F.codRestrict _ hf, ⟨fun _ _ e =>
      Subtype.ext (mul_left_cancel₀ nz (inj (congrArg Subtype.val e))),
    fun y => ⟨fun e => ?_,?_⟩,cut_surj p k n⟩,fun x => Subtype.ext ?_⟩
  · obtain ⟨u,hu⟩ := (lo_exact p n y.val).mp (congrArg Subtype.val e)
    have fix : (Wheel.action p (k+n)).Fixed u :=
      fun g ha => inj (by rw [hi_raw,hu,y.property g ha])
    refine ⟨⟨u/z,Wheel.division_fixed p (k+n) (z:=z) h u fix⟩,Subtype.ext ?_⟩
    change hi p n (z * (u/z)) = y.val
    rw [mul_div_cancel₀ u nz, hu]
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((lo_exact p n (F x)).mpr ⟨_,rfl⟩)
  · change _ = raw p k (n+1) _ (hi p n (z*x.val))
    rw [← hi_raw]
    change _ = hi p n (chiQp p (gamma p) ^ (k+n) • gamma p • (z*x.val))
    rw [smul_mul',hg,chi_gamma,←mul_smul_comm]
    rfl

open Function Ticket

def unlast {R : Type} [CommRing R] (A : Fin (n+1) → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    (∀ i, A i) ≃ₗ[R] A (Fin.last n) × (∀ i : Fin n, A i.castSucc) where
  toEquiv := (Fin.snocEquiv A).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma separable {R : Type} [CommRing R] {I : Type} [Fintype I]
    (c : I → R) (d : R) (h : ∀ i, IsUnit (c i - d)) :
    ∃ r : R, Bijective (fun x : Fee d => r • x) ∧
      ∀ y : ∀ i, Fee (c i), r • y = 0 := by
  classical
  refine ⟨∏ i, c i, ?_, fun y => funext fun i => ?_⟩
  · generalize (Finset.univ : Finset I) = s
    induction s using Finset.induction_on with
    | empty => simp; exact bijective_id
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi,mul_smul]
      exact (coprime (h i)).comp ih
  · obtain ⟨a,e⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    rw [e,Pi.smul_apply,mul_smul,smul_fee]
    rfl

lemma slit_empty (x : Slit p k 0) : x = 0 := by
  obtain ⟨y,e⟩ := Jet.surjective _ _ x.val
  exact Subtype.ext (e.symm.trans ((Jet.eq_zero _ _).mpr (by simp)))

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
  [IsDomain R]

lemma slit_ticket (w : R) (hw : ‖w‖ < 1)
    (hf : ∀ i : Fin n, ell p w + ((k:R) + i.val) ≠ 0) :
    Ticket (drift (1+w) (step p k n)) (∀ i : Fin n, Fee (ell p w + ((k:R) + i.val))) := by
  induction n with
  | zero =>
    have one : Subsingleton (Box R (Slit p k 0)) :=
      ⟨fun _ _ => Box.ext_probe p fun _ => (slit_empty ..).trans (slit_empty ..).symm⟩
    exact of_bijective ⟨fun _ _ _ => one.elim .., fun _ => ⟨0,one.elim ..⟩⟩
  | succ n ih =>
    obtain ⟨f,hf',h⟩ := stalk p k n
    have last := Wheel.ticket w hw (k+n) (by push_cast; exact hf (Fin.last n))
    have cast : ((k+n : ℤ) : R) = (k:R)+n := by simp
    rw [cast] at last
    have unit (i : Fin n) :
        IsUnit ((ell p w + ((k:R) + i.val)) - (ell p w + ((k:R) + n))) := by
      have ne : (i.val : ℚ_[p]) ≠ n := by exact_mod_cast i.isLt.ne
      simpa using ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map (algebraMap _ R))
    obtain ⟨r,left,right⟩ := separable _ _ unit
    have early := ih (fun i => hf i.castSucc)
    exact (Drift.glue (s := ((1 + q p : ℚ_[p])^(k+n) • Wheel.S p))
      f _ hf'.inj hf'.exact hf'.onto h (cut_step p k n) r left right
      last early).transport (unlast n (fun i => Fee (ell p w + ((k:R) + i.val)))).symm

end Gap
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Module
open scoped Topology TensorProduct

namespace Gap

variable {ι : Type} [Fintype ι]

open Box

lemma ticket_pi_drift
    {X : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℚ_[p] (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, IsUltrametricDist (X i)]
    {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]
    {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (s : ∀ i, X i →L[ℚ_[p]] X i)
    (t : (∀ i, X i) →L[ℚ_[p]] (∀ i, X i))
    (e : ∀ x i, t x i = s i (x i))
    (v : R) (h : ∀ i, Ticket (drift v (s i)) (A i)) :
    Ticket (drift v t) (∀ i, A i) := by
  classical
  let f (i) : (∀ i, X i) →L[ℚ_[p]] X i := ContinuousLinearMap.proj i
  let g (i) : X i →L[ℚ_[p]] (∀ i, X i) := ContinuousLinearMap.single ..
  apply (Ticket.pi h).via (LinearMap.pi (fun i => (right p R (f i)).toLinearMap))
  · constructor
    · intro x y h
      apply ext_probe p; intro d; funext i
      change f i (probe p d x) = f i (probe p d y)
      rw [← probe_right, ← probe_right]
      exact congrArg (probe p d) (congrFun h i)
    · intro x
      let y := ∑ i, right p R (g i) (x i)
      refine ⟨y,funext fun i => ?_⟩
      apply ext_probe p; intro d
      change probe p d (right p R (f i) y) = _
      rw [probe_right]
      have ey : probe p d y = ∑ j, Pi.single (M:=X) j (probe p d (x j)) := by
        simp only [y,map_sum,probe_right]; rfl
      rw [ey]
      change (∑ j, Pi.single (M:=X) j (probe p d (x j))) i = _
      simp [Finset.sum_apply]
  · exact fun x => funext fun i => Drift.map (f i) (fun y => e y i) _

open Ticket

variable (p : Nat.Primes) (k : ι → ℤ) (n : ι → ℕ)

abbrev Ribbon := ∀ i, Slit p (k i) (n i)
abbrev Cuts := Σ i, Fin (n i)

def wave : Ribbon p k n →L[ℚ_[p]] Ribbon p k n :=
  ContinuousLinearMap.piMap fun i => step p (k i) (n i)

omit [Fintype ι] in
lemma wave_apply (x i) : wave p k n x i = step p _ _ (x i) := rfl

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] [IsDomain R]

def price (w : R) (s : Cuts n) : R :=
  ell p w + ((k s.1:R) + s.2.val)

lemma wave_ticket (w : R) (hw : ‖w‖ < 1)
    (h : ∀ s, price p k n w s ≠ 0) :
    Ticket (drift (1+w) (wave p k n)) (∀ s, Fee (price p k n w s)) := by
  have u (i : ι) := slit_ticket p (k i) (n i) w hw (fun j => h ⟨i,j⟩)
  exact (ticket_pi_drift _ _ (wave_apply p k n) _ u).transport
    (LinearEquiv.piCurry R (fun i j => Fee (price p k n w ⟨i,j⟩))).symm
end Gap
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
