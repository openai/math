module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Setup.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered

/-!
# Crystalline comparison

Each Dieudonné function gives by evaluation a coordinate on crystalline
periods. In fact this identifies the two modules as dual (after scalar
extension from the frame). Here we prove the key assertions:
* the coordinates give a basis
* crystalline admissibility and weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Setup

open Hodge IsLocalRing Module
open scoped BSD.LocalIntAlgebra BSD.ModuleTop

variable {p : Nat.Primes} {K : Base p} (s : Setup K)
local notation "embed" => algebraMap (ACris p) (BDR p)

private lemma exists_coeff :
    ∃ f : s.F.W →+* K.unr, ∀ a, algebraMap _ (BDR p) (f a) = embed (s.i.r a) := by
  have h (a : s.F.W) : ∃ c : K.unr, algebraMap _ (BDR p) c = embed (s.i.r a) := by
    refine Kind.fixed_frac (k := .cris) K
      (Kind.mem_frac (BDR.acris_cris p (ACris.mem p _))) (fun g => ?_)
    rw [← algebraMap.smul', ← AC.gal_r]
    congr 1
    exact congrArg (fun u => u.r a) (s.fixGal g)
  choose c hc using h
  refine ⟨{ toFun := c, map_add' := ?_, map_mul' := ?_, map_zero' := ?_, map_one' := ?_ }, hc⟩
  all_goals intros; apply (algebraMap _ (BDR p)).injective; simp [hc]

@[no_expose] def coeff := s.exists_coeff.choose

lemma coeff_spec (a : s.F.W) :
    algebraMap _ (BDR p) (s.coeff a) = embed (s.i.r a) :=
  s.exists_coeff.choose_spec _

lemma norm_coeff (a : s.F.W) : ‖s.coeff a‖ ≤ 1 := by
  rw [← norm_algebraMap' (Cp p), ← Embedded.residue_algebraMap, coeff_spec,
    IsScalarTower.algebraMap_apply _ (BDRPlus p), BDR.residue_plus, ← ACris.θ_val]
  exact (ACris.θ _).property

variable {G : GS (LocalInt K)} [G.IsSmooth] [G.FiniteType] [G.Separated]
open scoped TensorProduct
local notation "T" => G.intTate K
local notation "V" => G.intTateV K
local notation "P" => Periods p V

private def evalT (d : s.M G) : T →ₗ[ℤ_[p]] BDR p where
  toFun x := embed (s.pair d x)
  map_add' _ _ := by rw [add_right, map_add]
  map_smul' _ _ := by rw [smul_right, algebraMap.smul]; rfl

/-- Integral pure periods. -/
abbrev pureT (x : T) : P := Periods.pure p V (1 ⊗ₜ[ℤ_[p]] x)

@[no_expose] def coord (d : s.M G) : P →ₗ[BDR p] BDR p :=
  Periods.extend ((s.evalT d).liftBaseChange ℚ_[p])

lemma coord_pure (d : s.M G) (x : T) :
    s.coord d (pureT x) = embed (s.pair d x) := by
  rw [coord, pureT, Periods.extend_pure, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

@[elab_as_elim] private lemma inductionT {Q : P → Prop} (S : BDR p → Prop) (x : P)
    (hx : ∀ l, S (x l))
    (zero : Q 0)
    (add : ∀ a b, Q a → Q b → Q (a+b))
    (term : ∀ c y, S c → Q (c • pureT y)) : Q x := by
  rw [← Periods.sum_coord ((finBasis ℤ_[p] T).baseChange ℚ_[p]) x]
  exact Finset.sum_induction _ _ add zero fun i _ => by
    rw [Basis.baseChange_apply]
    exact term _ _ (hx _)

private lemma induction' {Q : P → Prop} (x : P)
    (add : ∀ a b, Q a → Q b → Q (a+b))
    (term : ∀ (c : BDR p) y, Q (c • pureT y)) : Q x :=
  inductionT (fun _ => True) x (fun _ => trivial) (by simpa only [zero_smul] using term 0 0)
    add (fun _ _ _ => term ..)

lemma coord_add (d e : s.M G) (x : P) :
    s.coord (d+e) x = s.coord d x + s.coord e x := by
  induction x using induction' with
  | add => simp [*, add_add_add_comm]
  | term => rw [map_smul,map_smul,map_smul,coord_pure,coord_pure,coord_pure,
      add_left,map_add,smul_add]

lemma coord_smul (a : s.F.W) (d : s.M G) (x : P) :
    s.coord (a • d) x = s.coeff a • s.coord d x := by
  induction x using induction' with
  | add => simp [*, smul_add]
  | term => rw [map_smul,map_smul,coord_pure,coord_pure,smul_left,map_mul,
      smul_comm (s.coeff a), ← coeff_spec, ← Algebra.smul_def]

private lemma coord_ring (d : s.M G) (v : V) :
    s.coord d (Periods.pure p V v) ∈ BDR.crisPlus p := by
  refine inductionT (· ∈ BDR.crisPlus p) (Periods.pure p V v)
    (fun _ => (BDR.crisPlus p).algebraMap_mem _) ?_ ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intros; rw [map_add]; exact add_mem ‹_› ‹_›
  · intro c y h
    rw [map_smul, coord_pure]
    exact (BDR.crisPlus p).mul_mem h (BDR.acris_crisPlus p (ACris.mem p _))

lemma coord_gal (g : GalAbs K) (d : s.M G) (x : P) :
    s.coord d (Periods.gal K V g x) = K.iota g • s.coord d x := by
  induction x using induction' with
  | add => simp [*,smul_add]
  | term c y =>
    have e : Periods.gal K V g (pureT y) = pureT (G.intTateAction K g y) :=
      Periods.gal_pure K V g _
    rw [Periods.gal_smul,e,map_smul,map_smul,coord_pure,coord_pure, ← gal,
      algebraMap.smul', smul_eq_mul, smul_eq_mul, smul_mul']

private lemma stepP (c : BDR p) (y : T) :
    Periods.phi p V (c • pureT y) = BDR.phi c • pureT y := by
  ext l
  rw [Periods.phi_apply,Periods.smul_apply,Periods.smul_apply,pureT,Periods.pure_apply,
    smul_eq_mul,smul_eq_mul,mul_comm c,mul_comm (BDR.phi c),
    ← Algebra.smul_def, ← Algebra.smul_def,map_smul]

private lemma coord_phi (n : ℕ) (hn : p.val^n = Nat.card (LocalRes K))
    (d : s.M G) (x : P) (hx : ∀ l, x l ∈ BDR.st p) :
    s.coord (s.F.pull (special K G).frob d) ((Periods.phi p V ^ n) x) =
      (BDR.phi ^ n) (s.coord d x) := by
  refine inductionT _ x hx (by simp) ?_ ?_
  · intros; simp [*]
  intro c y hc
  have ep (m : ℕ) : ((Periods.phi p V ^ m) (c • pureT y)) =
      (BDR.phi ^ m) c • pureT y := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih => rw [pow_succ',pow_succ',End.mul_apply,ih,stepP]; rfl
  rw [ep,map_smul,map_smul,coord_pure,coord_pure, ← s.phi n hn,
    smul_eq_mul,smul_eq_mul]
  have hm (m) : (BDR.phi ^ m) c ∈ BDR.st p := by
    induction m with
    | zero => rw [pow_zero]; exact hc
    | succ m ih => rw [pow_succ']; exact BDR.phi_mem_st ih
  clear hn
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ACris.algebraMap_phi,pow_succ',
      End.mul_apply,End.mul_apply, ← ih,
      BDR.phi_mul (hm n) (BDR.acris_st p (ACris.mem p _))]

local notation "C" => Cris K V

private lemma fixed (d : s.M G) (x : C) :
    ∃ a : K.unr, algebraMap _ (BDR p) a = s.coord d x.val := by
  refine Kind.fixed_frac (k := .cris) K (Kind.mem_frac ?_) (fun g => by
    rw [← coord_gal, x.property.1])
  change _ ∈ BDR.cris p
  refine inductionT _ x.val x.property.2 (by rw [map_zero]; exact zero_mem _) ?_ ?_
  · intros; rw [map_add]; exact add_mem ‹_› ‹_›
  · intro c y h
    rw [map_smul,coord_pure]
    exact (BDR.cris p).mul_mem h (BDR.acris_cris p (ACris.mem p _))

/-- The Dieudonné duality pairing on crystalline periods. -/
@[no_expose] def q (d : s.M G) (x : C) := (s.fixed d x).choose

lemma q_spec (d : s.M G) (x : C) :
    algebraMap _ (BDR p) (s.q d x) = s.coord d x.val :=
  (s.fixed d x).choose_spec

def duality : s.M G →ₛₗ[s.coeff] Module.Dual K.unr C where
  toFun d := {
    toFun := s.q d
    map_add' x y := (algebraMap _ (BDR p)).injective (by
      rw [q_spec,D.val_add,map_add,map_add,q_spec,q_spec])
    map_smul' a x := (algebraMap _ (BDR p)).injective (by
      rw [q_spec,D.val_smul,LinearMap.map_smul_of_tower,RingHom.id_apply,smul_eq_mul,
        map_mul,q_spec,Algebra.smul_def])
  }
  map_add' d e := LinearMap.ext fun x => by
    change s.q (d+e) x = s.q d x + s.q e x
    apply (algebraMap _ (BDR p)).injective
    rw [map_add,q_spec,q_spec,q_spec,coord_add]
  map_smul' a d := LinearMap.ext fun x => by
    change s.q (a • d) x = s.coeff a * s.q d x
    apply (algebraMap _ (BDR p)).injective
    rw [map_mul,q_spec,q_spec,coord_smul,Algebra.smul_def]

lemma duality_phi (d : s.M G) (x : C) :
    s.duality (s.F.pull (special K G).frob d) (Cris.phiLin K V x) =
      s.duality d x := by
  have v (m : ℕ) : ((Cris.phi K V ^ m) x).val = (Periods.phi p V ^ m) x.val := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih => rw [pow_succ',pow_succ',End.mul_apply,Cris.val_phi,ih]; rfl
  have sgm (m : ℕ) (a : K.unr) : (BDR.phi ^ m) (algebraMap _ _ a) =
      algebraMap _ (BDR p) ((K.sigma ^ m) a) := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih => rw [pow_succ',pow_succ',End.mul_apply,ih,BDR.phi_unr]; rfl
  apply (algebraMap _ (BDR p)).injective
  change algebraMap _ (BDR p) (s.q _ _) = algebraMap _ (BDR p) (s.q _ _)
  rw [q_spec,Cris.phiLin_apply,v,coord_phi _ _ K.card_residue.symm _ _
    (Cris_le_ST K V x.property).2, ← q_spec, sgm,K.sigma_pow]; rfl

open CategoryTheory

private lemma coord_natural (u : G ⟶ G) (d : s.M G) (x : P) :
    s.coord d (Periods.map p (u.intTateVMap K).hom x) =
      s.coord (s.F.pull (u.bc (residue _)) d) x := by
  induction x using induction' with
  | add => simp [*]
  | term c y =>
    have e : Periods.map p (u.intTateVMap K).hom (pureT y) =
        pureT (u.intTateMap K y) := Periods.map_pure ..
    rw [map_smul,e,map_smul,map_smul,coord_pure,coord_pure,s.natural]

lemma duality_natural (u : G ⟶ G) (d : s.M G) (x : C) :
    s.duality d (Cris.map K (u.intTateVMap K) x) =
      s.duality (s.F.pull (u.bc (residue _)) d) x := by
  apply (algebraMap _ (BDR p)).injective
  change algebraMap _ (BDR p) (s.q _ _) = algebraMap _ (BDR p) (s.q _ _)
  rw [q_spec,q_spec]
  exact s.coord_natural ..

variable (h : (special K G).FiniteHeight) (r : G.IntTateResults K)
  {ι : Type*} [Fintype ι] (b : Basis ι s.F.W (s.M G))
include h r

private lemma expand (l : T →ₗ[ℤ_[p]] ℤ_[p]) (L : V →ₗ[ℚ_[p]] ℚ_[p])
    (hL : ∀ y, L (1 ⊗ₜ[ℤ_[p]] y) = algebraMap _ _ (l y)) :
    ∃ w : ι → BDR p, (∀ i, w i ∈ BDR.cris p ∧ w i ∈ BDR.fil p (-1)) ∧
      ∀ x : P, x L = ∑ i, s.coord (b i) x * w i := by
  obtain ⟨z,hz⟩ := s.decompose h r l b
  let m : ℚ_[p] := p^s.e
  let a := algebraMap _ (BDR p) m⁻¹
  let w i := (a * embed (z i)) * (BDR.t p)⁻¹
  refine ⟨w,fun i => ⟨(BDR.cris p).mul_mem ((BDR.cris p).mul_mem
    ((BDR.cris p).algebraMap_mem _) (BDR.acris_cris p (ACris.mem p _)))
    (BDR.t_inv_mem_cris p),?_⟩,?_⟩
  · rw [BDR.mem_fil]
    dsimp only [w]
    rw [zpow_neg,zpow_one,mul_div_cancel_right₀ _ (inv_ne_zero (BDR.t_ne_zero p))]
    exact (BDR.plus p).mul_mem ((BDR.plus p).algebraMap_mem _)
      (BDR.acris_plus p (ACris.mem p _))
  intro x
  induction x using induction' with
  | add => simp [*,add_mul,Finset.sum_add_distrib]
  | term c y =>
    refine Eq.trans (b := c * (a * (BDR.t p)⁻¹ * embed (∑ i, z i * s.pair (b i) y))) ?_ ?_
    · rw [hz,map_mul,map_pow,map_natCast,algebraMap.smul, ACris.algebraMap_t,
        Algebra.smul_def,Periods.smul_apply,pureT,Periods.pure_apply,hL,
        ← IsScalarTower.algebraMap_apply,smul_eq_mul]
      dsimp only [a,m]
      rw [map_inv₀,map_pow,map_natCast]
      have hp : (p : BDR p) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
      have := BDR.t_ne_zero p
      field_simp
    · rw [map_sum,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul,map_smul,coord_pure,smul_eq_mul]
        dsimp only [w]; ring

omit h r in
private abbrev vBasis (G : GS (LocalInt K)) [G.IsSmooth] [G.FiniteType] [G.Separated] :
    Basis (Fin (finrank ℤ_[p] (G.intTate K))) ℚ_[p] (G.intTateV K) :=
  (finBasis ℤ_[p] (G.intTate K)).baseChange ℚ_[p]

private lemma expand' (i) :
    ∃ w : ι → BDR p, (∀ j, w j ∈ BDR.cris p ∧ w j ∈ BDR.fil p (-1)) ∧
      ∀ x : P, x ((vBasis G).coord i) = ∑ j, s.coord (b j) x * w j :=
  s.expand h r b ((finBasis ℤ_[p] T).coord i) _ (fun y => by
    rw [vBasis,Basis.coord_apply,Basis.coord_apply,Basis.baseChange_repr_tmul,
      Algebra.smul_def,mul_one])

private lemma exists_basis :
    ∃ c : Basis ι (BDR p) P, ∀ x i, c.repr x i = s.coord (b i) x := by
  let f : P →ₗ[BDR p] ι → BDR p := LinearMap.pi (fun i => s.coord (b i))
  have inj : Function.Injective f := by
    intro x y e
    refine Periods.ext_coord (vBasis G) (fun i => ?_)
    obtain ⟨w,_,hw⟩ := s.expand' h r b i
    rw [hw,hw]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * w j) (congrFun e j)
  have := charP_localRes K p
  have dim : finrank (BDR p) P = finrank (BDR p) (ι → BDR p) := by
    refine (LinearMap.finrank_le_finrank_of_injective inj).antisymm ?_
    rw [Periods.finrank_eq,finrank_eq_card_basis (vBasis G),Fintype.card_fin,
      finrank_fintype_fun_eq_card, ← finrank_eq_card_basis b]
    apply (s.F.rank_bound h).2.2.trans
    rw [Frame.ht,special,r.height,p.2.factorization_pow]
    simp
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  exact ⟨Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨inj,surj⟩),
    fun _ _ => Basis.ofEquivFun_repr_apply ..⟩

/-- Every frame basis gives a dual crystalline basis.
We also obtain crystallinity and the weights. -/
theorem comparison :
    IsCris K V ∧ Weights K V 0 1 ∧
      ∃ c : Basis ι K.unr C, ∀ i, c.coord i = s.duality (b i) := by
  classical
  obtain ⟨c,hc⟩ := s.exists_basis h r b
  have ring (i) (j) :
      c i ((vBasis G).coord j) ∈ BDR.cris p ∧
      c i ((vBasis G).coord j) ∈ BDR.fil p (-1) := by
    obtain ⟨w,hw,e⟩ := s.expand' h r b j
    rw [e]
    simp only [← hc, Basis.repr_self,Finsupp.single_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,_root_.ite_true]
    exact hw i
  have pc (i) : c i ∈ Cris.space K V := by
    refine ⟨fun g => c.ext_elem fun j => ?_,
      (Periods.coord_mem_iff (vBasis G) (BDR.cris p).toSubmodule _).mp
        (fun j => (ring i j).1)⟩
    rw [hc, coord_gal, ← hc,Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  have coef (v : V) (i) : c.repr (Periods.pure p V v) i ∈ BDR.crisPlus p := by
    rw [hc]; exact s.coord_ring _ _
  have adm : IsCris K V :=
    isAdm_of_basis c pc (fun v i => BDR.crisPlus_le_cris p (coef v i))
  let e : Basis ι K.unr C := D.basisOfPeriods (k := .cris) c pc
  refine ⟨adm,(of_block ?_).2,e,?_⟩
  · intro v
    rw [← c.sum_repr (Periods.pure p V v)]
    exact Submodule.sum_mem _ fun i _ =>
      DR.mem_block (x := D.toDR .cris K V ⟨_,pc i⟩)
        ((BDR.mem_fil_zero _).mpr (BDR.crisPlus_plus p (coef v i)))
        ((Periods.coord_fil_iff (vBasis G) _ (c i)).mp (fun j => (ring i j).2))
  · intro i
    apply e.ext
    intro j
    apply (algebraMap _ (BDR p)).injective
    have em : (e j).val = c j := D.val_basisOfPeriods ..
    change _ = algebraMap _ (BDR p) (s.q _ _)
    rw [Basis.coord_apply,q_spec,em, ← hc, Basis.repr_self,Basis.repr_self,
      Finsupp.single_apply,Finsupp.single_apply]
    split <;> simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Setup
