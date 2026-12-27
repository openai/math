module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Snow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

/-!
# Smooth crystalline periods

Here we use crystalline periods over finite extensions; no
monodromy operator is required here. `Air p V` is sometimes written
`D_pcris(V)`. It is furnished with the linear Weil action
`w(g,d) = g φ^(-d)`, degree of arithmetic Frobenius +1.

Boilerplate for period modules adapted from Hodge.D.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function Module Filter Topology

namespace BSD.Common.Hodge

variable (p : Nat.Primes) (V : CRep ℚ_[p] (Gp p))

/-- Potentially crystalline. -/
def IsPCris : Prop := ∃ K : Base p, IsCris K (V.res K.iota)

lemma Periods.gal_snow (g : Gp p) (a : Snow p) (x : Periods p V) :
    gal (base p) V g (a • x) = Snow.gal p g a • gal (base p) V g x := by
  rw [← IsScalarTower.algebraMap_smul (BDR p), gal_smul]
  erw [Snow.bdr_smul, IsScalarTower.algebraMap_smul]
  rfl

def Air.space : Submodule (Snow p) (Periods p V) where
  carrier := {x |
    (∀ᶠ g in 𝓝 (1 : Gp p), Periods.gal (base p) V g x = x) ∧
    ∀ l, x l ∈ BDR.cris p}
  zero_mem' := ⟨Eventually.of_forall fun _ => map_zero _, fun _ => (BDR.cris p).zero_mem⟩
  add_mem' {x y} hx hy :=
    ⟨(hx.1.and hy.1).mono fun g h => by rw [map_add, h.1, h.2],
     fun l => (BDR.cris p).add_mem (hx.2 l) (hy.2 l)⟩
  smul_mem' a x hx := by
    refine ⟨(hx.1.and (Snow.smooth a)).mono fun g h => ?_, fun l => ?_⟩
    · rw [Periods.gal_snow, h.1, h.2]
    · rw [Periods.smul_apply, Algebra.smul_def]
      exact (BDR.cris p).mul_mem (Snow.bdr_mem _ _) (hx.2 l)

/-- Potential crystalline periods. -/
structure Air where
  val : Periods p V
  property : val ∈ Air.space p V

namespace Air

variable {p V}

lemma val_injective : Function.Injective (val (p := p) (V := V)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] lemma ext {x y : Air p V} (h : x.val = y.val) : x = y :=
  val_injective h

instance : Zero (Air p V) := ⟨⟨0, Submodule.zero_mem _⟩⟩

instance : Add (Air p V) :=
  ⟨fun x y => ⟨x.val + y.val, (space p V).add_mem x.property y.property⟩⟩

instance : Sub (Air p V) :=
  ⟨fun x y => ⟨x.val - y.val, (space p V).sub_mem x.property y.property⟩⟩

instance : Neg (Air p V) :=
  ⟨fun x => ⟨-x.val, (space p V).neg_mem x.property⟩⟩

instance {S : Type*} [SMul S (Periods p V)] [SMul S (Snow p)]
    [IsScalarTower S (Snow p) (Periods p V)] : SMul S (Air p V) :=
  ⟨fun c x => ⟨c • x.val, (space p V).smul_of_tower_mem c x.property⟩⟩

instance : AddCommGroup (Air p V) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {S : Type*} [Semiring S] [Module S (Periods p V)] [SMul S (Snow p)]
    [IsScalarTower S (Snow p) (Periods p V)] : Module S (Air p V) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] lemma val_zero : (0 : Air p V).val = 0 := rfl

@[simp] lemma val_add (x y : Air p V) : (x+y).val = x.val + y.val := rfl

@[simp] lemma val_sub (x y : Air p V) : (x-y).val = x.val - y.val := rfl

@[simp] lemma val_neg (x : Air p V) : (-x).val = -x.val := rfl

variable {S T : Type*}
  [SMul S (Periods p V)] [SMul S (Snow p)] [IsScalarTower S (Snow p) (Periods p V)]
  [SMul T (Periods p V)] [SMul T (Snow p)] [IsScalarTower T (Snow p) (Periods p V)]

@[simp] lemma val_smul (a : S) (x : Air p V) :
    (a • x).val = a • x.val := rfl

instance [SMul S T] [IsScalarTower S T (Periods p V)] :
    IsScalarTower S T (Air p V) :=
  ⟨fun _ _ _ => ext (smul_assoc _ _ _)⟩

instance [SMulCommClass S T (Periods p V)] :
    SMulCommClass S T (Air p V) :=
  ⟨fun _ _ _ => ext (smul_comm _ _ _)⟩

end Air

namespace Air

-- Shortcut the most common instance searches.
instance (priority := 1100) : Module (Snow p) (Air p V) := inferInstance
instance (priority := 1100) : SMul (Snow p) (Air p V) := inferInstance
instance (priority := 1100) : Module ℚ_[p] (Air p V) := inferInstance
instance (priority := 1100) : SMul ℚ_[p] (Air p V) := inferInstance
instance (priority := 1100) : IsScalarTower ℚ_[p] (Snow p) (Air p V) := inferInstance

def incl : Air p V →ₗ[Snow p] Periods p V where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma incl_apply (x : Air p V) : incl p V x = x.val := rfl

lemma val_sum {ι : Type*} (s : Finset ι) (x : ι → Air p V) :
    (∑ i ∈ s, x i).val = ∑ i ∈ s, (x i).val :=
  map_sum (incl p V) x s

variable {p V}

lemma mem_cris (x : Air p V) (l) : x.val l ∈ BDR.cris p :=
  x.property.2 l

lemma mem_st (x : Air p V) (l) : x.val l ∈ BDR.st p :=
  BDR.cris_le_st p (x.mem_cris l)

variable (p V)

lemma gal_mem (g : Gp p) (x : Air p V) :
    Periods.gal (base p) V g x.val ∈ space p V := by
  constructor
  · have hc : Tendsto (fun h => g⁻¹ * h * g) (𝓝 1) (𝓝 1) := by
      have hu := ((tendsto_const_nhds (x := g⁻¹)).mul
        (tendsto_id (α := Gp p) (x := 𝓝 1))).mul (tendsto_const_nhds (x := g))
      rw [mul_one, inv_mul_cancel] at hu
      exact hu
    refine (hc.eventually x.property.1).mono fun h e => ?_
    rw [← Periods.gal_mul, show h*g = g*(g⁻¹*h*g) by group, Periods.gal_mul]
    rw [show _ = _ from e]
  · intro l
    rw [Periods.gal_apply]
    exact BDR.smul_mem_cris _ (x.mem_cris _)

/-- The smooth semilinear Galois action. -/
def gal : Gp p →* End ℚ_[p] (Air p V) where
  toFun g :=
    { toFun := fun x => ⟨_, gal_mem p V g x⟩
      map_add' _ _ := ext (map_add _ _ _)
      map_smul' _ _ := ext (map_smul _ _ _) }
  map_one' := LinearMap.ext fun _ => ext (Periods.gal_one ..)
  map_mul' _ _ := LinearMap.ext fun _ => ext (Periods.gal_mul ..)

variable {p V}

lemma val_gal (g : Gp p) (x : Air p V) :
    (gal p V g x).val = Periods.gal (base p) V g x.val := rfl

lemma gal_smul (g : Gp p) (a : Snow p) (x : Air p V) :
    gal p V g (a • x) = Snow.gal p g a • gal p V g x :=
  ext (Periods.gal_snow ..)

lemma smooth (x : Air p V) : ∀ᶠ g in 𝓝 1, gal p V g x = x :=
  x.property.1.mono fun _ h => ext h

variable (V)

/-- Embedding the crystalline periods over any finite base. -/
def ofCris (K : Base p) :
    Cris K (V.res K.iota) →ₗ[ℚ_[p]] Air p V where
  toFun x :=
    ⟨x.val, mem_of_superset K.near_range (by
      rintro _ ⟨g,rfl⟩
      exact (Periods.gal_iota K V g x.val).symm.trans (x.property.1 g)),
      x.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V} (K : Base p)

lemma val_ofCris (x : Cris K (V.res K.iota)) :
    (ofCris V K x).val = x.val := rfl

lemma ofCris_smul (a : K.unr) (x : Cris K (V.res K.iota)) :
    ofCris V K (a • x) = K.snow a • ofCris V K x := by
  apply ext
  rw [val_ofCris, D.val_smul, val_smul, val_ofCris]
  rw [← IsScalarTower.algebraMap_smul (BDR p),
    ← K.snow_bdr, IsScalarTower.algebraMap_smul]

lemma ofCris_gal (g : GalAbs K) (x : Cris K (V.res K.iota)) :
    gal p V (K.iota g) (ofCris V K x) = ofCris V K x :=
  ext ((Periods.gal_iota K V g x.val).symm.trans (x.property.1 g))

variable (V) in
lemma ofCris_injective : Injective (ofCris V K) :=
  fun _ _ h => D.ext (congrArg val h)

lemma range_ofCris (x : Air p V) :
    (∃ y, ofCris V K y = x) ↔ ∀ g, gal p V (K.iota g) x = x := by
  constructor
  · rintro ⟨y, rfl⟩ g
    exact ofCris_gal K g y
  · intro h
    exact ⟨⟨x.val, fun g =>
      (Periods.gal_iota K V g _).trans (congrArg val (h g)), x.mem_cris⟩, rfl⟩

variable {K}

lemma exists_lift_family {ι : Type*} [Finite ι] (x : ι → Air p V) :
    ∃ (K : Base p) (y : ι → Cris K (V.res K.iota)), ∀ i, ofCris V K (y i) = x i := by
  let H : Subgroup (Gp p) :=
    { carrier := {g | ∀ i, gal p V g (x i) = x i}
      one_mem' := fun i => by rw [map_one]; rfl
      mul_mem' := fun h k i => by rw [map_mul, End.mul_apply, k i, h i]
      inv_mem' := by
        intro g hg i
        nth_rw 1 [← hg i]
        rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
  obtain ⟨K,_,hK⟩ := (base p).exists_range_res H
    (H.isOpen_of_mem_nhds (eventually_all.mpr fun i => (x i).smooth))
  rw [Base.res_base] at hK
  have hi (i) : ∃ y, ofCris V K y = x i := by
    rw [range_ofCris]
    exact fun g => (show K.iota g ∈ H by rw [← hK]; exact ⟨g,rfl⟩) i
  exact ⟨K, Classical.skolem.mp hi⟩

lemma exists_lift (x : Air p V) : ∃ (K : Base p), ∃ y, ofCris V K y = x := by
  obtain ⟨K,y,e⟩ := exists_lift_family (fun _ : Unit => x)
  exact ⟨K,_,e ()⟩

variable (p V)

/-- Frobenius before knowing bijective. -/
def phiEnd : End ℚ_[p] (Air p V) where
  toFun x :=
    ⟨Periods.phi p V x.val,
     x.property.1.mono fun g hg => by rw [Periods.gal_phi (base p) V _ _ x.mem_st, hg],
     fun l => BDR.phi_mem_cris (x.mem_cris l)⟩
  map_add' _ _ := ext (map_add _ _ _)
  map_smul' _ _ := ext (map_smul _ _ _)

variable [Module.Finite ℚ_[p] V]

lemma bijective_phiEnd : Bijective (phiEnd p V) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨K,x,rfl⟩ := exists_lift x
    intro h
    have h' : Cris.phi K _ x = 0 := ofCris_injective V K h
    rw [← map_zero (Cris.phi K _), (Cris.bijective_phi K _).injective.eq_iff] at h'
    rw [h', map_zero]
  · intro x
    obtain ⟨K,x,rfl⟩ := exists_lift x
    obtain ⟨y,rfl⟩ := (Cris.bijective_phi K _).surjective x
    exact ⟨ofCris V K y, rfl⟩

/-- The Frobenius bijection. -/
def phi : Air p V ≃ₗ[ℚ_[p]] Air p V :=
  LinearEquiv.ofBijective (phiEnd p V) (bijective_phiEnd p V)

variable {p V}

lemma val_phi (x : Air p V) : (phi p V x).val = Periods.phi p V x.val := rfl

lemma phi_ofCris (x : Cris K (V.res K.iota)) :
    phi p V (ofCris V K x) = ofCris V K (Cris.phi K _ x) := rfl

lemma phi_smul (a : Snow p) (x : Air p V) :
    phi p V (a • x) = Snow.sigma p a • phi p V x := by
  obtain ⟨K,a,rfl⟩ := Snow.exists_snow a
  ext : 1
  rw [val_phi, val_smul, K.sigma_snow, val_smul, val_phi]
  have he (b : K.unr) (y : Periods p V) : K.snow b • y = b • y := by
    rw [← IsScalarTower.algebraMap_smul (BDR p), K.snow_bdr,
      IsScalarTower.algebraMap_smul]
  rw [he, he]
  exact Periods.phi_smul K (V.res K.iota) _ _ x.mem_st

lemma gal_phi (g : Gp p) (x : Air p V) :
    gal p V g (phi p V x) = phi p V (gal p V g x) :=
  ext (Periods.gal_phi (base p) V g _ x.mem_st)

lemma zpow_phi_smul (i : ℤ) (a : Snow p) (x : Air p V) :
    (phi p V ^ i) (a • x) = (Snow.sigma p ^ i) a • (phi p V ^ i) x := by
  induction i using int_induction with
  | h => rw [zpow_zero, zpow_zero]; rfl
  | hs i =>
    rw [add_comm, zpow_add, zpow_one, zpow_add, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, AlgEquiv.mul_apply, ← phi_smul,
      (phi p V).injective.eq_iff]

lemma gal_zpow_phi (g : Gp p) (i : ℤ) (x : Air p V) :
    gal p V g ((phi p V ^ i) x) = (phi p V ^ i) (gal p V g x) := by
  induction i using int_induction with
  | h => rw [zpow_zero]; rfl
  | hs i =>
    rw [add_comm, zpow_add, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, gal_phi, (phi p V).injective.eq_iff]

variable (p V)

/-- Linear Weil action. -/
def weil : WeilP p →* End (Snow p) (Air p V) where
  toFun w :=
    { toFun := fun x => gal p V w.gal ((phi p V ^ (-w.deg)) x)
      map_add' _ _ := by rw [map_add, map_add]
      map_smul' a x := by
        rw [zpow_phi_smul, gal_smul, Snow.gal_weil, ← AlgEquiv.mul_apply,
          ← zpow_add, add_neg_cancel, zpow_zero]; rfl }
  map_one' := LinearMap.ext fun _ => by
    change gal p V 1 ((phi p V ^ (-(0:ℤ))) _) = _
    rw [neg_zero, zpow_zero, map_one]; rfl
  map_mul' u v := LinearMap.ext fun x => by
    change gal p V (u.gal*v.gal) ((phi p V ^ (-(u.deg + v.deg))) x) = _
    rw [map_mul, End.mul_apply, neg_add, zpow_add, LinearEquiv.mul_apply, gal_zpow_phi]
    rfl

variable {p V}

lemma weil_apply (w : WeilP p) (x : Air p V) :
    weil p V w x = gal p V w.gal ((phi p V ^ (-w.deg)) x) := rfl

lemma weil_inertia (g : localInertia ℚ_[p]) (x : Air p V) :
    weil p V (WeilP.inertia p g) x = gal p V g x := by
  rw [weil_apply, WeilP.deg_inertia, neg_zero, zpow_zero]; rfl

lemma weil_gal (w : WeilP p) (x : Air p V) :
    weil p V w ((phi p V ^ w.deg) x) = gal p V w.gal x := by
  rw [weil_apply, ← LinearEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl

lemma gal_weil (g : Gp p) (w : WeilP p) (x : Air p V) :
    gal p V g (weil p V w x) = weil p V (w.conjBy g) (gal p V g x) := by
  rw [weil_apply, weil_apply, ← gal_zpow_phi g, ← End.mul_apply, ← End.mul_apply,
    ← map_mul, ← map_mul, show (w.conjBy g).gal * g = _ from inv_mul_cancel_right _ _]
  rfl

lemma weil_phi (w : WeilP p) (x : Air p V) :
    weil p V w (phi p V x) = phi p V (weil p V w x) := by
  rw [weil_apply, weil_apply, ← gal_phi, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply,
    ((Commute.refl _).zpow_left _).eq]

end Air

namespace Air

variable {p V} {ι : Type*}

lemma linearIndependent_val {x : ι → Air p V}
    (h : LinearIndependent (Snow p) x) :
    LinearIndependent (BDR p) (fun i => (x i).val) := by
  rw [linearIndependent_iff_finset_linearIndependent] at *
  intro s
  obtain ⟨K,y,e⟩ := exists_lift_family (fun i : s => x i)
  have hy : LinearIndependent K.unr y := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have he := congrArg (ofCris V K) ha
    rw [map_sum, map_zero] at he
    simp_rw [ofCris_smul, e] at he
    exact K.snow.injective ((Fintype.linearIndependent_iff.mp (h s) _ he i).trans
      (map_zero _).symm)
  convert D.linearIndependent_val (k := .cris) hy using 1
  exact funext fun i => (congrArg val (e i)).symm

lemma linearIndependent_val_iff (x : ι → Air p V) :
    LinearIndependent (BDR p) (fun i => (x i).val) ↔
      LinearIndependent (Snow p) x :=
  ⟨fun h => LinearIndependent.of_comp (incl p V) (h.restrict_scalars' _),
   linearIndependent_val⟩

lemma linearIndependent_ofCris_iff (K : Base p) (x : ι → Cris K (V.res K.iota)) :
    LinearIndependent (Snow p) (fun i => ofCris V K (x i)) ↔
      LinearIndependent K.unr x := by
  rw [← linearIndependent_val_iff]
  exact D.linearIndependent_val_iff x

variable (p V) [Module.Finite ℚ_[p] V]

instance : Module.Finite (Snow p) (Air p V) := by
  let b := Module.Free.chooseBasis (Snow p) (Air p V)
  have := (linearIndependent_val b.linearIndependent).finite
  exact Module.Finite.of_basis b

lemma finrank_le : finrank (Snow p) (Air p V) ≤ finrank ℚ_[p] V := by
  rw [← Periods.finrank_eq, ← Fintype.card_fin (finrank _ (Air p V))]
  exact (linearIndependent_val (finBasis (Snow p) (Air p V)).linearIndependent)
    |>.fintype_card_le_finrank

end Air
end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
