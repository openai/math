module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Gear.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Slices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopeJoin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

open Gear Coord

variable {V W : CRep ℚ_[p] (Gp p)} (c : Coord V) (d : Coord W)
  {K : Base p} {s t : Kˣ}

def Frozen (x : Periods p V) : Prop := ∀ l, x l ∈ BDR.cris p

lemma row_frozen (x : Periods p V) :
    Frozen x ↔ ∀ i, c.row x i ∈ BDR.cris p := by
  simp_rw [row_apply]
  exact (Periods.coord_mem_iff c.b (BDR.cris p).toSubmodule _).symm

/-- A matrix block, sliced according to the basis of K.
The equation involving Frobenius incorporates a change from
factor s to factor t. -/
structure Shuttle (V W : CRep ℚ_[p] (Gp p)) (s t : Kˣ) where
  tr : Slots K → (Periods p V →ₗ[BDR p] Periods p W)
  gal (m g x) : tr m (Periods.gal (base p) V g x) = Periods.gal (base p) W g (tr m x)
  frozen (m) {x} : Frozen x → Frozen (tr m x)
  phi (τ : Dual ℚ_[p] K) {x} (hx : Frozen x) :
    (∑ m, τ (letter K m * t) • Periods.phi p W (tr m x)) =
      ∑ m, τ (letter K m * s) • tr m (Periods.phi p V x)

namespace Shuttle

variable (f : Shuttle V W s t)

def snow (m : Slots K) : Cris (base p) V →ₗ[ℚ_[p]] Cris (base p) W where
  toFun x := ⟨f.tr m x.val,
    ⟨fun g => by rw [← gal,x.property.1],f.frozen _ x.property.2⟩⟩
  map_add' x y := D.ext (map_add _ x.val y.val)
  map_smul' a x := D.ext (map_smul ((f.tr m).restrictScalars ℚ_[p]) a x.val)

lemma snow_phi (τ : Dual ℚ_[p] K) (x) :
    (∑ m, τ (letter K m * t) • Cris.phi (base p) W (f.snow m x)) =
      ∑ m, τ (letter K m * s) • f.snow m (Cris.phi (base p) V x) := by
  apply D.ext
  simp_rw [D.val_sum,D.val_smul]
  exact f.phi τ x.property.2

def window (m : Slots K) (i : d.ι) (j : c.ι) : BDR p :=
  d.row (f.tr m (Periods.pure p V (c.b j))) i

def read (i : d.ι) : Periods p W →ₗ[ℚ_[p]] BDR p :=
  ((LinearMap.proj i).comp d.row.toLinearMap).restrictScalars ℚ_[p]

lemma read_phi (i : d.ι) (x) :
    read d i (Periods.phi p W x) = BDR.phi (read d i x) := by
  change d.row _ i = BDR.phi (d.row _ i)
  rw [row_apply,row_apply, Periods.phi_apply]

lemma pure_frozen (x : V) : Frozen (Periods.pure p V x) := by
  intro l
  rw [Periods.pure_apply]
  exact Subalgebra.algebraMap_mem ..

lemma window_frozen (m i j) : f.window c d m i j ∈ BDR.cris p :=
  (row_frozen d _).mp (f.frozen _ (pure_frozen _)) _

lemma window_turn (τ : Dual ℚ_[p] K) (i j) :
    (∑ m, τ (letter K m * t) • BDR.phi (f.window c d m i j)) =
      ∑ m, τ (letter K m * s) • f.window c d m i j := by
  have h := congrArg (read d i) (f.phi τ (pure_frozen (c.b j)))
  have hp : Periods.phi p V (Periods.pure p V (c.b j)) = Periods.pure p V (c.b j) := by
    ext; rw [Periods.phi_apply,Periods.pure_apply,BDR.phi_padic]
  simp only [hp,map_sum,map_smul,read_phi] at h
  exact h

lemma window_before (i j m) :
    ∃ x ∈ BDR.cris p, BDR.phi x = f.window c d m i j := by
  let τ : Dual ℚ_[p] K := ((letter K).coord m).comp (LinearMap.mulRight _ s⁻¹.val)
  let M := (BDR.cris p).toSubmodule
  refine ⟨∑ n, τ (letter K n * t) • f.window c d n i j,
    M.sum_mem fun _ _ => M.smul_mem _ (window_frozen c d f _ _ _), ?_⟩
  simp_rw [map_sum,map_smul]
  rw [window_turn]
  simp [τ,Finsupp.single_apply]

lemma window_exists (m i j) : ∃ z, B.see p z = f.window c d m i j := by
  obtain ⟨x,hx,e⟩ := f.window_before c d i j m
  rw [← e]
  exact B.see_preimage x hx

def vane (m i j) := (f.window_exists c d m i j).choose

lemma vane_see (m i j) : B.see p (f.vane c d m i j) = f.window c d m i j :=
  (f.window_exists ..).choose_spec

lemma vane_turn (τ : Dual ℚ_[p] K) (i j) :
    (∑ m, τ (letter K m * t) • B.R p (f.vane c d m i j)) =
      ∑ m, τ (letter K m * s) • B.L p (f.vane c d m i j) := by
  simp_rw [← map_smul,← map_sum]
  choose z hz he using f.window_before c d i j
  apply B.see_edge (∑ m, τ (letter K m * t) • z m)
  · exact (BDR.cris p).toSubmodule.sum_mem
      (fun m _ => (BDR.cris p).toSubmodule.smul_mem _ (hz m))
  · simp_rw [map_sum,map_smul,vane_see,he]
  · simp_rw [map_sum,map_smul,vane_see,window_turn]

lemma tr_apply (m x i) :
    d.row (f.tr m x) i = ∑ j, f.window c d m i j * c.row x j := by
  conv_lhs => rw [← Periods.sum_coord c.b x, map_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,row_apply c,mul_comm]
  rfl

def mix {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] (M : d.ι → c.ι → A) :
    (c.ι → A) →L[ℚ_[p]] (d.ι → A) where
  toFun x i := ∑ j, M i j * x j
  map_add' _ _ := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]
  cont := by fun_prop

def patch (m : Slots K) : Patch c d where
  dr := f.tr m
  raw := mix c d (f.vane c d m)
  lip := mix c d fun i j => B.L p (f.vane c d m i j)
  gal := f.gal m
  plate x := by
    apply d.row.injective
    ext i
    rw [row_view,tr_apply c]
    change B.see p (∑ j, f.vane c d m i j * x j) = _
    simp_rw [map_sum,map_mul,vane_see,row_view]
  low x := by
    ext i
    change _ = B.L p (∑ j, f.vane c d m i j * x j)
    simp_rw [map_sum,map_mul]; rfl

lemma raw_turn (τ : Dual ℚ_[p] K) (x : c.Clear) :
    (∑ m, τ (letter K m * t) • d.hi ((f.patch c d m).raw x)) =
      ∑ m, τ (letter K m * s) • (f.patch c d m).lip (c.hi x) := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply]
  change (∑ m, τ (letter K m * t) • B.R p (∑ j, f.vane c d m i j * x j)) =
    ∑ m, τ (letter K m * s) • ∑ j, B.L p (f.vane c d m i j) * B.R p (x j)
  simp_rw [map_sum,map_mul,Finset.smul_sum, ← smul_mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, vane_turn]

lemma patch_turn (τ : Dual ℚ_[p] K) (x : c.ClearD) :
    (∑ m, τ (letter K m * t) • d.rD ((f.patch c d m).block x)) =
      ∑ m, τ (letter K m * s) • (f.patch c d m).endMap (c.rD x) := by
  apply (d.D tip).subtype_injective
  simp_rw [map_sum,map_smul]
  exact f.raw_turn c d τ x.val

variable (h : ∀ m, (f.patch c d m).Regular)

def beam (h : ∀ m, (f.patch c d m).Regular) : Beam c d (Slots K) where
  pane := f.patch c d
  pass := h

lemma covers {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    (f.beam c d h).Covers (fun m => ρ (letter K m)) (ρ s * a) (ρ t * a) := by
  intro r x
  simp_rw [← mul_assoc, ← map_mul]
  conv_lhs =>
    arg 2
    ext m
    rw [mul_smul,Box.smul_t a]
  conv_rhs =>
    arg 2
    ext m
    rw [mul_smul,Box.smul_t a]
  have u := shuffle ρ (Box.mkL p (a • r)).toLinearMap (fun τ => f.patch_turn c d τ x)
  exact u

end Shuttle
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

namespace JoinMat
open Gear Coord

variable {K : Base p} {X Y : Word K} (M : JoinMat X Y)

def tap (τ : Dual ℚ_[p] K) : JoinRing K →ₗ[ℚ_[p]] BDR p where
  toFun x := IsScalarTower.toAlgHom ℚ_[p] _ _ (chop x τ)
  map_add' _ _ := by simp
  map_smul' _ _ := by rw [map_smul,LinearMap.smul_apply,map_smul];rfl

lemma tap_mem (τ : Dual ℚ_[p] K) (x) : tap τ x ∈ BDR.cris p :=
  BCris.mem p _

lemma tap_tmul (τ : Dual ℚ_[p] K) (a x) :
    tap τ (a ⊗ₜ x) = τ a • algebraMap _ _ x := by
  change IsScalarTower.toAlgHom ℚ_[p] _ _ (chop _ _) = _
  rw [chop_tmul, map_smul];rfl

lemma tap_one (τ : Dual ℚ_[p] K) : tap τ 1 = τ 1 • (1 : BDR p) := by
  rw [Algebra.TensorProduct.one_def,tap_tmul,map_one (algebraMap _ _)]

lemma tap_gal (τ : Dual ℚ_[p] K) (g : Gp p) (x) :
    tap τ (JoinRing.gal K g x) = g • tap τ x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,smul_add]
  | tmul => rw [JoinRing.gal_tmul,tap_tmul,tap_tmul,smul_comm g,algebraMap.smul']

lemma tap_phi (τ : Dual ℚ_[p] K) (x) :
    tap τ (JoinRing.phi K x) = BDR.phi (tap τ x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  | tmul => rw [JoinRing.phi_tmul,tap_tmul,tap_tmul,map_smul,BCris.algebraMap_phi]

abbrev cell (m : Slots K) := tap ((letter K).coord m)

lemma tap_split (x : JoinRing K) :
    (∑ m, letter K m ⊗ₜ chop x ((letter K).coord m)) = x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ i j =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add,
      Finset.sum_add_distrib,i,j]
  | tmul =>
    simp_rw [chop_tmul, ← TensorProduct.smul_tmul,← TensorProduct.sum_tmul]
    simp

lemma tap_smul (τ : Dual ℚ_[p] K) (a : K) (x) :
    tap τ (a • x) = ∑ m, τ (letter K m * a) • cell m x := by
  conv_lhs => rw [← tap_split x,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [TensorProduct.smul_tmul',tap_tmul,smul_eq_mul,mul_comm]
  rfl

lemma tap_mul (τ : Dual ℚ_[p] K) (x y) :
    tap τ (x * y) =
      ∑ m, ∑ n, τ (letter K m * letter K n) • (cell m x * cell n y) := by
  conv_lhs =>
    rw [← tap_split x, ← tap_split y,Finset.sum_mul]
    simp only [Finset.mul_sum,map_sum,Algebra.TensorProduct.tmul_mul_tmul,
      tap_tmul,map_mul]
  rfl

/-- Action on coordinates, one basis vector of the coefficients at a time. -/
def hatch (i : X.ι) (j : Y.ι) (m : Slots K)
    (x : Periods p (X.V i)) (a : (Y.b j).ι) :=
  ∑ b, cell m (M.inv ⟨j,a⟩ ⟨i,b⟩) * (X.b i).row x b

def wing (i : X.ι) (j : Y.ι) (m : Slots K) :
    Periods p (X.V i) →ₗ[BDR p] Periods p (Y.V j) where
  toFun x := (Y.b j).row.symm (M.hatch i j m x)
  map_add' _ _ := by
    rw [← map_add]; congr 1
    ext; simp [hatch,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    rw [← map_smul]; congr 1
    ext; simp [hatch, Finset.mul_sum,mul_left_comm a]

lemma row_wing (i j m x a) : (Y.b j).row (M.wing i j m x) a =
    ∑ b, cell m (M.inv ⟨j,a⟩ ⟨i,b⟩) * (X.b i).row x b :=
  congrFun ((Y.b j).row.apply_symm_apply (M.hatch i j m x)) a

lemma wing_gal (i j m g x) :
    M.wing i j m (Periods.gal (base p) _ g x) =
      Periods.gal (base p) _ g (M.wing i j m x) := by
  apply (Y.b j).row.injective
  funext a
  rw [row_wing,row_gal,row_gal]
  simp_rw [etAct_apply,row_wing,Finset.mul_sum,Finset.smul_sum,smul_mul']
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => arg 2; ext; rw [mul_smul_comm]
  simp_rw [← smul_mul_assoc,← Finset.sum_mul]
  have h := congrArg (cell m) (M.inv_join.gal g j i a b)
  simp only [map_sum,map_smul,cell,tap_gal] at h
  exact congrArg (· * _) h.symm

lemma wing_frozen (i j m x) (hx : Frozen x) : Frozen (M.wing i j m x) := by
  rw [row_frozen (Y.b j)]
  intro a
  rw [row_wing]
  exact (BDR.cris p).sum_mem fun _ _ => (BDR.cris p).mul_mem
    (tap_mem _ _) ((row_frozen _ _).mp hx _)

lemma wing_phi (i j) (τ : Dual ℚ_[p] K) (x) (hx : Frozen x) :
    (∑ m, τ (letter K m * Y.c j) • Periods.phi p _ (M.wing i j m x)) =
      ∑ m, τ (letter K m * X.c i) • M.wing i j m (Periods.phi p _ x) := by
  apply (Y.b j).row.injective
  funext a
  have h0 {V : CRep ℚ_[p] (Gp p)} (c : Coord V) (x k) :
      c.row (Periods.phi p _ x) k = BDR.phi (c.row x k) := Shuttle.read_phi ..
  simp_rw [map_sum,row_smul,Finset.sum_apply,Pi.smul_apply,h0,row_wing,h0,
    map_sum,Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrArg (tap τ) (M.inv_join.phi ⟨j,a⟩ ⟨i,b⟩)
  simp only [tap_smul, cell, tap_phi] at h
  have e (m : Slots K) (y) : BDR.phi (cell m y * (X.b i).row x b) =
      BDR.phi (cell m y) * BDR.phi ((X.b i).row x b) :=
    BDR.phi_mul (BDR.cris_le_st p (tap_mem _ _))
      (BDR.cris_le_st p ((row_frozen _ _).mp hx b))
  simp_rw [e,← smul_mul_assoc,← Finset.sum_mul]
  exact congrArg (· * _) h

def fly (i j) : Shuttle (X.V i) (Y.V j) (X.c i) (Y.c j) where
  tr := M.wing i j
  gal := M.wing_gal i j
  frozen m _ := M.wing_frozen i j m _
  phi τ _ := M.wing_phi i j τ _

private lemma pull_sum {u v w : Type} [Fintype u] [Fintype v] [Fintype w]
    (f : u → v → w → BDR p) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma loop (i k j) (τ : Dual ℚ_[p] K) (x) (a) :
    (∑ m, ∑ n, τ (letter K m * letter K n) •
      (X.b k).row (M.symm.wing j k m (M.wing i j n x)) a) =
    ∑ b, ∑ c, tap τ (M.mat ⟨k,a⟩ ⟨j,b⟩ * M.inv ⟨j,b⟩ ⟨i,c⟩) *
      (X.b i).row x c := by
  simp_rw [row_wing, Finset.mul_sum, Finset.smul_sum]
  rw [pull_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pull_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [tap_mul, Finset.sum_mul,smul_mul_assoc,mul_assoc]
  rfl

lemma wing_law :
    Law (fun i j m => M.wing i j m) (fun j k m => M.symm.wing j k m) := by
  intro τ i k x
  apply (X.b k).row.injective
  funext a
  simp_rw [map_sum,row_smul,Finset.sum_apply,Pi.smul_apply,loop]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  have e (c) : (∑ j, ∑ b, M.mat ⟨k,a⟩ ⟨j,b⟩ * M.inv ⟨j,b⟩ ⟨i,c⟩) =
      (1 : X.Mat X) ⟨k,a⟩ ⟨i,c⟩ := by
    rw [← M.mat_mul_inv, Matrix.mul_apply,Fintype.sum_sigma]
  simp_rw [e, Matrix.one_apply]
  by_cases h : k = i
  · subst k
    simp [apply_ite (tap τ),tap_one]
  · rw [Pi.single_eq_of_ne h]
    simp [h]

lemma snow_law :
    Law (fun i j m => (M.fly i j).snow m)
        (fun j k m => (M.symm.fly j k).snow m) :=
  M.wing_law.test
    (fun _ => (D.incl .cris _ _).restrictScalars ℚ_[p])
    (fun _ => D.val) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => D.val_injective)

variable (c : ∀ i, Coord (X.V i)) (d : ∀ j, Coord (Y.V j))

def arch (i j) := Shuttle.patch (c i) (d j) (M.fly i j)

lemma arch_stage_law :
    Law (fun i j m => (M.arch c d i j m).stage)
        (fun j k m => (M.symm.arch d c j k m).stage) :=
  M.wing_law.test
    (fun _ => (D.incl .dr _ _).restrictScalars ℚ_[p])
    (fun _ => D.val) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => D.val_injective)

lemma arch_raw_law :
    Law (fun i j m => (M.arch c d i j m).raw)
        (fun j k m => (M.symm.arch d c j k m).raw) :=
  M.wing_law.test (fun i => (c i).view) (fun j => (d j).view)
    (fun i j m => (M.arch c d i j m).plate)
    (fun j k m => (M.symm.arch d c j k m).plate)
    (fun i => (c i).view_inj)

lemma arch_block_law :
    Law (fun i j m => (M.arch c d i j m).block)
        (fun j k m => (M.symm.arch d c j k m).block) :=
  (M.arch_raw_law c d).test
    (fun i => (c i).ClearD.subtype)
    (fun _ => Subtype.val) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => Subtype.val_injective)

lemma arch_lip_law :
    Law (fun i j m => (M.arch c d i j m).lip)
        (fun j k m => (M.symm.arch d c j k m).lip) := by
  intro τ i k x
  induction x using (c i).dense_low.induction_on with
  | hp =>
    refine isClosed_eq (by fun_prop) ?_
    apply Continuous.fun_const_smul
    exact (continuous_apply k).comp
      (continuous_single (A:=fun j => (c j).ι → B.Tip p) i)
  | ih x =>
    simp_rw [Patch.low, ← map_smul (c k).low, ← map_sum (c k).low]
    rw [M.arch_raw_law c d τ i k x,map_smul]
    exact congrArg _ (map_single (fun i => (c i).low.toLinearMap) i k x)

lemma arch_end_law :
    Law (fun i j m => (M.arch c d i j m).endMap)
        (fun j k m => (M.symm.arch d c j k m).endMap) :=
  (M.arch_lip_law c d).test
    (fun i => ((c i).D tip).subtype)
    (fun _ => Subtype.val) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => Subtype.val_injective)

end JoinMat
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
