module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep

/-!
# Ambient space for vector-valued periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

/-- Vectors with coordinates in B_dR (using dual functionals).
If V is finite dimensional, this models B_dR ⊗ V. -/
structure Periods (p : Nat.Primes) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] where
  toFun : (V →ₗ[ℚ_[p]] ℚ_[p]) → BDR p
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (a : ℚ_[p]) x, toFun (a • x) = a • toFun x

namespace Periods
section
variable {p : Nat.Primes} {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

instance : FunLike (Periods p V) (V →ₗ[ℚ_[p]] ℚ_[p]) (BDR p) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[simp] lemma mk_apply (f hadd hsmul) (l) : (mk f hadd hsmul : Periods p V) l = f l := rfl

@[ext] lemma ext {x y : Periods p V} (h : ∀ l, x l = y l) : x = y :=
  DFunLike.ext _ _ h

def toLinearMap (x : Periods p V) : (V →ₗ[ℚ_[p]] ℚ_[p]) →ₗ[ℚ_[p]] BDR p where
  toFun := x
  map_add' := x.map_add'
  map_smul' := x.map_smul'

def ofLinearMap (f : (V →ₗ[ℚ_[p]] ℚ_[p]) →ₗ[ℚ_[p]] BDR p) :
    Periods p V :=
  ⟨f, map_add f, map_smul f⟩

@[simp] lemma toLinearMap_apply (x : Periods p V) (l) : x.toLinearMap l = x l := rfl

@[simp] lemma ofLinearMap_apply (f : (V →ₗ[ℚ_[p]] ℚ_[p]) →ₗ[ℚ_[p]] BDR p) (l) :
    ofLinearMap f l = f l := rfl

instance : LinearMapClass (Periods p V) ℚ_[p] (V →ₗ[ℚ_[p]] ℚ_[p]) (BDR p) where
  map_add := map_add'
  map_smulₛₗ := map_smul'

instance : Zero (Periods p V) := ⟨⟨fun _ => 0, by simp, by simp⟩⟩

instance : Add (Periods p V) :=
  ⟨fun x y => ⟨fun l => x l + y l, by intros; rw [map_add, map_add, add_add_add_comm],
    by simp [smul_add]⟩⟩

instance : Neg (Periods p V) :=
  ⟨fun x => ⟨fun l => - x l, by intros; rw [map_add, neg_add], by simp⟩⟩

instance : Sub (Periods p V) :=
  ⟨fun x y => ⟨fun l => x l - y l, by intros; rw [map_add, map_add, add_sub_add_comm],
    by simp [smul_sub]⟩⟩

variable {S T : Type*}

instance [DistribSMul S (BDR p)] [SMulCommClass ℚ_[p] S (BDR p)] :
    SMul S (Periods p V) :=
  ⟨fun a x => ⟨fun l => a • x l, by simp [smul_add],
    fun b l => by rw [map_smul, smul_comm b]⟩⟩

instance : AddCommGroup (Periods p V) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [DistribSMul S (BDR p)] [SMulCommClass ℚ_[p] S (BDR p)] :
    DistribSMul S (Periods p V) where
  smul_zero _ := ext (fun _ => smul_zero _)
  smul_add _ _ _ := ext (fun _ => smul_add _ _ _)

instance [Monoid S] [DistribMulAction S (BDR p)] [SMulCommClass ℚ_[p] S (BDR p)] :
    DistribMulAction S (Periods p V) where
  smul_zero _ := ext (fun _ => smul_zero _)
  smul_add _ _ _ := ext (fun _ => smul_add _ _ _)
  one_smul _ := ext (fun _ => one_smul _ _)
  mul_smul _ _ _ := ext (fun _ => mul_smul _ _ _)

instance [Semiring S] [Module S (BDR p)] [SMulCommClass ℚ_[p] S (BDR p)] :
    Module S (Periods p V) where
  add_smul _ _ _ := ext (fun _ => add_smul _ _ _)
  zero_smul _ := ext (fun _ => zero_smul _ _)

@[simp] lemma zero_apply (l) : (0 : Periods p V) l = 0 := rfl

@[simp] lemma add_apply (x y : Periods p V) (l) : (x + y) l = x l + y l := rfl

@[simp] lemma neg_apply (x : Periods p V) (l) : (-x) l = - x l := rfl

@[simp] lemma sub_apply (x y : Periods p V) (l) : (x - y) l = x l - y l := rfl

variable [DistribSMul S (BDR p)] [SMulCommClass ℚ_[p] S (BDR p)]
  [DistribSMul T (BDR p)] [SMulCommClass ℚ_[p] T (BDR p)]

@[simp] lemma smul_apply (a : S) (x : Periods p V) (l) : (a • x) l = a • x l := rfl

instance [SMul S T] [IsScalarTower S T (BDR p)] :
    IsScalarTower S T (Periods p V) :=
  ⟨fun _ _ _ => ext (fun _ => smul_assoc _ _ _)⟩

instance [SMulCommClass S T (BDR p)] : SMulCommClass S T (Periods p V) :=
  ⟨fun _ _ _ => ext (fun _ => smul_comm _ _ _)⟩

end

variable (p : Nat.Primes) {V W X : Type*}
  [AddCommGroup V] [Module ℚ_[p] V]
  [AddCommGroup W] [Module ℚ_[p] W]
  [AddCommGroup X] [Module ℚ_[p] X]

def eval (l : V →ₗ[ℚ_[p]] ℚ_[p]) : Periods p V →ₗ[BDR p] BDR p where
  toFun x := x l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_apply (l : V →ₗ[ℚ_[p]] ℚ_[p]) (x : Periods p V) : eval p l x = x l := rfl

variable {p} in
lemma sum_apply {ι : Type*} (s : Finset ι) (x : ι → Periods p V) (l) :
    (∑ i ∈ s, x i) l = ∑ i ∈ s, x i l :=
  map_sum (eval p l) _ _

variable (V) in
/-- Inclusion of ordinary vectors. -/
def pure : V →ₗ[ℚ_[p]] Periods p V where
  toFun v := {
    toFun := fun l => algebraMap _ _ (l v)
    map_add' := by simp
    map_smul' := by intros; simp [Algebra.smul_def]
  }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Algebra.smul_def]

lemma pure_apply (v : V) (l) : pure p V v l = algebraMap _ _ (l v) := rfl

def map (f : V →ₗ[ℚ_[p]] W) : Periods p V →ₗ[BDR p] Periods p W where
  toFun x := ofLinearMap (x.toLinearMap.comp f.dualMap)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma map_apply (f : V →ₗ[ℚ_[p]] W) (x) (l) :
    map p f x l = x (l.comp f) := rfl

lemma map_pure (f : V →ₗ[ℚ_[p]] W) (v : V) :
    map p f (pure p V v) = pure p W (f v) := rfl

lemma map_id (x : Periods p V) : map p LinearMap.id x = x := rfl

lemma map_comp (f : W →ₗ[ℚ_[p]] X) (g : V →ₗ[ℚ_[p]] W) (x : Periods p V) :
    map p (f.comp g) x = map p f (map p g x) := rfl

lemma map_zero_left (x : Periods p V) : map p (0 : V →ₗ[ℚ_[p]] W) x = 0 := by
  ext l; simp [map_apply]

lemma map_add_left (f g : V →ₗ[ℚ_[p]] W) (x : Periods p V) :
    map p (f + g) x = map p f x + map p g x := by
  ext; simp [map_apply, LinearMap.comp_add]

lemma map_smul_left (a : ℚ_[p]) (f : V →ₗ[ℚ_[p]] W) (x : Periods p V) :
    map p (a • f) x = a • map p f x := by
  ext; simp [map_apply, LinearMap.comp_smul]

lemma map_smul_gal (g : Gp p) (f : V →ₗ[ℚ_[p]] W) (x : Periods p V) :
    map p f (g • x) = g • map p f x := rfl

lemma smul_pure (g : Gp p) (v : V) : g • pure p V v = pure p V v := by
  ext
  rw [smul_apply, pure_apply,
    IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), BDR.smul_algebraMap, g.commutes]

variable (V) in
def fil (i : ℤ) : Submodule (PadicAlgCl p) (Periods p V) where
  carrier := {x | ∀ l, x l ∈ BDR.fil p i}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy l := (BDR.fil p i).add_mem (hx l) (hy l)
  smul_mem' c _ hx l := (BDR.fil p i).smul_mem c (hx l)

variable {p}

lemma mem_fil (i : ℤ) (x : Periods p V) :
    x ∈ fil p V i ↔ ∀ l, x l ∈ BDR.fil p i :=
  Iff.rfl

lemma map_mem_fil (f : V →ₗ[ℚ_[p]] W) {i : ℤ} {x : Periods p V}
    (hx : x ∈ fil p V i) : map p f x ∈ fil p W i :=
  fun l => hx (l.comp f)

lemma smul_mem_fil {i j : ℤ} {a : BDR p} (ha : a ∈ BDR.fil p i)
    {x : Periods p V} (hx : x ∈ fil p V j) :
    a • x ∈ fil p V (i+j) :=
  fun l => BDR.mul_mem_fil ha (hx l)

variable (p V) in
lemma fil_anti : Antitone (fil p V) :=
  fun _ _ h _ hx l => BDR.fil_anti p h (hx l)

end Periods
namespace Periods

variable {p : Nat.Primes} (K : Base p) (V : CRep ℚ_[p] (GalAbs K))

/-- Diagonal action (on coefficients via iota and V via ρ).
`SMul (Gp p)` would act on coefficients only. -/
def gal (g : GalAbs K) : Periods p V →ₗ[K] Periods p V where
  toFun x := K.iota g • map p (V.ρ g) x
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' c x := by
    rw [LinearMap.map_smul_of_tower]
    exact Periods.ext (fun l => K.smul_comm _ _ _)

lemma gal_def (g : GalAbs K) (x : Periods p V) :
    gal K V g x = K.iota g • map p (V.ρ g) x := rfl

lemma gal_apply (g : GalAbs K) (x : Periods p V) (l) :
    gal K V g x l = K.iota g • x (l.comp (V.ρ g)) := rfl

lemma gal_smul (g : GalAbs K) (a : BDR p) (x : Periods p V) :
    gal K V g (a • x) = (K.iota g • a) • gal K V g x :=
  Periods.ext fun _ => smul_mul' _ _ _

lemma gal_one (x : Periods p V) : gal K V 1 x = x := by
  rw [gal_def, map_one, one_smul, map_one]
  rfl

lemma gal_mul (g h : GalAbs K) (x : Periods p V) :
    gal K V (g*h) x = gal K V g (gal K V h x) := by
  rw [gal_def, gal_def, gal_def, map_mul, map_mul, mul_smul]
  rfl

lemma gal_pure (g : GalAbs K) (v : V) :
    gal K V g (pure p V v) = pure p V (V.ρ g v) := by
  rw [gal_def, map_pure, smul_pure]

lemma gal_eq_self_iff (g : GalAbs K) (x : Periods p V) :
    gal K V g x = x ↔
      ∀ l, K.iota g • x l = x (l.comp (V.ρ (g⁻¹))) := by
  have h (g : GalAbs K) (l : V →ₗ[ℚ_[p]] ℚ_[p]) :
      (l.comp (V.ρ (g⁻¹))).comp (V.ρ g) = l := by
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  constructor
  · intro hx l
    have he := DFunLike.congr_fun hx (l.comp (V.ρ (g⁻¹)))
    rwa [gal_apply, h] at he
  · intro hx
    ext l
    have he := h g⁻¹ l
    rw [inv_inv] at he
    rw [gal_apply, hx, he]

variable (W : CRep ℚ_[p] (GalAbs K))

lemma gal_map (g : GalAbs K) (f : V →ₗ[ℚ_[p]] W)
    (hf : ∀ v, f (V.ρ g v) = W.ρ g (f v)) (x : Periods p V) :
    gal K W g (map p f x) = map p f (gal K V g x) := by
  rw [gal_def, gal_def, map_smul_gal, ← map_comp, ← map_comp,
    ← show f.comp (V.ρ g) = (W.ρ g).comp f from LinearMap.ext hf]

lemma gal_res (L : Base p) (h : K ≤ L) (g : GalAbs L) (x : Periods p V) :
    gal L (V.res (K.res L h)) g x = gal K V (K.res L h g) x := by
  rw [gal_def, gal_def, K.iota_res]
  rfl

lemma gal_iota (U : CRep ℚ_[p] (Gp p)) (g : GalAbs K) (x : Periods p U) :
    gal K (U.res K.iota) g x = gal (base p) U (K.iota g) x := rfl

end Periods
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
