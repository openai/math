module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodLoc

/-!
# Galois actions on the period rings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes)

/-- Cyclotomic character in ℚ_p. -/
def chiQp : Gp p →* ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp ((Units.coeHom _).comp (cyc ℚ_[p] p))

lemma chiQp_apply (g : Gp p) :
    chiQp p g = algebraMap ℤ_[p] ℚ_[p] (cyc ℚ_[p] p g) := rfl

lemma continuous_chiQp : Continuous (chiQp p) :=
  (continuous_algebraMap ℤ_[p] ℚ_[p]).comp ((Units.continuous_val).comp (cyc_continuous _ _))

variable {p}

lemma chiQp_ne_zero (g : Gp p) : chiQp p g ≠ 0 := (Group.isUnit g |>.map _).ne_zero

lemma chiQp_zpow_ne_zero (g : Gp p) (i : ℤ) : chiQp p g ^ i ≠ 0 :=
  zpow_ne_zero _ (chiQp_ne_zero g)

lemma chiQp_zpow (g : Gp p) (i : ℤ) :
    chiQp p g ^ i = algebraMap ℤ_[p] ℚ_[p] ((cyc ℚ_[p] p g ^ i).val) := by
  rw [chiQp_apply]
  let f := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  change (f _).val ^ i = (f _).val
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

namespace BDR

lemma smul_div (g : Gp p) (x y : BDR p) : g • (x/y) = (g • x)/(g • y) :=
  map_div₀ (MulSemiringAction.toRingHom _ _ g) _ _

lemma smul_natCast (g : Gp p) (n : ℕ) : g • (n : BDR p) = n :=
  map_natCast (MulSemiringAction.toRingHom _ _ g) _

lemma smul_t' (g : Gp p) : g • t p = chiQp p g • t p := by
  rw [smul_t, chiQp_apply, algebraMap_smul]

lemma smul_t_zpow (g : Gp p) (i : ℤ) :
    g • (t p ^ i) = chiQp p g ^ i • (t p ^ i) := by
  rw [show g • (t p ^ i) = (g • t p)^i from
      map_zpow₀ (MulSemiringAction.toRingHom _ _ g) _ _,
    smul_t', Algebra.smul_def, mul_zpow, Algebra.smul_def, map_zpow₀]

lemma smul_div_t (g : Gp p) (x : BDR p) (i : ℤ) :
    (g • x) / t p ^ i = chiQp p g ^ i • (g • (x / t p ^ i)) := by
  rw [smul_div, smul_t_zpow, Algebra.smul_def, Algebra.smul_def,
    mul_comm (algebraMap _ _ _) (_ / _), mul_comm _ (t p ^ i),
    ← div_div, div_mul_cancel₀ _ (by exact (map_ne_zero _).mpr (chiQp_zpow_ne_zero g i))]

variable {x : BDR p}

lemma smul_mem_fil (g : Gp p) {i : ℤ} (hx : x ∈ fil p i) : g • x ∈ fil p i := by
  rw [mem_fil, smul_div_t]
  exact ((plus p).restrictScalars ℚ_[p]).smul_mem (smul_mem_plus g hx) _

lemma smul_mem_fil_iff (g : Gp p) (x : BDR p) (i : ℤ) :
    g • x ∈ fil p i ↔ x ∈ fil p i :=
  ⟨fun h => inv_smul_smul g x ▸ smul_mem_fil g⁻¹ h, smul_mem_fil g⟩

lemma HasDenom.smul {m : ℕ} (h : HasDenom x m) (g : Gp p) :
    HasDenom (g • x) m := by
  obtain ⟨a,ha⟩ := h
  exact ⟨g • a, by rw [← smul_ainf, ha, smul_mul', smul_pow', smul_natCast]⟩

namespace Exponent

variable (E : Exponent) (g : Gp p)

lemma smul_mem_raw (hx : x ∈ E.raw p) : g • x ∈ E.raw p := by
  refine E.raw_induction (P := fun x => g • x ∈ E.raw p) (fun n a => ?_)
    (fun hx hy => by rw [smul_add]; exact (E.raw p).add_mem hx hy) hx
  exact E.raw_of_fil_denom
    (smul_mem_fil g (mul_mem_fil_plus (E.atom_mem_fil p n) (ainf_mem_plus p a)))
    ((E.den_atom_mul n a).smul g)

lemma smul_mem_wide (hx : x ∈ E.wide p) : g • x ∈ E.wide p := by
  refine E.mem_wide.mpr (fun n => ?_)
  obtain ⟨y,hy,h⟩ := E.mem_wide.mp hx n
  exact ⟨_,E.smul_mem_raw g hy,by rw [← smul_sub]; exact smul_mem_fil g h⟩

lemma smul_mem_modWide {m : ℕ} (hx : x ∈ E.modWide p m) : g • x ∈ E.modWide p m := by
  have := E.smul_mem_wide g (E.mem_modWide.mp hx)
  rwa [smul_div, smul_pow', smul_natCast] at this

lemma smul_mem_env (hx : x ∈ E.env p) : g • x ∈ E.env p := by
  refine E.mem_env.mpr (fun m => ?_)
  obtain ⟨y,hy,h⟩ := E.mem_env.mp hx m
  exact ⟨_,E.smul_mem_raw g hy,by rw [← smul_sub]; exact E.smul_mem_modWide g h⟩

end Exponent

lemma smul_mem_acris (g : Gp p) (hx : x ∈ acris p) : g • x ∈ acris p := by
  rw [← env_dpExp] at hx ⊢
  exact (dpExp p).smul_mem_env g hx

lemma smul_mem_crisPlus (g : Gp p) (hx : x ∈ crisPlus p) : g • x ∈ crisPlus p := by
  obtain ⟨n,hn⟩ := (mem_crisPlus x).mp hx
  have := smul_mem_acris g hn
  rw [smul_mul', smul_pow', smul_natCast] at this
  exact (mem_crisPlus _).mpr ⟨n,this⟩

lemma smul_mem_cris (g : Gp p) (hx : x ∈ cris p) : g • x ∈ cris p := by
  obtain ⟨n,hn⟩ := (mem_cris_via_plus x).mp hx
  have := smul_mem_crisPlus g hn
  rw [smul_mul', ← zpow_natCast, smul_t_zpow, mul_smul_comm] at this
  refine (mem_cris_via_plus _).mpr ⟨n,?_⟩
  have h := (crisPlus p).smul_mem this ((chiQp p g ^ (n : ℤ))⁻¹)
  rwa [inv_smul_smul₀ (chiQp_zpow_ne_zero g _), zpow_natCast] at h

lemma smul_mem_st (g : Gp p) (hx : x ∈ st p) : g • x ∈ st p := by
  refine st_induction p (fun _ h => cris_le_st p (smul_mem_cris g h)) ?_
    (fun _ _ hx hy => by rw [smul_add]; exact (st p).add_mem hx hy)
    (fun _ _ hx hy => by rw [smul_mul']; exact (st p).mul_mem hx hy) hx
  rw [smul_lambda]
  exact (st p).add_mem (lambda_mem_st p)
    (((st p).restrictScalars ℤ_[p]).smul_mem (t_mem_st p) _)

end BDR

section

variable {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    [Algebra R S] [SMul G R] [MulSemiringAction G S]

lemma distrib_of_map (h : ∀ (g : G) (x : R),
    algebraMap _ S (g • x) = g • algebraMap _ S x) :
    SMulDistribClass G R S := by
  constructor
  intro g x y
  rw [Algebra.smul_def, Algebra.smul_def (g • x), smul_mul', h]

end

namespace InRing

variable {B : Type} [CommRing B] (X : InRing B) {G : Type*} [Monoid G] [MulSemiringAction G B]

lemma distrib (h : ∀ g : G, ∀ x ∈ X.range, g • x ∈ X.range) :
    letI := X.action h
    SMulDistribClass G X.R B :=
  letI := X.action h
  distrib_of_map (X.algebraMap_act h)

variable [MulSemiringAction G X.R] [SMulDistribClass G X.R B]
  (S : Type*) [CommRing S] [Algebra S X.R] [Algebra S B] [IsScalarTower S X.R B]

instance (priority := 10) distrib_tower [SMul G S] [SMulDistribClass G S B] :
    SMulDistribClass G S X.R :=
  distrib_of_map fun g x => X.inj (by
    rw [algebraMap.smul' _ _ B, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, algebraMap.smul'])

lemma comm [SMulCommClass G S B] : SMulCommClass G S X.R where
  smul_comm g x y := X.inj (by
    rw [algebraMap.smul', algebraMap.smul, algebraMap.smul, algebraMap.smul', smul_comm])

end InRing

instance : SMulDistribClass (Gp p) (PadicAlgCl p) (BDR p) :=
  distrib_of_map fun g x => (BDR.smul_algebraMap g x).symm

instance : SMulDistribClass (Gp p) (AInf p) (BDR p) :=
  distrib_of_map fun g x => (BDR.smul_ainf g x).symm

instance : SMulDistribClass (Gp p) (BDRPlus p) (BDR p) :=
  distrib_of_map BDRPlus.algebraMap_smul

instance : SMulCommClass (Gp p) ℤ_[p] (BDR p) where
  smul_comm g x y := by
    rw [← algebraMap_smul ℚ_[p], smul_comm, algebraMap_smul]

instance : SMulCommClass ℤ_[p] (Gp p) (BDR p) := .symm ..
instance : SMulCommClass (Gp p) ℤ_[p] (BDRPlus p) := InRing.comm ..
instance : SMulCommClass ℤ_[p] (Gp p) (BDRPlus p) := .symm ..

namespace ACris

lemma stable (g : Gp p) :
    ∀ x ∈ (acrisRing p).range, g • x ∈ (acrisRing p).range := by
  rw [acrisRing_range]
  exact fun _ => BDR.smul_mem_acris g

instance : MulSemiringAction (Gp p) (ACris p) := (acrisRing p).action stable

instance : SMulDistribClass (Gp p) (ACris p) (BDR p) := (acrisRing p).distrib stable

instance : SMulCommClass (Gp p) ℤ_[p] (ACris p) := InRing.comm ..
instance : SMulCommClass ℤ_[p] (Gp p) (ACris p) := .symm ..

end ACris

namespace BCrisPlus

lemma stable (g : Gp p) :
    ∀ x ∈ (crisPlusRing p).range, g • x ∈ (crisPlusRing p).range := by
  rw [crisPlusRing_range]
  exact fun _ => BDR.smul_mem_crisPlus g

instance : MulSemiringAction (Gp p) (BCrisPlus p) := (crisPlusRing p).action stable

instance : SMulDistribClass (Gp p) (BCrisPlus p) (BDR p) := (crisPlusRing p).distrib stable

instance : SMulCommClass (Gp p) ℚ_[p] (BCrisPlus p) := InRing.comm ..
instance : SMulCommClass ℚ_[p] (Gp p) (BCrisPlus p) := .symm ..
instance : SMulCommClass (Gp p) ℤ_[p] (BCrisPlus p) := InRing.comm ..
instance : SMulCommClass ℤ_[p] (Gp p) (BCrisPlus p) := .symm ..

end BCrisPlus

namespace BCris

lemma stable (g : Gp p) :
    ∀ x ∈ (crisRing p).range, g • x ∈ (crisRing p).range := by
  rw [crisRing_range]
  exact fun _ => BDR.smul_mem_cris g

instance : MulSemiringAction (Gp p) (BCris p) := (crisRing p).action stable

instance : SMulDistribClass (Gp p) (BCris p) (BDR p) := (crisRing p).distrib stable

instance : SMulCommClass (Gp p) ℚ_[p] (BCris p) := InRing.comm ..
instance : SMulCommClass ℚ_[p] (Gp p) (BCris p) := .symm ..
instance : SMulCommClass (Gp p) ℤ_[p] (BCris p) := InRing.comm ..
instance : SMulCommClass ℤ_[p] (Gp p) (BCris p) := .symm ..

end BCris

namespace BST

lemma stable (g : Gp p) :
    ∀ x ∈ (stRing p).range, g • x ∈ (stRing p).range := by
  rw [stRing_range]
  exact fun _ => BDR.smul_mem_st g

instance : MulSemiringAction (Gp p) (BST p) := (stRing p).action stable

instance : SMulDistribClass (Gp p) (BST p) (BDR p) := (stRing p).distrib stable

instance : SMulCommClass (Gp p) ℚ_[p] (BST p) := InRing.comm ..
instance : SMulCommClass ℚ_[p] (Gp p) (BST p) := .symm ..
instance : SMulCommClass (Gp p) ℤ_[p] (BST p) := InRing.comm ..
instance : SMulCommClass ℤ_[p] (Gp p) (BST p) := .symm ..

end BST

namespace Jet

variable {n : ℕ}

instance : SMulDistribClass (Gp p) (BDRPlus p) (Jet p n) :=
  distrib_of_map (algebraMap_smul n)

instance (priority := 10) distrib (R : Type*) [CommRing R] [SMul (Gp p) R]
    [Algebra R (Jet p n)] [Algebra R (BDRPlus p)]
    [IsScalarTower R (BDRPlus p) (Jet p n)] [SMulDistribClass (Gp p) R (BDRPlus p)] :
    SMulDistribClass (Gp p) R (Jet p n) :=
  distrib_of_map fun g x => by
    rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), algebraMap.smul',
      algebraMap_smul, ← IsScalarTower.algebraMap_apply]

lemma smul_last (g : Gp p) (x : Cp p) :
    g • last p n x = chiQp p g ^ n • last p n (g • x) := by
  have ht : g • BDRPlus.t p = chiQp p g • BDRPlus.t p := by
    rw [BDRPlus.smul_t, chiQp_apply, _root_.algebraMap_smul]
  obtain ⟨x,rfl⟩ := BDRPlus.θ_surjective p x
  rw [last_of_θ, ← algebraMap_smul, smul_mul', smul_pow', ht, smul_pow,
    smul_mul_assoc, algebraMap.smul, ← BDRPlus.θ_smul, last_of_θ]

end Jet

namespace ACris

lemma θ_smul (g : Gp p) (x : ACris p) : θ (g • x) = g • θ x := by
  apply Subtype.ext
  change _ = g • (θ x).val
  rw [θ_val, θ_val, algebraMap.smul', BDRPlus.θ_smul]

lemma smul_t (g : Gp p) :
    g • t p = (cyc ℚ_[p] p g : ℤ_[p]) • t p := by
  apply inj p
  rw [algebraMap.smul', algebraMap.smul, algebraMap_t, BDR.smul_t]

lemma smul_log (g : Gp p) {x : ACris p} (hx : NearOne p x) :
    g • log x = log (g • x) :=
  map_iLog (regular_p p) hx (MulSemiringAction.toRingHom _ _ g)

lemma smul_logTeich (g : Gp p) {x : TiltInt p} (hx : Principal x) :
    g • logTeich x = logTeich (g • x) := by
  rw [logTeich, smul_log g hx.nearOne, ← algebraMap.smul', ← AInf.teich_smul, logTeich]

lemma LiftPhi.map_smul {F : ACris p →+* ACris p} (hF : LiftPhi F) (g : Gp p) (x : ACris p) :
    F (g • x) = g • F x := by
  let σ := MulSemiringAction.toRingHom _ (ACris p) g
  refine DFunLike.congr_fun (hom_ext (regular_p p) (F.comp σ) (σ.comp F) ?_) x
  intro a
  change F (g • _) = g • _
  rw [← algebraMap.smul', hF, hF, AInf.phi_smul, algebraMap.smul']

end ACris

lemma BCrisPlus.smul_t (g : Gp p) : g • t p = chiQp p g • t p := by
  apply inj p
  rw [algebraMap.smul', algebraMap.smul, algebraMap_t, BDR.smul_t']

lemma BCris.smul_t (g : Gp p) : g • t p = chiQp p g • t p := by
  apply inj p
  rw [algebraMap.smul', algebraMap.smul, algebraMap_t, BDR.smul_t']

lemma BST.smul_lambda (g : Gp p) :
    g • lambda p = lambda p + kappa p g • algebraMap _ _ (BCris.t p) := by
  apply inj p
  rw [algebraMap.smul', algebraMap_lambda, map_add, algebraMap.smul, algebraMap_lambda,
    ← IsScalarTower.algebraMap_apply, BCris.algebraMap_t, BDR.smul_lambda]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
