module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Forecast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Numeric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Defect


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}

namespace Duo

open mappingFiber
open scoped ZeroObject
open PTEuler

variable {E : Type*} [Category* E] [Abelian E]

/-- Concentrate in degree 0. -/
def bead (E : Type*) [Category* E] [Abelian E] : E ⥤ Bd E :=
  (strictlyBoundedProp E).lift (single E (ComplexShape.up ℤ) 0)
    (fun _ ↦ ⟨0,0,inferInstance,inferInstance⟩)

instance : (bead E).Additive where
  map_add := fun {_ _ f g} ↦ ObjectProperty.hom_ext _
    ((single E _ 0).map_add (f := f) (g := g))

lemma bead_scope (M : E) : Scope ((bead E).obj M) 0 0 :=
  fun i hi ↦ isZero_single_obj_X _ _ _ _ (by omega)

variable (M : E)

abbrev origin := (bead E).obj M

def trailing : Bd E :=
  ⟨loop (origin M).obj,1,1,
   (isStrictlyGE_iff _ _).mpr (fun i hi ↦
     Engine.isZero_biprod ((eval _ _ i).map_isZero (isZero_zero _))
       (bead_scope _ (i-1) (by omega))),
   (isStrictlyLE_iff _ _).mpr (fun i hi ↦
     Engine.isZero_biprod ((eval _ _ i).map_isZero (isZero_zero _))
       (bead_scope _ (i-1) (by omega)))⟩

variable (f : origin M ⟶ origin M)

lemma fiber_zero (i : ℤ) (hi : i < 0 ∨ 1 < i) :
    IsZero ((mappingFiber f.hom).X i) :=
  Engine.isZero_biprod (bead_scope _ i (by omega)) (bead_scope _ (i-1) (by omega))

def twin : Bd E :=
  ⟨mappingFiber f.hom,0,1,
    (isStrictlyGE_iff _ _).mpr (fun i hi ↦ fiber_zero M f i (.inl hi)),
    (isStrictlyLE_iff _ _).mpr (fun i hi ↦ fiber_zero M f i (.inr hi))⟩

def join : trailing M ⟶ twin M f := ⟨ι f.hom⟩

def leave : twin M f ⟶ origin M := ⟨π f.hom⟩

lemma shrink :
    ∃ g : twin M f ⟶ twin M (𝟙 _), 𝟙 _ ≫ join M (𝟙 _) = join M f ≫ g ∧
      g ≫ leave M (𝟙 _) = leave M f ≫ f := by
  refine ⟨⟨mappingFiber.map _ (𝟙 _) f.hom (𝟙 _) rfl⟩,
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ (map_π _ _ _ _ rfl)⟩
  have := loopMap_ι _ (𝟙 _) f.hom (𝟙 _) rfl
  rwa [loopMap, map_id] at this

/-- Observe two leading degrees after multiplying by n. -/
def pair (n : ℕ) := twin M (n • 𝟙 _)

/-- Observe two leading degrees of the cokernel coefficient. -/
def residue (n : ℕ) := origin (cokernel (n • 𝟙 M))

variable {M} (U : Bd E ⥤ CochainComplex (Modules ℤ) ℤ)

structure Sound : Prop where
  ses {x y z : Bd E} {u : x ⟶ y} {v : y ⟶ z} :
    IsSES u.hom v.hom → IsSES (U.map u) (U.map v)
  quasi {x y : Bd E} (u : x ⟶ y) : QuasiIso u.hom → QuasiIso (U.map u)
  balance {a b : ℤ} {x : Bd E} (s : Scope x a b) : Consistent (a+1) (b+3) (U.obj x)

def h (i : ℤ) : E ⥤ Modules ℤ :=
  bead E ⋙ U ⋙ homologyFunctor _ _ i

instance [U.Additive] (i : ℤ) : (h U i).Additive := by unfold h; infer_instance

abbrev atH (M : E) (i : ℤ) := (h U i).obj M

abbrev vol (x : Bd E) (i : ℤ) := volume ((U.obj x).homology i)

namespace Sound

variable {U} (s : Sound U) [U.Additive]

include s

omit [U.Additive] in
lemma fin (M : E) (i : ℤ) : Finite (atH U M i) :=
  (s.balance (bead_scope M)).finite _

omit [U.Additive] in
lemma gone (M : E) (i : ℤ) (hi : i < 1 ∨ 3 < i) :
    Subsingleton (atH U M i) :=
  (s.balance (bead_scope M)).sub _ hi

lemma acyclic (x : Bd E) (a : x.obj.Acyclic) : (U.obj x).Acyclic := by
  have := s.quasi (0 : x ⟶ x) (by
    refine ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
    rw [(a i).isZero_homology.eq_of_src (homologyMap _ _) (𝟙 _)]
    infer_instance)
  rw [U.map_zero] at this
  intro i
  apply (exactAt_iff_isZero_homology _ _).mpr
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (homologyMap (0 : U.obj x ⟶ U.obj x) i),
    homologyMap_zero, zero_comp, zero_comp]

omit [U.Additive] in
lemma row :
    IsSES (U.map (join M f)) (U.map (leave M f)) :=
  s.ses (mappingFiber.ses f.hom)

lemma iso (i : ℤ) : IsIso ((s.row (𝟙 (origin M))).δ i) := by
  have z := s.acyclic (twin M (𝟙 _)) (mappingFiber.acyclic_id _)
  have := ((s.row (𝟙 (origin M))).exact₃ i).mono_iff.mpr ((z _).isZero_homology.eq_of_src ..)
  have := ((s.row (𝟙 (origin M))).exact₁ i).epi_iff.mpr ((z _).isZero_homology.eq_of_tgt ..)
  exact isIso_of_mono_of_epi _

lemma row_mul (n : ℕ) (i : ℤ) :
    (s.row (n • 𝟙 (origin M))).δ i =
      (n • 𝟙 _) ≫ (s.row (𝟙 (origin M))).δ i := by
  obtain ⟨g,a,b⟩ := shrink M (n • 𝟙 _)
  have := (s.row (n • 𝟙 (origin M))).δ_natural (s.row (𝟙 _))
    (U.map (𝟙 _)) (U.map g) (U.map (n • 𝟙 _)) (by rw [← U.map_comp, a,U.map_comp])
    (by rw [← U.map_comp,b,U.map_comp]) i
  have h : homologyMap (n • 𝟙 (U.obj (origin M))) i =
      n • homologyMap (𝟙 _) i := (homologyFunctor _ _ i).map_nsmul ..
  rw [U.map_id, homologyMap_id, Category.comp_id, U.map_nsmul, U.map_id,h,homologyMap_id] at this
  exact this.symm

omit s in
private lemma vol_key {X Y : Modules ℤ} (n : ℕ) (u : X ⟶ Y) [Mono u] [Finite X] :
    lc X = volume (ntors X n) + lr ((n • 𝟙 _) ≫ u) := by
  let f := (n • 𝟙 _) ≫ u
  have := Finite.of_surjective f.hom.rangeRestrict (by rintro ⟨_,a,rfl⟩; exact ⟨a,rfl⟩)
  change lc X = lc _ + lc (LinearMap.range f.hom)
  apply lc_add
  have e : (LinearMap.ker f.hom).toAddSubgroup = ntors X n := by
    ext x
    change u (n • x) = 0 ↔ _
    rw [ntors.mem_iff,← map_zero (ConcreteCategory.hom u),
      ((ModuleCat.mono_iff_injective u).mp inferInstance).eq_iff]
  rw [← e,← Nat.card_congr f.hom.quotKerEquivRange.toEquiv,mul_comm]
  exact (LinearMap.ker f.hom).toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup

lemma vol_pair (n : ℕ) (i : ℤ) :
    vol U (pair M n) (i+1) =
      volume (ntors (atH U M i) n) + volume (ntors (atH U M (i+1)) n) := by
  have e := s.row (n • 𝟙 (origin M))
  have fin i : Finite ((U.obj (origin M)).homology i) := s.fin M i
  have := s.iso (M := M)
  let d (i : ℤ) := asIso ((s.row (𝟙 (origin M))).δ i)
  have finY : Finite ((U.obj (trailing M)).homology (i+1)) :=
    Finite.of_equiv _ (d i).toLinearEquiv.toEquiv
  have v i : lc (atH U M i) =
      volume (ntors (atH U M i) n) + lr (e.δ i) := by
    rw [s.row_mul]
    exact vol_key n (d i).hom
  have f : Scope (pair M n) 0 1 := fiber_zero M _
  change lc ((U.obj (twin M (n • 𝟙 _))).homology (i+1)) = _
  rw [lc_exact (e.exact₂ _) ((s.balance f).finite (i+1))]
  linear_combination (norm := ring!)
    v i + v (i+1) - lc_exact (e.exact₃ _) (fin (i+1)) -
    lc_exact (e.exact₁ _) finY - lc_iso (d i)

omit [U.Additive] in
lemma h_coker {M N P : E} {f : M ⟶ N} {g : N ⟶ P} (seq : IsSES f g) :
    ExactPair ((h U 3).map f) ((h U 3).map g) ∧ Epi ((h U 3).map g) := by
  have e := s.ses (u := (bead E).map f) (v := (bead E).map g)
    (seq.map (single E _ 0))
  have z := ModuleCat.isZero_iff_subsingleton.mpr (s.gone M (3+1) (by omega))
  exact ⟨e.exact₂ _, (e.exact₃ _).epi_iff.mpr (z.eq_of_tgt ..)⟩

lemma residue_top (n : ℕ) :
    vol U (residue M n) 3 = volume (ntors (atH U M 3) n) := by
  let f := n • 𝟙 M
  let F := h U 3
  have im : IsSES (image.ι f) (cokernel.π f) :=
    ⟨(exactPair_epi_comp_iff (factorThruImage f)).mp (by rw [image.fac]; exact .cokernel _),
      inferInstance,inferInstance⟩
  obtain ⟨a,b⟩ := s.h_coker im
  have := (s.h_coker (.kernel (factorThruImage f))).2
  have ex : ExactPair (n • 𝟙 _) (F.map (cokernel.π f)) := by
    have := (exactPair_epi_comp_iff (F.map (factorThruImage f))).mpr a
    rwa [← F.map_comp, image.fac,F.map_nsmul,F.map_id] at this
  have e := lc_exact ex (s.fin M _)
  have := s.fin M 3
  have q := vol_key n (𝟙 (atH U M 3))
  have r : lr (F.map (cokernel.π f)) = vol U (residue M n) 3 := by
    let f := F.map (cokernel.π f)
    let k := Equiv.ofBijective (Subtype.val : LinearMap.range f.hom → _)
      ⟨Subtype.val_injective,fun c ↦ ⟨⟨c,(ModuleCat.epi_iff_surjective f).mp b c⟩,rfl⟩⟩
    exact congrArg (fun n ↦ Real.log n) (congrArg Nat.cast (Nat.card_congr k))
  rw [r] at e
  rw [Category.comp_id] at q
  linear_combination q - e

lemma residue_three (n : ℕ) :
    vol U (residue M n) 2 - vol U (residue M n) 1 =
      volume (ntors (atH U M 3) n) := by
  rw [← s.residue_top]
  obtain ⟨w,e,z⟩ := (s.balance (bead_scope (cokernel (n • 𝟙 M)))).euler
  change ∀ i, vol U (residue M n) i = _ at e
  rw [e 2, e 1, e 3, z 1 (by omega),z (3+1) (by omega)]
  norm_num

end Sound

variable (M : E) (measure : Bd E → ℤ → ℝ)

/-- Reconstruction using the two families of readings. -/
def answer (n : ℕ) (i : ℤ) : ℝ :=
  if i = 1 then measure (pair M n) 1
  else if i = 2 then measure (pair M n) 2 - measure (pair M n) 1
  else if i = 3 then measure (residue M n) 2 - measure (residue M n) 1
  else 0

variable {U}

lemma Sound.answer [U.Additive] (s : Sound U)
    (read : ∀ x : Bd E, Scope x 0 1 → ∀ i : ℤ, i ≤ 2 → measure x i = vol U x i)
    (n : ℕ) (i : ℤ) :
    answer M measure n i = volume (ntors (atH U M i) n) := by
  have a := read (pair M n) (fiber_zero M (n • 𝟙 _))
  have b := read (residue M n) (fun i hi ↦ bead_scope _ i (by omega))
  have v j (hj : j < 1 ∨ 3 < j) : volume (ntors (atH U M j) n) = 0 :=
    have := s.gone M j hj
    lc_zero _
  have w : measure (pair M n) 1 = volume (ntors (atH U M 1) n) :=
    (a 1 (by omega)).trans ((s.vol_pair n 0).trans (by rw [v 0 (by omega),zero_add,zero_add]))
  unfold Duo.answer
  split_ifs with h k l
  · subst i; exact w
  · subst i
    rw [w]
    rw [a 2 le_rfl, show (2 : ℤ) = 1+1 from rfl, s.vol_pair, add_sub_cancel_left]
  · subst i
    rw [b _ le_rfl,b _ (by omega),s.residue_three]
  · exact (v i (by omega)).symm

end Duo

namespace Duo

open Spanning

def tier (p : Nat.Primes) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => v (p.val ^ (k+1)) / Real.log p.val

def times (a : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ⌊2 * a (k+1) - a k - a (k+2)⌋₊

abbrev chunk (p : Nat.Primes) (v : ℕ → ℝ) :=
  ∀ k, Fin (times (tier p v) k) → ZMod (p.val ^ k)

def divisor (N : ℕ) (q : N.primeFactors) : Nat.Primes :=
  ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩

/-- Reconstructed group: `v n` is wanted log-card of n-torsion
(only needed for n=p^k, p|N, k>0). -/
abbrev recovered (N : ℕ) (v : ℕ → ℝ) :=
  ∀ q : N.primeFactors, chunk (divisor N q) v

variable {G : Type} [AddCommGroup G] [Finite G] (N : ℕ)
    (kill : ∀ x : G, N • x = 0) (v : ℕ → ℝ)

private lemma chunk_ok (p : Nat.Primes) (c : ∀ n, v n = volume (ntors G n)) :
    Nonempty (body p G ≃+ chunk p v) := by
  obtain ⟨m,h⟩ := elementary_exists p G
  have t (k) : tier p v k = wt p (layer p G k) := by
    cases k with
    | zero =>
      have : Subsingleton (layer p G 0) := by
        have (x : layer p G 0) : x.val = 0 := by
          simpa only [pow_zero,one_smul] using ntors.smul_val x
        exact ⟨fun x y ↦ Subtype.ext ((this x).trans (this y).symm)⟩
      simp [tier,wt]
    | succ k => rw [tier,c]; rfl
  have cnt (k) : times (tier p v) k = m.count k := by
    cases k with
    | zero => rw [times,h.zero]
    | succ k => rw [times,t,t,t, ← h.count,Nat.floor_natCast]
  obtain ⟨ι,_,d,_,⟨e⟩,rfl⟩ := h
  let C (k) := ZMod (p.val ^ k)
  -- cf FGP.torsion_reconstruction
  let f : body p G ≃ₗ[ℤ] ((k : ℕ) → (j : {j // d j = k}) → C (d j)) :=
    e.toIntLinearEquiv.trans <| (LinearEquiv.piCongrLeft _ _ (Equiv.sigmaFiberEquiv d)).symm.trans
      (LinearEquiv.piCurry ℤ (fun k (j : {j // d j = k}) ↦ C (d j)))
  refine ⟨(f.trans (LinearEquiv.piCongrRight fun k ↦ ?_)).toAddEquiv⟩
  refine LinearEquiv.piCongrRight (ψ := fun _ ↦ C k)
    (fun j ↦ by rw [j.prop]) ≪≫ₗ ?_
  exact LinearEquiv.piCongrLeft ℤ (fun _ ↦ C k)
    (Fintype.equivFinOfCardEq (by
      rw [cnt,Multiset.count_map,Fintype.card_subtype]; simp_rw [eq_comm (a := k)]; rfl))

include kill

lemma recover (ne : N ≠ 0) (c : ∀ n, v n = volume (ntors G n)) :
    Nonempty (G ≃+ recovered N v) := by
  let f (p : ℕ) : ℤ := ((ordProj[p] N : ℕ) : ℤ)
  have h : DirectSum.IsInternal (fun q : N.primeFactors ↦ Submodule.torsionBy ℤ G (f q)) := by
    refine Submodule.torsionBy_isInternal ?_ ?_
    · intro p hp q hq h
      exact ((((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr h).pow _ _).isCoprime)
    · intro x
      have a : ∏ p ∈ N.primeFactors, ordProj[p] N = N := Nat.prod_factorization_pow_eq_self ne
      simp only [f,← Nat.cast_prod,a,natCast_zsmul,kill]
  refine ⟨((AddEquiv.ofBijective _ h).symm.trans (DirectSum.addEquivProd _)).trans
    (AddEquiv.piCongrRight fun q ↦ ?_)⟩
  let p := divisor N q
  have t : (Submodule.torsionBy ℤ G (f q)).toAddSubgroup = body p G := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, f, natCast_zsmul]
    constructor
    · exact fun e ↦ ⟨_,e⟩
    · rintro ⟨k,e⟩
      obtain ⟨i,_,w⟩ := (Nat.dvd_prime_pow p.prop).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero,w]
      exact (p.prop.pow_dvd_iff_dvd_ordProj ne).mp
        (w ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill x))
  change (Submodule.torsionBy ℤ G (f q)).toAddSubgroup ≃+ chunk p v
  exact t.symm ▸ (chunk_ok v p c).some

end Duo

namespace Surface
open Duo

variable (S) (r : Ref K)

lemma sound : Sound (runFin (compact S ℤ r)) where
  ses h := (compact_firm _ _ r).runFin (fun i ↦ EFin.short (h.f i))
  quasi := runFin_quasi _ (compact_firm _ _ r)
  balance := balance r

variable {S r}

attribute [local instance] Abelian.hasFiniteBiproducts

lemma one (M : EFin K S ℤ) (i : ℤ) :
    Nonempty (atH (runFin (compact S ℤ r)) M i ≅ M.obj.Hc r i) := by
  rw [runFin, ← run_pre]
  let A := (Engine.pre (EFin.incl K S ℤ)).obj (compact S ℤ r)
  refine ⟨isolate (bead_scope M) A i ≪≫ ?_⟩
  rw [sub_zero]
  exact (A.F ⋙ homologyFunctor _ _ i).mapIso (singleObjXSelf ..)

lemma killed (M : EFin K S ℤ) (F : EFin K S ℤ ⥤ Modules ℤ) [F.Additive]
    (x : F.obj M) : Nat.card M.obj • x = 0 := by
  have e : Nat.card M.obj • 𝟙 M = 0 := by
    exact ObjectProperty.hom_ext _
      (CRep.hom_ext (fun y ↦ show Nat.card M.obj • y = 0 from card_nsmul_eq_zero'))
  have w : Nat.card M.obj • 𝟙 (F.obj M) = 0 := by
    rw [← F.map_id, ← F.map_nsmul,e,F.map_zero]
  exact ConcreteCategory.congr_hom w x

variable {D : Type*} [Category* D] [Abelian D]
  {W : Modules ℤ ⥤ D} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {d : ℤ} (T : Surface S r W d)
  {len : D → ℝ} {fin : D → Prop} (m : Measures W len fin)

def scan (len : D → ℝ) (x : FiniteBd K S ℤ) (i : ℤ) : ℝ :=
  len ((T.pages.run.obj x).homology i)

include m

lemma gain {x : FiniteBd K S ℤ} {a b : ℤ} (g : Scope x a b) (i : ℤ) (hi : i < a+d) :
    fin ((T.pages.run.obj x).homology i) ∧
      T.scan len x i = vol (runFin (compact S ℤ r)) x i :=
  m.reads _ (compact_finite _ _ r x i) _ (@asIso _ _ _ _ _ (T.iso g i hi))

/-- Three axes recover all compact cohomology groups of M from
lengths in degrees one and two on two families of coefficients. -/
theorem decode (hd : 3 ≤ d) (M : EFin K S ℤ) (i : ℤ) :
    Nonempty (M.obj.Hc r i ≃+ recovered (Nat.card M.obj)
      (fun n ↦ answer M (T.scan len) n i)) := by
  have : Finite (atH (runFin (compact S ℤ r)) M i) := compact_finite S ℤ r (origin M) i
  obtain ⟨e⟩ := Duo.recover (Nat.card M.obj)
    (killed M (h (runFin (compact S ℤ r)) i)) _ Nat.card_pos.ne'
    (fun n ↦ (sound S r).answer M (T.scan len)
      (fun _ g j hj ↦ (T.gain m g j (by omega)).2) n i)
  exact ⟨(one (r := r) M i).some.symm.toLinearEquiv.toAddEquiv.trans e⟩

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
