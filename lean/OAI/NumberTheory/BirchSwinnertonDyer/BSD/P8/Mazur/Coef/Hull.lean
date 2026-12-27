module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Mirror

/-!
# Compact coefficients on all branches

The representation `Hull` is the full Iwasawa twist of the Tate
module. We need it as a Λ-module for PT, so we spell out its
action, continuity and branch maps in those terms (compare
`Lattice.full` and `cable` in Comparator/Kato with Ω coefficients).
`[a]` in our variable means `T.ψ a` (the Label variable, not the
untwisted tower element).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef

open Common CategoryTheory _root_.Matrix Matrix P6 Length Brand
open Comparator.Kato (Split tower_ψ_induction)
open BSDSpec.Kato (Deck)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
variable {E : EC ℚ} {p : Primes} {S : Finset Primes}
  (hs : E.Eligible p S) (T : Split p)

def breeze : GalAbs ℚ →* T.Ω :=
  (Units.coeHom _).comp (T.ψ.comp (cyc ℚ p))

abbrev sea (E : EC ℚ) (T : Split p) : CRep (Λ p) (GalAbs ℚ) :=
  let ρ := E.gear p (breeze T)
  have hρ : Continuous ρ :=
    E.continuous_gear p _ (continuous_algebraMap _ _)
      (Units.continuous_val.comp (T.continuous_ψ.comp (cyc_continuous ℚ p)))
  letI : Module (Λ p) (E.cofShape → T.Ω) := Module.compHom _ T.stem.toRingHom
  haveI : ContinuousConstSMul (Λ p) (E.cofShape → T.Ω) :=
    ⟨fun r => continuous_const_smul (T.stem r)⟩
  .of (W := E.cofShape → T.Ω)
    { toFun := fun g =>
        { toFun := (ρ g).mulVec
          map_add' := mulVec_add (ρ g)
          map_smul' r x := mulVec_smul (ρ g) (T.stem r) x }
      map_one' := LinearMap.ext fun x => show ρ 1 *ᵥ x = x from by rw [map_one, one_mulVec]
      map_mul' g h := LinearMap.ext fun x => show ρ (g * h) *ᵥ x = ρ g *ᵥ ρ h *ᵥ x by
        rw [map_mul, mulVec_mulVec] }
    ((hρ.comp continuous_fst).matrix_mulVec continuous_snd)

include hs in
lemma sea_unram : (sea E T).UnramOutside S := by
  intro q hq g hg
  have ha := hs.ready.quiet q.p hq g hg
  have hb : breeze T g = 1 := by
    simp [breeze, cyc_inertia q (ne_of_mem_of_not_mem hs.mem hq).symm hg]
  let : Module (Λ p) (E.cofShape → T.Ω) := Module.compHom _ T.stem.toRingHom
  exact LinearMap.ext fun x => show E.gear p (breeze T) g *ᵥ x = x by
    rw [EC.gear_apply, hb, one_smul, ha]; simp

def Hull : CRep (Λ p) (GalS ℚ S) :=
  (sea E T).descend (sea_unram hs T)

namespace Hull

def coords : Hull hs T ≃ₜ+ (E.cofShape → T.Ω) :=
  ContinuousAddEquiv.refl _

lemma coords_smul (r : Λ p) (x : Hull hs T) :
    coords hs T (r • x) = T.stem r • coords hs T x := rfl

instance : CompactSpace (Hull hs T) := inferInstanceAs (CompactSpace (E.cofShape → T.Ω))

instance : ContinuousSMul (Λ p) (Hull hs T) :=
  ⟨show Continuous (fun z : Λ p × Hull hs T => T.stem z.1 • coords hs T z.2) from
    (T.continuous_stem.comp continuous_fst).smul
    ((coords hs T).continuous.comp continuous_snd)⟩

section
variable (τ : Branch p)

lemma cuttw (g : GalAbs ℚ) (i j : E.cofShape) :
    T.cut τ (E.gear p (breeze T) g i j) = E.gear p (Patch.wind τ) g i j := by
  simp only [EC.gear_apply, breeze, MonoidHom.comp_apply, Units.coeHom_apply,
    Matrix.smul_apply, map_apply, smul_eq_mul, map_mul, AlgHom.commutes, T.cut_ψ]
  rfl

def peel : Hull hs T ⟶ Crew hs τ where
  hom :=
    { toFun := fun x i => T.cut τ (coords hs T x i)
      map_add' x y := funext fun i => map_add (T.cut τ) (coords hs T x i) (coords hs T y i)
      map_smul' r x := funext fun i =>
        show T.cut τ (T.stem r * coords hs T x i) = r * T.cut τ (coords hs T x i) by
          rw [map_mul, T.cut_stem] }
  comm σ x := by
    obtain ⟨g, rfl⟩ := GalRam.proj_surjective _ _ σ
    funext i
    change T.cut τ (∑ j, E.gear p (breeze T) g i j * coords hs T x j) =
      ∑ j, E.gear p (Patch.wind τ) g i j * T.cut τ (coords hs T x j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, cuttw]
  cont := continuous_pi fun i =>
    (T.continuous_cut τ).comp ((continuous_apply i).comp (coords hs T).continuous)

def hoist : Crew hs τ ⟶ Hull hs T where
  hom :=
    { toFun := fun x => (coords hs T).symm (fun i => T.fold τ (x i))
      map_add' x y := (coords hs T).injective (funext fun i => map_add (T.fold τ) (x i) (y i))
      map_smul' r x := (coords hs T).injective (funext fun i =>
        show T.fold τ (r * x i) = T.stem r * T.fold τ (x i) by
          simpa only [T.cut_stem] using T.fold_mul τ (T.stem r) (x i)) }
  comm σ x := by
    obtain ⟨g, rfl⟩ := GalRam.proj_surjective _ _ σ
    apply (coords hs T).injective
    funext i
    change T.fold τ (∑ j, E.gear p (Patch.wind τ) g i j * x j) =
      ∑ j, E.gear p (breeze T) g i j * T.fold τ (x j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← cuttw T, T.fold_mul]
  cont := (coords hs T).symm.continuous.comp (continuous_pi fun i =>
    (T.continuous_fold τ).comp (continuous_apply i))

lemma right :
    hoist hs T τ ≫ peel hs T τ = (2 : Λ p) • 𝟙 (Crew hs τ) :=
  CRep.hom_ext fun x => funext fun i => T.cut_fold τ (x i)

end

instance : Module.Finite (Λ p) (Hull hs T) := by
  apply Module.Finite.of_injective (LinearMap.pi (fun τ => (peel hs T τ).hom))
  intro x y h
  exact (coords hs T).injective (funext fun i =>
    T.cut_inj fun τ => congrFun (congrFun h τ) i)

def scale : T.Ω →+* End (Hull hs T) where
  toFun c :=
    { hom :=
        { toFun := fun x => (coords hs T).symm (c • coords hs T x)
          map_add' x y := by rw [map_add, smul_add, map_add]
          map_smul' r x := by
            apply (coords hs T).injective
            rw [RingHom.id_apply, coords_smul, coords_smul,
              ContinuousAddEquiv.apply_symm_apply, ContinuousAddEquiv.apply_symm_apply,
              smul_comm] }
      comm σ x := by
        obtain ⟨g, rfl⟩ := GalRam.proj_surjective _ _ σ
        apply (coords hs T).injective
        exact (mulVec_smul (E.gear p (breeze T) g) c (coords hs T x)).symm
      cont := (coords hs T).symm.continuous.comp ((coords hs T).continuous.const_smul c) }
  map_add' c d := CRep.hom_ext fun x => (coords hs T).injective (add_smul c d (coords hs T x))
  map_zero' := CRep.hom_ext fun x => (coords hs T).injective (zero_smul T.Ω (coords hs T x))
  map_one' := CRep.hom_ext fun x => (coords hs T).injective (one_smul T.Ω (coords hs T x))
  map_mul' c d := CRep.hom_ext fun x => (coords hs T).injective (mul_smul c d (coords hs T x))

def turn : ℤ_[p]ˣ →* End (Hull hs T) :=
  (scale hs T).toMonoidHom.comp ((Units.coeHom _).comp T.ψ)

lemma scale_stem_mul (r : Λ p) (c : T.Ω) :
    scale hs T (T.stem r * c) = r • scale hs T c :=
  CRep.hom_ext fun x => (coords hs T).injective (mul_smul (T.stem r) c (coords hs T x))

lemma left (τ : Branch p) :
    peel hs T τ ≫ hoist hs T τ = scale hs T (T.coin τ) :=
  CRep.hom_ext fun x => (coords hs T).injective
    (funext fun i => T.fold_cut τ (coords hs T x i))

/-! ### Absolute winding and Dirac masses -/

def cyclone : GalS ℚ S →ₜ* Λ p :=
  let f := (algebraMap ℤ_[p] (Λ p)).toMonoidHom.comp ((Units.coeHom _).comp (cyc ℚ p))
  have h : Continuous f :=
    (continuous_algebraMap _ _).comp (Units.continuous_val.comp (cyc_continuous ℚ p))
  ⟨QuotientGroup.lift (GalRam.subgroup ℚ S) f (GalRam.subgroup_le
    (isClosed_eq h continuous_const) fun q hq g hg => by
      simp [f, cyc_inertia q (ne_of_mem_of_not_mem hs.mem hq).symm hg]),
    (GalRam.isQuotientMap_proj _ _).continuous_iff.mpr h⟩

def seed (a : ℤ_[p]ˣ) : Lattice E p →+ Hull hs T where
  toFun v := (coords hs T).symm (fun i => v i • (T.ψ a).val)
  map_zero' := (coords hs T).injective (funext fun _ => zero_smul ℤ_[p] (T.ψ a).val)
  map_add' x y := (coords hs T).injective (funext fun i => add_smul (x i) (y i) (T.ψ a).val)

lemma seed_cont : Continuous (fun z : ℤ_[p]ˣ × Lattice E p => seed hs T z.1 z.2) :=
  (coords hs T).symm.continuous.comp (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_snd).smul
      (Units.continuous_val.comp (T.continuous_ψ.comp continuous_fst)))

lemma seed_smul (a : ℤ_[p]ˣ) (r : ℤ_[p]) (v : Lattice E p) :
    seed hs T a (r • v) = algebraMap ℤ_[p] (Λ p) r • seed hs T a v :=
  (coords hs T).injective (funext fun i =>
    show (r * v i) • _ = T.stem _ * (v i • (T.ψ a).val) by
      rw [T.stem.commutes, ← Algebra.smul_def, mul_smul])

lemma turn_seed (a b : ℤ_[p]ˣ) (v : Lattice E p) :
    (turn hs T b).hom (seed hs T a v) = seed hs T (a * b) v :=
  (coords hs T).injective (funext fun i =>
    show (T.ψ b).val * (v i • (T.ψ a).val) = v i • (T.ψ (a * b)).val by
      rw [map_mul, Units.val_mul, mul_smul_comm, mul_comm])

lemma gal_seed (g : GalAbs ℚ) (a : ℤ_[p]ˣ) (v : Lattice E p) :
    (Hull hs T).absGal.ρ g (seed hs T a v) =
      seed hs T (a * cyc ℚ p g) (E.cof.act p g *ᵥ v) := by
  apply (coords hs T).injective
  funext i
  change ∑ j, ((T.ψ (cyc ℚ p g)).val * algebraMap ℤ_[p] T.Ω (E.cof.act p g i j)) *
      (v j • (T.ψ a).val) =
    (∑ j, E.cof.act p g i j * v j) • (T.ψ (a * cyc ℚ p g)).val
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, Units.val_mul]
  ring

/-- Dirac masses detect continuous additive maps. -/
lemma seed_ext {B : Type} [AddCommGroup B] [TopologicalSpace B] [T2Space B]
    (f g : Hull hs T →+ B) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a v, f (seed hs T a v) = g (seed hs T a v)) :
    f = g := by
  let c := (coords hs T).symm
  have hc : f.comp c.toAddMonoidHom = g.comp c.toAddMonoidHom := by
    apply AddMonoidHom.pi_ext
    intro i x
    let S : Submodule ℤ_[p] T.Ω :=
      { carrier := {x | ∀ r : ℤ_[p], f (c (Pi.single i (r • x))) = g (c (Pi.single i (r • x)))}
        zero_mem' := fun _ => by simp
        add_mem' := fun hx hy r => by rw [smul_add, Pi.single_add, map_add, map_add, map_add, hx, hy]
        smul_mem' := fun r x hx r' => by rw [smul_smul, hx] }
    have hψ (a) : (T.ψ a).val ∈ S := by
      intro r
      have : c (Pi.single i (r • (T.ψ a).val)) = seed hs T a (Pi.single i r) :=
        congrArg c (funext fun j => by
          by_cases he : j = i
          · subst j; simp
          · simp [he])
      rw [this, h]
    have cl : IsClosed (S : Set T.Ω) := by
      change IsClosed {x | ∀ r : ℤ_[p], f (c (Pi.single i (r • x))) = g (c (Pi.single i (r • x)))}
      rw [_root_.Set.ofPred_forall]
      refine isClosed_iInter fun r => ?_
      have e := c.continuous.comp ((continuous_single i).comp (continuous_const_smul r))
      exact isClosed_eq (hf.comp e) (hg.comp e)
    change f (c (Pi.single i x)) = g (c (Pi.single i x))
    simpa only [one_smul] using tower_ψ_induction T.toTower S hψ cl x 1
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨z, rfl⟩ := c.surjective y
  exact DFunLike.congr_fun hc z

open scoped BSDSpec.Kato in
lemma rights (m : Mirror (cyclone hs) (Hull hs T)) (y : Hull hs T)
    (h : ∀ x, m.pair x y = 0) : y = 0 := by
  apply (coords hs T).injective
  rw [map_zero]
  funext i
  apply T.separate
  intro n
  rw [Pi.zero_apply, map_zero]
  apply QModZ.eq_zero
  intro f
  let l : Hull hs T →+ BSDSpec.Kato.Layer p n :=
    (T.π n).toLinearMap.toAddMonoidHom.comp
      ((Pi.evalAddMonoidHom _ i).comp (coords hs T).toAddMonoidHom)
  have hl : IsLocallyConstant l := (T.lc_π n).comp_continuous
    ((continuous_apply i).comp (coords hs T).continuous)
  obtain ⟨x, hx⟩ := m.lift (f.comp l) (hl.comp _)
  exact (DFunLike.congr_fun hx y).symm.trans (h x)

/-! ### Mass at a label -/

variable {n : ℕ}

def weight (b : Deck p n) : Hull hs T →+ Lattice E p where
  toFun y i := (T.evalLabel n (coords hs T y i)).coeff b
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma weight_cont (b : Deck p n) :
    Continuous (weight hs T b) :=
  continuous_pi fun i => (T.continuous_evalLabel n b).comp
    ((continuous_apply i).comp (coords hs T).continuous)

lemma weight_seed (a : ℤ_[p]ˣ) (v : Lattice E p) (b : Deck p n) :
    weight hs T b (seed hs T a v) = if BSDSpec.Kato.reduce p n a = b then v else 0 := by
  funext i
  change (T.evalLabel n (v i • (T.ψ a).val)).coeff b = _
  rw [map_smul, T.evalLabel_ψ, MonoidAlgebra.coeff_smul]
  split <;> simp_all

lemma weight_gal (g : GalAbs ℚ) (hg : BSDSpec.Kato.reduce p n (cyc ℚ p g) = 1)
    (b : Deck p n) (y : Hull hs T) :
    weight hs T b ((Hull hs T).absGal.ρ g y) = E.cof.act p g *ᵥ weight hs T b y := by
  let σ := (Hull hs T).absGal
  let ρ := E.cof.act p g
  have eq : (weight hs T b).comp (σ.ρ g).toAddMonoidHom =
      (Matrix.toLin' ρ).toAddMonoidHom.comp (weight hs T b) := by
    apply seed_ext hs T
    · exact (weight_cont hs T b).comp (CRep.continuous_ρ continuous_const continuous_id)
    · exact continuous_const.matrix_mulVec (weight_cont hs T b)
    · intro a v
      change weight hs T b ((Hull hs T).absGal.ρ g _) = ρ *ᵥ weight hs T b _
      rw [gal_seed, weight_seed, weight_seed, map_mul, hg, mul_one]
      split
      · rfl
      · rw [mulVec_zero]
  exact DFunLike.congr_fun eq y

lemma weight_hoist (τ : Branch p) (x : Crew hs τ) (b : Deck p n) (i : E.cofShape) :
    weight hs T b (hoist hs T τ x) i = (T.evalLabel n (T.fold τ (x i))).coeff b := rfl

/-! ### The slot dictionary -/

variable {hs T}
variable (m : Mirror (cyclone hs) (Hull hs T))

lemma imprint (a : ℤ_[p]ˣ) (x : m.D) :
    ∃ y, Recorded ((m.pair x).comp (seed hs T a)) y :=
  Recorded.exists_point ((m.lc x).comp_continuous
    ((seed_cont hs T).comp (continuous_const.prodMk continuous_id)))

def slot (a : ℤ_[p]ˣ) : m.D →+ Pts E where
  toFun x := (imprint m a x).choose
  map_zero' := (imprint m a 0).choose_spec.zero_iff.mp (by rw [map_zero]; rfl)
  map_add' x y := ((imprint m a (x + y)).choose_spec.eq_iff
    ((imprint m a x).choose_spec.add (imprint m a y).choose_spec)).mp (by rw [map_add]; rfl)

lemma imprinted (a : ℤ_[p]ˣ) (x : m.D) :
    Recorded ((m.pair x).comp (seed hs T a)) (slot m a x) :=
  (imprint m a x).choose_spec

lemma slot_gal (g : GalAbs ℚ) (a : ℤ_[p]ˣ) (x : m.D) :
    slot m a (m.D.absGal.ρ g x) = g • slot m (a / cyc ℚ p g) x := by
  apply ((imprinted m a (m.D.absGal.ρ g x)).eq_iff
    ((imprinted m _ x).act g (g := _) ?_)).mp rfl
  intro v
  let b := a / cyc ℚ p g
  have q := m.cyc (GalS.proj ℚ S g) x (seed hs T b v)
  change m.pair _ ((Hull hs T).absGal.ρ g _) = m.pair x (algebraMap ℤ_[p] (Λ p)
    (cyc ℚ p g).val • _) at q
  rw [gal_seed, show b * cyc ℚ p g = a by exact div_mul_cancel _ _, ← seed_smul] at q
  exact q

def spin : ℤ_[p]ˣ →* End m.D := m.flip (turn hs T)

lemma slot_spin (a b : ℤ_[p]ˣ) (x : m.D) :
    slot m a ((spin m b).hom x) = slot m (a * b) x :=
  ((imprinted ..).eq_iff (imprinted ..)).mp (AddMonoidHom.ext fun v =>
    (m.adj (turn hs T b) _ (seed hs T a v)).trans (congrArg (m.pair x) (turn_seed hs T a b v)))

lemma slot_lc (x : m.D) : IsLocallyConstant fun a => slot m a x := by
  have lc : IsLocallyConstant fun a v => m.pair x (seed hs T a v) :=
    lcCurry ((m.lc x).comp_continuous (seed_cont hs T))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [lc.eventually_eq a] with b h
  exact ((imprinted ..).eq_iff (imprinted ..)).mp (AddMonoidHom.ext (congrFun h))

lemma slot_ext {x y : m.D} (h : ∀ a, slot m a x = slot m a y) : x = y := by
  apply m.ext
  exact DFunLike.congr_fun (seed_ext hs T (m.pair x) (m.pair y)
    (m.lc x).continuous (m.lc y).continuous fun a =>
      DFunLike.congr_fun (((imprinted ..).eq_iff (imprinted ..)).mpr (h a)))

lemma absorbs (r : ℕ) (v : Deck p n → Lattice E p) :
    ∃ x : m.D,
      (∀ a, slot m a x = tv E p r (v (BSDSpec.Kato.reduce p n a))) ∧
      ∀ y, m.pair x y = QModZ.padicStep r (∑ b, E.brace (v b) (weight hs T b y)) := by
  obtain ⟨x, hx⟩ := m.lift (∑ b, (chord r (v b)).comp (weight hs T b)) (by
    rw [AddMonoidHom.coe_finsetSum]
    exact Finset.sum_induction _ IsLocallyConstant (fun _ _ x y => x.add y)
      (IsLocallyConstant.const 0) fun b _ => (chord_lc r (v b)).comp_continuous (weight_cont hs T b))
  refine ⟨x, fun a => ?_, fun y => ?_⟩
  · apply ((imprinted ..).eq_iff (Recorded.mk ..)).mp
    refine AddMonoidHom.ext fun w => ?_
    rw [AddMonoidHom.comp_apply, hx, AddMonoidHom.finsetSum_apply,
      Fintype.sum_eq_single (BSDSpec.Kato.reduce p n a)]
    · rw [AddMonoidHom.comp_apply, weight_seed, _root_.ite_eq_left rfl]
    · intro b hb
      rw [AddMonoidHom.comp_apply, weight_seed, _root_.ite_eq_right (Ne.symm hb), map_zero]
  · rw [hx, AddMonoidHom.finsetSum_apply, map_sum]; rfl

lemma reading (r : ℕ) (v : Deck p n → Lattice E p) (x : m.D)
    (h : ∀ a, slot m a x = tv E p r (v (BSDSpec.Kato.reduce p n a))) (y : Hull hs T) :
    m.pair x y = QModZ.padicStep r (∑ b, E.brace (v b) (weight hs T b y)) := by
  obtain ⟨x', h', e⟩ := absorbs m r v
  rw [slot_ext m (fun a => (h a).trans (h' a).symm), e]

open Filter

lemma slot_lift (f : ℤ_[p]ˣ → Pts E) (hf : IsLocallyConstant f) (ht : ∀ a, Tiny p (f a)) :
    ∃ x : m.D, ∀ a, slot m a x = f a := by
  have h := (lcCurry (f := fun a b => f (a * b))
    (hf.comp_continuous continuous_mul)).eventually_eq 1
  rw [Units.isOpenEmbedding_val.isEmbedding.nhds_eq_comap] at h
  obtain ⟨n, -, hn⟩ := ((red_basis _ _).comap Units.val).eventually_iff.mp h
  choose u hu using (show Function.Surjective (BSDSpec.Kato.reduce p n) from surj_ρ _ _)
  have he (a) : f (u (BSDSpec.Kato.reduce p n a)) = f a := by
    have hz : BSDSpec.Kato.reduce p n (u (BSDSpec.Kato.reduce p n a) / a) =
        BSDSpec.Kato.reduce p n 1 := by simp [hu]
    simpa using congrFun (hn (congrArg Units.val hz)) a
  have vanish : ∀ᶠ r in atTop, ∀ b, p.val^r • f (u b) = 0 := by
    rw [eventually_all]
    intro b
    obtain ⟨s, hs⟩ := ht (u b)
    filter_upwards [eventually_ge_atTop s] with r hr
    rw [← Nat.sub_add_cancel hr, pow_add, mul_smul, hs, smul_zero]
  obtain ⟨r, hr⟩ := vanish.exists
  choose v hv using fun b => exists_tv _ (hr b)
  obtain ⟨x, hx, -⟩ := absorbs m r v
  exact ⟨x, fun a => by rw [hx, hv, he]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Hull
