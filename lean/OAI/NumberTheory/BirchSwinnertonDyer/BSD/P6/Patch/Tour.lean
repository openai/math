module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Paths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight

/-! # Tour representations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

open IsLocalRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

variable {p : Primes} {S S' : Finset Tape} {q : Tape}
variable {ρ : RepMat G ι R} {z y : G → ι → M} {v w : ι → M}

def blurM (σ : RepMat Γ ι R) : RepMat G ι R := σ.comp blur

theorem blurM_apply (σ : RepMat Γ ι R) (g : G) : blurM σ g = σ (blur g) := rfl

def twin (p : Primes) [Algebra ℤ_[p.val] R] (ρ : RepMat G ι R) : RepMat G ι R :=
  starM (pushC (algebraMap ℤ_[p.val] R) (cycG p)) ρ

theorem twin_apply (p : Primes) [Algebra ℤ_[p.val] R] (ρ : RepMat G ι R) (g : G) :
    twin p ρ g = algebraMap ℤ_[p.val] R (cycG p g) • (ρ g⁻¹).transpose := rfl

@[simp] theorem twin_twin (p : Primes) [Algebra ℤ_[p.val] R] (ρ : RepMat G ι R) :
    twin p (twin p ρ) = ρ := by
  refine MonoidHom.ext fun g => ?_
  rw [twin_apply, twin_apply, Matrix.transpose_smul, Matrix.transpose_transpose, inv_inv,
    smul_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_smul]

section Local
variable [IsLocalRing R]

structure Light (ρ : RepMat G ι R) : Prop where
  thin : ∀ i j, Thin R (fun g => ρ g i j)
  residual : ∃ σ : RepMat Γ ι (ResidueField R), IsLocallyConstant σ ∧
    pushM (residue R) ρ = blurM σ

structure Tour (p : Primes) (S : Finset Tape) (ρ : RepMat G ι R) : Prop where
  valid : Valid p S
  light : Light ρ
  quiet : QuietOn S ρ 1

theorem Tour.mono (h : Tour p S ρ) (hS : Valid p S') (e : S ⊆ S') :
    Tour p S' ρ :=
  ⟨hS,h.light,h.quiet.mono e⟩

theorem Light.post (h : Light ρ) (v : ι → M) : Trail ρ (post ρ v) :=
  .post h.thin v

theorem Tour.post (h : Tour p S ρ) (v : ι → M) : Peace S ρ (post ρ v) :=
  ⟨h.light.post v, fun q hq g hg => by
    rw [Patch.post, h.quiet q hq g hg, one_act, sub_self]⟩

theorem Light.push_local (h : Light ρ) {A : Type} [CommRing A] [IsLocalRing A]
    (φ : R →+* A) [IsLocalHom φ] : Light (pushM φ ρ) := by
  refine ⟨fun i j => (h.thin i j).map_ring φ, ?_⟩
  obtain ⟨σ,hσ,e⟩ := h.residual
  refine ⟨pushM (ResidueField.map φ) σ,hσ.comp (ResidueField.map φ).mapMatrix,?_⟩
  change _ = pushM (ResidueField.map φ) (blurM σ)
  rw [← e]
  ext
  simp [pushM_apply]

theorem Tour.push_local (h : Tour p S ρ) {A : Type} [CommRing A] [IsLocalRing A]
    (φ : R →+* A) [IsLocalHom φ] : Tour p S (pushM φ ρ) :=
  ⟨h.valid,h.light.push_local φ, fun q hq g hg => by
    rw [pushM_apply, h.quiet q hq g hg]
    exact φ.mapMatrix.map_one⟩

theorem Light.dual (h : Light ρ) : Light (dualM ρ) := by
  refine ⟨fun i j => (h.thin j i).pre_inv, ?_⟩
  obtain ⟨σ,hσ,e⟩ := h.residual
  refine ⟨dualM σ, (hσ.comp_continuous continuous_inv).comp Matrix.transpose, ?_⟩
  rw [pushM_dualM, e]
  ext g
  simp only [dualM_apply, blurM_apply, map_inv]

theorem Light.twist (h : Light ρ) {χ : G →* R} (ht : Thin R χ)
    (hr : ∃ d : Γ →* ResidueField R, IsLocallyConstant d ∧
      pushC (residue R) χ = d.comp blur) :
    Light (twistM χ ρ) := by
  refine ⟨fun i j => ht.mul (h.thin i j), ?_⟩
  obtain ⟨σ,hσ,e⟩ := h.residual
  obtain ⟨d,hd,ee⟩ := hr
  refine ⟨twistM d σ, (hd.prodMk hσ).comp (fun a => a.1 • a.2), ?_⟩
  rw [pushM_twistM, e, ee]
  rfl

theorem Light.twist_one (h : Light ρ) {χ : G →* R} (ht : Thin R χ)
    (hr : ∀ g, residue R (χ g) = 1) : Light (twistM χ ρ) :=
  h.twist ht ⟨1,.const _,MonoidHom.ext hr⟩

theorem Light.residue_eq_one (h : Light ρ) {g : G} (hg : blur g = 1) :
    pushM (residue R) ρ g = 1 := by
  obtain ⟨_,_,e⟩ := h.residual
  rw [e, blurM_apply, hg, map_one]

theorem Light.smallThin [Finite R] (h : Light ρ) : SmallThin ρ :=
  (SmallThin.pi fun i => SmallThin.pi fun j => (h.thin i j).smallThin).comp Matrix.of

theorem Light.exists_tracks [Finite R] (h : Light ρ) :
    ∃ σ : ℕ → RepMat Γ ι R, Tracks ρ (fun n => σ n) ∧ ∀ n, IsLocallyConstant (σ n) :=
  h.smallThin.exists_hom

theorem Tour.tracks_ready [TopologicalSpace R] [Finite R]
    (h : Tour p S ρ) {σ : ℕ → RepMat Γ ι R} (ht : Tracks ρ (fun n => σ n)) :
    ∀ᶠ n in haze, Ready (slice S n) (σ n) := by
  filter_upwards [ht.smallThin_iff.mp h.light.smallThin, (ht.quietOn_iff ..).mp h.quiet]
    with n h1 h2 using ⟨h1.continuous,h2⟩

end Local

variable [TopologicalSpace R] [Tight R]

theorem Tight.ext_finite (R M : Type) [CommRing R] [TopologicalSpace R] [Tight R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x y : M}
    (h : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (k : M →ₗ[R] N),
      k x = k y) : x = y :=
  sub_eq_zero.mp (Tight.separate R M (fun k => by rw [map_sub,h,sub_self]))

theorem thin_iff_layer [Module.Finite R M] {f : G → M} :
    Thin R f ↔ ∀ n, SmallThin ((Tight.layer R M n).mkQ ∘ f) := by
  constructor
  · intro h n
    have := Tight.finite_layer R M n
    exact h.test _
  intro h
  apply ThinTest.thin
  intro N _ _ _ k
  let := moduleTopology R M
  obtain ⟨n,_,hn⟩ := (Tight.basis_module R M).mem_iff.mp
    ((Tight.ker_open R M k).mem_nhds (LinearMap.ker k).zero_mem)
  exact (h n).comp ((Tight.layer R M n).liftQ k hn)

theorem thin_iff_level {f : G → R} :
    Thin R f ↔ ∀ n : ℕ, SmallThin (Ideal.Quotient.mk (maximalIdeal R ^ n) ∘ f) := by
  rw [thin_iff_layer]
  refine forall_congr' fun n => ?_
  rw [Tight.layer_self]
  rfl

theorem Thin.fine {f : G → M} (h : Thin R f) (x : G) :
    ∀ᶠ y in fine x, f y = f x := by
  obtain ⟨P,hP,w,hw,rfl⟩ := h
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  have hh := eventually_countable_forall.mpr
    (fun n => ((thin_iff_layer.mp hw.thin) n).fine x)
  exact hh.mono fun _ he => congrArg P.subtype (sub_eq_zero.mp
    (Tight.zero_of_mem R P fun n => (Submodule.Quotient.eq _).mp (he n)))

theorem Thin.eq_of_eventuallyEq {f : G → M} (h : Thin R f)
    {x y : G} (e : x =ᶠ[haze] y) : f x = f y :=
  pure_le_fine e (h.fine y)

theorem Trail.fine (h : Trail ρ z) (x : G) : ∀ᶠ y in fine x, z y = z x :=
  (Thin.pi h.thin).fine x

theorem Light.fine (h : Light ρ) (x : G) : ∀ᶠ y in fine x, ρ y = ρ x :=
  (Thin.pi fun _ => Thin.pi fun _ => h.thin _ _).fine x

section
variable [Module.Finite R M] [TopologicalSpace M] [IsModuleTopology R M]

/-- Limits of continuous functions are thin. -/
theorem Thin.of_tendsto {f : G → M} {w : ℕ → Γ → M}
    (hw : ∀ᶠ n in haze, Continuous (w n))
    (h : ∀ x, Tendsto (fun n => w n (x n)) haze (𝓝 (f x))) :
    Thin R f := by
  apply ThinTest.thin
  intro N _ _ _ k
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  have := Tight.continuousSMul_finite R N
  have hc := IsModuleTopology.continuous_of_linearMap k
  have ht : Tracks (k ∘ f) (fun n => k ∘ w n) :=
    fun x => (hc.continuousAt.tendsto.comp (h x)).eventually (show ∀ᶠ y in 𝓝 (k (f x)), y = k (f x) from by simp)
  exact ht.smallThin (hw.mono fun _ hn => (IsLocallyConstant.iff_continuous _).mpr (hc.comp hn))

theorem Thin.blur {x : Γ → M} (h : Continuous x) : Thin R (x ∘ blur) :=
  .of_tendsto (w := fun _ => x) (Eventually.of_forall fun _ => h)
    fun _ => h.continuousAt.tendsto.comp (tendsto_blur _)

end

theorem Light.push {A : Type} [CommRing A] [TopologicalSpace A] [Tight A]
    (h : Light ρ) (φ : R →+* A) : Light (pushM φ ρ) :=
  have := Tight.isLocalHom φ
  h.push_local φ

theorem Tour.push {A : Type} [CommRing A] [TopologicalSpace A] [Tight A]
    (h : Tour p S ρ) (φ : R →+* A) : Tour p S (pushM φ ρ) :=
  have := Tight.isLocalHom φ
  h.push_local φ

theorem Light.blurM {σ : RepMat Γ ι R} (h : Continuous σ) : Light (blurM σ) := by
  refine ⟨fun i j => Thin.blur (h.matrix_elem i j), pushM (residue R) σ, ?_,rfl⟩
  let : TopologicalSpace (ResidueField R) := ⊥
  have : DiscreteTopology (ResidueField R) := ⟨rfl⟩
  apply (IsLocallyConstant.iff_continuous _).mpr
  exact continuous_matrix fun i j =>
    (Tight.continuous_finite (residue R)).comp (h.matrix_elem i j)

theorem Ready.tour {σ : RepMat Γ ι R} {s : Finset Primes} (h : Ready s σ)
    (hp : p ∈ s) : Tour p (grid s) (blurM σ) :=
  ⟨.grid hp, .blurM h.continuous, h.quiet.blur⟩

theorem Light.twist_blur (h : Light ρ) {χ : Γ →* R} (hc : Continuous χ) :
    Light (twistM (χ.comp blur) ρ) := by
  refine h.twist (Thin.blur hc) ⟨pushC (residue R) χ, ?_, rfl⟩
  let : TopologicalSpace (ResidueField R) := ⊥
  have : DiscreteTopology (ResidueField R) := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr ((Tight.continuous_finite (residue R)).comp hc)

theorem Light.twin (h : Light ρ) (p : Primes) [Algebra ℤ_[p.val] R] :
    Light (twin p ρ) :=
  h.dual.twist_blur (χ := pushC _ ((Units.coeHom _).comp (cyc ℚ p)))
    ((Tight.continuous (algebraMap _ R)).comp (Units.continuous_val.comp (cyc_continuous ℚ p)))

theorem Tour.twin [Algebra ℤ_[p.val] R] (h : Tour p S ρ) : Tour p S (twin p ρ) :=
  ⟨h.valid,h.light.twin p,fun q hq g hg => by
    rw [twin_apply, h.quiet q hq _ hg.inv, hg.cycG_eq_one (hq.apart h.valid.mem), map_one,
      one_smul, Matrix.transpose_one]⟩

/-- No topology needed on the source (apart from ℤp). -/
theorem padic_into_tight {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime]
    [Algebra ℤ_[p] A] [Algebra ℤ_[p] R] (φ : A →+* R) (a : ℤ_[p]) :
    φ (algebraMap _ _ a) = algebraMap _ _ a := by
  change (φ.comp (algebraMap _ _)) a = _
  refine PadicInt.denseRange_natCast.induction_on a ?_ ?_
  · exact isClosed_eq (Tight.continuous _) (Tight.continuous _)
  · intro n; rw [map_natCast,map_natCast]

theorem pushM_twin {A : Type} [CommRing A] (p : Primes)
    [Algebra ℤ_[p.val] A] [Algebra ℤ_[p.val] R]
    (φ : A →+* R) (σ : RepMat G ι A) :
    pushM φ (twin p σ) = twin p (pushM φ σ) := by
  unfold twin
  rw [pushM_starM]
  exact congrArg (fun χ => starM χ _) (MonoidHom.ext fun _ => padic_into_tight p.val φ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
