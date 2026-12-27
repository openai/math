module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Rain

/-! # Reparameterization; lifting arcs after shrinking -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Filter
open scoped Analytic

set_option autoImplicit false
open AlgebraicGeometry Topology Modular.Geo Hodge Function
variable {p : Nat.Primes}

local notation "C" => Cp p
local notation "D" => Disk p
local notation "ι" => algebraMap C D

abbrev Shift (p : Nat.Primes) := Disk p →ₐ[Cp p] Disk p

def Holds (σ : Shift p) := pearl 0 (σ Disk.X) = 0

def rate (σ : Shift p) : C := Disk.coeff 1 (σ Disk.X)

lemma hom_pearl (ψ : D →ₐ[C] C) (a : C) (ha : ‖a‖ < 1) (h : ψ Disk.X = a) :
    ψ = pearl a := by
  ext g
  obtain ⟨f,hf⟩ := Disk.linear_division a ha g
  simpa [Disk.linear,h,pearl,ha,sub_eq_zero] using congrArg ψ hf

lemma Holds.eval {σ : Shift p} (h : Holds σ) (g : D) : pearl 0 (σ g) = pearl 0 g :=
  DFunLike.congr_fun (hom_pearl ((pearl 0).comp σ) 0 (by simp) h) g

lemma exists_tail (g : D) : ∃ f : D, g = Disk.X * f + ι (pearl 0 g) := by
  obtain ⟨f,h⟩ := Disk.linear_division 0 (by simp) g
  exact ⟨f, by simpa [sub_eq_iff_eq_add,Disk.linear,pearl] using h⟩

lemma coeff₁_mul (x y : D) : Disk.coeff 1 (x * y) =
    pearl 0 x * Disk.coeff 1 y + Disk.coeff 1 x * pearl 0 y := by
  simp [Disk.coeff_mul,show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} from by decide]

lemma Holds.coeff₁ {σ : Shift p} (h : Holds σ) (g : D) :
    Disk.coeff 1 (σ g) = rate σ * Disk.coeff 1 g := by
  obtain ⟨f,e⟩ := exists_tail g
  rw [e,map_add,map_mul,σ.commutes,map_add,coeff₁_mul,h,h.eval]
  simp [rate,coeff₁_mul,Disk.coeff_X,Disk.coeff_algebraMap]

lemma exists_shift (g : D) (hg : ‖g‖ < 1) :
    ∃ σ : Shift p, σ Disk.X = g ∧ ∀ f, ‖σ f‖ ≤ ‖f‖ := by
  have h : DiskPos.ofDisk g hg.le ∈ IsLocalRing.maximalIdeal _ := by
    rw [← DiskPos.center_zero,DiskPos.center_eq,redHom_zero]
    change ‖(DiskPos.coeff 0 (DiskPos.ofDisk g hg.le)).val‖ < 1
    rw [← DiskPos.coeff_toDisk,DiskPos.ofDisk_spec]
    exact (Disk.norm_coeff_le ..).trans_lt hg
  exact ⟨Disk.subst ⟨_,h⟩, by simp, Disk.norm_subst_le _⟩

lemma scale_ex : ∀ᶠ a : C in 𝓝 0, ∃ σ : Shift p, σ Disk.X = a • Disk.X ∧ ∀ f, ‖σ f‖ ≤ ‖f‖ :=
  tiny.mono fun a ha => exists_shift _ (by simpa [norm_smul] using ha)

def Wanes (σ : Shift p) (a : C) : Prop := σ Disk.X = a • Disk.X

lemma Wanes.holds {σ : Shift p} {a : C} (h : Wanes σ a) : Holds σ := by
  rw [Holds,h,map_smul,pearl_X _ (by simp),smul_zero]

lemma Wanes.rate_eq {σ : Shift p} {a : C} (h : Wanes σ a) : rate σ = a := by
  rw [rate,h,map_smul, Disk.coeff_X]; simp

lemma Wanes.pearl_eq {σ : Shift p} {a : C} (h : Wanes σ a) :
    ∀ᶠ t in 𝓝 0, (pearl t).comp σ = pearl (a * t) := by
  filter_upwards [tiny,(wane a).eventually tiny] with t ht ha
  apply hom_pearl _ _ ha
  rw [AlgHom.comp_apply,h,map_smul,pearl_X t ht,smul_eq_mul]

lemma wane_shift (g : D) (hg : pearl 0 g = 0) :
    ∃ σ τ : Shift p, Holds σ ∧ rate σ ≠ 0 ∧ Holds τ ∧ τ Disk.X = σ g := by
  obtain ⟨f,hf⟩ := exists_tail g
  have h : ∀ᶠ a : C in 𝓝 0, ‖a‖ * ‖f‖ < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨a,ne,ha,σ,hσ,le⟩ :=
    ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and ((h.and scale_ex).filter_mono nhdsWithin_le_nhds)).exists
  change Wanes σ a at hσ
  obtain ⟨τ,hτ,-⟩ := exists_shift (σ g) (by
    rw [hf,hg,map_zero,add_zero,map_mul,hσ,norm_mul,norm_smul,Disk.norm_X,mul_one]
    exact (mul_le_mul_of_nonneg_left (le f) (norm_nonneg _)).trans_lt ha)
  exact ⟨σ,τ,hσ.holds,hσ.rate_eq.trans_ne ne,by rw [Holds,hτ,hσ.holds.eval,hg],hτ⟩

variable {R : Type} [CommRing R] {X Y : Sch R} {i : R →+* Cp p}

lemma shift_over (σ : Shift p) (i : R →+* C) :
    σ.toRingHom.comp (nozzle i) = nozzle i :=
  RingHom.ext fun _ => σ.commutes _

def shift (γ : X.pt (nozzle i)) (σ : Shift p) : X.pt (nozzle i) :=
  X.map _ (shift_over σ i) γ

lemma shift_app (f : X ⟶ Y) (γ : X.pt (nozzle i)) (σ : Shift p) :
    shift (f.app _ γ) σ = f.app _ (shift γ σ) :=
  (f.naturality _ (shift_over σ i) γ).symm

lemma Holds.zero {σ : Shift p} (h : Holds σ) (γ : X.pt (nozzle i)) :
    bead (shift γ σ) 0 = bead γ 0 :=
  X.map_map_eq (RingHom.ext h.eval) γ

lemma Wanes.bead_eq {σ : Shift p} {a : C} (h : Wanes σ a) (γ : X.pt (nozzle i)) :
    bead (shift γ σ) =ᶠ[𝓝 0] bead γ ∘ (a * ·) :=
  h.pearl_eq.mono fun _ e => X.map_map_eq (congrArg AlgHom.toRingHom e) γ

variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]

lemma exists_shift_lift [IsSeparated Y.scheme.hom]
    (f : X ⟶ Y) (x : X.pt i) (bij : Bijective (f.tangent x))
    (γ : Y.pt (nozzle i)) (hx : f.app i x = bead γ 0) :
    ∀ᶠ a in 𝓝 0, ∀ σ, Wanes σ a → ∃ δ, bead δ 0 = x ∧ f.app _ δ = shift γ σ := by
  obtain ⟨V,hV,het⟩ := (f.bijective_tangent_iff x).mp bij
  obtain ⟨z,hz,he,hy⟩ := (V.ι ≫ f).exists_analytic_lift (bead_analytic γ) ⟨x,hV⟩ hx
  filter_upwards [exists_bead (hz.app V.ι)] with a ha σ hσ
  obtain ⟨δ,hδ⟩ := ha
  refine ⟨δ, hδ.self_of_nhds.trans ?_, bead_ext ?_⟩
  · change V.ι.app _ (z (a * 0)) = x
    rw [mul_zero,he]; rfl
  · filter_upwards [hδ,hσ.bead_eq γ,(wane a).eventually hy] with t ht h e
    rw [bead_app,ht,h]; exact e

lemma bead_lift_inj [IsSeparated X.scheme.hom]
    (f : X ⟶ Y) (x : X.pt i) (bij : Bijective (f.tangent x))
    {γ δ : X.pt (nozzle i)} (hγ : bead γ 0 = x) (hδ : bead δ 0 = x)
    (h : f.app _ γ = f.app _ δ) : γ = δ := by
  obtain ⟨V,hV,het⟩ := (f.bijective_tangent_iff x).mp bij
  obtain ⟨s,o,hx,inj⟩ := ((V.ι ≫ f).isLocalHomeomorph_app _).isLocallyInjective ⟨x,hV⟩
  have n : V.ι.app i '' s ∈ 𝓝 x :=
    ((V.ι.isOpenEmbedding_app _).isOpenMap _ o).mem_nhds ⟨_,hx,rfl⟩
  apply bead_ext
  filter_upwards [(bead_analytic γ).continuousAt.eventually (hγ.symm ▸ n),
    (bead_analytic δ).continuousAt.eventually (hδ.symm ▸ n)] with t ht ht'
  obtain ⟨a,ha,ea⟩ := ht
  obtain ⟨b,hb,eb⟩ := ht'
  rw [← ea, ← eb]
  apply congrArg _ (inj ha hb _)
  change f.app i _ = f.app i _
  rw [ea,eb,← bead_app,← bead_app,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
