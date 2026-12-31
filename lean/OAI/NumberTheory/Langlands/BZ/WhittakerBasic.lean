module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker

/-!
# Elementary API for Whittaker functionals and functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

/-- Whittaker character, unit-valued. -/
def whChar (n : ℕ) (ψ : AddCharacter K) : MGL.unip n K →ₜ* ℂˣ where
  __ := MonoidHom.toHomUnits ψ.whit
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr ψ.continuous_whit

lemma whChar_apply (ψ : AddCharacter K) (u : MGL.unip n K) :
    (whChar n ψ u : ℂ) = ψ.whit u := rfl

variable {π σ τ : SmRep (MGL n K)} {ψ : AddCharacter K}

lemma mem_wh' (L : π →ₗ[ℂ] ℂ) :
    L ∈ wh ψ π ↔ ∀ (u : MGL.unip n K) (v : π), L (π.ρ u v) = ψ.whit u * L v :=
  ⟨fun h u => h _ u.property, fun h u hu => h ⟨u, hu⟩⟩

variable (ψ) in
/-- Pull back a Whittaker functional. -/
def whPull (f : π.Hom σ) : wh ψ σ →ₗ[ℂ] wh ψ π where
  toFun L :=
    ⟨L.val.comp f.toLinearMap, fun u hu v => by
      change L.val (f _) = _ * L.val (f v)
      rw [f.comm]
      exact L.property u hu _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma whPull_apply (f : π.Hom σ) (L : wh ψ σ) (v : π) :
    (whPull ψ f L).val v = L.val (f v) := rfl

lemma whFn_pull (f : π.Hom σ) (L : wh ψ σ) (v : π) :
    whFn (whPull ψ f L) v = whFn L (f v) := by
  funext g
  rw [whFn_apply, whPull_apply, f.comm]
  rfl

lemma whPull_injective (f : π.Hom σ) (hf : Function.Surjective f) :
    Function.Injective (whPull ψ f) := by
  intro L M h
  apply Subtype.ext
  ext v
  obtain ⟨v, rfl⟩ := hf v
  rw [← whPull_apply, ← whPull_apply, h]

variable (ψ) in
/-- Isomorphism by pullback. -/
def whPullIso (e : π.Iso σ) : wh ψ σ ≃ₗ[ℂ] wh ψ π where
  __ := whPull ψ e.toHom
  invFun := whPull ψ e.symm.toHom
  left_inv L := by
    apply Subtype.ext
    ext v
    change L.val (e (e.symm v)) = _
    rw [e.apply_symm_apply]
  right_inv L := by
    apply Subtype.ext
    ext v
    change L.val (e.symm (e v)) = _
    rw [e.symm_apply_apply]

lemma whFn_one (L : wh ψ π) (v : π) :
    whFn L v 1 = L.val v := by rw [whFn_apply, π.ρ_one]

lemma whFn_right (L : wh ψ π) (v : π) (g h : MGL n K) :
    whFn L v (g * h) = whFn L (π.ρ h v) g := by
  rw [whFn_apply, whFn_apply, π.ρ_mul]

lemma whFn_injective (hπ : π.Irred) {L : wh ψ π} (hL : L ≠ 0) :
    Function.Injective (whFn L) := by
  let S : π.Sub :=
    { toSubmodule := LinearMap.ker (whFn L)
      stable := by
        intro g v hv
        rw [LinearMap.mem_ker] at *
        funext h
        rw [← whFn_right, hv]
        rfl }
  rcases hπ.eq_bot_or_eq_top S with h | h
  · exact LinearMap.ker_eq_bot.mp (congrArg SmRep.Sub.toSubmodule h)
  · exfalso
    apply hL
    apply Subtype.ext
    ext v
    have hv : v ∈ S := by rw [h]; exact SmRep.Sub.mem_top _
    have hz : whFn L v = 0 := hv
    rw [← whFn_one, hz]
    rfl

variable {W : MGL n K → ℂ}

/-- Induction from individual Whittaker functions. -/
lemma Whittaker_induction {motive : (MGL n K → ℂ) → Prop}
    (gen : ∀ (L : wh ψ π) (v : π), motive (whFn L v))
    (zero : motive 0) (add : ∀ {A B}, motive A → motive B → motive (A + B))
    (smul : ∀ (c : ℂ) {A}, motive A → motive (c • A))
    (h : W ∈ Whittaker ψ π) : motive W := by
  induction h using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨L, hL, v, rfl⟩ := hw
    exact gen ⟨L, hL⟩ v
  | zero => exact zero
  | add _ _ _ _ ha hb => exact add ha hb
  | smul _ _ _ ha => exact smul _ ha

lemma Whittaker_isWhittaker (h : W ∈ Whittaker ψ π) : ψ.IsWhittaker W := by
  refine Whittaker_induction ?_ .zero (fun h h' => h.add h') (fun c _ h => h.smul c) h
  intro L v u g
  rw [whFn_right]
  exact L.property _ u.property _

lemma Whittaker_right (h : W ∈ Whittaker ψ π) (g : MGL n K) :
    (fun x => W (x * g)) ∈ Whittaker ψ π := by
  refine Whittaker_induction (motive := fun W => (fun x => W (x * g)) ∈ _) ?_
    (Whittaker ψ π).zero_mem ((Whittaker ψ π).add_mem)
    (fun c _ h => (Whittaker ψ π).smul_mem c h) h
  intro L v
  simp_rw [whFn_right]
  exact whFn_mem _ _

lemma Whittaker_smooth (h : W ∈ Whittaker ψ π) :
    ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, W (g * k) = W g := by
  refine Whittaker_induction (motive := fun W =>
    ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, W (g * k) = W g)
    ?_ (Eventually.of_forall fun _ _ => rfl) ?_ ?_ h
  · intro L v
    exact (π.smooth v).mono (fun k hk g => by rw [whFn_right, hk])
  · intro A B ha hb
    filter_upwards [ha, hb] with k h₁ h₂ g
    exact congrArg₂ (· + ·) (h₁ g) (h₂ g)
  · intro c A ha
    exact ha.mono (fun k hk g => congrArg (c • ·) (hk g))

lemma Whittaker_locallyConstant (h : W ∈ Whittaker ψ π) : IsLocallyConstant W := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ht : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have hc : Continuous (fun x => g⁻¹ * x) := by fun_prop
    simpa using hc.tendsto g
  exact (ht.eventually (Whittaker_smooth h)).mono fun x hx => by simpa using hx g

lemma Whittaker_le_of_whPull_surjective (f : π.Hom σ)
    (hf : Function.Surjective (whPull ψ f)) : Whittaker ψ π ≤ Whittaker ψ σ := by
  refine fun _ h => Whittaker_induction (motive := fun W => W ∈ Whittaker ψ σ) ?_
    (Whittaker ψ σ).zero_mem (Whittaker ψ σ).add_mem
    (fun c _ h => (Whittaker ψ σ).smul_mem c h) h
  intro L v
  obtain ⟨M, rfl⟩ := hf L
  rw [whFn_pull]
  exact whFn_mem _ _

lemma Whittaker_le_of_surjective (f : π.Hom σ) (hf : Function.Surjective f) :
    Whittaker ψ σ ≤ Whittaker ψ π := by
  refine fun _ h => Whittaker_induction (motive := fun W => W ∈ Whittaker ψ π) ?_
    (Whittaker ψ π).zero_mem (Whittaker ψ π).add_mem
    (fun c _ h => (Whittaker ψ π).smul_mem c h) h
  intro L v
  obtain ⟨v, rfl⟩ := hf v
  rw [← whFn_pull]
  exact whFn_mem _ _

lemma Whittaker_congr (h : π.IsIso σ) : Whittaker ψ π = Whittaker ψ σ := by
  obtain ⟨e⟩ := h
  exact le_antisymm (Whittaker_le_of_surjective e.symm.toHom e.symm.surjective)
    (Whittaker_le_of_surjective e.toHom e.surjective)

lemma Whittaker_eq_bot_iff :
    Whittaker ψ π = ⊥ ↔ wh ψ π = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro l hl
    rw [Submodule.mem_bot]
    ext v
    let L : wh ψ π := ⟨l, hl⟩
    have hv := whFn_mem L v
    rw [h, Submodule.mem_bot] at hv
    change L.val v = _
    rw [← whFn_one, hv]
    rfl
  · intro h
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, hl, v, rfl⟩
    rw [h, Submodule.mem_bot] at hl
    subst l
    exact (⊥ : Submodule ℂ (MGL n K → ℂ)).zero_mem

lemma wh_ne_bot_iff_of_iso (h : π.IsIso σ) :
    wh ψ π ≠ ⊥ ↔ wh ψ σ ≠ ⊥ := by
  simp only [Ne, ← Whittaker_eq_bot_iff, Whittaker_congr h]

lemma wh_ne_bot_iff_exists : wh ψ π ≠ ⊥ ↔ ∃ L : wh ψ π, L ≠ 0 := by
  constructor
  · intro h
    obtain ⟨l, hl, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨⟨l, hl⟩, fun h => hn (congrArg Subtype.val h)⟩
  · rintro ⟨⟨l, hl⟩, hn⟩ h
    apply hn
    apply Subtype.ext
    exact Submodule.mem_bot ℂ |>.mp ((le_of_eq h) hl)

lemma whFn_smul (L : wh ψ π) (v : π) (c : ℂ) :
    whFn (c • L) v = c • whFn L v := rfl

lemma whFn_range (L : wh ψ π) (hL : ∀ M : wh ψ π, ∃ c : ℂ, M = c • L) :
    LinearMap.range (whFn L) = Whittaker ψ π := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact whFn_mem _ _
  · rw [Whittaker, Submodule.span_le]
    rintro _ ⟨m, hm, v, rfl⟩
    obtain ⟨c, hc⟩ := hL ⟨m, hm⟩
    refine ⟨c • v, ?_⟩
    rw [map_smul, ← whFn_smul, ← hc]
    rfl

end OAI.NumberTheory.Langlands.BZ
