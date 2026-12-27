module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Ab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI

/-!
# Applying the transmission argument to the Galois pairs

Pole-order theory gives multiplicity comparison over pure pairs.
Combine with rank-one companions. This implies:

* agreement on abelian parts, and rationality by comparing with a conjugate;
* transmission via test pairs.

We conclude using weight separation (to produce pure pairs) and
`shrink` (to pass to connected groups).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open BSD Filter Topology
open Abelian Function
open scoped RepNotation

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {ℓ' : Nat.Primes} [Algebra ℚ_[ℓ'] ℂ]
variable {E : IntermediateField ℚ ℂ} {V W : Rho (Galois K)} {w : ℕ}
variable {θ : Galois K →* ℂ}

namespace Duo

lemma hom (h : Duo ℓ ℓ' E w V W) {F : IntermediateField ℚ ℂ} {X Y : Rho (Galois K)}
    (k : Duo ℓ ℓ' F w X Y) : X.homDim V = Y.homDim W := by
  rw [k.ss.iso_ss.homDim_eq h.ss.iso_ss, k.ss'.iso_ss.homDim_eq h.ss'.iso_ss]
  exact k.pure.homDim_eq h.pure k.pure' h.pure' k.agree h.agree

lemma step (h : Duo ℓ ℓ' E w V W) (hl : (Rho.line θ).homDim V ≠ 0) :
    ∃ (ψ : Galois K →* ℂ) (F : IntermediateField ℚ ℂ), E ≤ F ∧
      Duo ℓ ℓ' F w (.line θ) (.line ψ) ∧ Link ℓ ℓ' (.line θ) (.line ψ) ∧
      (Rho.line ψ).homDim W ≠ 0 := by
  obtain ⟨ψ, F, le, d, lk⟩ := track h.pure h.ss hl ℓ'
  exact ⟨ψ, F, le, d, lk, by rwa [← h.hom d]⟩

/-- Agreement including *all* unramified places on the abelian parts, away from both ℓ. -/
lemma link_ab (h : Duo ℓ ℓ' E w V W) : Link ℓ ℓ' (ab V) (ab W) := by
  induction hn : V.dim using Nat.strong_induction_on generalizing E V W with
  | h n ih =>
    by_cases l : ∃ θ, (Rho.line θ).homDim V ≠ 0
    · obtain ⟨θ, hl⟩ := l
      obtain ⟨ψ, F, le, d, lk, hl'⟩ := h.step hl
      obtain ⟨A, e⟩ := h.ss.split_irred (Rho.irred_line θ) hl
      obtain ⟨B, e'⟩ := h.ss'.split_irred (Rho.irred_line ψ) hl'
      have := d.pure.finite
      have lt : A.dim < n := by rw [← hn, e.dim_eq, Rho.dim_prod, Rho.dim_line]; omega
      have more := ih _ lt ((h.mono le).right e e' d) rfl
      exact Link.match_top.mpr (((Link.match_top.mp lk).iso (ab_line θ) (ab_line ψ)).ab_sum
        (Link.match_top.mp more) e e')
    · apply Link.zero
      · exact not_ne_iff.mp (fun h' => l (line_of_ab_ne h.ss h'))
      · by_contra hx
        obtain ⟨θ, hθ⟩ := line_of_ab_ne h.ss' hx
        obtain ⟨ψ, _, _, _, _, hψ⟩ := h.swap.step hθ
        exact l ⟨ψ, hψ⟩

end Duo

private abbrev alg (σ : ℂ ≃+* ℂ) : Algebra ℚ_[ℓ] ℂ :=
  (σ.toRingHom.comp (algebraMap ℚ_[ℓ] ℂ)).toAlgebra

private lemma weak_conjugate {X : Type} [TopologicalSpace X] {c : X → ℂ}
    (h : Weak ℓ c) (σ : ℂ ≃+* ℂ) :
    @Weak ℓ (alg σ) X _
      (fun x => σ (c x)) := by
  intro f
  let f' : ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    { toFun := fun z => f (σ z)
      map_add' := fun _ _ => by rw [map_add, map_add]
      map_smul' := fun a z => by
        rw [Algebra.smul_def, map_mul]
        let : Algebra ℚ_[ℓ] ℂ := (alg σ)
        exact f.map_smul a (σ z) }
  exact h f'

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

lemma rational_ab (h : IsPure (standard K) ℓ E w V) (hs : V.Semisimple) (v : FPlace K) (a : v.p ≠ ℓ)
    (hu : v.inertia ≤ (ab V).ρ.ker) :
    Rational E ((ab V).roots v.arithFrob) := by
  refine moments_iff.mpr (fun σ hσ => ?_)
  have ag : AgreeRoots (standard K) V (V.transform σ) := by
    filter_upwards [h.pureAt] with v hv
    rw [Rho.roots_transform]
    exact (moments_iff.mp hv.moment σ hσ).symm
  have pure' : @IsPure K _ _ (standard K) ℓ (alg σ) E w (V.transform σ) := by
    have hw := weak_conjugate h.weak σ
    have hc : (V.transform σ).char = (fun g => σ (V.char g)) :=
      funext (V.char_transform σ)
    refine @IsPure.mk K _ _ _ ℓ (alg σ) _ _ _
      h.finite (hc.symm ▸ hw) (h.unram.mono (fun v hv g hg => ?_)) ?_
    · have he : V.ρ g = 1 := hv hg
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := (V.transformEquiv σ).surjective y
      rw [← Rho.transform_comm, he]
      rfl
    · filter_upwards [h.pureAt, ag] with v hv eq
      rwa [← eq]
  have lk := @Duo.link_ab K _ _ _ ℓ _ ℓ (alg σ) E V (V.transform σ) w
    (@Duo.mk K _ _ _ ℓ ℓ _ (alg σ)
      _ _ _ _ h pure' hs (hs.transform σ) ag)
  obtain ⟨f, hf⟩ := ab_semilinear σ (V.transformEquiv σ) (V.transform_comm σ)
  rw [← Rho.roots_transform, ← ((ab V).iso_transform σ _ f hf).roots_eq]
  exact ((lk v a a).2 hu).symm

lemma Duo.match_ab (h : Duo ℓ ℓ' E w V W) : Match (standard K) ℓ ℓ' E (ab V) (ab W) := by
  intro v a b
  obtain ⟨e, eq⟩ := h.link_ab v a b
  exact ⟨e, fun hu => ⟨eq hu, rational_ab h.pure h.ss v a hu⟩⟩

theorem match_ab (h : Realization (standard K) ℓ E V)
    (k : Realization (standard K) ℓ' E W) (ha : AgreeRoots (standard K) V W) :
    Match (standard K) ℓ ℓ' E (ab V) (ab W) :=
  reduce h k ha (fun V W => Match (standard K) ℓ ℓ' E (ab V) (ab W))
    (fun d => d.match_ab.ab_untwist) (fun e e' a b => Match.ab_sum a b e e')

/-! ## Transmission -/

section
variable {G : Type} [Group G]

private lemma shows_line (V : Rho G) (θ χ : G →* ℂ) :
    HasLine V θ ↔ (Rho.line (θ * χ)).homDim (V.twist χ) ≠ 0 := by
  rw [Rho.line, ← Rho.twist_twist, Rho.homDim_twist_twist]
  rw [Rho.homDim, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff]
  change _ ↔ Nontrivial ((Rho.line θ).ρ →ᵣ V.ρ)
  exact ⟨fun ⟨f, hf⟩ => ⟨f, 0, hf⟩, fun _ => exists_ne _⟩

end

lemma Band.line : MatchLine (G := Galois K) (Band ℓ ℓ') := by
  rintro V W ⟨E, w, m, d⟩ θ h
  obtain ⟨ψ, F, _, l, _, k⟩ := d.step ((shows_line V θ (cyclo K ℓ ^ m)).mp h)
  let ν := ψ * (invMonoidHom.comp (cyclo K ℓ' ^ m))
  have e : ν * (cyclo K ℓ' ^ m) = ψ := by
    unfold ν
    ext x
    exact inv_mul_cancel_right₀ (((Group.isUnit x).map _).ne_zero) _
  refine ⟨ν, ⟨F, w, m, ?_⟩, (shows_line _ ν (cyclo K ℓ' ^ m)).mpr (by rwa [e])⟩
  rwa [Rho.line, Rho.line, Rho.twist_twist, Rho.twist_twist, e]

private lemma invDim_zero {m : ℕ} (h : Duo ℓ ℓ' E w (V.twist (cyclo K ℓ ^ m)) (W.twist (cyclo K ℓ' ^ m)))
    (hw : w ≠ 0 + 2*m) : V.invDim = 0 := by
  by_contra hd
  rw [← Rho.homDim_triv, ← Rho.homDim_twist_twist _ _ (cyclo K ℓ ^ m)] at hd
  obtain ⟨_, e⟩ := h.ss.split_irred (Rho.irred_line _) hd
  obtain ⟨v, a, p⟩ := ((away ℓ).and h.pure.pureAt).exists
  have hm : (v.q : ℂ)^m ∈ (Rho.line (cyclo K ℓ ^ m)).roots v.arithFrob := by
    simp [Rho.roots_line, cyclo_frob v a]
  have hnorm := p.norm _ (Multiset.mem_of_le (prod_roots_le e _) hm) (RingHom.id _)
  change ‖(v.q : ℂ)^m‖ = (v.q : ℝ) ^ ((w : ℝ)/2) at hnorm
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  rw [norm_pow, Complex.norm_natCast, ← Real.rpow_natCast,
    Real.rpow_right_inj (by positivity) (Ne.symm hq.ne)] at hnorm
  exact hw (by exact_mod_cast (show (w : ℝ) = 0 + 2*m by linarith))

lemma Band.invDim (h : Band ℓ ℓ' V W) : V.invDim = W.invDim := by
  obtain ⟨_, w, m, d⟩ := h
  by_cases hw : w = 0 + 2*m
  · subst w
    simpa only [Rho.homDim_twist_twist, Rho.homDim_triv] using d.hom (Duo.triv.twist m)
  · rw [invDim_zero d hw, invDim_zero d.swap hw]

lemma transmission : Transmits (G := Galois K) (Band ℓ ℓ') :=
  ⟨Band.triv, fun h k => Band.tprod h k, Band.dual, Band.wedge, Band.dim, Band.invDim, Band.line,
   fun _ _ h θ hl =>
    let ⟨ψ, d, hl'⟩ := Band.line _ _ (Band.swap h) θ hl
    ⟨ψ, d.swap, hl'⟩⟩

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

lemma restriction_batch (h : Realization (standard K) ℓ E V)
    (k : Realization (standard K) ℓ' E W) (ha : AgreeRoots (standard K) V W)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    Batch (Band ℓ ℓ') (V.restrict i) (W.restrict i) := by
  refine reduce h k ha (fun V W => Batch (Band ℓ ℓ') (V.restrict i) (W.restrict i))
    (fun d => .single (Band.restrict ⟨_, _, _, d⟩ i)) ?_
  intro _ _ _ _ _ _ e e' a b
  exact .split (e.pull (GalAbs.restrict i).toMonoidHom) (e'.pull _) a b

variable {n : Type} [Fintype n] [DecidableEq n]

theorem comparison {ρ ρ' : Galois K →* GL n ℂ}
    (h : Realization (standard K) ℓ E (Rho.ofGL ρ))
    (k : Realization (standard K) ℓ' E (Rho.ofGL ρ'))
    (ha : AgreeRoots (standard K) (Rho.ofGL ρ) (Rho.ofGL ρ')) :
    Nonempty (Comparison (group ρ) (group ρ')) := by
  obtain ⟨H, ho, step⟩ := shrink h.semisimple h.weak k.semisimple k.weak
  obtain ⟨T, _, _, _, i, hi⟩ := extension_for_open H ho
  let := choices T
  exact step (GalAbs.restrict i).toMonoidHom (GalAbs.isOpen_range_restrict i) hi.le _
    transmission (restriction_batch h k ha i)

theorem claim : Claim (standard K) :=
  fun _ _ _ _ _ => ⟨fun _ _ => match_ab, fun _ _ _ _ _ h k ha => groupMatch (comparison h k ha)⟩

theorem result : Goal canonical := by
  intro K _ _
  let := choices K
  exact claim

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
