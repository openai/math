module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.FullJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System.Cyclic

/-!
# Fertile seeds

Use the auxiliary Hodge vector and top column jets to obtain
generation of a seed and generation for staggered pairs.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Ad.Door VHS Common.TruncPath Matrix Filter Topology
open scoped Kronecker

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A rational Hodge column fixed by the open auxiliary Gal action. -/
@[expose] def Bud (s : Seed L t a ι) : Prop :=
  ∃ v : ι → ℚ, v ≠ 0 ∧
    (fun i ↦ (v i : ℂ)) ∈ s.F ⟨_, a⟩ 0 ∧
    ∀ᶠ g in 𝓝 1, extendMat ℚ_[2] (s.auxGal g) *ᵥ
      (fun i ↦ (v i : ℚ_[2])) = (fun i ↦ (v i : ℚ_[2]))

/-- Criterion for generation stable in staggered pairs. Along one
common probe the top line carries a jet-full column. -/
structure Fertile (s : Seed L t a ι) (u : ℂ → Univ t.base) (m N : ℕ) : Prop where
  bud : Bud s
  top : ∃ p : ℤ,
    (∀ x, ∃ v, s.F x p = ℂ ∙ v) ∧
    (∀ x, ∀ q > p, s.F x q = ⊥) ∧
    ∃ f : ℂ → (ι → ℂ), (∀ᶠ z in 𝓝[≠] 0, f z ∈ s.F (u z) p) ∧ FullJet m N f

namespace Bud

variable {s : Seed L t a ι}

theorem generates (h : Bud s) {p : ℤ}
    (hline : ∀ x, ∃ v, s.F x p = ℂ ∙ v)
    (hspan : (⨆ x, s.F x p) = ⊤) : s.Generates := by
  obtain ⟨v, hv, hF, hgal⟩ := h
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose x hx using hb
  let c : ℚ := (b : ℤ)
  have hc : c ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  let y := c • v
  have hy : y ≠ 0 := smul_ne_zero hc hv
  have hyx (i) : (x i : ℚ) = y i := by
    simpa [y, c] using hx i
  have hyF : (fun i ↦ (y i : ℂ)) ∈ s.F ⟨_, a⟩ 0 := by
    simpa [y, Pi.smul_def] using Submodule.smul_mem _ (c : ℂ) hF
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa [←hyx] using hyF
  · filter_upwards [hgal] with g hg
    let f := algebraMap ℤ_[2] ℚ_[2]
    have e : f ∘ (fun i ↦ (x i : ℤ_[2])) = (c : ℚ_[2]) • (fun i ↦ (v i : ℚ_[2])) := by
      ext i
      rw [Function.comp_apply, map_intCast]
      simpa [y] using congrArg (fun u : ℚ ↦ (u : ℚ_[2])) (hyx i)
    funext i
    have hh : extendMat ℚ_[2] (s.auxGal g) *ᵥ (f ∘ (fun i ↦ (x i : ℤ_[2]))) =
        f ∘ (fun i ↦ (x i : ℤ_[2])) := by rw [e, mulVec_smul, hg]
    have hf : Function.Injective f := Subtype.val_injective
    exact hf ((f.map_mulVec (s.auxGal g) (fun i ↦ (x i : ℤ_[2])) i).trans (congrFun hh i))
  · have hl (z) : Module.finrank ℂ (s.F z p) ≤ 1 := by
      obtain ⟨u, he⟩ := hline z
      rw [he]
      simpa using finrank_span_le_card (R := ℂ) {u}
    have he : (fun γ i ↦ ((s.M γ *ᵥ x) i : ℚ)) =
        fun γ ↦ extendMat ℚ (s.M γ) *ᵥ y := by
      funext γ i
      have e : (Int.castRingHom ℚ) ∘ x = y := funext hyx
      exact ((Int.castRingHom ℚ).map_mulVec (s.M γ) x i).trans (by rw [e]; rfl)
    rw [he]
    exact s.toSystem.cyclic L.minus.finite_compl p hl hspan y hy ⟨_, a⟩ hyF

theorem tensor (h : Bud s) {r : Seed L t a κ} (k : Bud r) : Bud (s.tensor r) := by
  obtain ⟨v, hv, hF, hgal⟩ := h
  obtain ⟨w, hw, kF, kgal⟩ := k
  have cast (K : Type) [Field K] [CharZero K] :
      (fun i ↦ (kronVec v w i : K)) =
        kronVec (fun i ↦ (v i : K)) (fun i ↦ (w i : K)) := by
    ext
    simp [kronVec_apply]
  refine ⟨kronVec v w, kronVec_ne_zero hv hw, ?_, ?_⟩
  · rw [Seed.tensor_F, cast]
    simpa only [add_zero] using tensorFil_mem hF kF
  · filter_upwards [hgal, kgal] with g hg kg
    rw [Seed.tensor_auxGal, extendMat_kronecker, cast, mulVec_kronVec, hg, kg]

end Bud

namespace Fertile

variable {s : Seed L t a ι} {r : Seed L t a κ} {u : ℂ → Univ t.base} {m N m' N' : ℕ}

theorem generates (h : Fertile s u m N) : s.Generates := by
  obtain ⟨p, hl, _, f, he, hjet⟩ := h.top
  exact h.bud.generates hl (hjet.eq_top _ (he.mono fun z hz ↦ le_iSup
    (fun x ↦ s.F x p) (u z) hz))

theorem pair (h : Fertile s u m N) (k : Fertile r u m' N')
    (hstag : N ≤ m' ∨ N' ≤ m) : Fertile (s.tensor r) u 1 (N+N') := by
  obtain ⟨p, hl, hb, f, he, hjet⟩ := h.top
  obtain ⟨q, kl, kb, g, ke, kjet⟩ := k.top
  refine ⟨h.bud.tensor k.bud,p+q,?_,?_,fun z ↦ kronVec (f z) (g z),?_,?_⟩
  · intro x
    rw [Seed.tensor_F]
    obtain ⟨_, hxl⟩ := hl x
    obtain ⟨_, kxl⟩ := kl x
    exact ⟨_, tensorFil_span (hb x) (kb x) hxl kxl⟩
  · intro x d hd
    rw [Seed.tensor_F]
    refine eq_bot_iff.mpr (tensorFil_le ?_)
    intro i j hij y hy z hz
    rcases show p < i ∨ q < j by omega with hlt | hlt
    · simp only [hb x i hlt, Submodule.mem_bot] at hy
      simp [hy]
    · simp only [kb x j hlt, Submodule.mem_bot] at hz
      simp [hz]
  · filter_upwards [he, ke] with z hz kz
    rw [Seed.tensor_F]
    exact tensorFil_mem hz kz
  · intro ℓ hℓ
    let B := kronVec.compr₂ ℓ
    have hB : B ≠ 0 := fun h0 ↦ hℓ (LinearMap.ker_eq_top.mp (top_of_kronVec fun x y ↦
      LinearMap.congr_fun (LinearMap.congr_fun h0 x) y))
    rcases hstag with hle | hle
    · obtain ⟨j,hj,h⟩ := hjet.kron kjet hle B hB
      exact ⟨j,hj,one_dvd _,h⟩
    · have hflip : B.flip ≠ 0 :=
        fun e ↦ hB (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
          LinearMap.congr_fun (LinearMap.congr_fun e y) x)
      obtain ⟨j,hj,h⟩ := kjet.kron hjet hle B.flip hflip
      exact ⟨j,by omega,one_dvd _,h⟩

end Fertile

section Stagger

variable {J : Type}

private theorem stagger_fin (P : J → ℕ → ℕ → Prop)
    (h : ∀ j m, 0 < m → ∃ N, P j m N) (s : Finset J) :
    ∃ m N : J → ℕ, (∀ j ∈ s, P j (m j) (N j)) ∧
      ∀ j ∈ s, ∀ k ∈ s, j ≠ k → N j ≤ m k ∨ N k ≤ m j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨m, N, hP, hstag⟩ := ih
    obtain ⟨n, hn⟩ := h j (s.sup N + 1) (Nat.succ_pos _)
    refine ⟨fun i ↦ if i = j then s.sup N + 1 else m i,
      fun i ↦ if i = j then n else N i, ?_, ?_⟩
    · intro i hi
      by_cases e : i = j
      · simpa [e] using hn
      · simpa [e] using hP i ((Finset.mem_insert.mp hi).resolve_left e)
    · intro i hi k hk hik
      by_cases e : i = j
      · subst i
        right
        simpa [Ne.symm hik] using Nat.le_succ_of_le (Finset.le_sup (f := N)
          ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hik)))
      have hi' := (Finset.mem_insert.mp hi).resolve_left e
      by_cases g : k = j
      · subst k
        left
        simpa [e] using Nat.le_succ_of_le (Finset.le_sup (f := N) hi')
      simpa [e, g] using hstag i hi' k ((Finset.mem_insert.mp hk).resolve_left g) hik

/-- For finitely many requests with flexible jet orders, pick
parameters enabling pairwise compatibility. -/
theorem stagger [Finite J] (P : J → ℕ → ℕ → Prop)
    (h : ∀ j m, 0 < m → ∃ N, P j m N) :
    ∃ m N : J → ℕ, (∀ j, P j (m j) (N j)) ∧
      ∀ j k, j ≠ k → N j ≤ m k ∨ N k ≤ m j := by
  cases nonempty_fintype J
  simpa using stagger_fin P h Finset.univ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Stagger
