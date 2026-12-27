module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.SlotMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Test
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Count

open CountCat SharedCat

variable {σ : Scale}

public abbrev Spaces (c : Coords σ) (K : Type) [Field K] :=
  ∀ n, Submodule K (c n → K)

/-- Normalized dimension, when it exists. -/
@[expose] public def dimVol (σ : Scale) (d : ℕ → ℕ) : ℝ :=
  limUnder σ.f fun n => σ.k n * (d n : ℝ) / σ.s n

section

variable {K : Type} [Field K] {c : Coords σ}

private def subCoords (U : Spaces c K) : Coords σ where
  val n := Fin (Module.finrank K (U n))
  fits := Index.fits_of_le c <| Eventually.of_forall fun n => by
    change Fintype.card (Fin _) ≤ Fintype.card (c n)
    simpa using Submodule.finrank_le (U n)

private lemma vol_subCoords (U : Spaces c K) :
    (subCoords U).volume = dimVol σ (fun n => Module.finrank K (U n)) := by
  have he : (subCoords U).card = fun n => Module.finrank K (U n) := by
    ext n; exact Fintype.card_fin _
  rw [←he]
  rfl

public theorem tendsto_dimVol (c : Coords σ) {d : ℕ → ℕ} (hd : d ≤ᶠ[σ.f] c.card) :
    Tendsto (fun n => σ.k n * (d n : ℝ) / σ.s n) σ.f (𝓝 (dimVol σ d)) := by
  let i : Index := { val := fun n => Fin (d n) }
  have : i.card = d := by ext n; simp [Index.card, i]
  rw [←this] at hd ⊢
  exact Index.fits_of_le c hd

public theorem tendsto_dimVol_finrank (U : Spaces c K) :
    Tendsto (fun n => σ.k n * (Module.finrank K (U n) : ℝ) / σ.s n)
      σ.f (𝓝 (dimVol σ fun n => Module.finrank K (U n))) := by
  refine tendsto_dimVol c (Eventually.of_forall fun n => ?_)
  simpa [Index.card] using Submodule.finrank_le (U n)

end

variable (c : Coords σ) (F : Level) (v : Place F)
variable (h d : ℝ) (U : Spaces c v.Completion)

private def cols : Mat (subCoords U) c v.Completion :=
  fun n => (Linear.pivot (U n)).cols

private def pick : Mat c (subCoords U) v.Completion :=
  fun n => (Linear.pivot (U n)).pick

/-- Local vector subspaces as a subobject of the finite-duration slot. -/
public def slotSpan : Subobject (slot c F v h d) :=
  imageSubobject (slotMap (subCoords U) c F v h d h d (cols c F v U))

private theorem safe_unit {A B : ℕ → Type} (M : ∀ n, Matrix (B n) (A n) v.Completion)
    (hM : ∀ n i j, ‖M n i j‖ ≤ 1) : Safe σ h d h d M := by
  apply Safe.of_shorter _ le_rfl
  intro ε hε
  exact Eventually.of_forall fun n ⟨i,j⟩ => (hM _ _ _).trans <| by
    rw [←σ.rad_zero n]
    exact σ.rad_mono n (by linarith)

private theorem cols_safe : Safe σ h d h d (cols c F v U) :=
  safe_unit F v h d _ fun n _ _ => (Linear.pivot (U n)).norm_le _ _

private theorem pick_safe : Safe σ h d h d (pick c F v U) :=
  safe_unit F v h d _ fun n _ _ => (Linear.pivot (U n)).norm_pick _ _

public section

theorem size_slotSpan :
    size (slotSpan c F v h d U) =
      dimVol σ (fun n => Module.finrank v.Completion (U n)) * v.localDegree * d⁺ := by
  let : ∀ n, DecidableEq (subCoords U n) := fun n =>
    inferInstanceAs (DecidableEq (Fin (Module.finrank _ (U n))))
  have : Mono (slotMap (subCoords U) c F v h d h d (cols c F v U)) := by
    apply mono_of_mono_fac (f := slotMap c _ F v h d h d (pick c F v U)) (h := 𝟙 _)
    rw [slotMap_comp (cols_safe ..) (pick_safe ..)]
    rw [show (fun n => pick c F v U n * cols c F v U n) = 1 from
      funext fun n => (Linear.pivot (U n)).pick_mul_cols]
    rw [slotMap_one le_rfl le_rfl, slotComp_refl]
  rw [slotSpan, size_imageSubobject, rk_of_mono, len_slot, vol_subCoords]

variable {c F v h d U} {I : Index}

theorem slotRead_in_span {x : Lists I c v.Completion} (hx : LocalBB σ h x)
    (hxU : ∀ᶠ n in σ.f, ∀ i, x n i ∈ U n) :
    In (slotRead c F v h d I x) (slotSpan c F v h d U) := by
  rw [slotSpan, in_image]
  let y := run (pick c F v U) x
  have hy : LocalBB σ h y := (pick_safe c F v h d U).run hx
  refine ⟨slotRead _ F v h d I y, ?_⟩
  rw [slotMap_read (cols_safe ..) hy, slotRead_eq ((cols_safe c F v h d U).run hy) hx]
  apply Near.zero.congr
  filter_upwards [hxU] with n hn
  ext i : 1
  let p := Linear.pivot (U n)
  change 0 = p.cols.mulVec (p.pick.mulVec _) - x n i
  rw [p.pick_mulVec, p.cols_mulVec_pick _ (hn i), sub_self]

theorem in_slotSpan {z : (slot c F v h d).Test I} :
    In z (slotSpan c F v h d U) ↔
      ∃ x, LocalBB σ h x ∧ (∀ n i, x n i ∈ U n) ∧ slotRead c F v h d I x = z := by
  refine ⟨?_, by rintro ⟨x,hx,hxU,rfl⟩; exact slotRead_in_span hx (.of_forall hxU)⟩
  rw [slotSpan, in_image]
  rintro ⟨w,rfl⟩
  obtain ⟨x,hx,rfl⟩ := slotRead_surj w
  have hc := cols_safe c F v h d U
  rw [slotMap_read hc hx]
  exact ⟨_, hc.run hx, fun n _ => (Linear.pivot (U n)).cols_mulVec_mem _, rfl⟩

theorem slotSpan_mono {V : Spaces c v.Completion} (he : ∀ᶠ n in σ.f, U n ≤ V n) :
    slotSpan c F v h d U ≤ slotSpan c F v h d V := by
  refine le_of_in fun _ z hz => ?_
  obtain ⟨x,hx,hxU,rfl⟩ := in_slotSpan.mp hz
  exact slotRead_in_span hx (he.mono fun n h i => h (hxU n i))

theorem slotSpan_congr {V : Spaces c v.Completion} (he : ∀ᶠ n in σ.f, U n = V n) :
    slotSpan c F v h d U = slotSpan c F v h d V :=
  le_antisymm (slotSpan_mono (he.mono fun _ h => h.le)) (slotSpan_mono (he.mono fun _ h => h.ge))

@[simp] theorem slotSpan_top : slotSpan c F v h d ⊤ = ⊤ := by
  refine top_unique (le_of_in fun I z _ => ?_)
  obtain ⟨x,hx,rfl⟩ := slotRead_surj (h := h) z
  exact slotRead_in_span hx (.of_forall fun _ _ => trivial)

@[simp] theorem slotSpan_bot : slotSpan c F v h d ⊥ = ⊥ := by
  refine bot_unique (le_of_in fun I z hz => ?_)
  obtain ⟨x,hx,hxU,rfl⟩ := in_slotSpan.mp hz
  have : x = 0 := funext fun n => funext (hxU n)
  simp [this, slotRead_zero]

variable {c' : Coords σ} {h' d' : ℝ} {M : Mat c c' v.Completion}

theorem slotSpan_push_le {V : Spaces c' v.Completion} (hM : Safe σ h d h' d' M)
    (he : ∀ᶠ n in σ.f, ∀ x ∈ U n, (M n).mulVec x ∈ V n) :
    (slotSpan c F v h d U).push (slotMap c c' F v h d h' d' M) ≤ slotSpan c' F v h' d' V := by
  refine le_of_in fun _ z hz => ?_
  obtain ⟨w,hw,rfl⟩ := in_push.mp hz
  obtain ⟨x,hx,hxU,rfl⟩ := in_slotSpan.mp hw
  rw [slotMap_read hM hx]
  exact slotRead_in_span (hM.run hx) (he.mono fun n he i => he _ (hxU n i))

theorem slotSpan_push_comp_le (hc : h ≤ h') (hp : h-d ≤ h'-d') :
    (slotSpan c F v h d U).push (slotComp c F v h d h' d') ≤ slotSpan c F v h' d' U := by
  classical
  exact slotSpan_push_le (Safe.one hc hp) (.of_forall fun _ x hx => by simpa)

theorem slotSpan_shorten (hd : d' ≤ d) :
    (slotSpan c F v h d U).push (slotComp c F v h d h d') = slotSpan c F v h d' U := by
  have hp := sub_le_sub_left hd h
  refine le_antisymm (slotSpan_push_comp_le le_rfl hp) (le_of_in fun _ z hz => ?_)
  obtain ⟨x,hx,hxU,rfl⟩ := in_slotSpan.mp hz
  exact in_push.mpr ⟨_, slotRead_in_span hx (.of_forall hxU), slotComp_read le_rfl hp hx⟩

theorem slotSpan_pull (hc : h ≤ h') (hp : h-d = h'-d') :
    (slotSpan c F v h' d' U).pull (slotComp c F v h d h' d') = slotSpan c F v h d U := by
  apply eq_of_in
  intro I z
  rw [in_pull]
  refine ⟨?_, fun hz => (hz.app _).mono (slotSpan_push_comp_le hc hp.le)⟩
  intro hz
  obtain ⟨x,hx,rfl⟩ := slotRead_surj z
  obtain ⟨y,hy,hyU,e⟩ := in_slotSpan.mp hz
  rw [slotComp_read hc hp.le hx, slotRead_eq hy (hx.mono hc), ←hp] at e
  let P := pick c F v U
  let B := cols c F v U
  have hP := pick_safe c F v h d U
  have hB := cols_safe c F v h d U
  have hz := hB.run (hP.run hx)
  have he : run B (run P y) = y := by
    funext n i
    let p := Linear.pivot (U n)
    change p.cols.mulVec (p.pick.mulVec _) = _
    rw [p.pick_mulVec, p.cols_mulVec_pick _ (hyU n i)]
  refine in_slotSpan.mpr ⟨run B (run P x), hz,
    fun n _ => (Linear.pivot (U n)).cols_mulVec_mem _, (slotRead_eq hz hx).mpr ?_⟩
  have : Near σ (h-d) (run B (run P (y-x))) :=
    ((e.run hP.ceiling c.slow).run hB.ceiling (subCoords U).slow).mono (by linarith)
  rw [run_sub, run_sub, he] at this
  simpa using e.sub this

theorem slotMap_image_le_span {V : Spaces c' v.Completion} (hM : Safe σ h d h' d' M)
    (he : ∀ᶠ n in σ.f, ∀ x, (M n).mulVec x ∈ V n) :
    imageSubobject (slotMap c c' F v h d h' d' M) ≤ slotSpan c' F v h' d' V := by
  refine le_of_in fun _ z hz => ?_
  obtain ⟨x,rfl⟩ := in_image.mp hz
  obtain ⟨x,hx,rfl⟩ := slotRead_surj x
  rw [slotMap_read hM hx]
  exact slotRead_in_span (hM.run hx) (he.mono fun n he i => he _)

theorem rk_slotMap_le (hM : Safe σ h d h' d' M) :
    rk (slotMap c c' F v h d h' d' M) ≤
      dimVol σ (fun n => (M n).rank) * v.localDegree * d'⁺ := by
  let V : Spaces c' v.Completion := fun n => (M n).mulVecLin.range
  have := size_mono (slotMap_image_le_span (F := F) (V := V) hM
    (.of_forall fun n x => ⟨x,rfl⟩))
  rw [size_slotSpan] at this
  exact this

theorem slotMap_zero_of_lowRank (hM : Safe σ h d h' d' M)
    (he : dimVol σ (fun n => (M n).rank) = 0) :
    slotMap c c' F v h d h' d' M = 0 := by
  rw [← rk_eq_zero]
  exact le_antisymm ((rk_slotMap_le hM).trans (by rw [he, zero_mul, zero_mul])) (rk_nonneg _)

theorem slotSpan_le_kernel (hM : Safe σ h d h' d' M)
    (he : ∀ᶠ n in σ.f, ∀ x ∈ U n, (M n).mulVec x = 0) :
    slotSpan c F v h d U ≤ kernelSubobject (slotMap c c' F v h d h' d' M) := by
  have : (slotSpan c F v h d U).push (slotMap c c' F v h d h' d' M) ≤ slotSpan c' F v h' d' ⊥ :=
    slotSpan_push_le hM he
  rw [slotSpan_bot] at this
  exact le_of_in fun _ x hx => in_kernel.mpr <| in_bot.mp ((hx.app _).mono this)

end

end BSD.P2.Count

end OAI.NumberTheory.BirchSwinnertonDyer
