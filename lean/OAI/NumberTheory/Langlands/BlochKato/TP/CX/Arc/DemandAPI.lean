module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Landing

/-!
# Demand on a gazette, from a ticket and archived motions

This is the demand side of Archive.

The vertex payload of a ticket gives rise to simultaneous issue data.
After repricing, joint reading at both digits detects (in particular)
the payload visible on the X side.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Filter Studio Scale
open scoped Classical Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K] {I : Batch}

open Fabric Armor

variable {s : Stage K} {T : Zoom s.E} {p : ℕ} [Fact p.Prime] {S : Finset (Place ℚ)}
  {J Δ : Type} [Fintype J] [DecidableEq J] [Fintype Δ] [DecidableEq Δ]

local notation "g" => weekly s p S
local notation "P" => T.fleet (vaults s p I)

theorem Embark.source [ForestTheorem] {N : Panel K} {X : Fabric T.target.R (HD I K)}
    {z : ℕ} {B : Finset ℕ} {v : Roll P J} {t : Roll P MonoT} {t' : Roll X MonoT}
    {ρ : AbsGal ℚ → Matrix J J ℤ_[p]} {χ : AbsGal ℚ → Matrix MonoT MonoT ℤ_[p]}
    {U : Type} [AddCommGroup U] [Module T.target.R U]
    {f : U →ₗ[T.target.R] Ship X (J × Δ) S} {coin : ℕ → ℕ → Seam K → U → Prop}
    {mute : ℕ → U → Prop}
    (tk : Embark N B z (v.right Δ) t t' (T.fleetSpin I (pairCell s p)) f coin)
    (silent : ∀ i u, mute i u → f u i = 0)
    (b : Bay N S B z) (hP : N.Use P) (hX : N.Use X)
    (glide : t.Glides (Envoy S)) (glide' : t'.Glides (Envoy S))
    (hs : Strong s) (hρ : Sound ρ S) (hχ : Sound χ S)
    (hv : Archive s T S ρ v) (ht : Archive s T S χ t)
    {ι : Type} {pick : ι → ℕ} (hx : ∀ i, pick i ∈ B) (depth : ι → ℝ) :
    ∃ v₀ t₀, (g).Tarnish ρ v₀ ∧ (g).Tarnish χ t₀ ∧
      (g).OpenSource T B pick z v₀ t₀ Δ
        (fun i => (read (pick i) (depth i)).comp f)
        (fun x d u => Dry (f u x) d d) mute coin := by
  obtain ⟨v₀,r,rL⟩ := weekly_land hs hρ hv
  obtain ⟨t₀,c,cL⟩ := weekly_land hs hχ ht
  refine ⟨v₀,t₀,r,c,?_⟩
  obtain ⟨Y,_,_,u,q,surj,af,mist,detect⟩ := tk.afloat b hP glide hX glide'
  let L := weeklyPeel s T I p S
  refine ⟨Y, inferInstance, inferInstance, q, fun δ j => ((g).publish L j δ).comp u, surj,
    fun δ j y => (g).publish_matched L j rL cL b.spare (af y) δ, ?_, ?_, ?_⟩
  · intro δ j y i hi hy k
    have hy : f (q y) i = 0 :=
      hy.elim (fun h => by rw [h,map_zero]; rfl) (silent _ _)
    exact (g).faint L .empty j cL (ne_of_mem_of_not_mem hi b.spare) (mist y i hi hy) (k,δ)
  · intro x hx
    filter_upwards [detect x hx, eventually_ge_atTop (0:ℝ)] with d det hd D hD y h
    exact det y d D D hd hD hD ((g).publish_detect L ((af y).dot _ hx) h)
  · intro i e he
    obtain ⟨d,det,hd⟩ := ((detect _ (hx i)).and (eventually_ge_atTop (depth i))).exists
    filter_upwards [eventually_gt_atTop d] with l hl y h
    have dry := det y 0 l e le_rfl hl he ((g).publish_detect L ((af y).dot _ (hx i)) h)
    exact funext (dry.mono hd le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
