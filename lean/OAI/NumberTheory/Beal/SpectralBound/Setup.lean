module

public import OAI.NumberTheory.Beal.SpectralBound.Discriminant
public import OAI.NumberTheory.Beal.JetBounds.JetLaws

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral Cone ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

def LeafReady (v : FinPlace K) (l loss : ℝ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
    Nonempty (L.LeafPack hk s I l loss)

def HasOverlap (v : FinPlace K) (t U loss : ℝ) (M : ℕ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ)
    (m : ℕ) [NeZero m] (_ : M ∣ m) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
    Nonempty (L.FlagOverlap hk s c d t U loss m)

structure Prepared {s : Input K} (z : Scene s) : Prop where
  leaf (v) : v ∈ z.small → LeafReady s v z.low (z.loss v)
  flagOverlap (v) : v ∈ z.small → HasOverlap s v z.t z.U (z.loss v) z.M

theorem exists_prepared [IsGalois ℚ K] [JetAPI K] : ∃ z : Scene s, Prepared z := by
  classical
  obtain ⟨S, hS⟩ := exists_covers s
  obtain ⟨b,hb⟩ := s.exists_bound_w
  obtain ⟨t,hwt,hbt⟩ := ((eventually_gt_atTop s.band.width).and
    (eventually_gt_atTop (b/2))).exists
  have ht (v) : (s.flag v).w / 2 < t := by linarith [hb v]
  choose loss _ leaf flagOverlap using fun v => JetAPI.flagOverlap s v t (ht v).le
  have hl : ∀ᶠ l in atTop, ∀ v ∈ S, LeafReady s v l (loss v) :=
    S.eventually_all.mpr fun v _ => leaf v
  obtain ⟨l,hlpos,hleaf⟩ := ((eventually_gt_atTop 0).and hl).exists
  have hU : ∀ᶠ U in atTop, ∀ v ∈ S, ∃ q > 0, HasOverlap s v t U (loss v) q :=
    S.eventually_all.mpr fun v _ => flagOverlap v
  obtain ⟨U,hU',htu,hu⟩ := (hU.and ((eventually_gt_atTop t).and
    (eventually_gt_atTop (t + b/2)))).exists
  choose! q hq hp using hU'
  refine ⟨⟨S,hS,t,U,hwt,htu,ht,fun v => by linarith [hb v],l,hlpos,loss,
    ∏ v ∈ S, q v, Finset.prod_pos hq⟩, hleaf, ?_⟩
  intro v hv κ L hk m _ dvd
  exact hp v hv L hk m ((Finset.dvd_prod_of_mem q hv).trans dvd)

end OAI.NumberTheory.Beal.SpectralBound
