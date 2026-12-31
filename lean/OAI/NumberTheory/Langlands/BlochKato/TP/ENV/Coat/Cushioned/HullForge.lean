module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Counter

/-!
# Forging coated lattice maps

Column version for synthesizing operators from the pull relation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV.Coat.Cushioned

open Studio Local

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {g : Gleam p X (tack K)}
  (c : O.Cushioned ρ g) (ctr : Counter S ρ g)
  {x : ℕ} {A C : ℝ} {m : ℕ} {L : Set (Paint K)} {H : Fabric R (Paint K)}
  {r s t d u v : Paint K}

open Fabric Function

local notation "e" => timer p (tack K x)
local notation "sp" => Fabric.powSpokes (X.F m) I
local notation "patchF" => Warp.F (Staff.patch T x A C) m
local notation "fee" => due O x A C m

include c ctr

theorem forge
    (reg : (X.F m).RadReg e L)
    (regP : (patchF).RadReg e L)
    (raw : H.Op ((X.F m).pow I) L s)
    (cost : r + fee ≤ t) (extra : s ≤ t) (near : (patchF).NearPin e L (t - r))
    (mono : (X.F m).Monic L (t - r))
    (test : ∀ d (z : H.cap [e] L d), ∃ y,
      S.Tech ρ A C m ((g.lit m x).capOne L (d+t))
        (across ((X.F m).capUp [e] L (add_le_add_right (sub_nonneg.mp mono.nonneg) d)) y)
        ((sp).capCol [e] L _ ((raw.capMap [e] (add_le_add_right extra d)).f z))) :
    ∃ f : H.Op patchF L r, ((O.peekAt x A C m L).comp f).Matches raw := by
  have rp : ((X.F m).pow I).RadReg e L :=
    (radReg_iff ..).mpr fun _ ha => (sp).monic (reg.monic ha)
  let lic := (c.license x A C).level m
  obtain ⟨f,hf⟩ := lic.forge rp regP (ctr.rollQ_inj reg C) (raw.pay extra) cost near
    (fun d z => by
      obtain ⟨y,hy⟩ := test d z
      obtain ⟨v,rfl⟩ := ((sp).capCol_bij [e] L (d+r)).2 y
      use v
      rw [Op.capMap_pay]
      exact (S.tech_iff_roll ρ g x A C m ((X.F m).capGuard_one e L) _ _ _).mp hy)
  exact ⟨f,hf.trans ((Op.Matches.refl raw).pay_left extra)
    (((sp).monic mono).floating.mono (sub_le_sub_left
      (le_add_of_nonneg_right lic.toOK.nn) t))⟩

theorem identify
    (reg : (X.F m).RadReg e L)
    {raw : H.Op ((X.F m).pow I) L s}
    {f : H.Op patchF L r} (h : ((O.peekAt x A C m L).comp f).Matches raw)
    (i : d + r ≤ u) (k : u + fee ≤ v) (j : d + s ≤ v)
    (uv : u ≤ v) (up : Injective ((X.F m).capUp [e] L uv).f)
    (z : H.cap [e] L d) (y)
    (test : S.Tech ρ A C m ((g.lit m x).capOne L v)
      (across ((X.F m).capUp [e] L uv) y)
      ((sp).capCol [e] L _ ((raw.capMap [e] j).f z))) :
    O.cab x A C m L u ((f.capMap [e] i).f z) = y := by
  apply across_inj _ up
  refine (c.tech_cab k uv ((f.capMap [e] i).f z)).decode_unique (ctr.Q_inj reg C v) ?_
  rw [glance_col, ← LinearMap.comp_apply _ _ z, ← DC.Hom.comp_f,
    ← Op.capMap_comp, h.capMap_eq _ _ j]
  exact test

end ENV.Coat.Cushioned
end OAI.NumberTheory.Langlands.BlochKato.TP
