module

import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin.Glitter
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Paint
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

/-!
# Reflection of vertical exactness
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin

open Filter Scale DC
open scoped ENNReal
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : Packets K} {b : ℕ → ℝ}
  {E : Point} {M : Type} [AddCommGroup M] [Module E.R M]
  {X : Paint K → Submodule E.R M} {c : ℝ}
variable (T : Dew E)
local notation "I" => DewBatch
local notation "U" => P.dew b X c T
local notation "ι" => HD.const I
variable {N L : Type} [AddCommGroup N] [Module E.R N] [AddCommGroup L] [Module E.R L]
  {Y : Paint K → Submodule E.R N} {Z : Paint K → Submodule E.R L} {e u : ℝ}
  {f : M →ₗ[E.R] N} {g : N →ₗ[E.R] L}

local notation "V" => P.dew b Y e T
local notation "Z'" => P.dew b Z u T

private lemma transfer_coat {A : ℕ → Unit → Submodule E.R M}
    {B : ℕ → Unit → Submodule E.R N} {C : ℕ → Unit → Submodule E.R L}
    (ae : ∀ᶠ n in uf.ultra, ∀ i, Coat f g (A n i) (B n i) (C n i)) :
    Coat (T.flock (fun _ _ => f)) (T.flock (fun _ _ => g)) (T.lane A) (T.lane B) (T.lane C) := by
  simp_rw [coat_iff] at ae ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← T.lane_ker, ← T.lane_inf, ← T.lane_bot]
    exact T.lane_congr (ae.mono fun n h i => (h i).1.inj)
  · rw [← T.lane_map, ← T.lane_ker, ← T.lane_inf]
    exact T.lane_congr (ae.mono fun n h i => (h i).1.ex)
  · rw [← T.lane_map]
    exact T.lane_congr (ae.mono fun n h i => (h i).2)

private lemma compact_image {A : Submodule E.R N} {C : Submodule E.R L}
    (h : A.map g ≤ C) (ha : E.Stone A) :
    E.Compact ((A.map g).comap C.subtype : Set C) := by
  let i : A →ₗ[E.R] C := g.restrict (fun x hx => h ⟨x,hx,rfl⟩)
  have eq : (A.map g).comap C.subtype = i.range := by
    apply le_antisymm
    · rintro z ⟨y,hy,ey⟩
      exact ⟨⟨y,hy⟩,Subtype.ext ey⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨x,x.2,rfl⟩
  rw [eq]
  exact ha.linear_range _

include T
lemma vertical [RawPortal] [Bar.Portal]
    (hx : P.Basin b X c) (hy : P.Basin b Y e) (hz : P.Basin b Z u)
    (coat : ∀ d, (P.bar b).High d → Coat f g (X d) (Y d) (Z d)) :
    (P.paint b X).Vertical (P.paint b Y) (P.paint b Z) (Lens.map f) (Lens.map g) := by
  have high (d : HD I K) (hd : (P.hbar I b).High d) :
      Coat (T.flock (fun _ _ => f)) (T.flock (fun _ _ => g)) ((U).w d) ((V).w d) ((Z').w d) :=
    transfer_coat T ((((draw d).high P b).mp hd).mono (fun n h i => coat _ (h i)))
  apply Bar.vertical_of_wide hx.source hy.source hz.source (P.dye_paint b X).loud coat
  intro d hd
  have k := Bar.wide_of_fueled (hx.dew_ok T).w_source (hy.dew_ok T).w_source
    ((U).dye I).loud high (hz.fueled T) (hx.aligned_above T).alit (Packets.lift_hot hd)
  apply dew_reflect T (hz.sat d).1 le_rfl
    (compact_image (Bar.sat_right coat d) (hy.sat d).1)
  rw [hz.dew_sat, hy.dew_sat] at k
  rw [T.lane_map]
  exact k

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin
