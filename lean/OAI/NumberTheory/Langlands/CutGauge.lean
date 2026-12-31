module

public import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
public import OAI.NumberTheory.Langlands.RankUL.CutUL
public import OAI.NumberTheory.Langlands.GaugeRescale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.NomGauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.HeightULBasic

/-!
# Gauge calculus on cuts
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal
open OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.Packet.Cut

variable {S : RankPP Mat ℝ} {a : Mat}

theorem dist_shadow (e : Frame a) (X Y : Cut S) :
    dist (shadow e X) (shadow e Y) ≤ dist X Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  rw [shadow_place_change, shadow_place_change, dist_place]
  exact S.dist_map ..

theorem continuous_shadow (e : Frame a) :
    Continuous (shadow (S := S.toPP) e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun X Y => by simpa using dist_shadow e X Y)).continuous

end ArithmeticIntersections.Packet.Cut
namespace RawPP.Height

open Cut

theorem Lsc.cut {S : RankPP Mat ℝ} {h : S.Height} (hl : h.Lsc) :
    LowerSemicontinuous h.cut := by
  intro X c hc
  obtain ⟨a,e,p,rfl⟩ := X.exists_place
  have : ∀ᶠ Y in 𝓝 (place e p), c < h (shadow e Y) := by
    apply ((hl a).comp (continuous_shadow e)) (place e p) c
    simpa using hc
  exact this.mono fun _ he => he.trans_le (h.shadow_le_cut ..)

variable {S T : PP Mat}

@[simp] theorem cut_rekey (h : S.Height) (φ : Key ↪ Key) (X : Cut S) :
    h.cut (X.rekey φ) = h.cut X := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place; simp

@[simp] theorem comp_cut (h : T.Height) (F : S.Hom T) (X : Cut S) :
    (h.comp F).cut X = h.cut (X.map F) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place; simp

@[simp] theorem rescale_cut (h : S.Height) (r : ℝ) (X : Cut S) :
    (h.rescale r).cut X = ENNReal.ofReal r * h.cut X := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place; simp

end RawPP.Height

namespace ArithmeticIntersections.Packet.Space.Gauge

variable {S T : Space}

theorem lsc_cut (h : S.Gauge) : LowerSemicontinuous h.cut := h.lsc.cut

@[simp] theorem cut_smul (h : S.Gauge) (g : Sym) (X : Cut S) :
    h.cut (g • X) = h.cut X := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place; simp

@[simp] theorem flat_smul (h : S.Gauge) (g : Sym) (X : Cut S) :
    h.Flat (g • X) ↔ h.Flat X := by simp [RawPP.Height.Flat]

@[simp] theorem flatI_smul (h : S.Gauge) (g : Sym) (I : Ivl S) :
    h.FlatI (g • I) ↔ h.FlatI I := by simp [RawPP.Height.FlatI]

@[simp] theorem comp_cut (h : T.Gauge) (f : S.NomEmb T) (X : Cut S) :
    (h.comp f).cut X = h.cut (X.map f.toHom) :=
  h.toHeight.comp_cut ..

@[simp] theorem rescale_cut (h : S.Gauge) (r : ℝ) (X : Cut S) :
    (h.rescale r).cut X = ENNReal.ofReal r * h.cut X :=
  h.toHeight.rescale_cut ..

theorem tensor_le (h : S.Gauge) {X Y : Cut S} (ha : Apart X Y) :
    h.cut (X ⊗ᵤ Y) ≤
      ENNReal.ofReal X.rk * h.cut Y + ENNReal.ofReal Y.rk * h.cut X := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  obtain ⟨_,_,_,rfl⟩ := Y.exists_place
  rw [Cut.tensor_place, Cut.rk_place, Cut.rk_place,
    RawPP.Height.cut_place, RawPP.Height.cut_place]
  exact (h.cut_push_le ..).trans (h.rect_le _ _ ha.symm.of_place.symm.of_place)

theorem tensor_le_of_flat (h : S.Gauge) {X Y : Cut S} (ha : Apart X Y) (hy : h.Flat Y) :
    h.cut (X ⊗ᵤ Y) ≤ ENNReal.ofReal Y.rk * h.cut X := by
  simpa [hy.eq] using h.tensor_le ha

end ArithmeticIntersections.Packet.Space.Gauge

namespace RankUL.IsHeightUL

variable {ι : Type} {U : UFrame ι} {S : ι → RankPP Mat ℝ} {T : RankPP Mat ℝ}
    {Q : RankPP.UL U S T} {h : ∀ i, (S i).Height} {k : T.Height}
    (u : Q.IsHeightUL h k)
include u

local notation "P" => PP.pi (fun i => RankPP.toPP (S i))

theorem cut_le (X : Cut P) {c} (hc : Tendsto (fun i => (h i).cut (X.ev i)) U.f (𝓝 c)) :
    k.cut (Q.cut X) ≤ c := by
  obtain ⟨_,_,p,rfl⟩ := X.exists_place
  simp at hc ⊢
  exact u.le p hc

theorem cut_le_limUnder (X : Cut P) :
    k.cut (Q.cut X) ≤ limUnder U.f (fun i => (h i).cut (X.ev i)) :=
  u.cut_le X (U.tendsto_compact_limUnder _)

theorem cut_le_of_le (X : Cut P) {c : ι → ℝ≥0∞} {d}
    (hc : Tendsto c U.f (𝓝 d)) (hl : ∀ᶠ i in U.f, (h i).cut (X.ev i) ≤ c i) :
    k.cut (Q.cut X) ≤ d :=
  (u.cut_le_limUnder X).trans (le_of_tendsto_of_tendsto (U.tendsto_compact_limUnder _) hc hl)

theorem flat_cut {X : Cut P} (hx : ∀ᶠ i in U.f, (h i).Flat (X.ev i)) :
    k.Flat (Q.cut X) :=
  le_zero_iff.mp (u.cut_le_of_le X tendsto_const_nhds (hx.mono fun _ e => e.eq.le))

theorem flat_ivl {I : Ivl P} (hi : ∀ᶠ i in U.f, (h i).FlatI (I.ev i)) :
    k.FlatI (Q.ivl I) :=
  ⟨u.flat_cut (hi.mono fun _ e => e.1), u.flat_cut (hi.mono fun _ e => e.2)⟩

theorem recover_cut (Y : Cut T) :
    ∃ X, Q.cut X = Y ∧ Tendsto (fun i => (h i).cut (X.ev i)) U.f (𝓝 (k.cut Y)) := by
  obtain ⟨_,e,p,rfl⟩ := Y.exists_place
  obtain ⟨q,hq,hq'⟩ := u.recover p
  exact ⟨Cut.place e q, by simp [hq], by simpa⟩

theorem tendsto_of_le (X : Cut P) {c : ι → ℝ≥0∞}
    (hc : Tendsto c U.f (𝓝 (k.cut (Q.cut X))))
    (hl : ∀ᶠ i in U.f, (h i).cut (X.ev i) ≤ c i) :
    Tendsto (fun i => (h i).cut (X.ev i)) U.f (𝓝 (k.cut (Q.cut X))) := by
  have t := U.tendsto_compact_limUnder (fun i => (h i).cut (X.ev i))
  rwa [le_antisymm (u.cut_le_limUnder X) (le_of_tendsto_of_tendsto t hc hl)]

theorem recover_has {I : Ivl P} (hi : ∀ᶠ i in U.f, (h i).FlatI (I.ev i))
    {Y : Cut T} (hy : (Q.ivl I).Has Y) :
    ∃ X, I.Has X ∧ Q.cut X = Y ∧ Tendsto (fun i => (h i).cut (X.ev i)) U.f (𝓝 (k.cut Y)) := by
  obtain ⟨X,rfl,t⟩ := u.recover_cut Y
  have e : Q.cut (I.clamp X) = Q.cut X := (Cut.map_clamp ..).trans hy.clamp_eq
  refine ⟨_,I.has_clamp _,e,?_⟩
  rw [← e] at t ⊢
  apply u.tendsto_of_le _ t
  filter_upwards [hi] with i hi
  simp only [Cut.map_clamp]
  exact hi.clamp_le _

end RankUL.IsHeightUL

namespace ArithmeticIntersections.Packet.Space.UL

variable {ι : Type} {U : UFrame ι} {S T : Space} (Q : Space.UL U (fun _ => S) T)

theorem gauge_cut_diag (h : S.Gauge) (X : Cut S) :
    (Q.gauge (fun _ => h)).cut (X.map Q.diag) = h.cut X := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  rw [Cut.map_place, RawPP.Height.cut_place, RawPP.Height.cut_place]
  exact Q.gauge_diag ..

end ArithmeticIntersections.Packet.Space.UL

end OAI.NumberTheory.Langlands
