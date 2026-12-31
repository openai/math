module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Now
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Hit

/-!
# Translated look and costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio _root_.NumberField Filter

variable {L : GField}

def xpt (σ : L.G) (a : 𝓞 L) : Intpt :=
  ⟨L.emb (σ a), (a.property.map σ.toRingHom.toIntAlgHom).map L.emb.toIntAlgHom⟩

def ypt (a : 𝓞 L) : Intpt :=
  ⟨L.emb a, a.property.map L.emb.toIntAlgHom⟩

def ask (T : Tile) (σ : L.G) (a : 𝓞 L) : Look :=
  ⟨T.x, xpt σ a, ypt a, T.w / 4⟩

def travel (T : Tile) (σ : L.G) (a : 𝓞 L) (n : ℕ) : Look :=
  ⟨T.x, xpt σ a + n, ypt a + n, T.w / 2⟩

def sample (T : Tile) (i : ℕ) : Look := ⟨T.x, i, i, T.w⟩

def cost (R : ℝ) (T : Tile) (n : ℕ) : ℝ := R * Real.log n * aperture T.x

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)

def Growth (R : ℝ) : Prop :=
  ∀ (T : Tile) {L : GField} (σ : L.G) (a : 𝓞 L),
    ∀ᶠ n : ℕ in atTop, m.Pays (travel T σ a n) (cost R T n)

lemma growth : ∃ R, 0 ≤ R ∧ m.Growth R := by
  obtain ⟨x,hx,gx⟩ := (m.G s.x).penRates.growth
  obtain ⟨y,_,gy⟩ := (m.G s.y).penRates.growth
  have h : 0 ≤ max x y := hx.le.trans (le_max_left ..)
  refine ⟨_,h,fun T _ σ a => ?_⟩
  filter_upwards [gx (xpt σ a),gy (ypt a), eventually_ge_atTop 1] with n h₁ h₂ hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have ht := (aperture_pos T.x).le
  exact ⟨mul_nonneg (mul_nonneg h hl) ht,
    mul_le_mul_of_nonneg_right
      (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hl)) ht,
    mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hl)) ht⟩

lemma common {ι : Type} [Finite ι] (r : ι → Look) :
    ∃ c, 0 ≤ c ∧ ∀ i, m.Pays (r i) c := by
  obtain ⟨c,b⟩ := (Set.finite_range (fun i =>
    max ((m.G s.x).charge (r i).l (r i).X) ((m.G s.y).charge (r i).l (r i).Y))).bddAbove
  refine ⟨_,le_max_left 0 c,fun i => ?_⟩
  have h := max_le_iff.mp ((b (Set.mem_range_self i)).trans (le_max_right 0 c))
  exact ⟨le_max_left ..,h.1,h.2⟩

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
