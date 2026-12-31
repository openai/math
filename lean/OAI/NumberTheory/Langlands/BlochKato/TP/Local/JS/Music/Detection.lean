module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Detect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.Backdrop
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.HitRead
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Return

/-!
# Global diagonal detection
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)
open _root_.NumberField Filter

private def Reach (s : Scene p F) (T : Tile) (g : ℝ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → g*T.w*u ≤ T.w/2*u ∧ s.duration (g*T.w*u) ≤ T.w/2*u

private lemma reach (s : Scene p F) :
    ∃ w g : ℝ, 0 ≤ w ∧ 0 < g ∧ ∀ T, w ≤ T.w → Reach s T g := by
  have hn := mul_nonneg (Real.exp_pos s.h).le s.thick
  let g := min (1/4) (1/4 / exp s.h)
  refine ⟨4*s.fee,g,mul_nonneg (by norm_num) hn,by unfold g; positivity,?_⟩
  intro T ht u hu
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have a : g ≤ 1/4 := min_le_left ..
  have b : g * exp s.h ≤ 1/4 := (le_div_iff₀ (Real.exp_pos _)).mp (min_le_right ..)
  unfold Scene.duration
  have pos := mul_nonneg T.pos.le hu'
  constructor
  · linarith only [pos, mul_le_mul_of_nonneg_right a pos]
  · linarith only [ht, mul_le_mul_of_nonneg_right b pos,
      mul_le_mul_of_nonneg_left hu T.pos.le]

private lemma arch (s : Scene p F) (P : Packets K) (b : ℕ → ℝ) (d : Paint K) (c : ℝ)
    (i) (h : i = s.x ∨ i = s.y) :
    (P.bed b).w (d+s.arch c) i = (P.bed b).w d i + c := by
  rcases h with rfl|rfl <;>
    simp [Bed.w_add,Scene.arch,tack_eq,s.ne,s.ne.symm]

theorem detection (back : s.Backdrop) :
    ∃ (J : ℕ) (w : ℝ), 0 < J ∧ 0 ≤ w ∧ m.Detect J w := by
  obtain ⟨P,b,C,hC,spend⟩ := back.spend
  obtain ⟨R,hR,growth⟩ := m.growth
  obtain ⟨w,g,hw,hg,re⟩ := reach s
  obtain ⟨J,hj⟩ := enough_exists hg hR hC
  refine ⟨J,w,hj.pos,hw,?_⟩
  intro e he L σ hue T wid c pay d z zero t ht a
  -- All large translates have enough hits to detect at both widths.
  have ev := (spend he).hits T hj (L:=L.toLField) (σ a) d
  have pow : Tendsto (fun n : ℕ => p^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
  obtain ⟨n,ret,hits,fee⟩ :=
    ((m.return_trip he d ht T σ a).and (pow.eventually (ev.and (growth T σ a)))).exists
  have trans : m.paid _ _ fee z = 0 := by
    refine hits ?_ (arch s P b d _ _ (.inl rfl)).le (arch s P b d _ _ (.inr rfl)).le _ ?_
    · simp [Scene.arch,tack_eq]
    intro v i u hit
    have hu := zero_le_one.trans hit.1
    obtain ⟨hx,hy⟩ := re T wid u hit.1
    exact m.at_hit he hue a T v hu hit.2 (mul_nonneg (mul_pos hg T.pos).le hu)
      hx hy (pay i) fee d z (zero i)
  -- Return at our fixed duration.
  have cv : F.Covers (s.edge e) (s.window e t) :=
    F.covers_subset (Set.subset_insert ..)
  have h : m.now he d ht (travel T σ a (p^n)) ((F.cut _ (s.tx t) _).cycles 0 z) = 0 :=
    (m.paid_zero cv (s.here he ht) d fee z).mp (by rw [trans,map_zero])
  rw [←ret,Module.End.mul_apply,h,map_zero]

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
