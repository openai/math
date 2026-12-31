module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Frame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Filament
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens.Sweep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sprit
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! Pay the live comparison, via a sweep into the full big target. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open scoped Ac
open _root_.CategoryTheory Double Diagonal Confluence Caravel Depths
namespace Lens

variable (ω : Lens) {C : TriCat.{0}} {P : Price C} {w : C → ℝ} (hc : P.Capped w 1)
  {t k : ℝ} {Z : C}

local notation "Φ" => ω.E P w

section Fee
variable {D : Cloud} {F : Frame D t C} {X Y : D.N}

private theorem pane_gap (f g : D.W.Mat X Y) :
    (len (Win D.C t)).sbDist (D.W.paneCoeff le_rfl f).range (D.W.paneCoeff le_rfl g).range =
      gap D t f g := by
  have i : (Win.incl (C := D.C) (w := t)).Scales 1 :=
    ⟨Win.incl_exact _ _, fun x => by rw [Win.incl_len, one_mul], zero_le_one⟩
  rw [← i.sbDist_eq, i.exact.sub_range, i.exact.sub_range]
  rfl

private theorem gap_swap (D : Cloud) (t : ℝ) {X Y : D.N} (f g : D.W.Mat X Y) :
    gap D t f g = gap D t g f := by
  rw [gap, gap, Length.sbDist, Length.sbDist, sup_comm, inf_comm]

include hc in
private theorem fee (sound : F.Sound P w k) (nn : 0 ≤ k / t)
    (f g : D.W.Mat X Y) (u : F.obj Y ⟶ Z) {e : ℝ} (h : gap D t f g ≤ e) :
    Φ (F.act f ≫ u) ≤ Φ (F.act g ≫ u) + 4 * (k / t) * e := by
  refine (ω.range hc (show_frame sound nn) (board X) (board X) ..).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rwa [pane_gap]

end Fee

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}
  {F : Frame s.D t C} (laws : j.Laws d) (sound : F.Sound P w k)
  (hk : 0 ≤ k) (hd : 0 < d) (hd' : d ≤ t)
  (c : Crack j d R X Y)
  (u : F.obj (s.root Y) ⟶ Z) (hz : P.Low (1 / 8) Z)
include hc laws sound hk hd hd' hz

private theorem ideal :
    Φ (F.act c.idealG ≫ F.boost j.big u) ≤
      Φ (F.act c.idealL ≫ u) + k / t * (d * s.D.W.rank (s.root X)) *
        (8 * (d / t) + 24 * ω.ε^2) := by
  obtain ⟨down, f⟩ := Caravel.sweep sound c.back c.passive u
  let back := s.D.R.active.wl (s.root Y) c.back
  have split : j.incX Y ≫ₐ back = aid _ := by
    unfold back
    rw [Stage.Day.incX, ← Active.wl_seq, c.split, Active.wl_aid]
  change F.act back ≫ _ = _ at f
  let z := F.act c.p.h ≫ F.act (j.incX Y) ≫ F.boost j.big u
  rw [c.idealG_eq laws, act_seq, act_seq, Category.assoc, Category.assoc]
  have stable : Φ (F.act c.backX ≫ z) = Φ z := by
    apply ω.shear hc ⟨_, rfl⟩
    exact ⟨F.act (j.incX X), by
      rw [← Category.assoc, ← act_seq, c.splitX, act_id, Category.id_comp]⟩
  rw [stable]
  apply ω.sweep hc sound hk hd hd' c.n c.p.f c.p.h laws.rank_small c.marked
    (fun _ => laws.filtration c.p.sun) u hz z down
  unfold z
  rw [Category.assoc, Category.assoc, ← f, ← Category.assoc (F.act (j.incX Y)),
    ← act_seq, split, act_id, Category.id_comp]

/-- Energy bound on live columns; replace by ideal using range price,
then remove the surplus source on the G side by stabilization. -/
theorem live {M : ℝ} (bound : k * s.D.W.rank (s.root X) ≤ M) :
    Φ (F.act c.liveG ≫ F.boost j.big u) - Φ (F.act c.liveL ≫ u) ≤
      M * (d / t) * (8 * (d / t) + 24 * ω.ε^2) + 8 * (k / t * c.flaw) := by
  have ht := hd.trans_le hd'
  have nn := div_nonneg hk ht.le
  have l := ω.fee hc sound nn c.idealL c.liveL u ((gap_swap ..).le.trans c.gapL)
  have r := ω.fee hc sound nn c.liveG c.idealG (F.boost j.big u)
    ((gap_seq ..).trans_eq (c.gap_g laws))
  have e := ω.ideal hc laws sound hk hd hd' c u hz
  have g : k / t * (d * s.D.W.rank (s.root X)) ≤ M * (d / t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (by positivity))
    exact (by ring : _ = _).le
  linarith only [l, r, e, mul_le_mul_of_nonneg_right g
    (show 0 ≤ 8 * (d / t) + 24 * ω.ε^2 by positivity)]

end Lens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
