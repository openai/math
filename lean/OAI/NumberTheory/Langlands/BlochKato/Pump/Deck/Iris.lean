module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Charge
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
import OAI.NumberTheory.Langlands.BlochKato.Pump.Thrift
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Apertures and window budgets

We use a positive-depth aperture for every profile needed in-pressure;
if its mass is zero, use an arbitrary fallback aperture instead (it
doesn't affect the objective). Everything here uses a *unit* width
window of this aperture's scope; the depth is set via the profile.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

lemma has (B : Surface G) (i) :
    ∃ d, 0 ≤ d ∧ 0 < B.D.deg d i := by
  obtain ⟨p, h, _, hp⟩ := B.D.fresh i (d := 0) le_rfl zero_le_one
  exact ⟨p, h, by simp [hp]⟩

open Classical in
def glass (B : Surface G) (i) (d : B.D) :=
  if 0 ≤ d ∧ 0 < B.D.deg d i then d else (has B i).choose

def lens (i : Bool) (d : B.D) :=
  F.axisScope (D.phys (glass B i d)) F.free i

abbrev Window (i d) := (D.lens i d).Win 1

def tint (i d) : F.Generic → D.Window i d := (D.lens i d).color 1

def view (i d) : Score2 F.Generic → Score2 (D.Window i d) := (D.lens i d).view 1

def matchlit (i d X Y) := pairing (D.view i d X) (D.view i d Y)

def pane (i d) (M : F.Model) : D.Window i d :=
  BTWin.clip _ _ ((D.lens i d).pt M)

/-- Window signal of the modification M, *not* including mass factor. -/
def glint (i d M X) :=
  pairing (D.view i d X) (Score2.ind (D.pane i d M))

def spark (i d X y) :=
  pairing (D.view i d X) (Score2.ind (D.tint i d y))

lemma glass_ok (B : Surface G) (i d) :
    0 ≤ glass B i d ∧ 0 < B.D.deg (glass B i d) i := by
  rw [glass]
  split
  · assumption
  · exact (has B i).choose_spec

lemma headroom (i d) : 0 < B.D.deg (D.phys (glass B i d)) i := by
  rw [D.deg]; exact mul_pos D.upos (glass_ok ..).2

variable {i : Bool} {d : B.D}

lemma glass_eq (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) :
    glass B i d = d := ite_eq_left ⟨hd, hm⟩

lemma lens_eq (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) :
    D.lens i d = F.axisScope (D.phys d) F.free i := by rw [lens, glass_eq hd hm]

variable [F.Sound] [ChargeAPI]

lemma window (i d) : (D.lens i d).Valid :=
  F.valid_axisScope (D.phys_nn (glass_ok ..).1) _ (D.headroom ..)

section
variable [Scope.SunAPI]

lemma view_ge (i d X t) : (D.view i d X).ge t = D.tint i d (X.ge t) :=
  ((D.window ..).vf 1).ge ..

lemma view_zero (i d) : D.view i d 0 = 0 := ((D.window ..).vf 1).zero

lemma view_mean (i d X) : (D.view i d X).mean = X.mean :=
  ((D.window ..).vf 1).mean _

lemma view_dist (i d X Y) :
    dist (D.view i d X) (D.view i d Y) ≤ dist X Y :=
  ((D.window ..).vf 1).lip ..

lemma view_norm (i d X) : dist (D.view i d X) 0 = dist X 0 :=
  ((D.window ..).vf 1).norm _

lemma view_shift (i d X c) :
    D.view i d (X.addConst c) = (D.view i d X).addConst c :=
  ((D.window ..).vf 1).add ..

lemma view_scale (i d X c) :
    D.view i d (X.scale c) = (D.view i d X).scale c :=
  ((D.window ..).vf 1).scale ..

lemma tint_top (i d) : D.tint i d ⊤ = ⊤ := ((D.window ..).vf 1).color_top

lemma tint_bot (i d) : D.tint i d ⊥ = ⊥ := ((D.window ..).vf 1).color_bot

end

variable [Scope.RoomAPI] {M N : F.Model}

lemma tint_rank (i d x) : rk (D.tint i d x) = rk x := (D.window ..).fm.rk_color ..

lemma tint_mono (i d) : Monotone (D.tint i d) := (D.window ..).fm.color_mono _

lemma len (z : D.Window i d) : rk z = rk z.val.val := by
  simpa [(D.window ..).rk_zero] using BTWin.len_eq z

set_option backward.isDefEq.respectTransparency.types false in
lemma pt_free (i d) : (D.lens i d).pt F.free = 0 := by
  simpa [lens] using (D.window i d).fm.pt_base 0

lemma pt_line (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) :
    (D.lens i d).pt (D.line d) = shift 0 1 := by
  have : (D.lens i d).base 1 = D.line d := by
    rw [D.lens_eq hd hm, base_ordinary, one_smul, ← D.tw_free]; rfl
  rw [← this, (D.window ..).fm.pt_base]

lemma pt_cup (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) {x} (hx : F.Actual x) :
    (D.lens i d).pt (D.cup d x) = (D.tint i d x).val.val := by
  have hy : (D.lens i d).Good x := hx
  have e := (D.window ..).fm.pt_strip 1 0 hy
  have c : (D.lens i d).strip 0 (0 + (1 : PosReal)) x = D.cup d x := by
    rw [D.lens_eq hd hm, strip_ordinary, zero_smul, twist_zero, zero_add]
    change F.free.spec (twist ((1:ℝ) • _) _) x = _
    rw [one_smul, cup, ← tw_free]; rfl
  rw [c, shift_zero] at e
  exact e

variable {D}

omit [Scope.RoomAPI] in
lemma Filled.sees (h : D.Filled d M) (hm : 0 < B.D.deg d i) : (D.lens i d).Sees M := by
  rw [D.lens_eq h.nonneg hm]; exact h.near

lemma Filled.pane_val (h : D.Filled d M) (hm : 0 < B.D.deg d i) :
    (D.pane i d M).val.val = (D.lens i d).pt M := by
  apply BTWin.val_val_clip_of_mem
  · rw [← D.pt_free]
    exact (D.window ..).pt_mono ((D.filled_free h.nonneg).sees hm) (h.sees hm) h.lo
  · change _ ≤ shift _ (1 : ℝ)
    rw [← D.pt_line h.nonneg hm]
    have a : D.Filled d (D.line d) := ⟨h.nonneg, D.le_line h.nonneg, le_rfl⟩
    exact (D.window ..).pt_mono (h.sees hm) (a.sees hm) h.hi

lemma mass_meet_cup (D : Deck F) (hd : 0 ≤ d) {x y} (hx : F.Actual x) (hy : F.Actual y) (i) :
    D.mass (D.cup d x ⊓ D.cup d y) i =
      B.D.deg d i * rk (D.tint i d x ⊓ D.tint i d y) := by
  have a := D.filled_cup hd x
  have b := D.filled_cup hd y
  rcases (B.D.deg_nonneg hd i).eq_or_lt with m|m
  · rw [← m, Pi.zero_apply, zero_mul]
    exact le_antisymm ((D.mass_mono (inf_le_left.trans a.hi) i).trans_eq
      ((D.mass_line ..).trans m.symm))
      ((D.mass_free i).symm.trans_le (D.mass_mono (le_inf a.lo b.lo) i))
  · have m' : 0 < B.D.deg (D.phys d) i := by rw [D.deg]; exact mul_pos D.upos m
    have w := D.window i d
    rw [D.len]
    change _ = _ * rk ((D.tint ..).val.val ⊓ (D.tint ..).val.val)
    rw [← D.pt_cup hd m hx, ← D.pt_cup hd m hy, ← w.fm.pt_inf (a.sees m) (b.sees m),
      w.fm.rk_pt (w.sees_inf (a.sees m) (b.sees m)), D.lens_eq hd m, height_ordinary,
      axisHeight, F.ax.charges_free, Pi.zero_apply, sub_zero,
      ← D.deg_u d i, mul_assoc, mul_div_cancel₀ _ m'.ne', mass]

variable [Scope.SunAPI]

lemma Filled.g (h : D.Filled d M) {X} (hx : X ∈ (D.g F.free i).dom) :
    D.g M i X = D.g F.free i X + B.D.deg d i * D.glint i d M X := by
  rw [g_eq, g_eq, F.ord.pot_J (D.phys_nn h.nonneg) h.near hx, mul_add, ← mul_assoc, D.deg_u]
  rcases (B.D.deg_nonneg h.nonneg i).eq_or_lt with m|m
  · rw [← m, Pi.zero_apply, zero_mul, zero_mul]
  rw [← D.lens_eq h.nonneg m, ← h.pane_val m, ((D.window ..).vf 1).J_view]
  simp only [show (1 : PosReal).val = 1 from rfl, one_mul]; rfl

variable (D)

lemma g_cup (hd : 0 ≤ d) {y} (hy : F.Actual y) {X} (hx : X ∈ (D.g F.free i).dom) :
    D.g (D.cup d y) i X = D.g F.free i X + B.D.deg d i * D.spark i d X y := by
  rw [(D.filled_cup hd y).g hx]
  rcases (B.D.deg_nonneg hd i).eq_or_lt with m|m
  · rw [← m, Pi.zero_apply, zero_mul, zero_mul]
  have p : D.pane i d (D.cup d y) = D.tint i d y :=
    BTWin.ext (((D.filled_cup hd y).pane_val m).trans (D.pt_cup hd m hy))
  rw [glint, p, spark]

lemma window_rank (i d) : rk (⊤ : D.Window i d) = 1 := by
  rw [← D.tint_top, D.tint_rank, F.basic.rk_top]

lemma view_pair_lip (z : D.Window i d) (X Y) :
    pairing (D.view i d X) (.ind z) - pairing (D.view i d Y) (.ind z) ≤ dist X Y := by
  have l : dist (Score2.ind z) 0 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← pairing_self, Score2.pairing_eq, one_pow]
    change (Score.ind z).pair (.ind z) ≤ 1
    rw [Score.ind_pair_ind]
    exact (rk_mono le_top).trans_eq (D.window_rank ..)
  exact (le_abs_self _).trans <| (abs_pairing_sub_le ..).trans <|
    (mul_le_of_le_one_right dist_nonneg l).trans (D.view_dist ..)

lemma spark_lip (i d X Y y) :
    D.spark i d X y - D.spark i d Y y ≤ dist X Y :=
  D.view_pair_lip _ _ _

omit [Scope.RoomAPI] in
lemma spark_zero (i d y) : D.spark i d 0 y = 0 := by simp [spark, D.view_zero]

variable {D}

lemma Filled.slope (h : D.Filled d M) {X k} (s : (D.g F.free i).SlopeLe X k) :
    (D.g M i).SlopeLe X (k + B.D.deg d i) := by
  have m : 0 ≤ B.D.deg d i := B.D.deg_nonneg h.nonneg i
  refine ⟨(D.g_dom F.free M i) ▸ s.mem, add_nonneg s.nonneg m, fun Y hy => ?_⟩
  rw [D.g_dom M F.free] at hy
  rw [h.g hy, h.g s.mem, add_sub_add_comm, ← mul_sub, add_mul]
  exact add_le_add (s.le hy) (mul_le_mul_of_nonneg_left
    ((D.view_pair_lip ..).trans_eq (dist_comm ..)) m)

lemma Filled.mild (h : D.Filled d M) {x k} (m : D.Safe x k) :
    D.Mild M x (fun i => k + B.D.deg d i) :=
  fun i => h.slope (m i)

lemma Filled.pay_le (h : D.Filled d M) (hf : M.FiniteChi) :
    D.pay M ≤ B.D.deg d false * B.D.deg d true := by
  have s (i) : (D.g M i).SlopeLe 0 (B.D.deg d i) := by
    simpa using h.slope (D.fine_zero.fit i)
  exact reserve_le (D.reserve hf) (s false) (s true)

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
