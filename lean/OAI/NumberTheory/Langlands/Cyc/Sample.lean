module

public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.BLine.Rigidity

/-!
# Sampling on the cyclotomic disk

Exhibits finitely many jump points of distinct depths, in any sample set of
unbounded depth. They let one control a subharmonic test (with widths) on
any smaller punctured disk. This gives the sampling input to `axes:jump`
in P5. Doesn't address the separate characterization of all sampling sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open BLine hiding Disk

variable (p : ℕ) [Fact p.Prime]

def scale : Scale := ⟨_, psub p⟩

abbrev band (b : ℝ) : Set (BLine (K p)) := (scale p).band b

/-- Potential identity through arbitrary finite cap. -/
class PotentialLaw : Prop where
  potential {a : K p} (ha : Good a) {L : ℝ} (hL : v a ≤ L) :
    ∃ U : Potential (K p) (scale p) L (v a),
      ∀ {z : K p}, Disk z → ∀ q ≤ L, (q ≤ U.u (pt z) ↔ Contact q z a)

/-- A budget and finite list of samples sufficient for estimates on all
depths ≥D and widths in (0, T]. Needs test on depths >b and widths up to c*cap,
and the jump inequality on widths < c*(capped contact with a sample). -/
structure Jumps (b D c T : ℝ) where
  n : ℕ
  x : Fin n → K p
  good : ∀ i, Good (x i)
  cap : ℝ
  room : Scale.Room b D c T cap (fun i => v (x i))

variable {p} {z : K p}

@[simp] theorem scale_v (x : BLine (K p)) : (scale p).v x = depth x := rfl

@[simp] theorem band_zero : band p 0 = punct p := by
  ext x
  exact and_congr_right (fun hx => (scale p).dep_pos hx)

variable {b D c T : ℝ}

theorem band_subset (hb : 0 ≤ b) : band p b ⊆ punct p :=
  by rw [← band_zero]; exact (scale p).band_anti hb

theorem pt_mem_band (hb : 0 ≤ b) :
    pt z ∈ band p b ↔ Good z ∧ b < v z := by
  refine ⟨fun h => ⟨pt_mem_punct.mp (band_subset hb h), by simpa only [scale_v, depth_pt] using h.2⟩,
    fun ⟨h, h'⟩ => ⟨by simpa using h.norm_pos, by simpa⟩⟩

theorem exists_jumps (S : K p → Prop) (h : ∀ A : ℝ, ∃ x, S x ∧ A < v x)
    (hb : 0 < b) (hD : b < D) (hc : 0 < c) (hT : 0 < T) :
    ∃ J : Jumps p b D c T, ∀ i, S (J.x i) := by
  choose f hf hd using h
  let a : ℕ → K p := Nat.rec (f D) (fun _ x => f (v x))
  have hm : StrictMono (fun i => v (a i)) :=
    strictMono_nat_of_lt_succ (fun i => hd _)
  obtain ⟨n, hn⟩ := exists_nat_gt (T/(c/4)/(D-b))
  let x (i : Fin n) := a i.val
  have deep i : D ≤ v (x i) := (hd D).le.trans (hm.monotone (Nat.zero_le _))
  obtain ⟨L, hL⟩ := exists_gt (∑ i, v (x i))
  have many : T ≤ c/4 * (Fintype.card (Fin n) * (D-b)) := by
    rw [Fintype.card_fin]
    exact (div_le_iff₀' (by positivity : 0 < c/4)).mp
      ((div_le_iff₀ (sub_pos.mpr hD)).mp hn.le)
  refine ⟨⟨n, x, fun i => vpos_good ((hb.trans hD).trans_le (deep i)), L,
    ⟨hb, hD, hc, hT, hm.injective.comp Fin.val_injective, deep, many, hL⟩⟩, ?_⟩
  intro i
  change S (a i.val)
  cases i.val <;> exact hf _

namespace Jumps

variable (J : Jumps p b D c T)

/-- Terminal test bounds (positive widths strictly less than c times
capped contact). -/
def Hits (f : K p → ℝ → ℝ) : Prop :=
  ∀ i z, Good z → b < v z → ∀ q ≤ J.cap, Contact q z (J.x i) →
    ∀ t ∈ Set.Ioo 0 (c*q), f z t ≤ 0

variable [PotentialLaw p] {f : K p → ℝ → ℝ}

theorem budget (hs : J.Hits f) (hD : D ≤ v z)
    {t E : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hf : WidthBudget (band p b) (c*J.cap) f z t E) : f z t ≤ E := by
  choose U hU using fun i => PotentialLaw.potential (J.good i) (J.room.below i).le
  have hz : Good z := vpos_good ((J.room.outer.trans J.room.inner).trans_le hD)
  refine J.room.budget U f ?_ hz.ne (by simpa) ht hf
  intro i y hy
  obtain ⟨hg, hb⟩ := (pt_mem_band J.room.outer.le).mp hy
  have hl := (U i).le _ ((scale p).band_anti J.room.outer.le hy)
  exact hs i y hg hb _ hl ((hU i hg.disk _ hl).mp le_rfl)

theorem sample (hf : WidthTest (band p b) (c*J.cap) f)
    (hs : J.Hits f) (hD : D ≤ v z)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : f z t ≤ 0 :=
  J.budget hs hD ht (hf.budget z t)

end Jumps

/-- Classical accuracy through depth `q`. The same depth units as `v`. -/
def Near (q : ℝ) (z a : K p) := dist z a ≤ (scale p).rad q

theorem Good.rad (h : Good z) : (scale p).rad (v z) = ‖z‖ := by
  rw [Scale.rad, v, mul_neg, neg_neg]
  change Real.exp (_ / ((p : ℝ)-1)) = _
  rw [mul_div_cancel_left₀ _ (psub p).ne', Real.exp_log h.norm_pos]

theorem Near.mono {a : K p} (h : Near D z a) (hD : b ≤ D) : Near b z a :=
  le_trans h ((scale p).rad_anti.antitone hD)

theorem Near.v_eq {a : K p} (h : Near D z a) (ha : Good a) (hD : v a < D) :
    v z = v a := by
  have hlt : dist z a < ‖a‖ := (lt_of_le_of_lt h ((scale p).rad_anti hD)).trans_eq ha.rad
  have he := eval_of_lt_dist (show pt z a < dist a 0 by simpa)
  have hn : ‖z‖ = ‖a‖ := by simpa using he
  rw [v, v, hn]

theorem Near.good {a : K p} (h : Near D z a) (ha : Good a) (hD : v a < D) : Good z :=
  vpos_good ((h.v_eq ha hD).symm ▸ ha.vpos)

/-- Rigidity with target depths `v` and probes at bounded relative
depths on classical disks. -/
theorem rigidity {f : K p → ℝ} (hf : WPSHOn (punct p) f)
    (hb : ∃ M : ℝ, ∀ z, Good z → f z ≤ M * v z)
    (c : ℝ)
    (hp : ∀ b > c, ∃ R > (1 : ℝ), ∀ D : ℝ,
      ∃ a, D < v a ∧ ∀ y, Near (R*v a) y a → f y ≤ b * v a)
    (hz : Good z) : f z ≤ c * v z := by
  have he (a : K p) : (scale p).v (pt a) = v a := by rw [scale_v, depth_pt]
  have hm (a : K p) : pt a ∈ (scale p).band 0 ↔ Good a :=
    show pt a ∈ band p 0 ↔ _ by rw [band_zero, pt_mem_punct]
  rw [← band_zero] at hf
  rw [← he]
  refine Scale.rigidity hf ?_ c ?_ ((hm z).mpr hz)
  · simpa only [hm, he]
  · intro b h
    obtain ⟨R, hR, hp⟩ := hp b h
    obtain ⟨C, hC⟩ := exists_gt R
    refine ⟨C, zero_lt_one.trans (hR.trans hC), ?_⟩
    intro D hD
    obtain ⟨a, ha, hf⟩ := hp D
    have hg := vpos_good (hD.trans ha)
    have hL := lt_mul_of_one_lt_left hg.vpos (hR.trans hC)
    have hr := mul_lt_mul_of_pos_right hC hg.vpos
    refine ⟨_, ha, C*v a, le_rfl, (scale p).poles (fun _ : Unit => a)
      (fun _ => hg.rad.symm) hL.le, hL, _, hr, ?_⟩
    intro y _ hy
    apply hf
    have ht := ((scale p).le_poles_iff _ _ _ _ hr.le).mp hy.le
    simpa [Near] using ht

end OAI.NumberTheory.Langlands.Cyc
