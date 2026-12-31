module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
Symmetric wide rails from loose oscillator bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

open World

variable [Finite L] [∀ n, Finite (Ls n)]
variable {c : LocalScene p N} {K : Kit c.s p N L} {o : Var} {t r s d : ℝ}

omit [Finite L] [∀ n, Finite (Ls n)] in
private lemma live {b} (h : Peg c K t r b o) (hg : K.Good) (hs : |s-t| < r) :
    K.Live s (VCut.X o) := by
  have ha : o ∈ K.osc.active s := ⟨h.mem,by
    rw [Port.Active,h.lo,h.hi]
    constructor <;> linarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2]⟩
  have e : VCut.X o = K.osc.coord s true o := by
    have eh : K.osc.power o = VCut.X o := by
      rw [Osc.power_eq,h.delta,add_zero]
      rfl
    funext l
    simp [Osc.coord,eh]
    exact fun _ => rfl
  rw [e]
  exact hg.toGood.live_coord ha true

variable [Process] [Helpers] [GateAPI] [Nontrivial N]

private lemma supply (P : Probe c.D.data L)
    (h : Peg c K t r (-1 - r*d) o) (hg : K.Good) (hs : |s-t| < r) :
    Supply c P K (0,s) (VCut.X o) (-1 - |s-t| *d) := by
  let S (a b) := Supply c P K (0,a) (VCut.X o) b
  have hc : S t (-1) := Charge.of_stock hg h.center
  have eh : K.osc.power o = VCut.X o := by
    rw [Osc.power_eq,h.delta,add_zero]; rfl
  have ends : S (t-r) (-1-r*d) ∧ S (t+r) (-1-r*d) := by
    have gw := GateAPI.law c P K
    have h1 := (gw.supply_row hg h.mem).lower h.row
    have h2 := (gw.supply_power hg h.mem).lower h.power
    rw [eh] at h2
    rw [← h.lo,← h.hi, Port.lo,Port.hi]
    exact ⟨(min_choice ..).elim (fun e => e.symm ▸ h1) (fun e => e.symm ▸ h2),
      (max_choice ..).elim (fun e => e.symm ▸ h1) (fun e => e.symm ▸ h2)⟩
  have hr := (abs_nonneg _).trans_lt hs
  let u := |s-t| /r
  have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold u; positivity,(div_le_one hr).mpr hs.le⟩
  have e : u*r = |s-t| := div_mul_cancel₀ _ hr.ne'
  obtain ⟨a,ha,he⟩ : ∃ a, S a (-1-r*d) ∧ (1-u)*t+u*a = s := by
    rcases le_total s t with h'|h'
    · exact ⟨_,ends.1,by linarith [abs_of_nonpos (sub_nonpos.mpr h')]⟩
    · exact ⟨_,ends.2,by linarith [abs_of_nonneg (sub_nonneg.mpr h')]⟩
  rw [← e,show -1-u*r*d = (1-u)*(-1)+u*(-1-r*d) by ring, ← he]
  exact Supply.vertical_interp hc ha hu

variable {D : Stage p N κ} {w : World D} {r : Ω → ℝ} {o : Ω → Var}

/-- Tractability for our certificate proof. -/
def Smooth (w : World D) (t : ℝ) (x : Raw p Ls) :=
  w.Val t x (-1) ∧ w.Compact x

lemma smooth_of_peg (hr : Tendsto r D.U atTop)
    (h : ∀ᶠ i in D.U, Peg (D.c i) (w.k i) t (r i) (-1 - r i * d) (o i)) :
    Smooth w t (fun i => VCut.X (o i)) := by
  have h' (s) : w.Val s (fun i => VCut.X (o i)) (-1 - |s-t| * d) := by
    have hk := hr.eventually (eventually_gt_atTop |s-t|)
    refine Full.val (Has.full (Afford.of_charge ?_)) ?_
    · filter_upwards [w.good,h,hk] with i hg hi he using supply _ hi hg he
    · filter_upwards [w.good,h,hk] with i hg hi he using live hi hg he
  refine ⟨by simpa using h' t, ⟨t,-1,-d,d,fun s hs => ?_,fun s hs => ?_⟩⟩
  · simpa only [mul_neg,neg_mul,abs_of_nonpos (sub_nonpos.mpr hs)] using h' s
  · simpa [abs_of_nonneg (sub_nonneg.mpr hs)] using h' s

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
