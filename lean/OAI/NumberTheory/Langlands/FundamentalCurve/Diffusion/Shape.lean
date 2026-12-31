module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Cover
public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Germ

/-!
# Triangle bills and lattice identities
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G]

/-- Permute coordinates if needed to place the active one first. -/
def Axis.activeFirst {α : Type*} (i : Axis) (z : α × α) : α × α :=
  i.pair z.1 z.2

@[simp] theorem Axis.activeFirst_pair {α : Type*} (i : Axis) (a b : α) :
    i.activeFirst (i.pair a b) = (a,b) := by cases i <;> rfl

/-- Height hypothesis (without right derivatives). -/
structure ShapeBound (c : Profile G) (h : Shape(G)) : Prop where
  cont : Continuous h
  nonneg : 0 ≤ h
  cap (i : Axis) (x y) : h (i.pair x y) ≤ scale x * c x

namespace Frame

variable (F : Frame G)

/-- Evaluate coordinate pair along the i-path. -/
def walk (i : Axis) (j : Fin F.n) (s : ℝ) (z : TimeGroup G × TimeGroup G) :=
  let p := i.activeFirst z
  i.pair (i.move (F.path j s) p.2 p.1) p.2

def D (i : Axis) (h : Shape(G)) (j : Fin F.n) (z : TimeGroup G × TimeGroup G) : ℝ :=
  speed (fun s => h (F.walk i j s z)) (h z)

structure Valid (c : Profile G) (h : Shape(G)) : Prop extends ShapeBound c h where
  rate (i : Axis) (j : Fin F.n) (z) : Rate (fun s => h (F.walk i j s z)) (h z) (F.D i h j z)

def bill (i : Axis) (h : Shape(G)) : Shape(G) :=
  fun z => h z * (∑ j, (F.D i h j z)^2) / (2 * scale z.1 * scale z.2)

/-- Finite-difference variant used before passing to the limit in lower bills. -/
def billStep (i : Axis) (h : Shape(G)) (s : ℝ) : Shape(G) :=
  fun z => (∑ j,
    min (h z) (h (F.walk i j s z)) * ((h (F.walk i j s z) - h z) / s)^2)
    / (2 * scale z.1 * scale z.2)

namespace Valid

variable {F} {c : Profile G} {h k : Shape(G)}

theorem sup (p : F.Valid c h) (q : F.Valid c k) : F.Valid c (h ⊔ k) where
  cont := p.cont.max q.cont
  nonneg := p.nonneg.trans le_sup_left
  cap i x y := max_le (p.cap i x y) (q.cap i x y)
  rate i j z := by
    rcases (p.rate i j z).sort (q.rate i j z) with ⟨_,r,_⟩ | ⟨_,r,_⟩
    all_goals exact r.saved

theorem inf (p : F.Valid c h) (q : F.Valid c k) : F.Valid c (h ⊓ k) where
  cont := p.cont.min q.cont
  nonneg := le_inf p.nonneg q.nonneg
  cap i x y := (min_le_left ..).trans (p.cap i x y)
  rate i j z := by
    rcases (p.rate i j z).sort (q.rate i j z) with ⟨_,_,r⟩ | ⟨_,_,r⟩
    all_goals exact r.saved

theorem bilaw (p : F.Valid c h) (q : F.Valid c k) (i) (z) :
    F.bill i (h ⊔ k) z + F.bill i (h ⊓ k) z = F.bill i h z + F.bill i k z := by
  unfold bill
  rw [← add_div, ← add_div]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ => ?_)
  rcases (p.rate i j z).sort (q.rate i j z) with ⟨e,r,t⟩ | ⟨e,r,t⟩
  · rw [show F.D i (h ⊔ k) j z = _ from r.speed_eq,
      show F.D i (h ⊓ k) j z = _ from t.speed_eq,
      Pi.sup_apply, Pi.inf_apply, sup_eq_left.mpr e, inf_eq_right.mpr e]
  · rw [show F.D i (h ⊔ k) j z = _ from r.speed_eq,
      show F.D i (h ⊓ k) j z = _ from t.speed_eq,
      Pi.sup_apply, Pi.inf_apply, sup_eq_right.mpr e, inf_eq_left.mpr e, add_comm]

theorem billStep_nonneg (p : F.Valid c h) (i s z) : 0 ≤ F.billStep i h s z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg
      (le_min (p.nonneg _) (p.nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (scale_pos _).le) (scale_pos _).le)

theorem billStep_lim (p : F.Valid c h) (i z) :
    Tendsto (fun s => F.billStep i h s z) (𝓝[>] 0) (𝓝 (F.bill i h z)) := by
  unfold billStep bill
  rw [Finset.mul_sum]
  refine Tendsto.div_const (tendsto_finsetSum _ fun j _ => ?_) _
  have hr := p.rate i j z
  have hm := (tendsto_const_nhds (x := h z)).min hr.tendsto
  rw [min_self] at hm
  exact hm.mul (Tendsto.pow hr _)

end Valid
end Frame

def volumeDensity (h : Shape(G)) : Shape(G) :=
  fun z => (h z)^2 / (2 * scale z.1 * scale z.2)

omit [Group G] [TopologicalSpace G] [MeasurableSpace G] in
theorem volume_law (h k : Shape(G)) (z) :
    volumeDensity (h ⊔ k) z + volumeDensity (h ⊓ k) z =
      volumeDensity h z + volumeDensity k z := by
  unfold volumeDensity
  rw [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (h z) (k z) with e|e
  · rw [sup_eq_right.mpr e, inf_eq_left.mpr e, add_comm]
  · rw [sup_eq_left.mpr e, inf_eq_right.mpr e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
