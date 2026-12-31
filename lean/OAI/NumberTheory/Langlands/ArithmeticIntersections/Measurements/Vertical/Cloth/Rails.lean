module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
The fresh oscillator rails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter
open MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable {J : Type} [Finite L] [∀ n, Finite (Ls n)] [Fintype J]
variable {D : Stage p N κ} {w v : World D} {f : Loom J}

open Literal

namespace Cloth

variable (C : Cloth w f) (b : ℝ) (j : J)

lemma sight : (C.over b).Sight Set.univ (C.x j) := by
  intro k
  filter_upwards [C.tax_good b,w.good,C.pad_fresh,C.grows.eventually (eventually_gt_atTop (k:ℝ))]
    with n hp hk hf hs t _ ht
  exact hp.live_over hk hf j (Loom.active j (ht.trans_lt hs))

variable [Process] [Helpers] [Nontrivial N]

private lemma interpolate {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
    {z : Signal p L} {s t u d k : ℝ} (hs : s ∈ Set.Icc t u)
    (h : Supply c P K (0,t) z (d-t*k))
    (h' : Supply c P K (0,u) z (d-u*k)) :
    Supply c P K (0,s) z (d-s*k) := by
  rw [← segment_eq_Icc (hs.1.trans hs.2)] at hs
  obtain ⟨a,r,ha,hr,he,rfl⟩ := hs
  obtain rfl : a = 1-r := by linarith
  rw [smul_eq_mul,smul_eq_mul,
    show d-((1-r)*t+r*u)*k = (1-r)*(d-t*k)+r*(d-u*k) by ring]
  exact h.vertical_interp h' ⟨hr,by linarith⟩

variable [GateAPI]

private lemma piece (t k : ℝ) (hk : (t ≤ 0 ∧ k = f.lo j) ∨ (0 ≤ t ∧ k = f.hi j)) :
    (C.over b).Val t (C.x j) ((f.d j+b)-t*k) := by
  apply World.Full.val _ ((C.sight b j).liveAt (Set.mem_univ _))
  apply World.Has.full
  apply World.Afford.of_charge
  filter_upwards [C.tax_good b,(C.over b).good,C.pad_fresh,
    C.grows.eventually (eventually_gt_atTop |t|)] with n hp hg hf ht
  let P := C.tax b n
  let K := P.kit (D.c n) (Ls n)
  let S (r d) := Supply (D.c n) (D.bg n) K (0,r) (C.x j n) d
  have center : S 0 (f.d j+b) :=
    Charge.of_stock (hp.kit _) (P.kit_full _ j)
  have G := GateAPI.law (D.c n) (D.bg n) K
  have hm : P.name j ∈ K.osc.dom := P.name_mem j
  have hr := G.supply_row (hp.kit _) hm
  have hv := G.supply_power (hp.kit _) hm
  have he : K.osc.power (P.name j) = C.x j n := by
    rw [Osc.power_eq]
    simp [K]
    rfl
  rw [he] at hv
  rw [show K.osc.port (P.name j) = P.port j by simp [K]] at hr hv
  change S _ _ at hr hv
  have ends : S (-C.span n) (f.d j+b - (-C.span n)*f.lo j) ∧
      S (C.span n) (f.d j+b - C.span n*f.hi j) := by
    simp only [P,tax,pad,Pad.tax,Loom.frame,Loom.port,Loom.near,Loom.far] at hr hv
    by_cases h : 0 < f.lo j
    · rw [ite_eq_left h,ite_eq_left h] at hr hv
      constructor
      · convert hr using 1; ring
      · convert hv using 1; ring
    · rw [ite_eq_right h,ite_eq_right h] at hr hv
      constructor
      · convert hv using 1; ring
      · convert hr using 1; ring
  have hgoal : S t (f.d j+b - t*k) := by
    rcases hk with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact interpolate ⟨(abs_lt.mp ht).1.le,h⟩ ends.1 (by rw [zero_mul,sub_zero]; exact center)
    · exact interpolate ⟨h,(abs_lt.mp ht).2.le⟩ (by rw [zero_mul,sub_zero]; exact center) ends.2
  exact Charge.extend hgoal (hf.tax b).sub_over hg

lemma rails : (C.over b).Rails (C.x j) (f.lo j) (f.hi j) (f.d j+b) :=
  ⟨fun s hs => by rw [sub_zero]; exact C.piece _ _ _ _ (Or.inl ⟨hs,rfl⟩),
    fun s hs => by rw [sub_zero]; exact C.piece _ _ _ _ (Or.inr ⟨hs,rfl⟩)⟩

end Cloth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
