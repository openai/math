module
public import OAI.NumberTheory.EllipticRank.Gate.Measure
public import OAI.NumberTheory.EllipticRank.Gate.Hop.Equilibrium
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Hop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing Wind Gems Apex
open scoped Classical

namespace Stage
variable (t : Stage)

private theorem inner_coord (i c k)
    (u y : ℝ)
    (hu : |u - t.cen (t.prev i) c k| ≤ (1-t.guard)*t.span c k / 2)
    (hy : |y - t.hop i k / t.v| ≤ t.eps * t.margin / t.v / 2) :
    |(1-t.v)*u + t.v*y - t.cen i c k| < t.span c k / 2 := by
  have fuel : |t.v*y - t.hop i k| ≤ t.eps*t.margin/2 := by
    rw [← mul_div_cancel₀ (t.hop i k) t.v_pos.ne', ← mul_sub, abs_mul]
    gpay geometry t [hy]
  have ub : |u| ≤ 10*t.M := by
    gpay geometry t [hu,t.cen_bdd (t.prev i) c k,t.span_bdd c k]
  have cut : |t.v*u| ≤ t.guard*t.span c k / 10 := by
    gpay geometry t [ub,t.span_bdd c k]
  have cut' : |t.v*y - t.hop i k| < t.guard*t.span c k / 10 := by
    gpay geometry t [fuel,t.span_bdd c k]
  rw [t.cen_prev]
  cash only [hu,cut,cut']

theorem inner_mix (i c)
    (u y)
    (hu : u ∈ t.trimSite (t.prev i) c)
    (hy : y ∈ t.fuelSite i) :
    (1-t.v) • u + t.v • y ∈ interior (t.site i c : Set (Slope (Axis t.d))) := by
  rw [t.site_rect,rect_interior]
  rw [← SetLike.mem_coe, t.trim_rect] at hu
  exact fun k => inner_coord t i c k _ _ (hu k) (hy k)

variable {r : Shard} (a : Shape (t.g r))

abbrev before : t.RowLabel r ≃ t.RowLabel r :=
  Equiv.prodCongr (.refl _) t.prev

abbrev prevWire : t.Wire a ≃ t.Wire a :=
  Equiv.prodCongr t.before (.refl _)

/-- Full physical hop activation problem. -/
abbrev hopAct : Problem (Axis t.d) where
  X := t.Wire a
  Y := t.RowLabel r
  Z := t.Wire a
  sx := t.air a
  sy y := t.fuelSite y.2
  sz := t.air a
  edge x y z := x = t.prevWire a z ∧ y = z.1

/-- Use all edges (one per output wire) and input cores. -/
abbrev cert : Hop.Cert (t.hopAct a) where
  q := t.s ^ 10
  δ := t.v
  I := t.Wire a
  x := t.prevWire a
  y := Prod.fst
  z := id
  K w := t.focus a (t.prevWire a w)

open MeasureTheory

theorem trim_mass_upper (i c) : (t.trimSite i c).mass ≤ (t.site i c).mass :=
  measureReal_mono (t.trim_le i c)

private theorem cert_fiber (y : t.RowLabel r) :
    (∑ᶠ i : {i // (t.cert a).y i = y}, ((t.cert a).K i.val).mass) ≤ 2*t.mu a := by
  let j := t.prev y.2
  let e : a.slot ≃ {i // (t.cert a).y i = y} :=
    ⟨fun z => ⟨(y,z),rfl⟩,fun w => w.val.2,fun _ => rfl, by
      rintro ⟨⟨y',z⟩,h⟩
      change y' = y at h
      cases h; rfl⟩
  calc
    _ = ∑ᶠ z : a.slot, (t.trimSite j (a.cell z)).mass := by
      symm
      exact FSum.equiv e (fun _ => rfl)
    _ ≤ _ := (FSum.le (fun z : a.slot => trim_mass_upper t j (a.cell z))).trans
      (t.mass_single a j)

theorem hop_act_range :
    (t.hopAct a).Range ((1-t.s^10)*t.v) ((1+t.s^10)*t.v) := by
  rintro _ _ z ⟨rfl,rfl⟩ p hp q hq h u
  have b : |q none / t.v - 1| ≤ t.s^10 :=
    (t.hop_range hp hq h u).trans (by gpay geometry t)
  constructor <;> cash only [b,t.v_pos]

theorem hop_cert (h : a.vol ≤ t.I.H^2) :
    (t.cert a).Valid (t.s⁻¹ ^ 8) where
  δ_pos := t.v_pos
  δ_le := by change t.v ≤ t.s^10; gpay geometry t
  q_le := by change t.s^10 ≤ _; gpay geometry t
  range := t.hop_act_range a
  match_edge _ := ⟨rfl,rfl⟩
  diagonal i j y e := by
    have : i = j := (t.prevWire a).injective e.1
    subst j; exact ⟨rfl,e.2.symm⟩
  subset _ := t.trim_le ..
  mix _ u hu y hy := t.inner_mix _ _ _ _ hu hy
  load y := by
    refine (mul_le_mul_of_nonneg_left (cert_fiber t a y) (by positivity)).trans ?_
    change _ ≤ t.s ^ 10 * (t.fuelSite y.2).mass / t.v
    rw [t.mu_eq]
    gpay both t [h,t.W_pos,t.W_fuel y.2,
      show 1 ≤ t.width from t.width_ge,a.vol_nonneg]

theorem hop_activates (h : a.vol ≤ t.I.H^2) :
    Hop.Activates (t.hopAct a) (t.s⁻¹ ^ 8)
      ((1-t.s^2) * Real.log 2 * ∑ᶠ x, (t.air a x).mass) := by
  refine ⟨_, t.hop_cert a h, ?_⟩
  have loss : 1-t.s^2 ≤ (1-10^4*t.s^10)*(1-t.s^3) := by
    have H : 10^4*t.s^10+t.s^3 ≤ t.s^2 := by gpay geometry t
    cash only [H,t.s_pos]
  have nn : 0 ≤ ∑ᶠ x, (t.air a x).mass :=
    finsum_nonneg (fun x => (Sector.mass_pos _).le)
  have ok : 0 ≤ 1-10^4*t.s^10 := by gpay geometry t
  change _ ≤ (1-10^4*t.s^10)*Real.log 2 *
    (∑ᶠ w, (t.focus a (t.prevWire a w)).mass)
  calc
    _ ≤ (1-10^4*t.s^10)*(1-t.s^3)*Real.log 2 *
        ∑ᶠ x, (t.air a x).mass := by gcongr
    _ ≤ _ := by
      rw [mul_right_comm _ (1-t.s^3),mul_assoc _ (1-t.s^3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_finsum]
      refine (FSum.le (fun x : t.Wire a => t.trim_mass x.1.2 (a.cell x.2))).trans ?_
      exact le_of_eq (FSum.equiv (t.prevWire a) (fun _ => rfl)).symm
