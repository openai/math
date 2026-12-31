module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Support
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Budget via measured and sample limits

At fixed t, scaling l and z, the raw support comparison as seen through
Loeb samples has a limit expressed through pointwise rays. Sending z to
infinity gives pairing in Tits fibers. Then send t to infinity, to
recover the J terms. Only countably many comparisons are needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory _root_.Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

section Pairing

variable {B : LMS C} (D : B.TitsSystem) {A : Row C}

theorem solar_pairing (x y : D.space A) :
    Tendsto (fun z => pairing (D.solar (dilate z x)) (D.solar (dilate z y)) / z^2)
      atTop (𝓝 (pairing x y)) := by
  have d (a b : D.space A) :
      Tendsto (fun z => (dist (D.solar (dilate z a)) (D.solar (dilate z b)) / z) ^ 2)
        atTop (𝓝 (dist a b ^ 2)) := by
    simpa only [D.eval, D.iso.dist_eq] using
      ((D.iso a).tendsto_ratio (D.iso b) 0 0).pow 2
  refine ((((d x 0).add (d y 0)).sub (d x y)).div_const 2).congr ?_
  intro z
  simp only [pairing, dilate_zero, Solar.map_zero, div_pow]
  ring

theorem solar_pairing_scaled (x y : D.space A) {l N : ℝ} (hl : 0 < l) (hN : 0 < N) :
    Tendsto (fun z => N / (z^2 * l) *
      pairing (D.solar (dilate (z*l) x)) (D.solar (dilate (z/N) y)))
      atTop (𝓝 (pairing x y)) := by
  have h := (solar_pairing D (dilate l x) (dilate N⁻¹ y)).const_mul (N/l)
  have hi := (inv_pos.mpr hN).le
  rw [pairing_dilate _ _ hl.le, pairing_dilate_right _ _ hi,
    show N/l * (l * (N⁻¹ * pairing x y)) = pairing x y by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with z hz
  rw [dilate_dilate _ hz hl.le, dilate_dilate _ hz hi, ← div_eq_mul_inv]
  ring

end Pairing

/-- Pointwise Tits disintegration. -/
structure Screen (S : Station P L) (i : I) where
  tits (e : P.Sample i) : ((S.D i).site e).TitsSystem
  d : (S.M i).Disintegration (P.ν i) (fun e => (tits e).space)
  ray {A} (x : S.M i A) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ e ∂P.ν i,
      (S.D i).d.rep (S.solar i (dilate t x)) e = (tits e).solar (dilate t (d.rep x e))

namespace Test
variable [Fintype I] {S : Station P L} {q : P.Menu} {A : Row C} {s : P.stack}
variable (T : Test S q A s)
variable (D : Screen S i)

def pair (e : P.Sample i) :=
  pairing (D.d.rep (T.U i) e) (D.d.rep (T.V T.H i) e)

def short (e : P.Sample i) (l z : ℝ) :=
  T.N / (z^2 * l) *
    pairing ((D.tits e).solar (dilate (z*l) (D.d.rep (T.U i) e)))
      ((D.tits e).solar (dilate (z/T.N) (D.d.rep (T.V T.H i) e)))

variable [Nonempty I]

theorem short_tends (e) {l} (hl : 0 < l) :
    Tendsto (T.short D e l) atTop (𝓝 (T.pair D e)) :=
  solar_pairing_scaled (D.tits e) _ _ hl T.pos

theorem support_tends {l z} (hl : 0 < l) (hz : 0 < z) :
    ∀ᵐ e ∂P.ν i, Tendsto (fun r => T.support l z (seed e r)) P.V.f
      (𝓝 (T.short D e l z)) := by
  have h₁ := (mul_pos hz hl).le
  have h₂ := (div_pos hz T.pos).le
  have x := T.link_w i h₁
  have y := T.link_v_dilate i T.bH (z/T.N)
  have o := T.link_o i
  filter_upwards [(S.D i).sample_dist x o, (S.D i).sample_dist y o,
    (S.D i).sample_dist x y, (S.D i).d.rep_zero (L.cell A s),
    D.ray (T.U i) _ h₁, D.ray (T.V T.H i) _ h₂] with e dx dy dxy hz hx hy
  rw [hz] at dx dy
  rw [hx] at dx dxy
  rw [hy] at dy dxy
  exact ((((dx.pow 2).add (dy.pow 2)).sub (dxy.pow 2)).div_const 2).const_mul _

private abbrev Z (n : ℕ) := (n : ℝ) + 1
private theorem Z_top : Tendsto Z atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem compare_pair {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᵐ e ∂P.ν i, T.cost - T.pair D e + T.systemFee t ≤ T.c + ε := by
  obtain ⟨l, hl, h⟩ := T.compare_support i ht hε
  have a (n : ℕ) :
      ∀ᵐ e ∂P.ν i, T.cost - T.short D e l (Z n) + T.systemFee t ≤ T.c + ε := by
    have hz : 1 ≤ Z n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hz' := zero_lt_one.trans_le hz
    filter_upwards [T.support_tends D hl hz', h _ hz'] with e hs he
    exact le_of_tendsto ((hs.const_sub _).add (T.fee_tends ht.le hz)) he
  filter_upwards [ae_all_iff.mpr a] with e he
  exact le_of_tendsto ((((T.short_tends D e hl).comp Z_top).const_sub _).add_const _)
    (Eventually.of_forall he)

theorem compare_price [JTheory.{0}] :
    ∀ᵐ e ∂P.ν i, T.price - T.pair D e ≤ T.c - T.cost := by
  have h (n : ℕ) : 0 < Z n := by unfold Z; positivity
  filter_upwards [ae_all_iff.mpr (fun n => T.compare_pair D (h n) (inv_pos.mpr (h n)))] with e he
  have a : T.cost - T.pair D e + T.price ≤ T.c + 0 :=
    le_of_tendsto_of_tendsto ((T.systemFee_tends.comp Z_top).const_add _)
      ((tendsto_inv_atTop_zero.comp Z_top).const_add _) (Eventually.of_forall he)
  linarith only [a]

end Test

theorem Station.budget [Fintype I] [Nonempty I] [JTheory.{0}]
    (S : Station P L) (hD : ∀ i, Nonempty (Screen S i))
    (q : P.Menu) (h : q.Valid) :
    S.world.Budget q := by
  refine ⟨S.requests h, fun hx => S.requests_complete h hx, fun e he i => ?_⟩
  obtain ⟨D⟩ := hD i
  refine ⟨_, _, _, _, _, D.d, fun p => (D.tits p).cone, fun p => (D.tits p).pure inferInstance, ?_⟩
  intro A f y sf rf sy ry s X c hX g
  obtain ⟨x, hx, hX⟩ := hX
  obtain ⟨G, hG⟩ := S.cell_aut g
  let T : Test S q A s := ⟨h, e, he, c, x, hx, X, hX, f, y, sf, sy, rf, ry, g, G, hG⟩
  exact T.compare_price D

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
