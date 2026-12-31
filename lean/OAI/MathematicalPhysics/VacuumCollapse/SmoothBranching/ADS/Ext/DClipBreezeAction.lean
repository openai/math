module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Action on pen data; rotation apertures

Continuation of `Breeze`. We estimate widths including the observer
parameters. A trap with that argument for e.g. the nominal metric:
the rotation acts levered by spatial radius; use exact constancy
near spatial infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

noncomputable section

section
namespace Rotate.Iso
open Ultra ZoomCalc
open scoped Matrix

variable [Zoom] {w : ℝ}

private theorem azP {A : Type} {b : A → K} {P : (A → K) → Prop}
    (z : P fun _ => 0) (o : P fun _ => 1) (c : P fun t => (b t).cos)
    (s : P fun t => (b t).sin) (n : P fun t => -(b t).sin)
    (i j : Fin 4) : P (fun t => azMat (b t) i j) := by
  simp only [azMat, Matrix.of_apply]
  split <;> assumption

variable {A R : Type} [Reps A R] {U : Set A}

theorem azMat_lifts {b : A → K} (hb : LiftsOn b U) :
    LiftsOn (fun t => azMat (b t)) U :=
  LiftsOn.matrix <| azP (P := (LiftsOn · U)) (.const _) (.const _) hb.cos hb.sin hb.sin.neg

theorem pos_lifts {a b : A → K} {x : A → K4}
    (ha : LiftsOn a U) (hb : LiftsOn b U) (hx : LiftsOn x U) :
    LiftsOn (fun t => (az (a t) (b t)).pos (x t)) U := by
  simp only [pos, m_az, a_az]
  apply ((azMat_lifts hb).mulVec hx).add
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact ha
  all_goals exact LiftsOn.const 0

theorem azMat_arc [ElemTheory] {b : K → K} {y : K}
    (hb : Arc b) (h : Set.MapsTo b delta (disc 0 y)) :
    Arc (fun t => azMat (b t)) :=
  arc_matrix_iff.mpr <|
    azP (.const _) (.const _) ((hol_cos y).arc hb h) ((hol_sin y).arc hb h)
      ((hol_sin y).arc hb h).neg

theorem pos_arc [ElemTheory] {a b : K → K} {x : K → K4} {y : K}
    (ha : Arc a) (hb : Arc b) (hx : Arc x)
    (h : Set.MapsTo b delta (disc 0 y)) :
    Arc (fun t => (az (a t) (b t)).pos (x t)) := by
  simp only [pos, m_az, a_az]
  apply Arc.add
  · refine arc_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact .sum fun j _ =>
      (arc_matrix_iff.mp (azMat_arc hb h) i j).mul (hx.apply j)
  · apply arc_pi_iff.mpr
    intro i
    fin_cases i
    · exact ha
    all_goals exact Arc.const 0

/-! ## The lever-arm issue -/

variable {a b a' b' : K} {x y : K4}

private theorem cross {p q u v : K} (h : High w (p - q)) (hp : Price 0 p)
    (g : High w (u - v)) (gv : Price 0 v) :
    High w (p * u - q * v) := by
  rw [show p * u - q * v = p * (u - v) + (p - q) * v by ring]
  apply High.add
  · simpa only [zero_add] using hp.mul_high g
  · simpa only [add_zero] using h.mul_price gv

theorem pos_high_sub (ha : High w (a - a')) (hb : High w (b - b'))
    (hx : High w (x - y)) (h₁ : Price 0 (y 1)) (h₂ : Price 0 (y 2)) :
    High w ((az a b).pos x - (az a' b').pos y) := by
  obtain ⟨q, hw, hb⟩ := hb
  have hc := hb.cos_sub.high hw
  have hs := hb.sin_sub.high hw
  rw [pos_az, pos_az]
  rw [high_pi_iff] at hx ⊢
  simp only [Pi.sub_apply] at hx ⊢
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> simp only [Matrix.cons_val]
  · rw [add_sub_add_comm]
    exact (hx 0).add ha
  · rw [sub_sub_sub_comm]
    exact (cross hc (.cos _) (hx _) h₁).sub <| cross hs (.sin _) (hx _) h₂
  · rw [add_sub_add_comm]
    exact (cross hs (.sin _) (hx _) h₁).add <| cross hc (.cos _) (hx _) h₂
  · exact hx 3

theorem breeze_radius (a b : K) (x : K4) :
    Hall.radius ((az a b).pos x) = Hall.radius x := by
  rw [pos_az]
  unfold Hall.radius Hall.length
  apply congrArg
  simp only [dotProduct, Fin.sum_univ_three, Hall.spatialPart, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, Matrix.cons_val]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * b.sin_sq_add_cos_sq

end Rotate.Iso
end

section
namespace Breeze

open Rotate Ultra ZoomCalc
open scoped Matrix
variable [Zoom]

theorem price_of_radius {x : K4} (hx : Hall.radius x ≤ 6) (i : Fin 3) :
    Price 0 (x i.succ) := by
  have : |x i.succ| ≤ Hall.radius x := by
    apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
    rw [sq_abs]
    let f := Hall.spatialPart x
    have he (i) : 0 ≤ f i * f i := mul_self_nonneg _
    change _ ≤ K.sqrt (∑ j, f j * f j) ^ 2
    rw [K.sq_sqrt (Finset.sum_nonneg fun _ _ => he _), pow_two]
    exact Finset.single_le_sum (f := fun j => f j * f j)
      (fun _ _ => he _) (Finset.mem_univ i)
  exact (Price.ofNat 6).of_abs_le ((this.trans hx).trans (le_abs_self _))

variable {B S : Type} [Arcs B] [Reps B S] {w : ℝ}
local notation "Sk" => Fin 3 → K

/-- A field constant at spatial infinity retains its width after input
change by axial observers with parameters. -/
theorem width [ElemTheory] {f : K × K4 → B} (hf : UniformZ w f) {b : B}
    (hfar : ∀ a x, 6 ≤ Hall.radius x → f (a, x) = b) (hw : 0 ≤ w) :
    UniformZ w (fun p : (Sk) × K4 =>
      f (p.1 2, (Iso.az (p.1 0) (p.1 1)).pos p.2)) where
  lifts := hf.lifts.comp (.pair (LiftsOn.id.fst.apply _)
    (Iso.pos_lifts (LiftsOn.id.fst.apply _) (LiftsOn.id.fst.apply _) LiftsOn.id.snd))
      (Set.mapsTo_univ ..)
  hol p := by
    intro c hc hd
    let d := fun t => ((c t).1 2, (Iso.az ((c t).1 0) ((c t).1 1)).pos (c t).2)
    change Arc fun t => f (d t)
    by_cases h : ∃ t ∈ delta, Hall.radius (c t).2 ≤ 6
    · obtain ⟨t, ht, hr⟩ := h
      apply (hf.hol (d t)).arc
      · apply (hc.fst.apply _).pair
        apply Iso.pos_arc (y := p.1 1) (hc.fst.apply _) (hc.fst.apply _) hc.snd
        intro u hu
        have hz : High w (c u - p) := hd hu
        exact (hz.fst.apply _).mono hw

      intro u hu
      have hz : High w (c u - c t) := by
        rw [← sub_sub_sub_cancel_right (c u) (c t) p]
        exact High.sub (hd hu) (hd ht)
      exact (hz.fst.apply 2).pair (Iso.pos_high_sub (hz.fst.apply _) (hz.fst.apply _)
        hz.snd (price_of_radius hr 0) (price_of_radius hr 1))
    apply (Arc.const b).congr
    intro t ht
    apply Eq.symm
    apply hfar
    rw [Iso.breeze_radius]
    exact le_of_not_ge fun ha => h ⟨t, ht, ha⟩

/-- Nominal metric width in particular, including tensor factors. -/
theorem base_width [ElemTheory] {g : K × K4 → RM} (hg : UniformZ w g) {b : RM}
    (hfar : ∀ a x, 6 ≤ Hall.radius x → g (a, x) = b) (hw : 0 ≤ w) :
    UniformZ w (fun p : (Sk) × K4 =>
      base (Iso.az (p.1 0) (p.1 1)) (fun x => g (p.1 2, x)) p.2) := by
  simp only [base, Iso.m_az]
  have hf := width hg hfar hw
  constructor
  · have hm : Lifts (fun p : (Sk) × K4 => Iso.azMat (p.1 1)) :=
      Iso.azMat_lifts (LiftsOn.id.fst.apply 1)
    refine LiftsOn.mul (LiftsOn.mul ?_ hf.lifts) hm
    exact LiftsOn.matrix fun _ _ => hm.entry _ _
  intro p c hc hd
  have hm : Arc (fun t => Iso.azMat ((c t).1 1)) :=
    Iso.azMat_arc (y := p.1 1) (hc.fst.apply _) fun _ ht =>
      (((show High w (_ - p) from hd ht).fst).apply 1).mono hw
  refine Arc.mul (Arc.mul ?_ ((hf.hol p).arc hc hd)) hm
  exact arc_matrix_iff.mpr fun _ _ => arc_matrix_iff.mp hm _ _

end Breeze
end

section
namespace Breeze
open Rotate DSL Ultra ZoomCalc
open scoped Matrix
variable [Zoom] [ArcTheory]

/-- Chart velocity in pulled-back pose. Needs some regularity; the
fallback-value convention for derivatives wouldn't generally transform
as a vector. -/
theorem chart_dif_pos (i : Iso) (f : Chart K) (a v : Coord K) (hf : HolAt f.pos a) :
    difZ (chart i f).pos a v = i.mᵀ *ᵥ difZ f.pos a v := by
  have h := ((hf.hasDifZ v).linear (Matrix.mulVecLin i.mᵀ)).add
    (.const i.symm.a)
  rw [add_zero] at h
  exact h.difZ

end Breeze
end

namespace Rotate
open Breeze DSL Ultra ZoomCalc
open scoped Matrix

variable [Zoom] {i : Iso} {U : Set K4} (p q : Iso)

theorem NomMatch.breeze {f g} (h : NomMatch i U f g) :
    NomMatch ((p.trans i).trans q.symm) (p.pos ⁻¹' U) (base p f) (base q g) := by
  intro x hx
  change p.pos x ∈ U at hx
  simp only [base, Iso.pos_trans, Iso.pos_pos_symm, h hx, Iso.m_trans, Iso.m_symm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  repeat rw [mul_assoc]
  rw [← mul_assoc p.m, p.orth', one_mul, ← mul_assoc p.m, p.orth', one_mul]

variable [ArcTheory] {f g : DSL.Chart K}

theorem LightPair.breeze {a b} (h : LightPair i f g a b)
    (hf : HolAt f.pos a) (hg : HolAt g.pos b) :
    LightPair ((p.trans i).trans q.symm) (chart p f) (chart q g) a b where
  light := h.light
  pos := by simp only [chart, Iso.pos_trans, Iso.pos_pos_symm, h.pos]
  vel := by
    rw [chart_dif_pos _ _ _ _ hg, chart_dif_pos _ _ _ _ hf, h.vel]
    simp only [Iso.m_trans, Iso.m_symm, Matrix.mulVec_mulVec, mul_assoc, p.orth', mul_one]

theorem LightMatch.breeze (h : LightMatch i U f g)
    (hf : ∀ a, HolAt f.pos a) (hg : ∀ b, HolAt g.pos b) :
    LightMatch ((p.trans i).trans q.symm) (p.pos ⁻¹' U) (chart p f) (chart q g) where
  left hx hb := by
    simp only [Set.mem_preimage, chart, Iso.pos_pos_symm] at hx
    exact (h.left hx hb).imp fun _ hp => hp.breeze p q (hf _) (hg _)
  right {b} hx hb := by
    let v := p.symm.pos (i.symm.pos (g.pos b))
    have eq : (chart q g).pos b = ((p.trans i).trans q.symm).pos v := by
      simp only [v, chart, Iso.pos_trans, Iso.pos_pos_symm]
    rw [eq, Iso.pos_symm_pos] at hx
    simp only [v, Set.mem_preimage, Iso.pos_pos_symm] at hx
    exact (h.right hx hb).imp fun _ hp => hp.breeze p q (hf _) (hg _)

end Rotate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
