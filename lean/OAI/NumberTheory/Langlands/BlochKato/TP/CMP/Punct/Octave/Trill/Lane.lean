module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Bend

/-!
# Single-lane test
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Octave.Trill
open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven
open Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} [F.Oiled] {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}
  {ℓ : ℕ} [NeZero ℓ] {κ : AbsGal ℚ → ZMod ℓ} (t : O.Trill κ)

variable (T)

def chime (r : ZMod ℓ) :=
  T.dewy (t.lane r) (.const (ℓ / F.v.period)
    (div_nonneg (by positivity) O.pos.le))

variable {T}

omit [F.Oiled] [NeZero ℓ] in
theorem lane_div {r} {x y} (hx : x ∈ t.lane r) (hy : y ∈ t.lane 0) :
    x*y⁻¹ ∈ t.lane r := by
  rw [lane_mem] at *
  have e : O.color (x*y⁻¹) = 1 := by simp [hx.1,hy.1]
  exact ⟨e, by simpa [hy.2,hx.2] using (t.adds _ _ e hy.1).symm⟩

theorem note (h : T.hue = 1) (r) : T.Note (t.chime T r) := by
  apply T.note_of _ (fun _ e => ((t.lane_mem _).mp e).1.trans h.symm) (by exact_mod_cast NeZero.pos ℓ)
    (fun w => by rw [lane_price, div_mul_eq_div_div])
  intro s n
  apply Exact.lane O.pos
  intro x hx
  obtain ⟨E,f,g⟩ := t.sharpen
  refine ⟨E,g x hx,fun a b ha hb y => ?_⟩
  obtain ⟨u,v⟩ := T.dew_pos _ _ (pos_of_mul_pos_right ha s.coe_nonneg)
  obtain ⟨u',v'⟩ := T.dew_pos _ _ (pos_of_mul_pos_right hb s.coe_nonneg)
  obtain ⟨k,e,-⟩ := O.echo n x hx y
  obtain rfl := eq_zero rfl u (e ▸ Ioo_subset_Icc_self u')
  rw [lane_mem] at v v'
  exact ⟨by simpa [tick] using e.symm, f _ _ v.1 v'.1 (v.2.trans v'.2.symm)⟩

omit [F.Oiled] [NeZero ℓ] in
private theorem high (r) (s : ℝ≥0) (n z) (p : 0 < (s • t.chime T r n) z) :
    tick n z ∈ T.zone ∧ TimeGroup.gal K z ∈ t.lane r ∧
    exp (tick n z)*(s • t.chime T r n) z ≤ exp T.hi * (s * (ℓ / F.v.period)) := by
  obtain ⟨u,v⟩ := T.dew_pos _ _ (pos_of_mul_pos_right p s.coe_nonneg)
  refine ⟨Ioo_subset_Icc_self u,v,mul_le_mul (Real.exp_le_exp.mpr u.2.le) ?_
    p.le (Real.exp_pos _).le⟩
  exact mul_le_mul_of_nonneg_left (T.dew_le ..) s.coe_nonneg

omit [F.Oiled] [NeZero ℓ] in
private theorem bend (r) (s : ℝ≥0) :
    ∃ H, ∀ w : Win, (∀ x ∈ T.zone, ∀ y ∈ T.zone, H ≤ exp x * w (x-y)) →
      ∀ n, Rail.Late n (s • t.chime T r n) (s • t.chime T 0 n)
        (Rail.voice K (t.lane r) w) := by
  let a := exp T.hi * (s * (ℓ / F.v.period))
  refine ⟨a+a, fun w h n x y hx hy => ?_⟩
  obtain ⟨u,v,e⟩ := t.high _ _ _ _ hx
  obtain ⟨u',v',e'⟩ := t.high _ _ _ _ hy
  rw [Rail.voice_apply,map_mul,map_inv,ite_eq_left (t.lane_div v v'),
    show (x*y⁻¹).1.toAdd = tick n x - tick n y by rw [tick,tick,sub_sub_sub_cancel_right]; rfl]
  exact (add_le_add e e').trans (h _ u _ u')

theorem notice (m : F.Pair A d i j) (h : T.hue = 1) (r) {x}
    (f : ∀ H, ∃ w : Win, (∀ x ∈ T.zone, ∀ y ∈ T.zone, H ≤ exp x * w (x-y)) ∧
      x ∈ F.box A (d - (Rail.voice K (t.lane r) w).toll i j)) :
    (T.key i * T.key j).op x = 0 := by
  change _ ∈ (⊥ : F.Site)
  rw [← m.left.toGood.clear, Submodule.mem_iInf]
  intro b
  obtain ⟨c,bc,cp⟩ : ∃ c, b ≤ c ∧ 0 < c := ⟨max b 1,le_max_left ..,by positivity⟩
  let s : ℝ≥0 := ⟨c,cp.le⟩
  have l {k} (n : F.Flag A d k) :
      (T.key k).part (F.box A (d - F.nail k s)) ≤ F.nib A d A c :=
    le_trans ((T.fits n (n.toGood.less (F.nail_pass n.here n.axis.1 n.ne _))).le)
      (by simpa [s,depth,n.ne,cp.le] using! (F.nib_one (a := c) (A := A) (d := d) n.here))
  obtain ⟨H,g⟩ := t.bend (T := T) r s
  obtain ⟨w,fee,xw⟩ := f H
  exact F.nib_anti _ _ _ bc (sup_le (l m.left) (l m.right)
    ((t.note h r).bend m (t.note h 0) _ cp cp (g w fee) (Key.mem_part _ xw)))

end Octave.Trill
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
