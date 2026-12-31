module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave.Tile.Wire
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave.Tile.Tower

/-!
# Bends through a late corner
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven

namespace Rail

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Triangle absolute price, relative to a common lag offset. -/
def Bend (b : ℝ) (p q r : Rail K) : Prop :=
  ∀ x y, 0 < p x → 0 < q y →
    exp (x.1.toAdd+b)*p x + exp (y.1.toAdd+b)*q y ≤ exp (x.1.toAdd+b)*r (x*y⁻¹)

theorem Bend.triad {b} {p q r : Rail K} (h : Bend b p q r) :
    Triad p.val.flip q.val.flip r.val := by
  intro x y z hp hq
  rw [mul_add, Seam.scale_flip, Seam.scale_flip]
  rw [Seam.flip_apply,mul_inv_rev,inv_inv] at hp hq
  have e := h _ _ (pos_of_mul_pos_right hp (Real.exp_pos _).le)
    (pos_of_mul_pos_right hq (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-x.1.toAdd+b))
  have l (a : TimeGroup K) :
      (-x.1.toAdd+b)+a.1.toAdd = (a*x⁻¹).1.toAdd+b := by
    change _ = a.1.toAdd + -x.1.toAdd + b
    ring
  rw [mul_add]
  simp only [←mul_assoc,←Real.exp_add,l]
  rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at e

abbrev Late (n : ℕ) (p q r : Rail K) := Bend (-(Fringe.τ n + Fringe.τ n)) p q r

end Rail

namespace Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} [F.Oiled] {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}

variable (m : F.Pair A d i j)

include m in
theorem Note.bend {p q} (hp : T.Note p) (hq : U.Note q) (r : Rail K) {s t : ℝ≥0}
    (hs : 0 < s) (ht : 0 < t)
    (y : ∀ n, Rail.Late n (s • p n) (t • q n) r) :
    (T.key i * U.key j).part (F.box A (d - r.toll i j)) ≤
      (T.key i).part (F.box A (d - F.nail i s)) ⊔
      (U.key j).part (F.box A (d - F.nail j t)) := by
  have sub : F.box A (d - r.toll i j) ≤ F.damp A d i p s ⊔ F.damp A d j q t := by
    unfold damp muff
    rw [← Track.flip_cut, ← Track.flip_cut (t • q)]
    exact m.left.toGood.tri F.oil m.left.perm m.left.here m.right.here
      (Ne.symm m.left.ne) (Ne.symm m.right.ne) m.ne (Eventually.of_forall fun n => (y n).triad)
  refine ((T.key i * U.key j).mono sub).trans ?_
  rw [Key.part,Submodule.map_sup]
  apply sup_le_sup
  · rintro _ ⟨x,hx,rfl⟩
    have z := U.fits m.right (m.left.less F.oil (hp.tight.smul s)).toGood hx
    exact ⟨_,hp.cover m.left hs ((T.key i).mem_part z), (T.key i).idem _⟩
  · rw [mul_comm]
    rintro _ ⟨x,hx,rfl⟩
    have z := T.fits m.left (m.right.less F.oil (hq.tight.smul t)).toGood hx
    exact ⟨_,hq.cover m.right ht ((U.key j).mem_part z), (U.key j).idem _⟩

variable {w : Win}

omit [F.Oiled] in
theorem bend_wire {X Y : Set ℝ} {p q : Rail K} {r : ℝ} {g : O.G}
    (left : ∀ z, 0 < p z → O.tint z = T.hue/g ∧ z.1.toAdd+r ∈ X ∧ exp (z.1.toAdd+r)*p z ≤ a)
    (right : ∀ z, 0 < q z → O.tint z = U.hue/g ∧ z.1.toAdd+r ∈ Y ∧ exp (z.1.toAdd+r)*q z ≤ b)
    (high : ∀ x ∈ X, ∀ y ∈ Y, a+b ≤ exp x * w (x-y)) :
    Rail.Bend r p q (T.wire U w) := by
  intro x y hx hy
  obtain ⟨u,v,e⟩ := left x hx
  obtain ⟨u',v',e'⟩ := right y hy
  have tint : O.tint (x*y⁻¹) = T.mix U := by
    rw [map_mul,map_inv,u,u', ←div_eq_mul_inv,div_div_div_cancel_right,mix]
  rw [wire_val _ _ _ tint,
    show (x*y⁻¹).1.toAdd = x.1.toAdd+r - (y.1.toAdd+r) by rw [add_sub_add_right_eq_sub]; rfl]
  exact (add_le_add e e').trans (high _ v _ v')

omit [F.Oiled] in
theorem Tall.extra (h : T.Tall U (a+b) w) (hp : 0 < a+b) :
    ∃ a' b', a < a' ∧ b < b' ∧ ∀ x ∈ T.zone, ∀ y ∈ U.zone, a'+b' < exp x * w (x-y) := by
  obtain ⟨z,⟨u,v⟩,y⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(T.lo,U.lo),T.left,U.left⟩
    ((Real.continuous_exp.comp continuous_fst).mul (w.smooth.continuous.comp
      (continuous_fst.sub continuous_snd))).continuousOn
  obtain ⟨ε,pos,lt⟩ := exists_between
    (half_pos (sub_pos.mpr (h hp _ u _ v)))
  exact ⟨a+ε,b+ε,by linarith,by linarith,fun x l t r =>
    lt_of_lt_of_le (show _ < exp z.1 * w (z.1-z.2) from by linarith)
      (y (show (x,t) ∈ T.zone ×ˢ U.zone from ⟨l,r⟩))⟩

private structure Thin (T : O.Tile) (a a' : ℝ) (s : ℝ≥0) : Prop where
  pos : 0 < s
  fits : ∀ x ∈ T.zone, a * T.ratio x < s ∧ (s:ℝ) ≤ a' * T.ratio x

omit [F.Oiled] in
private theorem Thin.drum {a' s} (h : Thin T a a' s) (g : T.Sub U)
    (n z) (hz : 0 < (s • T.drum n) z) :
    O.tint z = U.hue/1 ∧ tick n z ∈ U.zone ∧
    exp (tick n z) * (s • T.drum n) z ≤ a' := by
  obtain ⟨x,y⟩ := T.drum_carries.smul s n z hz
  have l := O.pos
  have u := Ioo_subset_Icc_self x
  refine ⟨by rw [div_one,←g.hue]; exact y,g.zone u,?_⟩
  rw [Rail.smul_apply]
  calc
    _ ≤ exp (tick n z) * (s * (1 / F.v.period)) := by gcongr; exact drum_high ..
    _ ≤ exp (tick n z) * ((a' * T.ratio (tick n z)) * (1 / F.v.period)) := by
      gcongr; exact (h.fits _ u).2
    _ = a' := by rw [ratio, Real.exp_neg]; field_simp

private theorem narrow (ax : F.OpenAxis i) {a' : ℝ} (p : 0 ≤ a) (q : a < a')
    {x : F.Y} {W : F.Site}
    (h : ∀ U : O.Tile, U.Sub T → ∀ s, Thin U a a' s → (U.key i).op x ∈ W) :
    (T.key i).op x ∈ W := by
  apply patch ax
  intro t _
  obtain ⟨s,l,r⟩ := exists_between (mul_lt_mul_of_pos_right q (T.ratio_pos t))
  have sp := (mul_nonneg p (T.ratio_pos t).le).trans_lt l
  have c (b : ℝ) : Continuous (fun x => b * T.ratio x) := by unfold ratio; fun_prop
  refine ⟨_,((isOpen_lt (c a) continuous_const).inter
    (isOpen_lt continuous_const (c a'))).mem_nhds ⟨l,r⟩,
    fun U g v => h U g ⟨s,sp.le⟩ ⟨sp,fun _ y => ⟨(v y).1,(v y).2.le⟩⟩⟩

include m in
theorem corner (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) :
    T.cable U A d i j (a+b) ≤
      F.box A (d - T.post i a) ⊔ F.box A (d - U.post j b) := by
  apply cable_le ((m.left.toGood.less (T.post_pass' m.left _)).solid.sup
    (m.left.toGood.less (U.post_pass' m.right _)).solid).shut
  rintro R S w f g y _ ⟨x,hx,rfl⟩
  obtain ⟨a',b',l,r,high⟩ := y.extra p
  rw [Key.mul_apply]
  apply narrow m.left.axis pa l
  intro P u s hs
  rw [Key.swap]
  apply narrow m.right.axis pb r
  intro Q v t ht
  rw [Key.swap,←Key.mul_apply]
  refine sup_le_sup
    (post_high m.left (u.trans f) pa hs.pos (fun _ y => (hs.fits _ y).1))
    (post_high m.right (v.trans g) pb ht.pos (fun _ y => (ht.fits _ y).1))
    (P.beat.bend m Q.beat (R.wire S w) hs.pos ht.pos
      (fun n => bend_wire (X := R.zone) (Y := S.zone) (a := a') (b := b') (g := 1)
        (hs.drum u n) (ht.drum v n) (fun _ a _ b => (high _ a _ b).le))
        (Key.mem_part _ hx))

end Octave.Tile
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
