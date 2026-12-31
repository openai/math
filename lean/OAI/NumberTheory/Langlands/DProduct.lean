module
public import OAI.NumberTheory.Langlands.DProductDef
public import OAI.NumberTheory.Langlands.DSeries.Aligned
import OAI.NumberTheory.Langlands.Price.Product.ProductBasic

/-!
# Delayed product compatibility

Bounds and charges for products hold on the nose after passing to
the limit.
-/

public section

namespace OAI.NumberTheory.Langlands
open CategoryTheory Filter Topology

lemma Price.Product.delay {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
    {F : C ⥤ D ⥤ E} (h : P.Product Q R F) :
    P.delay.Product Q.delay R.delay F :=
  fun _ _ _ _ l => ⟨P, Q, R, h,
    ⟨P.fits_delay, le_add_of_nonneg_right l.le⟩,
    ⟨Q.fits_delay, le_add_of_nonneg_right l.le⟩,
    ⟨R.fits_delay, le_add_of_nonneg_right l.le⟩⟩

namespace DelayedPrice.Product

variable {C D E : TriCat.{0}} {d : DelayedPrice C} {e : DelayedPrice D} {f : DelayedPrice E}
  {F : C ⥤ D ⥤ E}

lemma mass_le (h : d.Product e f F) (X : C) (Y : D) :
    f.mass ((F.obj X).obj Y) ≤ d.mass X * e.mass Y := by
  obtain ⟨ε, _, l, t⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have u := (t.const_add (d.mass X)).mul (t.const_add (e.mass Y))
  simp only [add_zero] at u
  apply ge_of_tendsto' u
  intro n
  obtain ⟨P, Q, R, g, p, q, r⟩ := h X Y ((F.obj X).obj Y) (l n)
  exact (r.1.mass _).trans ((g.mass_le X Y).trans (mul_le_mul p.2 q.2
    (Q.mass_nonneg _) ((P.mass_nonneg _).trans p.2)))

end DelayedPrice.Product

namespace DSeries.Product

variable {I : Type*} {U : UFrame I} {C D E : I → TriCat.{0}}
  {s : DSeries U C} {t : DSeries U D} {u : DSeries U E}
  {F : ∀ i, C i ⥤ D i ⥤ E i} {X : ∀ i, C i} {Y : ∀ i, D i}
  (h : s.Product t u F)
include h

lemma bulk (hx : s.Bulk X) (hy : t.Bulk Y) :
    u.Bulk (fun i => ((F i).obj (X i)).obj (Y i)) := by
  obtain ⟨a, b, bx⟩ := hx.band
  obtain ⟨c, d, by'⟩ := hy.band
  obtain ⟨e, k⟩ := s.bddK
  obtain ⟨f, l⟩ := t.bddK
  obtain ⟨g, m⟩ := u.bddK
  obtain ⟨n, mn⟩ := (hx.tendsto_mass.mul hy.tendsto_mass).isBoundedUnder_le
  refine ⟨⟨a+c-e-f-g-1, b+d+e+f+g, ?_⟩, ⟨n, ?_⟩⟩
  · filter_upwards [h, bx, by', k, l, m] with i hi x y ki li mi
    obtain ⟨P, Q, R, hr, p, q, r⟩ := hi (X i) (Y i) (((F i).obj (X i)).obj (Y i)) zero_lt_one
    have x' := (s.d i).base.high_ge x.1
    have y' := (t.d i).base.high_ge y.1
    have p' := p.1.disp.sends
    have q' := q.1.disp.sends
    have r' := r.1.disp.symm.sends
    exact ⟨r'.ge (hr.ge (p'.ge x') (q'.ge y')) (by linarith),
      (u.d i).base.low_mono (r'.low (hr.low (p'.low x.2) (q'.low y.2))) (by linarith)⟩
  · filter_upwards [h, mn] with i hi ni
    exact (hi.mass_le _ _).trans ni

lemma neg_left (hx : s.Neg X) (hy : t.Bulk Y) :
    u.Neg (fun i => ((F i).obj (X i)).obj (Y i)) := by
  unfold Neg at *
  exact squeeze_zero' (Eventually.of_forall fun i => (u.d i).mass_nonneg _)
    (Eventually.mono h fun _ hi => hi.mass_le _ _) (by simpa using hx.mul hy.tendsto_mass)

lemma neg_right (hx : s.Bulk X) (hy : t.Neg Y) :
    u.Neg (fun i => ((F i).obj (X i)).obj (Y i)) := by
  unfold Neg at *
  exact squeeze_zero' (Eventually.of_forall fun i => (u.d i).mass_nonneg _)
    (Eventually.mono h fun _ hi => hi.mass_le _ _) (by simpa using hx.tendsto_mass.mul hy)

variable [U.CI]

lemma aligned (hx : s.Bulk X) (hy : t.Bulk Y) :
    ∃ P Q R, s.Aligned P X ∧ t.Aligned Q Y ∧ u.Aligned R (fun i => ((F i).obj (X i)).obj (Y i)) ∧
      ∀ᶠ i in U.f, (P i).Product (Q i) (R i) (F i) := by
  obtain ⟨ε, l, v⟩ := exists_pos U
  have : ∀ i, Nonempty (Price (C i)) := fun i => ⟨(s.d i).base⟩
  have : ∀ i, Nonempty (Price (D i)) := fun i => ⟨(t.d i).base⟩
  have : ∀ i, Nonempty (Price (E i)) := fun i => ⟨(u.d i).base⟩
  obtain ⟨P, p⟩ := U.eventually_exists.mp (Eventually.mono h fun i hi =>
    hi (X i) (Y i) (((F i).obj (X i)).obj (Y i)) (l i))
  obtain ⟨Q, q⟩ := U.eventually_exists.mp p
  obtain ⟨R, r⟩ := U.eventually_exists.mp q
  refine ⟨P, Q, R, s.aligned_of_le v hx ?_ ?_, t.aligned_of_le v hy ?_ ?_,
    u.aligned_of_le v (h.bulk hx hy) ?_ ?_, r.mono fun _ z => z.1⟩
  · exact r.mono fun _ z => z.2.1.1
  · exact r.mono fun _ z => z.2.1.2
  · exact r.mono fun _ z => z.2.2.1.1
  · exact r.mono fun _ z => z.2.2.1.2
  · exact r.mono fun _ z => z.2.2.2.1
  · exact r.mono fun _ z => z.2.2.2.2

lemma charge (hx : s.Bulk X) (hy : t.Bulk Y) :
    u.Z (fun i => ((F i).obj (X i)).obj (Y i)) = s.Z X * t.Z Y := by
  obtain ⟨P, Q, R, x, y, z, g⟩ := h.aligned hx hy
  exact tendsto_nhds_unique_of_eventuallyEq z.tendsto_Z (x.tendsto_Z.mul y.tendsto_Z)
    (g.mono fun _ hi => hi.charge _ _)

lemma ge {a b : ℝ} (hx : s.Bulk X) (hy : t.Bulk Y)
    (gx : s.Ge a X) (gy : t.Ge b Y) :
    u.Ge (a+b) (fun i => ((F i).obj (X i)).obj (Y i)) := by
  obtain ⟨P, Q, R, x, y, z, g⟩ := h.aligned hx hy
  rw [z.bulk.ge_iff_r]
  intro r hr
  obtain ⟨p, q, hp, hq, e⟩ : ∃ p q, p < a ∧ q < b ∧ p + q = r+1 :=
    ⟨(r+1+a-b)/2, (r+1+b-a)/2, by linarith, by linarith, by ring⟩
  have nx := x.neg_lower tendsto_const_nhds (s.ge_iff.mp gx p hp)
  have ny := y.neg_lower tendsto_const_nhds (t.ge_iff.mp gy q hq)
  have m := ((x.upper (fun _ => p)).mass.mul ((y.lower _).mass_zero ny)).add
    (((x.lower _).mass_zero nx).mul y.mass)
  rw [mul_zero, zero_mul, add_zero] at m
  refine tendsto_nhds_unique (z.tendsto_r r)
    (squeeze_zero' (Eventually.of_forall fun i => (R i).r_nonneg _ _) ?_ m)
  filter_upwards [g] with i hi
  apply ((R i).r_triangle r (((P i).cut p (X i)).ext.map (hi.left (Y i)))).trans
  refine add_le_add ?_ (((R i).r_le_mass _ _).trans (hi.mass_le _ _))
  apply ((R i).r_triangle r (((Q i).cut q (Y i)).ext.map
    (hi.right ((P i).upper p (X i))))).trans
  have gap := hi.ge ((P i).high_ge ((P i).upper_high p (X i)))
    ((Q i).high_ge ((Q i).upper_high q (Y i)))
  rw [e] at gap
  rw [(R i).r_ge gap, zero_add]
  exact ((R i).r_le_mass _ _).trans (hi.mass_le _ _)

lemma low {a b : ℝ} (hx : s.Bulk X) (hy : t.Bulk Y)
    (gx : s.Low a X) (gy : t.Low b Y) :
    u.Low (a+b) (fun i => ((F i).obj (X i)).obj (Y i)) := by
  obtain ⟨P, Q, R, x, y, z, g⟩ := h.aligned hx hy
  rw [z.bulk.low_iff_r]
  intro r hr
  obtain ⟨p, q, hp, hq, e⟩ : ∃ p q, a < p ∧ b < q ∧ p + q = r :=
    ⟨(r+a-b)/2, (r+b-a)/2, by linarith, by linarith, by ring⟩
  have nx := x.neg_upper_of_lt tendsto_const_nhds gx hp
  have ny := y.neg_upper_of_lt tendsto_const_nhds gy hq
  have m := ((x.lower (fun _ => p)).mass.mul ((y.upper _).mass_zero ny)).add
    (((x.upper _).mass_zero nx).mul y.mass)
  rw [mul_zero, zero_mul, add_zero] at m
  refine tendsto_nhds_unique (z.tendsto_r r)
    (squeeze_zero' (Eventually.of_forall fun i => (R i).r_nonneg _ _) ?_ m)
  filter_upwards [g] with i hi
  apply ((R i).r_triangle r (((P i).cut p (X i)).ext.map (hi.left (Y i)))).trans
  rw [add_comm]
  refine add_le_add ?_ (((R i).r_le_mass _ _).trans (hi.mass_le _ _))
  apply ((R i).r_triangle r (((Q i).cut q (Y i)).ext.map
    (hi.right ((P i).lower p (X i))))).trans
  have gap := hi.low ((P i).lower_low p (X i)) ((Q i).lower_low q (Y i))
  rw [e] at gap
  rw [(R i).r_low gap, add_zero]
  exact ((R i).r_le_mass _ _).trans (hi.mass_le _ _)

end DSeries.Product
end OAI.NumberTheory.Langlands
