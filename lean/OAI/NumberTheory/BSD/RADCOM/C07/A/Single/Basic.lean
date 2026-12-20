module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Regular
public import OAI.NumberTheory.BSD.RADCOM.C07.A.GridBasic

/-!
# Core packet manipulations for single frames
-/

@[expose] public section
noncomputable section
open Set
namespace OAI.NumberTheory.BSD.RADCOM.Cones

theorem cap_lt_vert {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    cap a c t < Real.exp t * a := harm_lt_left (by positivity) hc

theorem cap_lt_horiz {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    cap a c t < c := harm_lt_right (by positivity) hc

namespace Single

variable {Λ L : Type*} {P : Price} {s : Side} {a c d : ℝ}
variable {B A A' : Box} {D D' : Cell}

def Side.width : Side → ℝ → ℝ → ℝ := Side.coord

theorem Side.scale_pos (s : Side) (t : ℝ) : 0 < s.scale t := by
  cases s <;> simp [scale,Real.exp_pos]

theorem Side.continuous_scale (s : Side) : Continuous s.scale := by
  cases s <;> simp [scale, Real.continuous_exp, continuous_const]

theorem Side.coord_le {y z y' z' : ℝ} (s : Side) (hy : y ≤ y') (hz : z ≤ z') :
    s.coord y z ≤ s.coord y' z' := by cases s <;> assumption

theorem bump_valid {I : Band} (h : P.Valid I) (s : Side) (d : ℝ) :
    (bump P s d).Valid I :=
  ⟨h.level.add (s.continuous_scale.mul continuous_const), h.slope, h.le⟩

@[simp] theorem bump_surplus (x : ℝ × ℝ) :
    (bump P s d).surplus x = P.surplus x + s.scale x.1 * d := by
  simp only [Price.surplus, bump]; ring

theorem TangentSmall.mono (h : TangentSmall P s d D a c) {d' : ℝ}
    (hd : d' ≤ d) (le : D' ≤ D) :
    TangentSmall P s d' D' a c :=
  fun x hx => le_trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (s.scale_pos _).le))
    (h x (Cell.closed_mono le hx))

theorem VerticalSmall.mono (h : VerticalSmall P d D a) {d' : ℝ}
    (hd : d' ≤ d) (le : D' ≤ D) : VerticalSmall P d' D' a :=
  fun x hx => lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le))
    (h x (Cell.closed_mono le hx))

theorem TangentSmall.vert (h : TangentSmall P .vert d D a c)
    (ha : 0 < a) (hc : 0 < c) : VerticalSmall P d D a :=
  fun x hx => lt_of_le_of_lt (h x hx)
    (div_lt_div_of_pos_right (cap_lt_vert ha hc _) (by norm_num))

theorem Paid.mono {y z : ℝ} (py : Paid P y z A) (h : P.Valid A.band)
    (le : A' ≤ A) : Paid P y z A' :=
  ⟨py.y_nonneg, py.z_nonneg, fun t ht =>
    (py.le t (Band.cc_mono le.1 ht)).trans (h.anti (Band.cc_mono le.1 ht) le.2)⟩

theorem Pack.mono {I J : Band} {s s' : Finset Λ} {y z : Λ → ℝ}
    (h : Pack I a c d s y z) (hJ : J ≤ I) (hs : s' ⊆ s) : Pack J a c d s' y z :=
  ⟨h.d_nonneg, h.d_le, fun g hg => h.y_nonneg g (hs hg), fun g hg => h.y_le g (hs hg),
    fun g hg => h.z_nonneg g (hs hg),
    fun t ht g hg => h.small t (Band.cc_mono hJ ht) g (hs hg),
    fun t ht => le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun g hg _ => h.y_nonneg g hg))
      (Real.exp_pos t).le) (h.total t (Band.cc_mono hJ ht))⟩

namespace Frame.Regular

variable [Lattice L] [SupSet L] [InfSet L] {F : Frame Λ L} {m : ℝ} {r : L → ℝ}
variable {g : Λ} {y z : ℝ} {test : Λ → ℝ → ℝ → Prop}
variable (f : F.Regular B r m a c)
include f

theorem a_pos : 0 < a := f.fans.left.pos
theorem c_pos : 0 < c := f.fans.right.pos
theorem val : IsValOn F.lo F.hi r := f.isRank.toIsValOn

theorem fan (s : Side) : IsFan F.lo F.hi (s.width a c) (F.packet s) := by
  cases s; exact f.fans.left; exact f.fans.right

theorem stable_box (s : Side) (hA : A ≤ B) :
    FanStable F.lo F.hi (s.width a c) (F.packet s) (F.box A) := by
  cases s; exact f.stable_y hA; exact f.stable_z hA

theorem nested_slab : F.Nested B (F.slab s g d) :=
  f.grid.nested.sup_const ((f.fan s).mem g d).2

theorem slab_anti {d' : ℝ} (h : d ≤ d') : F.slab s g d' A ≤ F.slab s g d A :=
  sup_le_sup le_rfl ((f.fan s).anti g h)

theorem slab_zero (hA : A ≤ B) : F.slab s g 0 A = F.hi := by
  rw [slab, (f.fan s).zero]
  exact sup_eq_right.mpr (f.grid.bound hA).2

theorem nested_rect : F.Nested B (F.rect g y z) :=
  (f.nested_slab (s := .vert)).sup_const (f.fans.right.mem g z).2

theorem rect_anti {y' z' : ℝ} (hy : y ≤ y') (hz : z ≤ z') :
    F.rect g y' z' A ≤ F.rect g y z A :=
  sup_le_sup (sup_le_sup le_rfl (f.fans.left.anti g hy)) (f.fans.right.anti g hz)

theorem rect_le_rect {y' z' : ℝ} (hA : A ≤ B) (le : A' ≤ A) (hy : y ≤ y') (hz : z ≤ z') :
    F.rect g y' z' A ≤ F.rect g y z A' :=
  (f.rect_anti hy hz).trans (f.nested_rect.anti le hA)

theorem slab_le_rect (hA : A ≤ B) (le : A' ≤ A) (h : s.coord y z ≤ d) :
    F.slab s g d A ≤ F.rect g y z A' := by
  apply le_trans (f.slab_anti h)
  apply le_trans (f.nested_slab.anti le hA)
  cases s
  · exact le_sup_left
  · exact sup_le_sup le_sup_left le_rfl

private theorem le_spanInf_iff {s : Set L} (hs : s ⊆ Icc F.lo F.hi) {k : L} :
    k ≤ sInf (insert F.hi s) ↔ k ≤ F.hi ∧ ∀ p ∈ s, k ≤ p := by
  have h := f.isRank.glb (insert_nonempty F.hi s)
    (insert_subset (show F.hi ∈ Icc _ _ from ⟨f.grid.lo_hi, le_rfl⟩) hs)
  refine ⟨fun le => ⟨le.trans (h.1 (mem_insert _ _)),
    fun _ hp => le.trans (h.1 (mem_insert_of_mem _ hp))⟩, ?_⟩
  rintro ⟨khi, le⟩
  apply h.2
  rintro x (rfl | hx)
  · exact khi
  · exact le x hx

theorem le_span_iff (hA : A ≤ B) {k : L} :
    k ≤ F.span P test A ↔ k ≤ F.hi ∧
      ∀ g y z, test g y z → ∀ C ≤ A, Paid P y z C → k ≤ F.rect g y z C := by
  unfold span
  rw [f.le_spanInf_iff]
  · refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h g y z hg C hc py
      exact h _ ⟨g,y,z,hg,C,hc,py,rfl⟩
    · rintro h _ ⟨g,y,z,hg,C,hc,py,rfl⟩
      exact h g y z hg C hc py
  · rintro _ ⟨_,_,_,_,_,le,_,rfl⟩
    exact f.nested_rect.mem f.grid (le.trans hA)

theorem le_span (hA : A ≤ B) {k : L} (hk : k ≤ F.hi)
    (h : ∀ g y z, test g y z → ∀ C ≤ A, Paid P y z C → k ≤ F.rect g y z C) :
    k ≤ F.span P test A :=
  (f.le_span_iff hA).mpr ⟨hk,h⟩

theorem span_le_hi (hA : A ≤ B) : F.span P test A ≤ F.hi :=
  ((f.le_span_iff hA).mp le_rfl).1

theorem span_le_rect (hA : A ≤ B) (le : A' ≤ A) (ht : test g y z)
    (py : Paid P y z A') :
    F.span P test A ≤ F.rect g y z A' :=
  ((f.le_span_iff hA).mp le_rfl).2 g y z ht A' le py

theorem nested_span : F.Nested B (F.span P test) where
  bound _ hA := ⟨f.le_span hA (f.grid.bound hA).2 (fun _ _ _ _ _ le _ =>
    (f.grid.anti le hA).trans (f.nested_rect.bound (le.trans hA)).1), f.span_le_hi hA⟩
  anti _ _ h hA := f.le_span (h.trans hA) (f.span_le_hi hA) fun _ _ _ ht _ le =>
    f.span_le_rect hA (le.trans h) ht

theorem span_anti {test' : Λ → ℝ → ℝ → Prop} (hA : A ≤ B)
    (sub : ∀ g y z, test g y z → test' g y z) :
    F.span P test' A ≤ F.span P test A :=
  f.le_span hA (f.span_le_hi hA) fun g y z ht _ le => f.span_le_rect hA le (sub g y z ht)

theorem nested_cone : F.Nested B (F.cone P) := f.nested_span
theorem nested_triangle : F.Nested B (F.triangle P g) := f.nested_span
theorem nested_strip : F.Nested B (F.strip P s g d) := f.nested_span

theorem cone_le_span (hA : A ≤ B) : F.cone P A ≤ F.span P test A :=
  f.span_anti hA fun _ _ _ _ => trivial

theorem cone_le_rect (hA : A ≤ B) (le : A' ≤ A) (py : Paid P y z A') :
    F.cone P A ≤ F.rect g y z A' :=
  f.span_le_rect hA le (test := fun _ _ _ => True) trivial py

theorem triangle_le_rect (hA : A ≤ B) (le : A' ≤ A) (py : Paid P y z A') :
    F.triangle P g A ≤ F.rect g y z A' :=
  f.span_le_rect hA le (test := fun i _ _ => i = g) rfl py

theorem strip_le_rect (hA : A ≤ B) (le : A' ≤ A)
    (hd : s.coord y z ≤ d) (py : Paid P y z A') :
    F.strip P s g d A ≤ F.rect g y z A' :=
  f.span_le_rect hA le (test := fun i y z => i = g ∧ s.coord y z ≤ d) ⟨rfl,hd⟩ py

theorem slab_le_strip (hA : A ≤ B) :
    F.slab s g d A ≤ F.strip P s g d A := by
  apply f.le_span hA (f.nested_slab.bound hA).2
  rintro _ y z ⟨rfl,hd⟩ _ le _
  exact f.slab_le_rect hA le hd

theorem touch_mem (hD : D.box ≤ B) :
    F.touch P s g d D ∈ Icc F.lo F.hi :=
  ⟨le_sup_of_le_left (f.nested_cone.onCell_mem f.grid hD).1,
    sup_le (f.nested_cone.onCell_mem f.grid hD).2 (f.nested_slab.onCell_mem f.grid hD).2⟩

theorem touch_cell (hA : A ≤ B) :
    F.touch P s g d A.cell = F.cone P A ⊔ F.slab s g d A := by
  rw [touch, f.nested_cone.onCell_cell f.grid hA, f.nested_slab.onCell_cell f.grid hA]

variable {I : Finset Λ} {u v : Λ → ℝ}

theorem pack_eq (hA : A ≤ B) :
    F.pack I u v A = fmeet F.hi I (fun i => F.rect i (u i) (v i) A) := by
  refine eq_of_forall_le_iff fun x => ?_
  rw [pack, le_fmeet_iff, f.le_spanInf_iff]
  · simp
  · rintro _ ⟨_,_,rfl⟩
    exact f.nested_rect.mem f.grid hA

theorem nested_pack : F.Nested B (F.pack I u v) where
  bound _ hA := by
    rw [f.pack_eq hA]
    exact ⟨le_fmeet (f.grid.bound hA).2 (fun _ _ => (f.nested_rect.bound hA).1),
      fmeet_le_self ..⟩
  anti _ _ le hA := by
    rw [f.pack_eq hA, f.pack_eq (le.trans hA)]
    exact fmeet_mono le_rfl fun _ _ => f.nested_rect.anti le hA

theorem pack_empty (hA : A ≤ B) : F.pack ∅ u v A = F.hi := by
  rw [f.pack_eq hA, fmeet_empty]

theorem pack_singleton (hA : A ≤ B) : F.pack {g} u v A = F.rect g (u g) (v g) A := by
  rw [f.pack_eq hA, fmeet_singleton, inf_eq_left]
  exact (f.nested_rect.bound hA).2

/-- Direct pack rank at d=0. -/
theorem amount_pack [Infinite Λ] (h : F.Direct B r m a c)
    (hD : D.box ≤ B) (pk : Pack D.band a c 0 I u v) :
    F.amount r (F.pack I u v) D =
      m * D.area * ∑ i ∈ I, u i / a * (v i / c) := by
  obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset I
  have e := h hD pk hg
  rw [zero_div, zero_add, Grid.amount, Grid.onCell,
    f.slab_zero hD, inf_eq_right.mpr (f.nested_pack.bound hD).2] at e
  exact e

/-- Short slab rank from directness, not using general fan lengths. -/
theorem amount_short_slab (h : F.Direct B r m a c)
    (hD : D.box ≤ B) (hd : 0 ≤ d) (hsmall : d ≤ a / 2) :
    F.amount r (F.slab .vert g d) D = m * D.area * (d / a) := by
  have da : 0 ≤ a-d := by linarith only [f.a_pos, hsmall]
  have pk : Pack D.band a c d (∅ : Finset Λ) 0 0 := by
    refine ⟨hd,hsmall,by simp, by simp, by simp, by simp, ?_⟩
    intro t _
    rw [Finset.sum_empty, mul_zero]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le da) f.c_pos.le
  have e := h hD pk (Finset.notMem_empty g)
  rw [Finset.sum_empty, add_zero, Grid.amount, Grid.onCell,
    f.pack_empty hD, inf_eq_left.mpr (f.nested_slab.bound hD).2] at e
  exact e

/-- Inclusion-exclusion. -/
theorem amount_cone_inter_slab (hD : D.box ≤ B) :
    F.amount r (fun A => F.cone P A ⊓ F.slab s g d A) D =
      F.amount r (F.cone P) D + F.amount r (F.slab s g d) D -
        (r (F.box D.floor) - r (F.touch P s g d D)) := by
  unfold Grid.amount touch
  rw [Grid.onCell_inf]
  linarith only [f.val.val
    ((f.nested_cone (P := P)).onCell_mem f.grid hD)
    ((f.nested_slab (s := s) (g := g) (d := d)).onCell_mem f.grid hD)]

end Frame.Regular

/-- Density in the touch formula. -/
def touchDensity (P : Price) (s : Side) (d a c : ℝ) (x : ℝ × ℝ) :=
  P.q x * (s.scale x.1 * d) / (Real.exp x.1 * a * c)

theorem continuous_touchDensity {I : Band} (h : P.Valid I) (ha : 0 < a) (hc : 0 < c) :
    Continuous (touchDensity P s d a c) :=
  (h.q.mul ((s.continuous_scale.comp continuous_fst).mul continuous_const)).div
    (by fun_prop) (fun _ => by dsimp; positivity)

end Single

/-- Half harmonic cap remains admissible after shortening up to half. -/
theorem half_harm_lt {A B c : ℝ} (hA : 0 < A) (hc : 0 < c) (h : A/2 ≤ B) :
    harm A c / 2 < harm B c := by
  have hB : 0 < B := (half_pos hA).trans_le h
  rw [harm, harm]
  field_simp
  linarith only [mul_pos hA hB, mul_le_mul_of_nonneg_left h hc.le]

theorem Price.frac_eq {P : Price} {x : ℝ × ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hq : P.q x ≤ cap a c x.1) :
    P.frac a c x =
      P.q x * (Real.exp x.1 * a + c) / (Real.exp x.1 * a * c) := by
  rw [Price.frac, min_eq_right ((div_le_one (cap_pos ha hc _)).mpr hq),
    cap, harm, div_div_eq_mul_div]

namespace Single

theorem frac_diff_vert {P : Price} {x : ℝ × ℝ} {a c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : d ≤ a/2) (hq : P.q x ≤ cap a c x.1 / 2) :
    P.frac a c x - touchDensity P .vert d a c x =
      (a-d)/a * P.frac (a-d) c x := by
  have ν := Real.exp_pos x.1
  have ha' : 0 < a-d := by linarith only [ha,hd]
  have le : Real.exp x.1 * a / 2 ≤ Real.exp x.1 * (a-d) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd]) ν.le
  rw [Price.frac_eq ha hc (hq.trans (half_le_self (cap_pos ha hc _).le)),
    Price.frac_eq ha' hc (hq.trans (half_harm_lt (mul_pos ν ha) hc le).le)]
  unfold touchDensity
  simp only [Side.scale]
  field_simp
  ring

theorem frac_diff_vert_integral {P : Price} {D : Cell} {a c d : ℝ}
    (hp : P.Valid D.band)
    (ha : 0 < a) (hc : 0 < c) (hd : d ≤ a/2)
    (hq : ∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 2) :
    D.integral (P.frac a c) - D.integral (touchDensity P .vert d a c) =
      (a-d)/a * D.integral (P.frac (a-d) c) := by
  rw [← D.integral_const_mul, ← Cell.integral_sub (hp.frac ha hc).continuousOn
    (continuous_touchDensity hp ha hc).continuousOn]
  exact Cell.integral_congr fun x hx => frac_diff_vert ha hc hd (hq x hx)

/-- Length above short vertical slab, using full single law. -/
theorem Frame.Regular.vert_short {Λ L : Type*} [Lattice L] [SupSet L] [InfSet L]
    {F : Frame Λ L} {B : Box} {D : Cell} {r : L → ℝ} {m a c d : ℝ} {P : Price}
    (f : F.Regular B r m a c) (h : F.Law B r m a c)
    (hD : D.box ≤ B) (hp : P.Valid D.band) (g : Λ) (hd : 0 ≤ d) (hd' : d ≤ a / 4)
    (hq : ∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 4) :
    F.amount r (fun A => F.cone P A ⊓ F.slab .vert g d A) D -
      F.amount r (F.slab .vert g d) D =
        m * ((a-d)/a) * D.integral (P.frac (a-d) c) := by
  have hv : VerticalSmall P d D a := by
    intro x hx
    linarith only [hq x hx, cap_lt_vert f.a_pos f.c_pos x.1,
      mul_le_mul_of_nonneg_left hd' (Real.exp_pos x.1).le]
  have hq' : ∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 2 :=
    fun x hx => by linarith only [hq x hx, cap_pos f.a_pos f.c_pos x.1]
  have ht : r (F.box D.floor) - r (F.touch P .vert g d D) =
      m * D.integral (touchDensity P .vert d a c) :=
    (h.vertical hD hp g hd hv).2 hq'
  have hd'' : d ≤ a / 2 := by linarith only [f.a_pos, hd']
  rw [f.amount_cone_inter_slab hD, ht, h.rank hD hp,
    mul_assoc m ((a-d)/a), ← frac_diff_vert_integral hp f.a_pos f.c_pos hd'' hq']
  ring

end Single
end OAI.NumberTheory.BSD.RADCOM.Cones
