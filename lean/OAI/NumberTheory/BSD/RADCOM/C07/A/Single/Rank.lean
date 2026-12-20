module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic

/-!
# Rank of single cones from basic (exp-slope) upper bound

Lower via directness; includes shortened assertion needed for touch rank.
Transfer to faster slope via vertical additivity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single

variable {Λ L : Type*} [Lattice L] [SupSet L] [InfSet L]
  {F : Frame Λ L} {r : L → ℝ} {B : Box} {m a c : ℝ}
  (f : F.Regular B r m a c)

namespace Frame.Regular
variable {P : Price} {d : ℝ} {D : Cell}

/-- If positive fraction, approach it using constant horizontal depth z
and total vertical depth Y, spread over many rectangles. -/
private theorem fill {x : ℝ × ℝ} {k : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : d ≤ a / 2) (pf : 0 < P.frac (a-d) c x)
    (hk : k < m * (d/a + (a-d)/a * P.frac (a-d) c x)) :
    ∃ n : ℕ, ∃ y z : ℝ, 0 ≤ y ∧ y ≤ a / 2 ∧ 0 ≤ z ∧
      Real.exp x.1 * y + z < min (P.surplus x) (cap (a-d) c x.1) ∧
      Real.exp x.1 * (n * y) < Real.exp x.1 * (a-d) + c ∧
      k < m * (d/a + n * (y/a * (z/c))) := by
  have a' : 0 < a-d := by linarith only [ha,hd]
  have cap' := cap_pos a' hc x.1
  have s' : 0 < P.surplus x := by
    by_contra! q
    rw [Price.frac, Price.q, max_eq_right q, zero_div] at pf
    exact not_lt_of_ge (min_le_right _ _) pf
  let z₀ := min (P.surplus x) (cap (a-d) c x.1)
  let Y₀ := (Real.exp x.1 * (a-d) + c) / Real.exp x.1
  have fz : P.frac (a-d) c x = z₀ / cap (a-d) c x.1 := by
    rw [Price.frac, Price.q, max_eq_left s'.le, min_comm]
    nth_rw 1 [← div_self cap'.ne']
    rw [min_div_div_right cap'.le]
  have hk' : k < m * (d/a + ((Y₀-0)/a) * ((z₀-0)/c)) := by
    apply hk.trans_eq
    rw [fz, sub_zero, sub_zero]
    unfold Y₀ cap harm
    field_simp
  let f' (e : ℝ) := m * (d/a + ((Y₀-e)/a) * ((z₀-e)/c))
  have cont : Continuous f' := by unfold f'; fun_prop
  obtain ⟨e,ke,ee⟩ := ((cont.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
    |>.eventually (lt_mem_nhds hk')).and (Ioo_mem_nhdsGT
    (show 0 < min Y₀ z₀ from lt_min (by unfold Y₀; positivity) (lt_min s' cap')))).exists
  let Y := Y₀-e
  let z := z₀-e
  have y' : 0 < Y := sub_pos.mpr ((lt_min_iff.mp ee.2).1)
  have z' : 0 < z := sub_pos.mpr ((lt_min_iff.mp ee.2).2)
  have zt : z < z₀ := sub_lt_self _ ee.1
  have lim : Tendsto (fun n : ℕ => Y / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds (show 0 < min (a/2) ((z₀-z)/Real.exp x.1)
      from lt_min (half_pos ha) (div_pos (sub_pos.mpr zt) (Real.exp_pos _)))))).exists
  obtain ⟨ha'',he⟩ := lt_min_iff.mp h
  have n' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n, Y/n, z, (div_pos y' n').le, ha''.le, z'.le, ?_, ?_, ?_⟩
  · exact lt_sub_iff_add_lt.mp ((lt_div_iff₀' (Real.exp_pos _)).mp he)
  · rw [mul_div_cancel₀ _ n'.ne']
    exact (lt_div_iff₀' (Real.exp_pos x.1)).mp (sub_lt_self Y₀ ee.1)
  · rw [← mul_assoc (n : ℝ), ← mul_div_assoc (n : ℝ), mul_div_cancel₀ _ n'.ne']
    exact ke

variable (direct : F.Direct B r m a c)
include f direct

private theorem shortened_aux (hD : D.box ≤ B) (hp : P.Valid D.band) {U : Set Λ}
    (hu : U.Infinite) (test : Λ → ℝ → ℝ → Prop) (ht : ∀ g ∈ U, ∀ y z, test g y z)
    (g : Λ) (hd : 0 ≤ d) (hd' : d ≤ a / 2) :
    m * (D.area * (d/a) + ((a-d)/a) * D.integral (P.frac (a-d) c)) ≤
      F.amount r (fun A => F.slab .vert g d A ⊓ F.span P test A) D := by
  have a' : 0 < a-d := by linarith only [f.a_pos, hd']
  have con := (hp.frac a' f.c_pos).const_mul ((a-d)/a)
  rw [← D.integral_const, ← D.integral_const_mul, ← D.integral_add
    continuousOn_const con.continuousOn, ← D.integral_const_mul]
  refine Cell.integral_le_of_local ?_ (((con.const_add _).const_mul _).continuousOn) ?_
  · intro E L R hE
    exact Grid.amount_super f.grid f.val (f.nested_slab.inf f.nested_span)
      (Box.le_cell.mpr (hE.1.trans hD))
  intro x _ k hk
  rcases (Price.frac_nonneg (P := P) (x := x) a' f.c_pos).eq_or_lt with h|h
  · rw [← h, mul_zero, add_zero] at hk
    refine ⟨_, univ_mem, ?_⟩
    intro E hE _ _
    apply le_trans _ (Grid.amount_anti f.grid f.val
      (f.nested_slab.inf f.nested_span) f.nested_slab (hE.1.trans hD) inf_le_left)
    rw [f.amount_short_slab direct (hE.1.trans hD) hd hd', mul_comm m, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk.le E.area_nonneg
  obtain ⟨n,y,z,y0,ya,z0,he,hy,hk'⟩ := fill f.a_pos f.c_pos hd' h hk
  obtain ⟨s,sub,card⟩ := (hu.sdiff (finite_singleton g)).exists_subset_card_eq n
  have ng : g ∉ s := fun h => (sub h).2 rfl
  have e₁ : ∀ᶠ x' in 𝓝 x, Real.exp x'.1 * y + z <
      min (P.surplus x') (cap (a-d) c x'.1) :=
    ContinuousAt.eventually_lt (by fun_prop) (hp.surplus.min
        ((continuous_cap a' f.c_pos).comp continuous_fst)).continuousAt he
  have e₂ : ∀ᶠ x' in 𝓝 x, Real.exp x'.1 * (n * y) < Real.exp x'.1 * (a-d) + c :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hy
  refine ⟨_, e₁.and e₂, ?_⟩
  intro E hE _ hsub
  have pt {t} (ht : t ∈ E.cc) : (t,E.h) ∈ E.closed :=
    ⟨ht, E.u_le, le_rfl⟩
  have pk : Pack E.band a c d s (fun _ => y) (fun _ => z) := by
    refine ⟨hd,hd',fun _ _ => y0, fun _ _ => ya, fun _ _ => z0, ?_, ?_⟩
    · intro t ht _ _
      exact (hsub (pt ht)).1.le.trans (min_le_right _ _)
    · intro t ht
      rw [Finset.sum_const, card, nsmul_eq_mul]
      exact (hsub (pt ht)).2.le
  have pd : Paid P y z E.box :=
    ⟨y0,z0,fun t ht => (hsub (pt ht)).1.le.trans (min_le_left _ _)⟩
  have hb := hE.1.trans hD
  have le : F.span P test E.box ≤ F.pack s (fun _ => y) (fun _ => z) E.box := by
    rw [f.pack_eq hb]
    exact le_fmeet (f.span_le_hi hb) fun i hi => f.span_le_rect hb le_rfl (ht i (sub hi).1 ..) pd
  refine le_trans ?_ (Grid.amount_anti f.grid f.val
    (f.nested_slab.inf f.nested_span) (f.nested_slab.inf f.nested_pack) hb
    (inf_le_inf le_rfl le))
  rw [direct hb pk ng, Finset.sum_const, card, nsmul_eq_mul, mul_comm m, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk'.le E.area_nonneg

private theorem lower_aux (hD : D.box ≤ B) (hp : P.Valid D.band) {U : Set Λ}
    (hu : U.Infinite) (test : Λ → ℝ → ℝ → Prop) (ht : ∀ g ∈ U, ∀ y z, test g y z) :
    m * D.integral (P.frac a c) ≤ F.amount r (F.span P test) D := by
  obtain ⟨g,_⟩ := hu.nonempty
  have h := f.shortened_aux direct hD hp hu test ht g le_rfl (half_pos f.a_pos).le
  rw [zero_div, mul_zero, zero_add, sub_zero, div_self f.a_pos.ne', one_mul,
    Grid.amount, Grid.onCell, f.slab_zero hD, inf_eq_right.mpr (f.span_le_hi hD)] at h
  exact h

variable [Infinite Λ]

theorem lower (hD : D.box ≤ B) (hp : P.Valid D.band) :
    m * D.integral (P.frac a c) ≤ F.amount r (F.cone P) D :=
  f.lower_aux direct hD hp infinite_univ _ (by simp)

theorem touch_upper (hD : D.box ≤ B) (hp : P.Valid D.band) (g : Λ)
    (rank : F.amount r (F.cone P) D = m * D.integral (P.frac a c))
    (hd : 0 ≤ d) (hd' : d ≤ a / 2) (hq : ∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 2) :
    r (F.box D.floor) - r (F.touch P .vert g d D) ≤
      m * D.integral (touchDensity P .vert d a c) := by
  have e : m * (D.area * (d/a) + ((a-d)/a) * D.integral (P.frac (a-d) c)) ≤
      F.amount r (fun A => F.cone P A ⊓ F.slab .vert g d A) D := by
    simp_rw [inf_comm (F.cone P _)]
    exact f.shortened_aux direct hD hp infinite_univ _ (by simp) g hd hd'
  rw [f.amount_cone_inter_slab hD, rank, f.amount_short_slab direct hD hd hd',
    ← frac_diff_vert_integral hp f.a_pos f.c_pos hd' hq] at e
  linarith only [e]

end Frame.Regular

namespace Frame

/-- Band exactness premise. -/
def ConeSplit (F : Frame Λ L) (B : Box) : Prop :=
  ∀ ⦃P : Price⦄ ⦃A L R : Box⦄, A ≤ B → P.Valid A.band → A.Bin L R →
    F.cone P L ⊓ F.cone P R = F.cone P A

/-- Only need the basic upper rank bound on boxes. -/
def ExpUpper (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃P : Price⦄ ⦃A : Box⦄, A ≤ B → P.Valid A.band → P.slope = Real.exp →
    r F.hi - r (F.cone P A) ≤ m * A.cell.integral (P.frac a c)

/-- Cone rank at all prices. -/
def Rank (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃D : Cell⦄, D.box ≤ B → ∀ ⦃P : Price⦄, P.Valid D.band →
    F.amount r (F.cone P) D = m * D.integral (P.frac a c)

namespace Regular
variable {P : Price} {D : Cell} {A : Box}
include f

theorem split_cost (split : F.ConeSplit B) {L R : Box}
    (hA : A ≤ B) (hp : P.Valid A.band) (s : A.Bin L R) :
    r (F.cone P A) + r F.hi = r (F.cone P L) + r (F.cone P R) := by
  have lh := f.nested_cone (P := P) |>.bound (s.left.trans hA)
  have rh := f.nested_cone (P := P) |>.bound (s.right.trans hA)
  have sup : F.cone P L ⊔ F.cone P R = F.hi :=
    (sup_le lh.2 rh.2).antisymm <| (f.grid.split_sup hA s).ge.trans (sup_le_sup lh.1 rh.1)
  rw [← split hA hp s, ← sup]
  exact f.val.val (f.nested_cone.mem f.grid (s.left.trans hA))
    (f.nested_cone.mem f.grid (s.right.trans hA))

theorem amount_le_inc (hD : D.box ≤ B) :
    F.amount r (F.cone P) D ≤ r (F.cone P D.floor) - r (F.cone P D.box) := by
  unfold Grid.amount Grid.onCell
  have hA := D.floor_le.trans hD
  have a' := f.grid.bound hA
  have b' := f.nested_cone (P := P) |>.mem f.grid hD
  have k := f.val.mono ⟨le_sup_of_le_left a'.1,sup_le a'.2 b'.2⟩
    (f.nested_cone.mem f.grid hA)
    (sup_le (f.nested_cone.bound hA).1 (f.nested_cone.anti D.floor_le hD))
  linarith only [k, f.val.val a' b']

omit f in
private def slow (P : Price) (u : ℝ) : Price :=
  ⟨fun t => P.level t - (P.slope t - Real.exp t)*u, Real.exp⟩

omit f in
private theorem slow_valid {I : Band} (hp : P.Valid I) (u : ℝ) :
    (slow P u).Valid I :=
  ⟨hp.level.sub ((hp.slope.sub Real.continuous_exp).mul continuous_const),
    Real.continuous_exp, fun _ _ => le_rfl⟩

private theorem compare_inc (hD : D.box ≤ B) (hp : P.Valid D.band) :
    r (F.cone P D.floor) - r (F.cone P D.box) ≤
      r (F.cone (slow P D.u) D.floor) - r (F.cone (slow P D.u) D.box) := by
  let Q := slow P D.u
  have hA := D.floor_le.trans hD
  have p := f.nested_cone (P := P) |>.mem f.grid hA
  have q := f.nested_cone (P := Q) |>.mem f.grid hD
  have le₁ : F.cone P D.floor ≤ F.cone Q D.floor := by
    refine f.le_span hA p.2 ?_
    intro g y z _ C le paid
    refine f.cone_le_rect hA le ⟨paid.y_nonneg, paid.z_nonneg, fun t ht => ?_⟩
    apply le_trans (paid.le t ht)
    have l := hp.le t (Band.cc_mono le.1 ht)
    have v : C.h ≤ D.u := le.2
    unfold Price.surplus Q slow
    dsimp
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v)]
  have le₂ : F.cone P D.floor ⊓ F.cone Q D.box ≤ F.cone P D.box := by
    refine f.le_span hD (inf_le_of_left_le p.2) ?_
    intro g y z _ C le paid
    rcases le_total C.h D.u with v|v
    · exact inf_le_of_left_le (f.cone_le_rect hA ⟨le.1,v⟩ paid)
    refine inf_le_of_right_le (f.cone_le_rect hD le
      ⟨paid.y_nonneg, paid.z_nonneg, fun t ht => ?_⟩)
    apply le_trans (paid.le t ht)
    have l := hp.le t (Band.cc_mono le.1 ht)
    unfold Price.surplus Q slow
    dsimp
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v)]
  have i := f.val.mono ⟨le_inf p.1 q.1, inf_le_of_left_le p.2⟩
    (f.nested_cone.mem f.grid hD) le₂
  have s := f.val.mono ⟨le_sup_of_le_left p.1, sup_le p.2 q.2⟩
    (f.nested_cone.mem f.grid hA) (sup_le le₁ (f.nested_cone.anti D.floor_le hD))
  linarith only [i,s,f.val.val p q]

private theorem neg_inc_super (split : F.ConeSplit B) (hD : D.box ≤ B) (hp : P.Valid D.band) :
    D.Super (fun E => -(r (F.cone P E.floor) - r (F.cone P E.box))) := by
  rintro E L R hE (s | s)
  · have hb := hE.1.trans hD
    have valid := hp.mono hE.1.1
    have lo := f.split_cost split (E.floor_le.trans hb) valid s.floor
    have hi := f.split_cost split hb valid s.box
    linarith only [lo,hi]
  · dsimp only
    rw [s.bottom,s.middle,s.top]
    linarith only

variable [Infinite Λ]
variable (direct : F.Direct B r m a c) (exp : F.ExpUpper B r m a c)
include direct exp

private theorem slow_inc (hD : D.box ≤ B) (hp : P.Valid D.band) :
    r (F.cone P D.floor) - r (F.cone P D.box) ≤
      m * D.integral ((slow P D.u).frac a c) := by
  refine le_trans (f.compare_inc hD hp) ?_
  have hq := slow_valid hp D.u
  have b := exp hD hq rfl
  have l := f.lower direct (D := D.floor.cell) (D.floor_le.trans hD) hq
  rw [f.nested_cone.amount_cell f.grid (D.floor_le.trans hD)] at l
  have s : D.box.cell.VSplit D.floor.cell D := ⟨rfl,rfl,rfl⟩
  rw [s.split.integral_add (hq.frac f.a_pos f.c_pos).continuousOn] at b
  linarith only [l,b]

private theorem inc (split : F.ConeSplit B) (hD : D.box ≤ B) (hp : P.Valid D.band) :
    r (F.cone P D.floor) - r (F.cone P D.box) ≤
      m * D.integral (P.frac a c) := by
  apply neg_le_neg_iff.mp
  rw [← Cell.integral_const_mul, ← Cell.integral_neg]
  refine Cell.integral_le_of_local (f.neg_inc_super split hD hp)
    (((hp.frac f.a_pos f.c_pos).const_mul m).neg.continuousOn) ?_
  intro x _ k hk
  have coin : (slow P x.2).frac a c x = P.frac a c x := by
    have eq : (slow P x.2).surplus x = P.surplus x := by
      simp only [Price.surplus, slow]; ring
    unfold Price.frac Price.q; rw [eq]
  have con : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => -(m * (slow P p.1.2).frac a c p.2)) := by
    have hl := hp.level
    have hs := hp.slope
    unfold Price.frac Price.q Price.surplus slow
    refine (Continuous.neg (Continuous.const_mul (continuous_const.min
      (Continuous.div ?_ ((continuous_cap f.a_pos f.c_pos).comp (by fun_prop))
        (fun _ => (cap_pos f.a_pos f.c_pos _).ne'))) _))
    fun_prop
  rw [← coin] at hk
  obtain ⟨s, hs, t, ht, sub⟩ :=
    mem_nhds_prod_iff.mp (con.continuousAt (x := (x,x)) (lt_mem_nhds hk))
  refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
  intro E hE _ inc
  apply le_trans _ (neg_le_neg (f.slow_inc direct exp (hE.1.trans hD) (hp.mono hE.1.1)))
  rw [← Cell.integral_const_mul, ← Cell.integral_neg, ← Cell.integral_const]
  refine Cell.integral_mono continuousOn_const
    ((((slow_valid hp E.u).frac f.a_pos f.c_pos).const_mul m).neg.continuousOn) ?_
  intro y hy
  have v : (y.1,E.u) ∈ E.closed := ⟨hy.1, le_rfl, E.u_le⟩
  exact le_of_lt (sub (show ((y.1,E.u),y) ∈ s ×ˢ t from ⟨(inc v).1,(inc hy).2⟩))

theorem rank_of_exp (split : F.ConeSplit B) : F.Rank B r m a c :=
  fun _ hD _ hp =>
    ((f.amount_le_inc hD).trans (f.inc direct exp split hD hp)).antisymm (f.lower direct hD hp)

omit [Infinite Λ] exp in
theorem generation (rank : F.Rank B r m a c) (hA : A ≤ B) (hp : P.Valid A.band)
    {U : Set Λ} (hu : U.Infinite) :
    F.span P (fun g _ _ => g ∈ U) A = F.cone P A := by
  have e := (rank (D := A.cell) hA hp).trans_le
    (f.lower_aux direct hA hp hu (fun g _ _ => g ∈ U) (by simp))
  rw [f.nested_cone.amount_cell f.grid hA, f.nested_span.amount_cell f.grid hA,
    sub_le_sub_iff_left] at e
  by_contra ne
  exact e.not_gt <| f.isRank.strict
    (f.nested_cone.mem f.grid hA) (f.nested_span.mem f.grid hA)
    ((f.cone_le_span hA).lt_of_ne (Ne.symm ne))

end Regular
end Frame
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
