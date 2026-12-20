module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single

private theorem expand {L ι : Type*} [Lattice L] {r : L → ℝ} {a b : L}
    (v : IsValOn a b r) (s : Finset ι) (f g : ι → L)
    (hf : ∀ i, f i ∈ Icc a b) (hg : ∀ i, g i ∈ Icc a b)
    (le : ∀ i ∈ s, f i ≤ g i) :
    r (fmeet b s g) - r (fmeet b s f) ≤ ∑ i ∈ s, (r (g i) - r (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have ls : ∀ j ∈ s, f j ≤ g j := fun j hj => le j (Finset.mem_insert_of_mem hj)
    rw [fmeet_insert, fmeet_insert, Finset.sum_insert hi]
    have h1 := v.val (hf i) ⟨le_fmeet v.le (fun j (_ : j ∈ s) => (hf j).1), fmeet_le_self ..⟩
    have h2 := v.val (hg i) ⟨le_fmeet v.le (fun j (_ : j ∈ s) => (hg j).1), fmeet_le_self ..⟩
    have lm := sup_le_sup (le i (Finset.mem_insert_self ..))
      (fmeet_mono (le_refl b) ls)
    have h3 := v.mono
      ⟨le_sup_of_le_left (hf i).1, sup_le (hf i).2 (fmeet_le_self ..)⟩
      ⟨le_sup_of_le_left (hg i).1, sup_le (hg i).2 (fmeet_le_self ..)⟩ lm
    linarith only [h1,h2,h3,ih ls]

variable {Λ L : Type*} [Infinite Λ] [Lattice L] [SupSet L] [InfSet L]
variable {F : Frame Λ L} {B A : Box} {r : L → ℝ} {m a c d : ℝ} {P : Price} {s : Finset Λ}
variable {w : L}

private theorem subdivide_lower (f : F.Regular B r m a c) (h : F.Law B r m a c)
    (hA : A ≤ B) (hp : P.Valid A.band) (hd : 0 ≤ d)
    (tan : TangentSmall P .vert d A.cell a c)
    (whi : w ≤ F.hi)
    (test : ∀ i ∈ s, ∀ X ≤ A, ∀ z : ℝ, 0 ≤ z →
      (∀ t ∈ X.cc, z ≤ P.surplus (t,X.h) + Real.exp t * d) →
      w ≤ F.rect i d z X)
    (z : ℝ) (hz : ∀ t ∈ A.cc, cap a c t / 2 ≤ z)
    (pk : Pack A.band a c 0 s (fun _ => d) (fun _ => z)) :
    (s.card:ℝ) * (m * A.cell.integral (touchDensity P .vert d a c)) ≤
      F.amount r (fun X => F.cone P X ⊔ w) A.cell := by
  let T (i : Λ) := F.touch P .vert i d A.cell
  let S := F.strip (bump P .vert d) .vert
  let R (i : Λ) := F.rect i d z A
  have low (i : Λ) : S i d A ≤ T i := by
    have le := (h.tangent (D := A.cell) hA hp i hd tan).2.1
    rw [f.nested_strip.onCell_cell f.grid hA] at le
    exact le
  have rwTouch (i : Λ) (hi : i ∈ s) : R i ⊔ w ≤ T i := by
    -- both follow from universal property
    refine le_trans ?_ (low i)
    apply f.le_span hA (sup_le (f.nested_rect.bound hA).2 whi)
    rintro g y z' ⟨rfl, hy⟩ X le py
    change y ≤ d at hy
    have hx (t : ℝ) (ht : t ∈ X.cc) :
        z' ≤ P.surplus (t,X.h) + Real.exp t * d := by
      have k := py.le t ht
      rw [bump_surplus] at k
      exact le_trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos t).le py.y_nonneg)) k
    have xA := Band.cc_mono le.1 X.band.lo_mem_cc
    have zz : z' ≤ z := calc
      _ ≤ _ := hx _ X.band.lo_mem_cc
      _ ≤ P.q (X.lo,X.h) + Real.exp X.lo * d := by
        exact add_le_add (le_max_left _ _) le_rfl
      _ ≤ cap a c X.lo / 2 := tan (X.lo,X.h) ⟨xA,X.h_nonneg,le.2⟩
      _ ≤ z := hz _ xA
    exact sup_le (f.rect_le_rect hA le hy zz)
      ((test g hi X le z' py.z_nonneg hx).trans (f.rect_anti hy le_rfl))
  have tm (i : Λ) : T i ∈ Icc F.lo F.hi := f.touch_mem hA
  have expn := expand f.val s R T (fun i => f.nested_rect.mem f.grid hA) tm
    (fun i hi => le_sup_left.trans (rwTouch i hi))
  let τ := m * A.cell.integral (touchDensity P .vert d a c)
  let σ := m * A.cell.area * (d / a * (z / c))
  have diff (i : Λ) (hi : i ∈ s) : r (T i) - r (R i) = σ - τ := by
    have eT := (h.tangent (D := A.cell) hA hp i hd tan).1
    unfold Frame.TouchRank at eT
    rw [f.grid.cell_floor hA] at eT
    change r F.hi - r (T i) = τ at eT
    have eR := f.amount_pack h.direct (D := A.cell) hA
      (pk.mono le_rfl (Finset.singleton_subset_iff.mpr hi))
    rw [f.nested_pack.amount_cell f.grid hA, f.pack_singleton hA, Finset.sum_singleton] at eR
    change r F.hi - r (R i) = σ at eR
    linarith only [eT,eR]
  rw [Finset.sum_congr rfl diff, Finset.sum_const, nsmul_eq_mul] at expn
  have dir : r F.hi - r (fmeet F.hi s R) = s.card * σ := by
    have dir := f.amount_pack h.direct (D := A.cell) hA pk
    rw [f.nested_pack.amount_cell f.grid hA, f.pack_eq hA,
      Finset.sum_const,nsmul_eq_mul] at dir
    exact dir.trans (by dsimp [σ]; ring)
  have ns := (f.nested_cone (P := P)).sup_const whi
  rw [ns.amount_cell f.grid hA]
  refine le_trans (b := r F.hi - r (fmeet F.hi s T)) ?_ ?_
  · change ↑s.card * τ ≤ _
    linarith only [dir,expn]
  · apply sub_le_sub_left
    apply f.val.mono (ns.mem f.grid hA)
      ⟨le_fmeet f.val.le (fun i _ => (tm i).1),fmeet_le_self ..⟩
    apply le_fmeet (ns.bound hA).2
    intro i hi
    exact sup_le (by rw [show T i = _ from f.touch_cell hA]; exact le_sup_left)
      (le_sup_right.trans (rwTouch i hi))

private theorem tweak (ha : 0 < a) (hc : 0 < c)
    {η n t : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) (hn : 0 ≤ n)
    (total : Real.exp t * a + c ≤ Real.exp t * (n*d)) :
    ∃ b ∈ Icc (0:ℝ) d, ∃ z : ℝ, ∀ᶠ t in 𝓝 t,
      z ∈ Icc (cap a c t / 2) (cap a c t * 3 / 4) ∧
      Real.exp t * (n*b) ∈ Icc (η * (Real.exp t * a + c)) (Real.exp t * a + c) := by
  have ν := Real.exp_pos t
  have q : 0 < Real.exp t * a + c := by positivity
  obtain ⟨b',hb1,hb2⟩ := exists_between (mul_lt_of_lt_one_left q hη.2)
  have np : 0 < n := hn.lt_of_ne (by rintro rfl; simp at total; exact not_le.mpr q total)
  let b := b' / (Real.exp t * n)
  have eq : Real.exp t * (n*b) = b' := by dsimp [b]; field_simp
  have bp : 0 ≤ b := div_nonneg ((mul_pos hη.1 q).trans hb1).le (by positivity)
  have bd : b ≤ d := (mul_le_mul_iff_right₀ np).mp
    ((mul_le_mul_iff_right₀ ν).mp (eq.le.trans (hb2.le.trans total)))
  obtain ⟨z,hz1,hz2⟩ := exists_between (show cap a c t / 2 < cap a c t * 3 / 4 by
    linarith only [cap_pos ha hc t])
  refine ⟨b,⟨bp,bd⟩,z,?_⟩
  have H := (continuous_cap ha hc).continuousAt (x := t)
  have νc := Real.continuous_exp.continuousAt (x := t)
  have A := (νc.mul_const a).add_const c
  have D := νc.mul_const (n*b)
  filter_upwards [
    (H.div_const 2).eventually_lt continuousAt_const hz1,
    continuousAt_const.eventually_lt ((H.mul_const 3).div_const 4) hz2,
    (A.const_mul η).eventually_lt D (hb1.trans_le eq.ge),
    D.eventually_lt A (eq.trans_lt hb2)]
    with _ h i j k using ⟨⟨h.le,i.le⟩,j.le,k.le⟩

private theorem density_le {η n : ℝ} {b : ℝ} {D : Cell}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m) (hp : P.Valid D.band)
    (hη : 0 ≤ η)
    (amount : ∀ t ∈ D.cc, η * (Real.exp t * a + c) ≤ Real.exp t * (n*b)) :
    η * (m * D.integral (P.frac a c)) ≤
      n * (m * D.integral (touchDensity P .vert b a c)) := by
  rw [mul_left_comm η, mul_left_comm n]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [← D.integral_const_mul, ← D.integral_const_mul]
  apply Cell.integral_mono
    (continuous_const.mul (hp.frac ha hc)).continuousOn
    (continuous_const.mul (continuous_touchDensity hp ha hc)).continuousOn
  intro x hx
  calc
    η * P.frac a c x ≤ η * (P.q x / cap a c x.1) :=
      mul_le_mul_of_nonneg_left (min_le_right ..) hη
    _ = P.q x * (η * (Real.exp x.1 * a + c)) / (Real.exp x.1*a*c) := by
      rw [cap, harm, div_div_eq_mul_div]; ring
    _ ≤ P.q x * (Real.exp x.1 * (n*b)) / (Real.exp x.1*a*c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (amount x.1 hx.1) Price.q_nonneg) (by positivity)
    _ = _ := by
      unfold touchDensity
      simp only [Side.scale, Pi.mul_apply]
      ring

theorem Frame.Regular.subdivide (f : F.Regular B r m a c) (h : F.Law B r m a c)
    (hA : A ≤ B) (hp : P.Valid A.band)
    (total : ∀ t ∈ A.cc, Real.exp t * a + c ≤ Real.exp t * (s.card * d))
    (small : ∀ t ∈ A.cc, Real.exp t * d ≤ cap a c t / 4)
    (tan : TangentSmall P .vert d A.cell a c)
    (whi : w ≤ F.hi)
    (test : ∀ i ∈ s, ∀ X ≤ A, ∀ z : ℝ, 0 ≤ z →
      (∀ t ∈ X.cc, z ≤ P.surplus (t,X.h) + Real.exp t * d) →
      w ≤ F.rect i d z X) :
    w ≤ F.cone P A := by
  have ns := (f.nested_cone (P := P)).sup_const whi
  suffices goal : ∀ η ∈ Ioo (0:ℝ) 1, η * (m * A.cell.integral (P.frac a c)) ≤
      F.amount r (fun X => F.cone P X ⊔ w) A.cell by
    have clim : 1 ∈ closure (Ioo (0:ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
    have ge := (isClosed_le
      (continuous_id'.mul (continuous_const (y := m * A.cell.integral (P.frac a c))))
      continuous_const).closure_subset_iff.mpr goal clim
    change (1:ℝ) * _ ≤ _ at ge
    rw [one_mul, ← h.rank (D := A.cell) hA hp,
      f.nested_cone.amount_cell f.grid hA, ns.amount_cell f.grid hA,
      sub_le_sub_iff_left] at ge
    rw [← sup_eq_left]
    by_contra neq
    exact (f.isRank.strict (f.nested_cone.mem f.grid hA) (ns.mem f.grid hA)
      (lt_of_le_of_ne le_sup_left (Ne.symm neq))).not_ge ge
  intro η hη
  let D := A.cell.withBand
  have DA {I : Band} (i : I ≤ A.band) : D I ≤ A.cell := Cell.withBand_le i
  apply Band.patch (I := A.band) (P := fun I =>
    η * (m * (D I).integral (P.frac a c)) ≤
      F.amount r (fun X => F.cone P X ⊔ w) (D I))
  · intro I L R i split left right
    have sp : (D I).Split (D L) (D R) := (Cell.hsplit_withBand split).split
    rw [sp.integral_add (hp.frac f.a_pos f.c_pos).continuousOn, mul_add, mul_add]
    exact (add_le_add left right).trans (Grid.amount_super f.grid f.val ns
      ((DA i).trans (Box.le_cell.mpr hA)) sp)
  · intro t ht
    obtain ⟨b,hb,z,hz⟩ := tweak f.a_pos f.c_pos hη (Nat.cast_nonneg _) (total t ht)
    obtain ⟨U,hU,k⟩ := eventually_iff_exists_mem.mp hz
    refine ⟨U,hU,?_⟩
    intro I i _ inc
    have kp : P.Valid (D I).band := hp.mono i
    apply le_trans (density_le f.a_pos f.c_pos f.mass.nonneg kp hη.1.le
      (fun x hx => (k x (inc hx)).2.1))
    apply subdivide_lower f h (A := (D I).box) ((DA i).1.trans hA) kp hb.1
      (tan.mono hb.2 (DA i)) whi _ z (fun x hx => (k x (inc hx)).1.1)
    · have ds : d ≤ a/2 := by
        apply (mul_le_mul_iff_right₀ (Real.exp_pos t)).mp
        linarith only [small t ht, cap_lt_vert f.a_pos f.c_pos t, cap_pos f.a_pos f.c_pos t]
      have zp : 0 ≤ z := (half_pos (cap_pos f.a_pos f.c_pos I.lo)).le.trans
        (k _ (inc I.lo_mem_cc)).1.1
      refine ⟨le_rfl,(half_pos f.a_pos).le,fun _ _ => hb.1,fun _ _ => hb.2.trans ds,
        fun _ _ => zp, ?_, ?_⟩
      · intro x hx _ _
        rw [sub_zero]
        linarith only [mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos x).le,
          (k x (inc hx)).1.2, small x (Band.cc_mono i hx)]
      · intro x hx
        rw [Finset.sum_const,nsmul_eq_mul,sub_zero]
        exact (k x (inc hx)).2.2
    · intro j hj X le p hn hl
      apply le_trans (test j hj X (le.trans (DA i).1) p hn (fun x hx =>
        (hl x hx).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.2
          (Real.exp_pos x).le))))
      exact f.rect_anti hb.2 le_rfl

end OAI.NumberTheory.BSD.RADCOM.Cones.Single
