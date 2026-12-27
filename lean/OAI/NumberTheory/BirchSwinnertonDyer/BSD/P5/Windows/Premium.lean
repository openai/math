module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Terms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open Real

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable [Linear ℂ C] [CostLinear ℂ C] {I : Type*}

/-- Both ordinary and sharp bounds, on a single family of presentations,
in low degrees. -/
structure Premium (r : C → ℝ≥0∞) (T N : I → ℝ)
    {X : I → EntCat C} (W : ∀ i, X i ⟶ X i) extends Coach r T N W where
  low : Lin T N
  gap : ∀ i (x : (X i).seq.ι), 0 < (X i).seq.d x →
    exp (2 * T i) * K i ≤ ((X i).seq.d x : ℝ)
  discount : Discount T (fun i => T i + N i) W

variable {r : C → ℝ≥0∞} {T N : I → ℝ} {X : I → EntCat C} {W : ∀ i, X i ⟶ X i}

namespace Premium

variable (h : Premium r T N W)
include h

theorem short : Caliber r T (fun i => (X i).seq.base) :=
  h.fares.caliber.mono ((Lin.refl T).add h.low)

theorem card : ExpLin T (fun i => (Nat.card ((X i).seq.Ball 0) : ℝ)) :=
  h.short.card (.const ..)

theorem ranked : ∃ M > 0, ∃ δ > 0, ∀ i u, 0 ≤ u →
    radiusRank r (X i).seq.base u ≤ ENNReal.ofReal
      (exp (M * (T i + ell (N i)) - δ * N i) * (1+u)) :=
  h.short.low_ranked h.horizon h.low

private theorem save (i : I) (z : ℂ) (hz : Sun (T i) z)
    {s} (hs : s ≤ 0.001 * pace (T i)^2)
    {U V : C} (f : U ⟶ V) :
    ocost f (-0.01*T i*‖z‖) ≤ ocost (token (T i) (tare T i) z 0 • f) s := by
  have b := token_ne (T i) (tare T i) z 0
  conv_lhs => rw [← inv_smul_smul₀ b f]
  apply ocost_smul
  rw [norm_inv,norm_token,tag_zero,← exp_neg, ← exp_add, exp_le_exp]
  have ht : 0 < T i := by linarith [h.horizon i]
  have hp : pace (T i) ≤ 2*T i := by
    rw [pace, abs_of_pos ht]
    linarith [h.horizon i]
  have q : pace (T i)^2 ≤ 2*T i * (4*‖z‖) := by
    rw [sq]
    gcongr
    linarith [hz.1,Complex.re_le_norm z]
  have hr : 0 ≤ z.re := by linarith [hz.1]
  have hnorm : ‖z‖ ≤ 2*z.re := by
    linarith [Complex.norm_le_abs_re_add_abs_im z, abs_of_nonneg hr, hz.2]
  rw [neg_neg,headwind,← max_add_add_right,max_le_iff]
  constructor <;> linarith [mul_nonneg ht.le hr, mul_le_mul_of_nonneg_left hnorm ht.le]

theorem sharp : ∃ δ > 0, ∀ a > 0, ∀ J : Growth, ∃ t₀, ∀ i, t₀ ≤ T i →
    ∀ z, Sun (T i) z → ‖z‖ ≤ J (T i) →
    ∀ y x, (X i).seq.d y = 0 → (X i).seq.d x = 0 →
      ocost ((W i).mat.eval z y x) (-δ * T i * ‖z‖)
        ≤ ENNReal.ofReal (exp (-a * T i)) := by
  refine ⟨0.01,by norm_num,fun a ha _J => ?_⟩
  let S i := T i + N i
  obtain ⟨c,_,g⟩ := (((Lin.refl T).add h.low).abs.add
    (.const T (ell (1 + log 3))))
  obtain ⟨s,hs,p⟩ := affordable_iff_ocost.mp (h.discount c) a
  obtain ⟨t,ht⟩ := eventually_large.mp (Subquad.eventually hs
    (by positivity : (0 : ℝ) < 0.001))
  refine ⟨t,fun i hi z hz _ y x hy hx => ?_⟩
  have he : ell (slopeHeight z) ≤ ell (1 + log 3) := by
    have hu : |z.im| / (1 + |z.re|) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [hz.2, le_abs_self z.re])
    have hr := (slopeHeight_pos z).le
    unfold ell
    gcongr
    unfold slopeHeight
    gcongr
    linarith
  let q : Special T S X c := ⟨⟨⟨i,z,0⟩,x,y⟩, hx, hy,
    (add_le_add le_rfl he).trans ((le_abs_self _).trans (g i))⟩
  have hp : T i ≤ pace (T i) := by rw [pace]; linarith [le_abs_self (T i)]
  specialize p q
  change ocost ((voucher _ _ _ 0 (W i)).mat y x) _ ≤ _ at p
  rw [voucher_head] at p
  exact (h.save i z hz ((le_abs_self _).trans (ht q (hi.trans hp))) _).trans
    (p.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hp (by linarith)))))

end Premium

abbrev Runway.first (a : Runway) (T : I → ℝ) (i : I) : Board T a :=
  ⟨i,a.star (T i),le_rfl⟩

private theorem first_sale {a : Runway} {g : ∀ q : Board T a, Grow (X q.i)}
    (h : Offer r T (fun i => T i + N i) W g) (degree : ∀ i, 0 ≤ N i) :
    Sale r T (fun i => T i + N i) (fun i => a.K (T i)) (fun i => a.star (T i))
      (fun i => (g (a.first T i)).enlarge (W i)) := by
  have le : Lin (fun i => T i + N i) T := by
    refine (Lin.refl _).of_le' fun i => ?_
    have hl : 20 ≤ T i := h.large (a.first T i)
    rw [abs_of_pos (by linarith)]
    exact le_add_of_nonneg_right (degree _)
  exact (h.reindex (a.first T)).mono
    ((Lin.refl _).add (((a.cut T).mono le).ell))

private def first_premium {a : Runway} {g : ∀ q : Board T a, Grow (X q.i)}
    (h : Offer r T (fun i => T i + N i) W g)
    (degree : ∀ i, 0 ≤ N i) (low : Lin T N) :
    Premium r T N (fun i => (g (a.first T i)).enlarge (W i)) where
  K i := a.K (T i)
  fares := (first_sale h degree).toFares
  degree := degree
  budget := (a.budget T).mono ((Lin.refl _).of_le' fun i => by
    have hl : 20 ≤ T i := h.large (a.first T i)
    rw [abs_of_pos (by linarith)]
    exact le_add_of_nonneg_right (ell_nonneg _))
  low := low
  gap i x hx := (a.gap _).trans (by exact_mod_cast (first_sale h degree).gap i x hx)
  discount := (first_sale h degree).discount

theorem Itinerary.install {b : ∀ i, X i ⟶ X i} (h : Itinerary r T N W b)
    (B : ℝ) :
    ∃ t, ∃ g : ∀ i : Low T N B t, Grow (X i.1),
    ∃ b' : ∀ i, (g i).Y ⟶ (g i).Y,
    Nonempty (Premium r (fun i => T i.1) (fun i => N i.1)
      (fun i => (g i).enlarge (W i.1))) ∧
    ∀ i, Widen (g i) (b i.1) (b' i) := by
  obtain ⟨c⟩ := h.coach
  obtain ⟨t,w⟩ := h.widen
  let A := Low T N B (max t B)
  let f (i : A) : Early T N t :=
    ⟨i.val,(le_max_left ..).trans i.property.1,
      i.property.2.trans (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans i.property.1)
          (zero_le_one.trans (c.horizon _)))⟩
  have low : Lin (fun i : A => T i.val) (fun i => N i.val) := by
    refine ((Lin.refl _).const_mul B).of_le' fun i => ?_
    rw [abs_of_nonneg (c.degree _)]
    exact i.property.2
  obtain ⟨a,g,b',u,v⟩ := w.reindex f
  exact ⟨max t B, fun i => g (a.first _ i), fun i => b' (a.first _ i),
    ⟨first_premium u (fun i => c.degree _) low⟩, fun i => v _⟩

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
