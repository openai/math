module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Impl.Emit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Weight outside a rectangle

Cost at the preliminary tolerance, saving in log radius proportional
to the clipped depth at the boundary. Includes the case of an empty
rectangle (estimate on the full packed value).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Windows.Fare

open CategoryTheory
open scoped ENNReal
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Real

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

section
variable {X Y Z : C}

/-- Pay at most `c` to achieve log radius `v`. -/
structure Paid (f : X ⟶ Y) (v c : ℝ) : Prop where
  nonneg : 0 ≤ c
  le : ocost f v ≤ ENNReal.ofReal c

namespace Paid

variable {f : X ⟶ Y} {v c : ℝ}

lemma mono (h : Paid f v c) {v' c' : ℝ} (hv : v ≤ v') (hc : c ≤ c') :
    Paid f v' c' :=
  ⟨h.nonneg.trans hc, (ocost_mono f hv).trans (h.le.trans (ENNReal.ofReal_le_ofReal hc))⟩

lemma pre (h : Paid f v c) (g : Z ⟶ X) (hg : ocost g 0 = 0) : Paid (g ≫ f) v c := by
  have hh := ocost_comp g f 0 v
  rw [hg, zero_add, zero_add] at hh
  exact ⟨h.nonneg, hh.trans h.le⟩

lemma post (h : Paid f v c) (g : Y ⟶ Z) (hg : ocost g 0 = 0) : Paid (f ≫ g) v c := by
  have hh := ocost_comp f g v 0
  rw [hg, add_zero, add_zero] at hh
  exact ⟨h.nonneg, hh.trans h.le⟩

lemma add (h : Paid f (v-1) c) {g : X ⟶ Y} {d : ℝ} (k : Paid g (v-1) d) :
    Paid (f+g) v (c+d) := by
  have ha : exp (v-1) + exp (v-1) ≤ exp v :=
    calc
      _ = exp (v-1) * 2 := (mul_two _).symm
      _ ≤ exp (v-1) * exp 1 := by gcongr; linarith [add_one_le_exp 1]
      _ = _ := by rw [← exp_add, sub_add_cancel]
  exact ⟨add_nonneg h.nonneg k.nonneg,
    (ocost_add f g ha).trans ((add_le_add h.le k.le).trans_eq
      (ENNReal.ofReal_add h.nonneg k.nonneg).symm)⟩

lemma shrink [ShrinkRank C] {d r : ℝ} (h : Paid f (v+d) c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hf : ShrinkRank.rk f ≤ ENNReal.ofReal r) : Paid f v (c + r*(1+d)) := by
  have hk : 0 ≤ r*(1+d) := by positivity
  refine ⟨add_nonneg h.nonneg hk, (ShrinkRank.shrink f v hd).trans ?_⟩
  rw [ENNReal.ofReal_add h.nonneg hk, ENNReal.ofReal_mul hr]
  exact add_le_add h.le (mul_le_mul_left hf _)

lemma sum {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y)) {q : ℝ}
    (h : ∀ i ∈ s, Paid (g i) v (exp c)) (hc : (s.card : ℝ) ≤ exp q) :
    Paid (∑ i ∈ s, g i) (v+q) (exp (c+q)) := by
  have hb (x : ℝ) : ∑ _i ∈ s, exp x ≤ exp (x+q) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, exp_add]
    gcongr
  refine ⟨(exp_pos _).le, (ocost_sum s g (fun _ => v) (hb v)).trans
    ((Finset.sum_le_sum (fun i hi => (h i hi).le)).trans ?_)⟩
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  exact ENNReal.ofReal_le_ofReal (hb c)

end Paid
end

variable [HasTower C]

/-- The depth rectangle. Both indices inside. -/
def rect (X : DSeq C) (f : X.tower ⟶ X.tower) (m : ℝ) : X.tower ⟶ X.tower :=
  X.tCut m ≫ f ≫ X.tCut m

lemma Paid.rectangle [TowerCost C]
    (X : DSeq C) {f : X.tower ⟶ X.tower} {v c : ℝ}
    (h : Paid f v c) (m : ℝ) :
    Paid (rect X f m) v c :=
  (h.post _ (X.ocost_tCut m)).pre _ (X.ocost_tCut m)

variable [Linear ℝ C]

section
variable {X : DSeq C} {F : Mat X X} {q : X.ι → ℝ}
  {f : X.tower ⟶ X.tower}

lemma rect_eq_sum (h : Emits F q q f) (m : ℝ) :
    rect X f m =
    ∑ ij ∈ (X.shortSet m) ×ˢ (X.shortSet m),
      X.rProj q ij.1 ≫ F ij.2 ij.1 ≫ X.rIn q ij.2 := by
  rw [rect, DSeq.tCut, Finset.sum_product]
  rw [DSeq.tTrunc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← X.proj_rIn q x, ← X.proj_rIn q y, Category.assoc, h.get_assoc]

lemma paid_rect_sum [TowerCost C]
    (h : Emits F q q f) {m v c b : ℝ}
    (hq : ∀ i ∈ X.shortSet m, q i = 0)
    (hcard : ((X.shortSet m).card : ℝ)^2 ≤ exp b)
    (hf : ∀ i ∈ X.shortSet m, ∀ j ∈ X.shortSet m, Paid (F j i) v (exp c)) :
    Paid (rect X f m) (v+b) (exp (c+b)) := by
  rw [rect_eq_sum h]
  refine Paid.sum _ _ ?_ (by simpa [pow_two] using hcard)
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  dsimp only
  simp only [DSeq.rProj, DSeq.rIn, hq i hi, hq j hj, neg_zero, exp_zero, one_smul]
  exact ((hf i hi j hj).post _ (X.ocost_tι j)).pre _ (TowerCost.proj X i)

private def outside (F : Mat X X) (m : ℝ) : Mat X X :=
  Mat.of (fun y x =>
    if |(X.d x : ℝ)| < m ∧ |(X.d y : ℝ)| < m then 0 else F y x)

omit [CostCat C] [Linear ℝ C] [HasTower C] in
private lemma outside_zero : outside F 0 = F := by
  ext y x
  simp [outside, not_lt_of_ge (abs_nonneg _)]

private lemma emits_rest (h : Emits F q q f) (m : ℝ) :
    Emits (outside F m) q q (f - rect X f m) := by
  intro y
  rw [Preadditive.sub_comp, rect, Category.assoc, Category.assoc, DSeq.tCut_rProj]
  split_ifs with hy
  · refine ((h y).sub ((h y).pre _)).congr_fun ?_
    intro x
    rw [DSeq.tCut_rProj_assoc]
    split_ifs with hx <;> simp [outside, hx, hy]
  · rw [Limits.comp_zero, Limits.comp_zero, sub_zero]
    exact (h y).congr_fun (fun x => by simp [outside, hy])

end

/-! ### Decay in clipped depth -/

def slope (K M x : ℝ) : ℝ := max (x / K - 2*M) 0

private def fuzz (K M : ℝ) : ℝ := (12*(1+M)*K)⁻¹

section
variable {K M x y m : ℝ}

private lemma slope_nonneg (K M x : ℝ) : 0 ≤ slope K M x :=
  le_max_right ..

private lemma slope_mono (hK : 0 < K) : Monotone (slope K M) := by
  intro x y h
  unfold slope
  gcongr

/-- Conjugating yields decay (u+u')/6. -/
private lemma clip_decay (K M x y : ℝ) :
    leaning K M x y + clip K M x - clip K M y ≤ -(slope K M x + slope K M y)/6 := by
  change _ + slope K M x / 2 - slope K M y / 2 ≤ _
  have hz : leaning K M x y ≤ 0 := neg_nonpos.mpr (le_max_right ..)
  have h : leaning K M x y ≤ -(slope K M x - slope K M y/2) := by
    unfold slope
    rcases max_choice (x/K-2*M) 0 with e|e <;> rw [e]
    · have h₁ : leaning K M x y ≤ -((x-y/2)/K-M) := neg_le_neg (le_max_left ..)
      rw [sub_div, div_right_comm y] at h₁
      linarith only [h₁, le_max_left (y/K-2*M) 0]
    · linarith only [hz, le_max_right (y/K-2*M) 0]
  linarith only [h, hz]

private lemma fuzz_le (K : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    fuzz K M * x ≤ slope K M x / 12 + 1/2 := by
  rw [fuzz, mul_comm (12*(1+M)), ← div_eq_inv_mul, ← div_div,
    div_le_iff₀ (show 0 < 12*(1+M) by positivity)]
  have hx : x/K - 2*M ≤ slope K M x := le_max_left ..
  linarith only [hx, hM, mul_nonneg (slope_nonneg K M x) hM]

/-- Reserve half of the decay for summing. -/
private lemma entry_bound (hK : 0 < K) (hM : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hout : ¬ (|x| < m ∧ |y| < m)) (w : ℝ) :
    w + leaning K M x y ≤
      w + 1 - slope K M m / 12
        - fuzz K M * (|x| ^ (1:ℝ) + |y| ^ (1:ℝ)) - clip K M x + clip K M y := by
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at hout ⊢
  rw [rpow_one, rpow_one]
  have h : slope K M m ≤ slope K M x + slope K M y := by
    rcases not_and_or.mp hout with h|h
    · exact (slope_mono hK (le_of_not_gt h)).trans
        (le_add_of_nonneg_right (slope_nonneg ..))
    · exact (slope_mono hK (le_of_not_gt h)).trans
        (le_add_of_nonneg_left (slope_nonneg ..))
  linarith only [h, clip_decay K M x y, fuzz_le K hM x, fuzz_le K hM y]
end

omit [HasTower C] [Linear ℝ C] in
private lemma weight_outside {I : Type*} {u w K M : I → ℝ} {X : I → DSeq C}
    {F : ∀ i, Mat (X i) (X i)}
    (h : Weight (Entry.param u)
      (fun e : MEntry X X => w e.i + leaning (K e.i) (M e.i) e.dx e.dy)
      (fun e => F e.i e.y e.x))
    (hk : ∀ i, 0 < K i) (hm : ∀ i, 0 ≤ M i)
    (hn : ∀ i, (X i).toShape.Nonneg) (m : I → ℝ) :
    Weight (Entry.param u) (fun e : MEntry X X =>
      w e.i + 1 - slope (K e.i) (M e.i) (m e.i) / 12
      - fuzz (K e.i) (M e.i) * (|(e.dx : ℝ)| ^ (1:ℝ) + |(e.dy : ℝ)| ^ (1:ℝ))
      - clip (K e.i) (M e.i) e.dx + clip (K e.i) (M e.i) e.dy)
      (fun e => outside (F e.i) (m e.i) e.y e.x) := by
  rw [weight_iff] at h ⊢
  obtain ⟨P, h⟩ := h
  refine ⟨P, fun e a ha => ?_⟩
  simp only [outside]
  split_ifs with he
  · simp
  · refine (ocost_mono _ (add_le_add ?_ le_rfl)).trans (h e a ha)
    refine entry_bound (hk _) (hm _) ?_ ?_ he _
    · exact_mod_cast hn e.i e.x
    · exact_mod_cast hn e.i e.y

variable [TowerCost C] [CostLinear ℝ C]

private lemma outside_series {I : Type*} {u w K M : I → ℝ} {X : I → DSeq C}
    {F : ∀ i, Mat (X i) (X i)}
    (h : Weight (Entry.param u)
      (fun e : MEntry X X => w e.i + leaning (K e.i) (M e.i) e.dx e.dy)
      (fun e => F e.i e.y e.x))
    (hk : ∀ i, 0 < K i) (hm : ∀ i, 0 ≤ M i)
    (hk' : Moderate u K) (hm' : Moderate u M)
    (hn : ∀ i, (X i).toShape.Nonneg) (hf : Format u (fun i => (X i).toShape)) :
    let q i x := clip (K i) (M i) ((X i).d x)
    let f i := (F i).emit (q i) (q i)
    (∀ i, Emits (F i) (q i) (q i) (f i)) ∧
    Weight (fun i : I × ℝ => u i.1)
      (fun i => w i.1 + 1 - slope (K i.1) (M i.1) i.2 / 12)
      (fun i => f i.1 - rect (X i.1) (f i.1) i.2) := by
  intro q f
  have rate : DecayRate u (fun i => fuzz (K i) (M i)) := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hk i
      have := hm i
      unfold fuzz
      positivity
    · simp only [fuzz, inv_inv]
      exact ((Moderate.const ..).mul ((Moderate.const ..).add hm')).mul hk'
  have fmt := hf.reindex (Prod.fst : I × ℝ → I) (Poly.refl _)
  have out := weight_outside
    (u := fun i : I × ℝ => u i.1) (w := fun i => w i.1) (K := fun i => K i.1)
    (M := fun i => M i.1) (X := fun i => X i.1) (F := fun i => F i.1)
    (h.reindex (Entry.map Prod.fst)) (fun i => hk _) (fun i => hm _) (fun i => hn _) Prod.snd
  obtain ⟨hpack, hem⟩ := Impl.emit_rpow (S := weightSys C)
    (F := fun i : I × ℝ => outside (F i.1) i.2)
    (p := fun i => q i.1) (q := fun i => q i.1) (r := fun _ => ())
    (w := fun i => w i.1 + 1 - slope (K i.1) (M i.1) i.2 / 12)
    fmt fmt (rate.reindex _) zero_lt_one le_rfl out
  have hall (i) : Emits (F i) (q i) (q i) (f i) := by
    simpa only [outside_zero] using (hem (i, 0)).1
  exact ⟨hall, ScaledWeight.congr hpack fun i => (emits_rest (hall i.1) i.2).emit_eq⟩

variable [Linear ℂ C] [CostLinear ℂ C] {I : Type*} {r : C → ℝ≥0∞} {T N : I → ℝ}
  {X : I → EntCat C} {W : ∀ i, X i ⟶ X i}

private lemma series (h : Coach r T N W) :
    (∀ w : Sit I,
      let q := gauge (X w.i).seq.toShape (h.K w.i) w.p
      Emits ((W w.i).mat.eval (w.p.iy + w.z)) q q
        (packed (W w.i) (h.K w.i) w.p (w.p.iy + w.z))) ∧
    Weight (fun i : Sit I × ℝ => Sit.size T N i.1)
      (fun i => headwind (T i.1.i) i.1.z + 1 -
        slope (h.K i.1.i) i.1.p.M i.2 / 12)
      (fun i =>
        let f := packed (W i.1.i) (h.K i.1.i) i.1.p (i.1.p.iy + i.1.z)
        f - rect (X i.1.i).seq.base f i.2) := by
  let u : Sit I → ℝ := Sit.size T N
  refine outside_series (u := u)
    (w := fun i => headwind (T i.i) i.z)
    (K := fun i => h.K i.i) (M := fun i => i.p.M)
    (X := fun i => (X i.i).seq.base)
    (F := fun i => (W i.i).mat.eval (i.p.iy + i.z))
    h.weight (fun i => zero_lt_one.trans_le (h.one_le _)) (fun i => i.p.nonneg)
    ?_ ?_ (fun i => h.nonneg _) ?_
  · refine (h.budget.moderate.comp Sit.i).mono ((Poly.refl u).of_le' fun i => ?_)
    dsimp only [u, Sit.size]
    have ht := zero_le_one.trans (h.horizon i.i)
    rw [abs_of_nonneg (add_nonneg ht (ell_nonneg _))]
    linarith [ell_le (N i.i), abs_of_nonneg (h.degree i.i), ell_nonneg i.p.M, ell_nonneg ‖i.z‖]
  · refine (Poly.refl u).of_le' (fun i => ?_)
    dsimp only [u, Sit.size]
    rw [abs_of_nonneg (ell_nonneg _)]
    linarith [h.horizon i.i, h.degree i.i, ell_nonneg ‖i.z‖]
  · refine h.format.reindex Sit.i ((Poly.refl u).of_le' fun i => ?_)
    dsimp only [u, Sit.size]
    rw [abs_of_nonneg (add_nonneg (zero_le_one.trans (h.horizon _)) (h.degree _))]
    linarith [ell_nonneg i.p.M, ell_nonneg ‖i.z‖]

theorem packed_emits (h : Coach r T N W) (w : Sit I) :
    let q := gauge (X w.i).seq.toShape (h.K w.i) w.p
    Emits ((W w.i).mat.eval (w.p.iy + w.z)) q q
      (packed (W w.i) (h.K w.i) w.p (w.p.iy + w.z)) :=
  (series h).1 w

/-- Preliminary tolerance pays for the entire sum outside any rectangle,
with saving corresponding to the rectangle depth. -/
def Initial (h : Coach r T N W) (L : ℝ) (P : Growth) : Prop :=
  ∀ (w : Sit I) (m : ℝ),
    let f := packed (W w.i) (h.K w.i) w.p (w.p.iy + w.z)
    let u := T w.i + N w.i + addenda w.p w.z
    Paid (f - rect (X w.i).seq.base f m)
      (headwind (T w.i) w.z + P u - slope (h.K w.i) w.p.M m / 12)
      (exp (-L * u))

theorem initial (h : Coach r T N W) {L : ℝ} (hL : 0 < L) :
    ∃ P, Initial h L P := by
  obtain ⟨Q, k⟩ := weight_iff.mp (series h).2
  refine ⟨1 + Q.comp (Growth.const (L+2) * Growth.id), ?_⟩
  intro w m f u
  have hu : 1 ≤ u := by
    dsimp only [u, addenda]
    linarith [h.horizon w.i, h.degree w.i, ell_nonneg w.p.M, ell_nonneg ‖w.z‖]
  have he : Sit.size T N w = u := add_assoc ..
  have h₀ := k (w, m) ((L+1)*u)
    (one_le_mul_of_one_le_of_one_le (by linarith) hu)
  have hn := zero_le_one.trans hu
  dsimp only at h₀
  rw [he, abs_of_nonneg hn, show u+(L+1)*u = (L+2)*u by ring] at h₀
  simp only [Growth.add_apply, Growth.one_apply, Growth.comp_apply, Growth.mul_apply,
    Growth.const_apply, Growth.id_apply, abs_of_nonneg (show 0 ≤ L+2 by linarith),
    max_eq_right hn]
  refine ⟨(exp_pos _).le, (ocost_mono _ ?_).trans
    (h₀.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))⟩
  · linarith only [hn]
  · linarith only [hn]

omit [TowerCost C] [CostLinear ℝ C] in
lemma Initial.all {h : Coach r T N W} {L : ℝ} {P : Growth}
    (k : Initial h L P) (w : Sit I) :
    let u := T w.i + N w.i + addenda w.p w.z
    Paid (packed (W w.i) (h.K w.i) w.p (w.p.iy + w.z))
      (headwind (T w.i) w.z + P u) (exp (-L*u)) := by
  have hs : slope (h.K w.i) w.p.M 0 = 0 := by
    rw [slope, zero_div, max_eq_right]
    linarith [w.p.nonneg]
  simpa [rect, hs] using k w 0

end BSD.P5.Windows.Fare

namespace BSD.P5.Windows.Coach

open CategoryTheory
open scoped ENNReal
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Fare

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℂ C] [CostLinear ℂ C] [Linear ℝ C] [HasTower C] [ShrinkRank C]
  {I : Type*} {r : C → ℝ≥0∞} {T N : I → ℝ} {X : I → EntCat C}
  {W : ∀ i, X i ⟶ X i}

/-- Rank of the joint rectangle (the actual hypothesis needed by
the bill besides the budget and weight/format hypotheses). -/
def Rectangle (h : Coach r T N W) : Prop :=
  ∃ A > 0, ∃ δ > 0, ∀ (w : Sit I) (m : ℝ), 0 ≤ m →
    ShrinkRank.rk (rect (X w.i).seq.base
      (packed (W w.i) (h.K w.i) w.p (w.p.iy + w.z)) m) ≤
        ENNReal.ofReal (Real.exp (A * (T w.i + ell (N w.i)) - δ * N w.i) * (1+m))

end BSD.P5.Windows.Coach

end OAI.NumberTheory.BirchSwinnertonDyer
