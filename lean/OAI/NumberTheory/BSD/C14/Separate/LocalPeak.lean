module

public import OAI.NumberTheory.BSD.C07.Horiz.JetDefs
public import OAI.NumberTheory.BSD.AG.Metric.Peak
public import OAI.NumberTheory.BSD.C03.Lit.Region
public import OAI.NumberTheory.BSD.C03.Coord.Local
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
import OAI.NumberTheory.BSD.C03.Coord.Twist
import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.BSD.C03.Lit.Approx

/-!
# Peak blocks at an archimedean spot

Work with a fixed infinite place of a number field of definition. Group
the peak columns according to any finite coloring of their centers. The
resulting projectors:

* have local cost ≤ 0;
* split the identity;
* composed into jet rows far from the block, are locally **two units**
  cheaper than the jet budget that works globally.

Rates are uniform, as needed for using the same constant at every grid
width. The inputs (`PeakAPI`, `JetMatAPI`) concern ordinary matrices,
and have no dependence on arithmetic categories.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Separate.Peaks

open RankCircuits RankCircuits.EC ShaFiniteness Filter AG Lit Horiz
open Space
open scoped Topology

variable {F : Amb} [NumberField F]

def sigma (v : Spot F none) : AutC :=
  match v.world with
  | .inf g => g
  | .fin _ => 1

lemma sigma_norm (v : Spot F none) (z : ℂ) : v.extAbs z = ‖sigma v z‖ := by
  unfold Spot.extAbs sigma
  have h := v.base_world
  generalize v.world = g at *
  cases g
  · rfl
  · simp [World.base] at h

omit [NumberField F] in
private lemma inv_mem {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Matrix ι ι ℂ} (h : ∀ i j, M i j ∈ F) (hd : M.det ≠ 0) (i j : ι) :
    M⁻¹ i j ∈ F := by
  let X : Matrix ι ι F := Matrix.of fun i j => ⟨M i j, h i j⟩
  let f := IntermediateField.val F |>.toRingHom
  have m : M = f.mapMatrix X := rfl
  have hx : IsUnit X.det := by
    rw [m, ← f.map_det] at hd
    exact isUnit_iff_ne_zero.mpr (fun e => hd (by rw [e, map_zero]))
  have e : M⁻¹ = f.mapMatrix X⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [m, ← map_mul, X.mul_nonsing_inv hx, map_one])
  rw [e]
  exact (X⁻¹ i j).property

variable (E : Geo) (w : ℚ) (v : Spot F none)

private abbrev L (w : ℚ) := unarySpace w

private def forward : (L w).Mat (L w) :=
  ⟨fun D => peakMat E (powerNat w D) (sigma v)⟩

private def backward : (L w).Mat (L w) :=
  ⟨fun D => ((peakMat E (powerNat w D) (sigma v))⁻¹ :
    Matrix (Fin (powerNat w D)) (Fin (powerNat w D)) ℂ)⟩

private lemma back_forward [PeakAPI] : backward E w v * forward E w v = 1 := by
  apply Mat.ext
  intro D
  let : DecidableEq ((L w).idx D) := inferInstanceAs (DecidableEq (Fin _))
  rw [Mat.one_apply]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (peakSpec E _ (sigma v)).det)

private lemma forward_back [PeakAPI] : forward E w v * backward E w v = 1 := by
  apply Mat.ext
  intro D
  let : DecidableEq ((L w).idx D) := inferInstanceAs (DecidableEq (Fin _))
  rw [Mat.one_apply]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (peakSpec E _ (sigma v)).det)

private lemma eventually_error {f : ℕ → ℝ} {w : ℚ} (hw : 0 < w)
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in dlarge, f (powerNat w D) ≤ K D * ε := by
  have hw' : (0:ℝ) < w := Rat.cast_pos.mpr hw
  filter_upwards [eventually_powerNat_pos hw', eventually_powerNat_cast_real hw.le,
    (hf.comp (tendsto_powerNat hw')).eventually (ge_mem_nhds (div_pos he hw'))]
    with D h1 h2 h3
  have hem := (div_le_iff₀ (Nat.cast_pos.mpr h1)).mp h3
  rw [h2, ← mul_assoc, div_mul_cancel₀ _ hw'.ne', mul_comm ε] at hem
  exact hem

private lemma forward_loc [PeakAPI] (hw : 0 < w) (hI : Complex.I ∈ F) :
    (forward E w v).localCost v 0 := by
  refine ⟨Eventually.of_forall fun _ => (peakSpec E _ _).mem hI, fun ε he => ?_⟩
  filter_upwards [eventually_error hw (peakErr_lim E) he] with D h i j
  rw [sigma_norm, zero_add]
  exact le_trans ((peakSpec E _ _).norm i j) (Real.exp_le_exp.mpr h)

private lemma backward_loc [PeakAPI] (hw : 0 < w) (hI : Complex.I ∈ F) :
    (backward E w v).localCost v 0 := by
  constructor
  · apply Eventually.of_forall
    intro D
    have h := peakSpec E (powerNat w D) (sigma v)
    exact inv_mem (ι := Fin _) (h.mem hI) h.det
  intro ε he
  filter_upwards [eventually_error hw (peakErr_lim E) he] with D h i j
  rw [sigma_norm, zero_add]
  exact le_trans ((peakSpec E _ _).norm_inv i j) (Real.exp_le_exp.mpr h)

open scoped Classical
variable {α : Type} (color : Pt → α)

private def mask (a : α) : (L w).Mat (L w) :=
  Mat.diagonal (fun D i => if color (peakCenter E (powerNat w D) (sigma v) i) = a then 1 else 0)

private lemma mask_loc (a : α) : (mask E w v color a).localCost v 0 := by
  apply (Mat.localCost.one (X := L w)).of_entries
  refine Eventually.of_forall fun D i j => ?_
  rw [mask, Mat.diagonal_apply_apply]
  split_ifs
  · exact Or.inr ⟨i,i,by rw [Mat.one_apply, Matrix.one_apply_eq]⟩
  · exact .inl rfl
  · exact .inl rfl

private lemma sum_mask [Fintype α] : ∑ a, mask E w v color a = 1 := by
  apply Mat.ext
  intro D
  rw [Mat.sum_apply, Mat.one_apply]
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [mask, Mat.diagonal_apply_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

private lemma mul_mask (a b : α) :
    mask E w v color a * mask E w v color b =
      if a = b then mask E w v color a else 0 := by
  apply Mat.ext
  intro D
  ext i j
  rw [mask, mask, Mat.diagonal_mul_diagonal, Mat.diagonal_apply_apply]
  simp only [Pi.mul_apply]
  by_cases hab : a = b
  · rw [ite_eq_left hab, Mat.diagonal_apply_apply, hab]
    split_ifs <;> simp
  · rw [ite_eq_right hab, Mat.zero_apply, Matrix.zero_apply]
    split
    · split
      · subst a; rw [ite_eq_right hab, mul_zero]
      · rw [zero_mul]
    · rfl

/-- Local block projector. -/
def proj (a : α) : (unarySpace w).Mat (unarySpace w) :=
  forward E w v * mask E w v color a * backward E w v

variable [PeakAPI]

lemma proj_local (hw : 0 < w) (hI : Complex.I ∈ F) (a : α) :
    (proj E w v color a).LocalCost (v.region le_top) 0 :=
  Mat.localCost.region
    (((forward_loc E w v hw hI).mul_zero_left (mask_loc E w v color a)).mul_zero_left
      (backward_loc E w v hw hI)) _

lemma sum_proj [Fintype α] : ∑ a, proj E w v color a = 1 := by
  unfold proj
  rw [← Mat.sum_mul, ← Mat.mul_sum, sum_mask, Mat.mul_one, forward_back]

lemma proj_mul (a b : α) [Decidable (a = b)] :
    proj E w v color a * proj E w v color b =
      if a = b then proj E w v color a else 0 := by
  unfold proj
  rw [← Mat.mul_assoc, ← Mat.mul_assoc, Mat.mul_assoc (_ * _) (backward ..),
    back_forward, Mat.mul_one, Mat.mul_assoc (forward ..), mul_mask]
  split_ifs
  · rfl
  · rw [Mat.mul_zero, Mat.zero_mul]

variable [JetMatAPI]

omit [PeakAPI] [JetMatAPI] in
/-- Localized exponent estimate. -/
private lemma exponent {w r k n j d c h R ε A B : ℝ}
    (hr : r ≤ w) (hr1 : r ≤ 1)
    (hk : 0 < k) (hn : n = w*k) (hj : 0 ≤ j) (hj' : j ≤ r*k)
    (hc : 0 ≤ c) (far : 4 ≤ R*w*d^2)
    (hA : A ≤ k*(ε/2)) (hB : B ≤ k*(ε/2)) :
    n * h + c*j*Real.log (Real.exp 1 * n / j) + A + B + min 0 (j - R*n*d^2) ≤
      k * (w*h + c*logBall w r - 2 + ε) := by
  have discount : min 0 (j - R*n*d^2) ≤ -2*k := by
    apply le_trans (min_le_right ..)
    have jd := hj'.trans (mul_le_mul_of_nonneg_right hr1 hk.le)
    have nd : 4*k ≤ R*n*d^2 := by
      rw [hn]
      exact (mul_le_mul_of_nonneg_right far hk.le).trans_eq (by ring)
    linarith only [hk, jd, nd]
  have hlog : logBall n j ≤ k * logBall w r := by
    rw [hn, mul_comm w, ← logBall_scale]
    exact logBall_mono hj (by rwa [mul_comm k]) (mul_le_mul_of_nonneg_left hr hk.le)
  rw [mul_assoc c]
  change n*h + c*logBall n j + _ + _ + _ ≤ _
  rw [show n*h = k*(w*h) by rw [hn]; ring]
  exact (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hlog hc)) hA) hB) discount).trans_eq (by ring)

omit [PeakAPI] in
private lemma jet_over (hw : 0 < w) {P : Pt} (hp : P ∈ Defined E F)
    (p : Nat.Primes) (r : ℝ) :
    (jet E w F P p r).Over F := by
  filter_upwards [eventually_powerNat_pos (Rat.cast_pos.mpr hw)] with D hD
  let : NeZero (powerNat w D) := ⟨hD.ne'⟩
  rw [jet_apply]
  exact fun j i => (jetMat_spec hp _ p).mem _ i

/-- Reduction on duration two will vanish on distant blocks. -/
lemma far (hw : 0 < w) (hI : Complex.I ∈ F)
    {P : Pt} (hp : P ∈ Defined E F) (p : Nat.Primes)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ w) (hr1 : r ≤ 1)
    {a : α}
    (far : ∀ z, color z = a → 4 ≤ peakRate E * w * dist (E.auto (sigma v) P) z ^ 2) :
    (jet E w F P p r * proj E w v color a).LocalCost
      (v.region le_top) (jetAllowance E w P r - 2) := by
  apply Mat.localCost.region
  rw [proj, ← Mat.mul_assoc, ← Mat.mul_assoc]
  apply Mat.localCost.mul_zero_right _ (backward_loc E w v hw hI)
  refine ⟨((jet_over E w hw hp p r).mul (forward_loc E w v hw hI).1).mul
    (mask_loc E w v color a).1, fun ε he => ?_⟩
  filter_upwards [
    eventually_error hw (jetErr_lim E F p) (half_pos he),
    eventually_error hw (peakErr_lim E) (half_pos he),
    eventually_powerNat_cast_real hw.le,
    eventually_powerNat_dvd hw.le (by decide : 0 < 4)] with D hA hB hn hd j i
  rw [mask, Mat.mul_diagonal, sigma_norm]
  split
  swap
  · rw [mul_zero, map_zero, norm_zero]; exact (Real.exp_pos _).le
  rename_i h
  rw [mul_one]
  change Fin _ at j
  let j' := Fin.castLE (powerNat_mono (min_le_right r (w:ℝ)) D) j
  have hj : (j'.val : ℝ) ≤ r * K D := by
    exact le_trans
      (Nat.cast_le.mpr (le_trans j.isLt.le (powerNat_mono (min_le_left ..) D)))
      (powerNat_le hr0 D)
  exact le_trans ((peakSpec E _ (sigma v)).decay hd hp p j' i) (Real.exp_le_exp.mpr <|
    exponent hr hr1 (Nat.cast_pos.mpr (K_pos D)) hn (Nat.cast_nonneg _) hj
      (jetCost_nonneg E) (far _ h) hA hB)

end OAI.NumberTheory.BSD.C14.Separate.Peaks

/-!
## The packet generator, with local peak support

Scale the jet map by a principalization of the budget which pays
the allowance at 2 and saves the same amount at infinity. This
way the global map has no expense at infinity and its reduction
(with target twisted at 2) factors through the local action of the
scaled jet matrix. Thus the savings on distant blocks above
give actual vanishing there, in the modification interval.
-/

namespace OAI.NumberTheory.BSD.C14.Separate.Peaks

open ShaFiniteness Stage Obj Lit RankCircuits RankCircuits.EC AG Horiz
open Space

def two : Nat.Primes := ⟨2,Nat.prime_two⟩

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) [C.HasPlaces]

section Matrix

variable {X Y : Space} {r : Region ⊤}

variable [AC.Coord.LocalAPI]

/-- Vanishing on a local projector detected by local matrix cost. -/
private lemma kill {f : X.Mat Y} {p : X.Mat X}
    (fg : f.Good ⊤) (fl : f.LocalCost r 0) (pl : p.LocalCost r 0)
    {d : Budget ⊤} (hd : 0 ≤ d)
    (g : C.obj X ⟶ᵦ C.tw d (C.obj Y)) (hg : g.fiber = C.map f)
    (t : ℝ) (far : (f * p).LocalCost r (-t)) :
    ((C.here r).red t).map g.obj ∘ₒ C.lmap r t p = 0 := by
  have hh := C.compatible_lmap t fl fg (by rw [sub_self]; exact .zero)
    (C.obj X).id (C.toTw hd (C.obj Y)) g
    (by rw [hg]; rfl)
  rw [← hh]
  -- Factor through lmap.
  rw [AC.Bundle.id_obj, AddFun.map_id, Hom.comp_id]
  rw [Hom.assoc, ← C.lmap_mul t fg.1 rfl fl pl, C.lmap_eq_zero fg.1 far, Hom.comp_zero]

private lemma lmap_sum {ι : Type} (f : ι → X.Mat X) (hf : ∀ i, (f i).LocalCost r 0)
    (t : ℝ) (s : Finset ι) :
    C.lmap r t (∑ i ∈ s, f i) = ∑ i ∈ s, C.lmap r t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, C.lmap_zero r t rfl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
      C.lmap_add t rfl (hf i) (.sum fun _ _ => hf _)]

omit [AC.Coord.LocalAPI] [C.HasPlaces] in
private lemma drange_scaled {f : X.Mat Y} (fg : f.Good ⊤) {d : Budget ⊤} (hd : d.degree = 0)
    {x : ℕ+ → ℂ} (hx : ∀ D, x D ≠ 0) (hs : (Mat.scalar .unit x).Cost d) :
    (C.map (x • f)).drange = (C.map f).drange := by
  have one : x⁻¹ * x = 1 := funext fun D => inv_mul_cancel₀ (hx D)
  have e :
      C.map (Mat.scalar Y x⁻¹) ∘ₒ C.map (Mat.scalar Y x) = (C.obj Y).fiber.id := by
    rw [← C.map_mul ((hs.scalar_inv hd).scalar.good rfl) (hs.scalar.good rfl),
      Mat.scalar_mul_scalar, one, Mat.scalar_one, C.map_one]
  have h : Function.LeftInverse (C.map (Mat.scalar Y x⁻¹)) (C.map (Mat.scalar Y x)) :=
    fun z => congrArg (fun u => u z) e
  apply OrderDual.ofDual.injective
  rw [Hom.ofDual_drange, Hom.ofDual_drange, ← Mat.scalar_mul, C.map_mul (hs.scalar.good rfl) fg,
    Hom.ker_comp, Hom.ker_eq_bot.mpr h.injective, Hom.comap_bot]

end Matrix

variable {F : Amb} [NumberField F] (E : Geo) (w : ℚ)
variable {α : Type}

/-- The block arrow on the duration-two reduction. -/
def block (v : Spot F none) (color : Pt → α) (a : α) :
    (C.loc v le_top).R 2 (Horiz.Z C w) ⟶ₒ (C.loc v le_top).R 2 (Horiz.Z C w) :=
  C.lmap (v.region le_top) 2 (proj E w v color a)

variable [AC.Coord.LocalAPI] [PeakAPI]

lemma block_mul (hw : 0 < w) (hI : Complex.I ∈ F) (v : Spot F none)
    (color : Pt → α) (a b : α) [Decidable (a = b)] :
    block C E w v color a ∘ₒ block C E w v color b =
      if a = b then block C E w v color a else 0 := by
  unfold block
  rw [← C.lmap_mul 2 rfl rfl (proj_local E w v color hw hI a)
    (proj_local E w v color hw hI b), proj_mul]
  split
  · rfl
  · rw [C.lmap_zero _ _ rfl]

lemma sum_block [Fintype α] (hw : 0 < w) (hI : Complex.I ∈ F)
    (v : Spot F none) (color : Pt → α) :
    ∑ a, block C E w v color a = ((C.loc v le_top).R 2 (Horiz.Z C w)).id := by
  unfold block
  rw [← lmap_sum C _ (proj_local E w v color hw hI), sum_proj, C.lmap_one]
  rfl

variable [PktAPI] [JetMatAPI]

/-- Generator of a horizontal packet. The target is a neutral bundle
twisted by the jet allowance at a single finite prime. -/
lemma generator (hw : 0 < w) (hI : Complex.I ∈ F)
    {P : Pt} (hp : P ∈ Defined E F) (hp0 : height E P = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ w) (hr1 : r ≤ 1) :
    ∃ B : A.Bundle,
    ∃ f : Horiz.Z C w ⟶ᵦ C.tw ((jetCost E * logBall w r) • Budget.rat (some two)) B,
      B.Neutral ∧
      f.fiber.drange = pkt C E w P r ∧
      ∀ (v : Spot F none) {α : Type} (color : Pt → α) (a : α),
        (∀ z, color z = a → 4 ≤ peakRate E * w * dist (E.auto (sigma v) P) z ^ 2) →
          ((C.loc v le_top).red 2).map f.obj ∘ₒ block C E w v color a = 0 := by
  let c := jetCost E * logBall w r
  let d : Budget ⊤ := c • Budget.rat (some two)
  let e : Budget ⊤ := c • Budget.rat none
  have ca : jetAllowance E w P r = c := by rw [jetAllowance, hp0, mul_zero, zero_add]
  have hdeg : (d-e).degree = 0 := by simp [d,e]
  obtain ⟨x,hx,xs⟩ := Mat.principal (d-e) hdeg
  have hjet : (jet E w F P two r).Cost e := by
    have h := jet_cost hw hp two r
    rw [jetBudget, show max (min r (w:ℝ)) 0 = r by rw [min_eq_left hr, max_eq_left hr0], ca] at h
    exact h
  have hf := hjet.smul xs
  rw [sub_add_cancel] at hf
  refine ⟨_, (C.integral (f := x • jet E w F P two r) rfl hf).lift, C.neutral _, ?_, ?_⟩
  · rw [pkt_eq C hw hp two r]
    exact drange_scaled C (hjet.good rfl) hdeg hx xs
  intro v α color a ha
  have hbase (g : World) (hg : g ∈ v.region (le_top : F ≤ ⊤)) : g.base = none :=
    (Region.mem_rat _).mp (Region.le_iff.mp (v.region_le_rat le_top) hg)
  apply kill C (hf.good rfl)
    (hf.region (fun g hg => by simp [d,hbase g hg])) (proj_local E w v color hw hI a) _ _ rfl 2
  · have save := (far E w v color hw hI hp two hr0 hr hr1 ha).smul
      (xs.region (r := -c) (fun g hg => by simp [d, e, hbase g hg]))
    rw [ca, show -c + (c-2) = -2 by ring] at save
    rw [Mat.smul_mul]
    exact save
  · intro g
    exact mul_nonneg (mul_nonneg (jetCost_nonneg E) (logBall_nonneg hr0 hr))
      (Budget.rat_nonneg _ g)

end OAI.NumberTheory.BSD.C14.Separate.Peaks

namespace OAI.NumberTheory.BSD.C14.Separate.Peaks
open ShaFiniteness Stage Obj Lit RankCircuits RankCircuits.EC AG Horiz
open Space
open scoped Classical

private lemma split_matrix {F : Amb} [NumberField F] [PeakAPI]
    (E : Geo) (w : ℚ) (v : Spot F none) {α : Type} (color : Pt → α)
    (a : α) (hw : 0 < w) (hI : Complex.I ∈ F) :
    ∃ (X : Space) (f : X.Mat (L w)) (g : (L w).Mat X),
      X.grade = (L w).grade ∧
      f.localCost v 0 ∧ g.localCost v 0 ∧ f * g = proj E w v color a ∧ g * f = 1 := by
  let p D i := color (peakCenter E (powerNat w D) (sigma v) i) = a
  let X : Space := {
    idx D := {i : (L w).idx D // p D i}
    grade := (L w).grade
    bound := by
      obtain ⟨c,h⟩ := (L w).bound
      refine ⟨c, ?_⟩
      filter_upwards [h] with D hD using (Fintype.card_subtype_le ..).trans hD
  }
  let j (D) : X.idx D → (L w).idx D := Subtype.val
  refine ⟨X, forward E w v * Mat.ofFn j, (Mat.ofFn j).transpose * backward E w v, rfl,
    (forward_loc E w v hw hI).mul_zero_left (.ofFn _),
    Mat.localCost.mul_zero_right (Mat.localCost.ofFn j |>.transpose) (backward_loc E w v hw hI), ?_, ?_⟩
  swap
  · rw [← Mat.mul_assoc, Mat.mul_assoc _ (backward ..), back_forward, Mat.mul_one,
      Mat.transpose_ofFn_mul_ofFn j (fun _ => Subtype.val_injective)]
  have eq : Mat.ofFn j * (Mat.ofFn j).transpose = mask E w v color a := by
    apply Mat.ext
    intro D
    ext i k
    rw [Mat.mul_apply, Matrix.mul_apply, mask, Mat.diagonal_apply_apply]
    simp only [Mat.transpose_apply, Matrix.transpose_apply, Mat.ofFn_apply_apply]
    by_cases hi : p D i
    · let i' : X.idx D := ⟨i,hi⟩
      rw [Fintype.sum_eq_single i', show j D i' = i from rfl, ite_eq_left rfl, one_mul]
      · split <;> rfl
      · intro z hz
        rw [ite_eq_right (show j D z ≠ i from Subtype.val_injective.ne hz), zero_mul]
    · rw [Finset.sum_eq_zero]
      · split <;> rfl
      · intro z _
        have h : j D z ≠ i := fun h => hi (h ▸ z.property)
        rw [ite_eq_right h, zero_mul]
  rw [← Mat.mul_assoc, Mat.mul_assoc (forward ..), eq]; rfl

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) [C.HasPlaces]
variable {F : Amb} [NumberField F] (E : Geo) (w : ℚ) {α : Type}
variable [AC.Coord.LocalAPI] [PeakAPI]

/-- A block is locally isomorphic to the reduction of a bundle:
just restrict literal coordinates to the selected columns. -/
lemma block_free (hw : 0 < w) (hI : Complex.I ∈ F)
    (v : Spot F none) (color : Pt → α) (a : α) :
    ∃ (D : A.Bundle)
      (f : (C.loc v le_top).R 2 D ⟶ₒ (C.loc v le_top).R 2 (Horiz.Z C w))
      (g : (C.loc v le_top).R 2 (Horiz.Z C w) ⟶ₒ (C.loc v le_top).R 2 D),
      f ∘ₒ g = block C E w v color a ∧ g ∘ₒ f = ((C.loc v le_top).R 2 D).id := by
  obtain ⟨X,f,g,e,hf,hg,hfg,hgf⟩ := split_matrix E w v color a hw hI
  refine ⟨C.obj X, C.lmap (v.region le_top) 2 f, C.lmap (v.region le_top) 2 g, ?_, ?_⟩
  · rw [← C.lmap_mul 2 e e.symm (hf.region _) (hg.region _), hfg]
    rfl
  · rw [← C.lmap_mul 2 e.symm e (hg.region _) (hf.region _), hgf, C.lmap_one]

end OAI.NumberTheory.BSD.C14.Separate.Peaks
