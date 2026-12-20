module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Join
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Paid

/-! # Letter sizing and paid lanes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open CT OAI.NumberTheory.HeckeWeil.G Filter
open scoped Classical Topology

structure Format where
  M : Tape.WeightPlan
  r : ℝ
  pos : 0 < r

namespace Format

/-! Round sqrt(H/r) down to a multiple of a factorial
(falling back to 1 when too small). -/

variable (P : Format)

/-- Final unit scale. -/
def H (y : Y) : ℝ := y.t * U P.M y.n
lemma H_pos (y) : 0 < P.H y := mul_pos (by positivity) (U_pos ..)

def u (y : Y) : ℝ := Real.sqrt (P.H y / P.r) / Tape.n y.n

def D (y : Y) : ℕ := max 1 (⌊P.u y⌋₊ * Tape.n y.n)

lemma D_pos (y) : 0 < P.D y := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

private lemma u_pos (y) : 0 < P.u y :=
  div_pos (Real.sqrt_pos.mpr (div_pos (P.H_pos _) P.pos)) (Tape.n_pos_real _)

private lemma u_sq (y) : (P.u y * Tape.n y.n)^2 = P.H y / P.r := by
  rw [u,div_mul_cancel₀ _ (Tape.n_pos_real _).ne',Real.sq_sqrt (div_pos (P.H_pos _) P.pos).le]

private lemma u_top (n) : Tendsto (fun t => P.u ⟨n,t⟩) atTop atTop := by
  have h := (tendsto_t.atTop_mul_const (U_pos P.M n)).atTop_div_const P.pos
  exact (Real.tendsto_sqrt_atTop.comp h).atTop_div_const (Tape.n_pos_real n)

private lemma floor_sq (y) : (⌊P.u y⌋₊ * (Tape.n y.n : ℝ)) ^ 2 ≤ P.H y / P.r := by
  rw [← P.u_sq]
  gcongr
  exact Nat.floor_le (P.u_pos _).le

lemma D_bound (y) : (P.D y : ℝ)^2 ≤ P.H y / P.r + 1 := by
  rcases le_total 1 (⌊P.u y⌋₊ * Tape.n y.n) with h|h
  · rw [D,max_eq_right h,Nat.cast_mul]
    linarith [P.floor_sq y]
  · rw [D,max_eq_left h,Nat.cast_one]
    linarith [div_pos (P.H_pos y) P.pos]

private lemma D_ev (n) : ∀ᶠ t in atTop, P.D ⟨n,t⟩ = ⌊P.u ⟨n,t⟩⌋₊ * Tape.n n := by
  filter_upwards [(P.u_top n).eventually (eventually_ge_atTop 1)] with t ht
  apply max_eq_right; exact Nat.mul_pos (Nat.floor_pos.mpr ht) (Tape.n_pos _)

lemma ev_ui {q : Y → Prop} (h : ∀ᶠ n in Tape.limFilter, ∀ᶠ t in atTop, q ⟨n,t⟩) :
    ∀ᶠ i in ui, q (Coord.toY i) := by
  change ∀ᶠ n in Tape.limFilter, ∀ᶠ t in ut, ∀ᶠ _ in uk.toFilter, q ⟨n,t⟩
  simpa using h.mono (fun n hn => hn.filter_mono ut_le)

def filter : Ultrafilter ℕ := ui.map (fun i => P.D (Coord.toY i))

lemma fine : P.filter.toFilter ≤ divFilter := by
  rintro s ⟨k,hk,h⟩
  apply ev_ui (q := fun y => P.D y ∈ s)
  filter_upwards [Tape.eventually_dvd_n k hk] with n hn
  filter_upwards [P.D_ev n] with t ht
  exact h _ (P.D_pos _) (by rw [ht]; exact dvd_mul_of_dvd_right hn _)

lemma limit_ui {f : Y → ℝ} {a : ℝ} (h : ∀ n, Tendsto (fun t => f ⟨n,t⟩) atTop (𝓝 a)) :
    Tendsto (fun i => f (Coord.toY i)) ui (𝓝 a) := by
  intro s hs
  exact ev_ui (q := fun y => f y ∈ s) (Eventually.of_forall fun n => h n hs)

lemma ratio :
    Tendsto (fun i : Coord => (P.D i.toY : ℝ)^2 / P.H i.toY) ui (𝓝 P.r⁻¹) := by
  apply limit_ui (f := fun y => (P.D y : ℝ)^2 / P.H y)
  intro n
  have h := ((tendsto_nat_floor_div_atTop.comp (P.u_top n)).pow 2).div_const P.r
  rw [one_pow, one_div] at h
  apply h.congr'
  filter_upwards [P.D_ev n] with t ht
  dsimp
  rw [ht,Nat.cast_mul]
  have e := (eq_div_iff P.pos.ne').mp (P.u_sq ⟨n,t⟩)
  rw [← e]
  dsimp
  field_simp [(P.u_pos _).ne',P.pos.ne',(Tape.n_pos_real _).ne']

lemma tiny (A : frame) :
    Tendsto (fun i : Coord => Real.log (Fintype.card (A i.toY)) / P.H i.toY) ui (𝓝 0) := by
  apply limit_ui (f := fun y => Real.log (Fintype.card (A y)) / P.H y)
  intro n
  simpa only [zero_div,div_div,H] using (A.small.tiny n).div_const (U P.M n)

/-- Block-letter register. -/
@[instance_reducible] def A : frame where
  rows :=
    { carrier := fun y => Block (P.D y)
      ne := fun y => ⟨⟨0,pow_pos (P.D_pos y) _⟩⟩ }
  small := by
    intro n
    refine Asymptotics.isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [P.D_ev n,
      tendsto_t.eventually (eventually_ge_atTop (U P.M n / P.r))] with t he ht
    have g : (P.D ⟨n,t⟩ : ℝ)^2 ≤ (t : ℝ)^2 := by
      rw [he,Nat.cast_mul]
      refine (P.floor_sq _).trans ?_
      rw [H,mul_div_assoc,pow_two]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have h : 1 ≤ (P.D ⟨n,t⟩ : ℝ)^2 :=
      one_le_pow₀ (by exact_mod_cast P.D_pos _)
    change ‖Real.log (Fintype.card (Fin _))‖ ≤ _
    rw [Fintype.card_fin,Nat.cast_pow,Real.norm_of_nonneg (Real.log_nonneg h)]
    refine (Real.log_le_log (by linarith) g).trans ?_
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by norm_num)

abbrev blank (n : ℕ) : frame := powReg P.A n
abbrev page (I : Slots) (n : ℕ) : frame := reg P.A I n

def wd (y : Y) : (n : ℕ) → P.blank n y ≃ Word n (P.D y)
  | 0 => Equiv.refl _
  | n + 1 => (Equiv.refl _).prodCongr (wd y n)

abbrev read (y : Y) (I : Slots) (n : ℕ) : P.page I n y ≃ Ix I n (P.D y) :=
  (Equiv.refl _).prodCongr (P.wd y n)

abbrev glue (n m k) (h : n + m = k) (y : Y) :
    P.blank n y × P.blank m y ≃ P.blank k y := powGlue P.A n m k h y

lemma wd_glue (n m k) (h : n + m = k) (y : Y)
    (i : P.blank n y) (j : P.blank m y) :
    P.wd y k (P.glue n m k h y (i,j)) =
    zip n m k h (P.D y) (P.wd y n i,P.wd y m j) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : m = k := by omega
    rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,i⟩ := i
      exact congrArg (Prod.mk a) (ih k (by omega) i)

abbrev flip (n m k) (h : n + m = k) (y : Y) : Equiv.Perm (P.blank k y) :=
  (P.glue n m k h y).symm.trans ((Equiv.prodComm ..).trans (P.glue m n k (by omega) y))

lemma wd_flip (n m k) (h : n + m = k) (y : Y) (i) :
    P.wd y k (P.flip n m k h y i) = twist n m k h (P.D y) (P.wd y k i) := by
  obtain ⟨⟨i,j⟩, rfl⟩ := (P.glue n m k h y).surjective i
  simp [flip,twist,P.wd_glue]

variable {K : Type} [Field K] {I : Slots} {n : ℕ} (c : Code K I n)

abbrev leaf (y : Y) (t : ℝ) : Flat K (P.page I n y) :=
  (sheet c (P.D y) t).pull (P.read y I n)

abbrev src (y : Y) (i : P.page I n y) := c.src i.1

lemma leaf_wt (y : Y) (t : ℝ) (i) :
    (P.leaf c y t).wt i = if P.src c y i then -t else 0 := rfl

lemma leaf_mat (y : Y) (t : ℝ) (i j) :
    (P.leaf c y t).mat i j =
      (if i = j then 1 else 0) -
        c.mat (P.D y) (P.read y I n j) (P.read y I n i) := by
  change right c _ _ _ = _
  rw [right_apply]
  simp

lemma leaf_inv (y : Y) (t : ℝ) :
    (P.leaf c y t).inv.transpose =
      (left c (P.D y)).submatrix (P.read y I n) (P.read y I n) := by
  unfold leaf
  rw [Flat.pull_inv,sheet_inv]; rfl

lemma src_count (y : Y) :
    (Fintype.card {i // P.src c y i} : ℝ) =
      Fintype.card (P.page I n y) * c.mass := by
  let e : {i // P.src c y i} ≃ {j // c.src j} × P.blank n y :=
    { toFun := fun i => (⟨i.val.1,i.property⟩,i.val.2)
      invFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change _ = (Fintype.card (I × P.blank n y) : ℝ) * _
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod,Nat.cast_mul,Code.mass]
  field_simp

open scoped Matrix

def spin : Spin (P.page I n) K where
  mat y := (left c (P.D y)).submatrix (P.read y I n) (P.read y I n)
  inv y := (P.leaf c y 0).matᵀ
  score y i := if P.src c y i then 1 else 0

lemma spin_mat (y : Y) (t : ℝ) : (P.spin c).mat y = (P.leaf c y t).invᵀ :=
  (P.leaf_inv c y t).symm

lemma valid : (P.spin c).Valid := by
  apply Spin.Valid.mk_mi
  · intro y
    rw [P.spin_mat c y 0]
    change _ * (P.leaf c y 0).matᵀ = _
    rw [← Matrix.transpose_mul,Flat.mul_inv,Matrix.transpose_one]
  · refine ⟨1, fun y i => ?_⟩
    by_cases h : P.src c y i <;> simp [spin,h]

lemma paid : (P.spin c).Paid P.M (c.price P.r) := by
  apply Spin.Paid.shear
  exact {
    valid := P.valid c
    high := P.src c
    score := fun _ _ => rfl
    diag := by
      intro y i
      change left c _ _ _ = _
      rw [left_apply,ite_eq_left rfl]
    mask := by
      intro y i j e h
      change left c _ _ _ ≠ 0 at h
      rw [left_apply,ite_eq_right (fun g => e ((P.read y I n).injective g))] at h
      exact c.support _ _ _ h
    integral := fun _ _ _ => left_int ..
    mass := P.src_count c
    mass_nonneg := by unfold Code.mass; positivity
    nonneg := div_nonneg c.nonneg P.pos.le
    bound := by
      refine ⟨c.fee, fun y i j σ => (left_arch ..).trans (Real.exp_le_exp.mpr ?_)⟩
      exact (mul_le_mul_of_nonneg_right (P.D_bound _) c.nonneg).trans_eq (by unfold H; ring)
  }

lemma overlap_exists (c' : Code K I n) :
    ∃ x, Tendsto (c.overlap c') P.filter (𝓝 x) := by
  suffices Set.Icc 0 1 ∈ (P.filter.map (c.overlap c') : Filter ℝ) by
    obtain ⟨x,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr this)
    exact ⟨x,h⟩
  change ∀ᶠ D in P.filter.toFilter, c.overlap c' D ∈ Set.Icc 0 1
  filter_upwards with D
  unfold Code.overlap
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  norm_cast
  simpa using Submodule.finrank_le (c.literal D ⊓ c'.literal D)

open OAI.NumberTheory.RankCircuits
variable (v : FinPlace K) {ρ : ℝ} (hρ : 0 < ρ)

def cost (v : FinPlace K) {ρ : ℝ} (hρ : 0 < ρ) (i : Coord) : Cost K where
  v := v
  h := P.H i.toY / ρ
  pos := div_pos (P.H_pos _) hρ

lemma fine_pull {q : ℕ → Prop} (h : ∀ᶠ d in divFilter, q d) :
    ∀ᶠ i in ui.toFilter, q (P.D i.toY) := by
  have le : Tendsto (fun i : Coord => P.D i.toY) ui divFilter := P.fine
  exact le.eventually h

lemma leaf_same {c c' : Code K I n} {d t : ℝ}
    (h : Code.Close (fun x => ‖v.2 x‖) d c c') (ht : 0 < t) (hd : P.r * t < d) :
    ∀ᶠ i in ui.toFilter, (P.cost v hρ i).Same
      (P.leaf c i.toY (ρ*t)) (P.leaf c' i.toY (ρ*t)) := by
  have ev := P.fine_pull h.2
  have g : P.r⁻¹ * -d < -t := by
    rw [← neg_mul_eq_mul_neg,neg_lt_neg_iff,← div_eq_inv_mul]
    exact (lt_div_iff₀' P.pos).mpr hd
  filter_upwards [ev,(P.ratio.mul_const (-d)).eventually (gt_mem_nhds g)] with i hi gi
  apply Cost.Same.pull
  apply sheet_same _ _ _ (mul_pos hρ ht) h.1
  intro a b
  rw [Cost.pay_iff]; simp only [cost]
  refine (hi a b).trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (P.H_pos _)] at gi
  refine gi.le.trans_eq ?_
  field_simp

def allowance [NumberField K] (c' : Code K I n) : ℝ :=
  Module.finrank ℚ K * (P.r⁻¹ * max c.fee c'.fee)

/-- Given a limit of local join volumes (at time ρ*t), estimate it
(after rescaling by 1/ρ) by the limiting literal overlap. -/
lemma rank [NumberField K] (c' : Code K I n) {x t L : ℝ} (ht : 0 < t)
    (hx : Tendsto (c.overlap c') P.filter (𝓝 x))
    (h : Tendsto (fun i : Coord => (P.cost v hρ i).joinVol
        (P.leaf c i.toY (ρ*t)) (P.leaf c' i.toY (ρ*t)) /
        Fintype.card (P.page I n i.toY)) ui (𝓝 L)) :
    |ρ⁻¹ * L + t * x| ≤ P.allowance c c' := by
  have proj : Tendsto (fun i : Coord => P.D i.toY) ui P.filter := le_rfl
  have p := (h.add ((hx.comp proj).const_mul (ρ*t))).abs
  have q := (((P.tiny (P.page I n)).add (P.ratio.mul_const (max c.fee c'.fee))).const_mul
    (Module.finrank ℚ K : ℝ)).mul_const ρ
  rw [zero_add] at q
  apply le_of_mul_le_mul_right _ hρ
  rw [show ∀ a, |a| * ρ = |a * ρ| by simp [abs_mul, abs_of_pos hρ],
    add_mul, show ρ⁻¹ * L * ρ = L by field_simp,
    show t * x * ρ = ρ*t*x by ring]
  exact le_of_tendsto_of_tendsto' p q fun i =>
    (pull_error c c' _ (P.read i.toY I n) (P.cost v hρ i) (mul_pos hρ ht)).trans_eq (by
      simp only [cost,div_div_eq_mul_div]; ring)

end Format
end OAI.NumberTheory.BSD.RADCOM.Graph.Song
