module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Dyadic

/-!
# Transfer of increments

A test of interest is a stable mask plus a cycle, examined at two
depths. Under a robustness condition, comparison transfers this test
exactly to any finite list of packets. Two applications:

* the collision lemma: a test can't be cold if a translate is hot;
* estimating rank on orbit lattices: divide the cold band into short
  parts and transfer increments on each part back to cold rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank

open Matrix Submodule Filter
open scoped Topology

variable {ι : Type}

/-! ## Masked increments -/

structure Test (ι : Type) where
  H : ℕ → Cell ι
  e : ℕ → L ι
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Test.changeRow (T : Test ι) (f : ℕ → L ι) : Test ι := { T with e := f }

def Test.atBits (T : Test ι) (a : ℕ → ℕ) : ℕ → Cell ι := T.H ⊔ ray T.e a

def Test.gain (T : Test ι) (R : Score ι) : ℝ :=
  R (T.atBits T.lo) - R (T.atBits T.hi)

variable {s : Schedule} {D : ℕ}

/-- Submodularity: masking can only reduce this increment. -/
lemma Test.gain_le (T : Test ι) {R : Score ι} (law : Law s D R)
    (le : ∀ᶠ n in s.u, T.lo n ≤ T.hi n) :
    T.gain R ≤ R (ray T.e T.lo) - R (ray T.e T.hi) := by
  have sub := law.submod (H := ray T.e T.hi) (H' := ray T.e T.lo)
    T.H (le.mono fun n hn ↦ cycle_anti _ hn)
  rw [gain, atBits, atBits, sup_comm T.H, sup_comm T.H]
  linarith only [sub]

private lemma mask_eq {H : Cell ι} {x y : L ι} {lo a : ℕ}
    (h : (2 ^ lo : ℤ_[2]) • (x-y) ∈ H) (le : lo ≤ a) :
    H ⊔ cycle x a = H ⊔ cycle y a := by
  have hd : (2 ^ a : ℤ_[2]) • (x-y) ∈ H :=
    cycle_le.mp ((cycle_anti _ le).trans (cycle_le.mpr h))
  rw [smul_sub] at hd
  apply le_antisymm
  · refine sup_le le_sup_left (cycle_le.mpr ?_)
    exact Submodule.mem_sup.mpr ⟨_,hd,_,cycle_mem _ _,sub_add_cancel ..⟩
  · replace hd := H.neg_mem hd
    rw [neg_sub] at hd
    refine sup_le le_sup_left (cycle_le.mpr ?_)
    exact Submodule.mem_sup.mpr ⟨_,hd,_,cycle_mem _ _,sub_add_cancel ..⟩

variable [Fintype ι] [DecidableEq ι] {G : Type} [Group G]
  (ρ : G →* Matrix ι ι ℤ_[2])

lemma label_mul (h g : G) (e : L ι) :
    label ρ (h*g) e = label ρ h (label ρ g e) := by simp [label]

lemma label_one (e : L ι) : label ρ 1 e = e := by simp [label]

lemma map_cycle (g : G) (x : L ι) (a : ℕ) :
    (cycle x a).map (label ρ g) = cycle (label ρ g x) a := by simp [cycle, Submodule.map_span]

def Stable (H : Cell ι) : Prop := ∀ (g : G), H.map (label ρ g) ≤ H

/-- Robustness at the comparison precision. -/
def Safe (H : Cell ι) (x : L ι) (lo hi d : ℕ) : Prop :=
  lo ≤ hi ∧ Stable ρ H ∧
  ∀ h g : G, Near ρ d h g → (2 ^ lo : ℤ_[2]) • (label ρ h x - label ρ g x) ∈ H

def Robust (s : Schedule) (d : ℕ → ℕ) (T : Test ι) : Prop :=
  ∀ᶠ n in s.u, Safe ρ (T.H n) (T.e n) (T.lo n) (T.hi n) (d n)

def move (T : Test ι) (g : ℕ → G) : Test ι :=
  T.changeRow (fun n ↦ label ρ (g n) (T.e n))

lemma move_one (T : Test ι) : move ρ T (fun _ ↦ 1) = T := by
  simp [move,Test.changeRow,label_one]

variable {ρ}

lemma Stable.apply {H : Cell ι} (h : Stable ρ H) (g : G)
    {x} (hx : x ∈ H) : label ρ g x ∈ H :=
  h g (Submodule.mem_map_of_mem hx)

lemma Stable.image {H : Cell ι} (h : Stable ρ H) (g : G) :
    H.map (label ρ g) = H := by
  refine le_antisymm (h g) fun x hx ↦ Submodule.mem_map.mpr ⟨_, h.apply g⁻¹ hx, ?_⟩
  rw [← label_mul, mul_inv_cancel, label_one]

variable {d : ℕ → ℕ} {good : Score ι → Prop}

lemma Robust.le {T} (safe : Robust ρ s d T) :
    ∀ᶠ n in s.u, T.lo n ≤ T.hi n :=
  safe.mono fun _ h ↦ h.1

private lemma shift_test {T} (safe : Robust ρ s d T) {h g : ℕ → G}
    (near : ∀ᶠ n in s.u, Near ρ (d n) (h n) (g n))
    {R} (law : Law s D R) {a} (le : ∀ᶠ n in s.u, T.lo n ≤ a n) :
    R (shift ρ h (T.atBits a)) = R ((move ρ T g).atBits a) := by
  apply law.congr
  filter_upwards [safe, near, le] with n sf nr hn
  change (T.H n ⊔ cycle (T.e n) (a n)).map (label ρ (h n)) = _
  rw [Submodule.map_sup, sf.2.1.image, map_cycle]
  exact mask_eq (sf.2.2 _ _ nr) hn

/-- Transfer finitely many tests to finitely many packets. -/
lemma CompareAt.transfer (cmp : CompareAt ρ s D good d)
    {I J : Type} [Fintype I] [Fintype J] (g : I → ℕ → G) (T : J → Test ι)
    (safe : ∀ j, Robust ρ s d (T j)) :
    ∃ (R : Score ι) (R' : I → Score ι), Law s D R ∧ good R ∧
      (∀ i, Law s D (R' i)) ∧ (∀ i, good (R' i)) ∧
      (∀ i j, (T j).gain R = (move ρ (T j) (g i)).gain (R' i)) := by
  let σ : Option I → ℕ → G
    | none => fun _ ↦ 1
    | some i => g i
  let test : J × Bool → ℕ → Cell ι
    | (j,true) => (T j).atBits (T j).lo
    | (j,false) => (T j).atBits (T j).hi
  obtain ⟨h,R,near,law,good,agree⟩ := cmp σ test
  refine ⟨R none, fun i ↦ R (some i), law _, good _, fun _ ↦ law _, fun _ ↦ good _,
    fun i j ↦ ?_⟩
  have eq (k) : R k (shift ρ (h k) (test (j,true))) -
      R k (shift ρ (h k) (test (j,false))) =
      (move ρ (T j) (σ k)).gain (R k) :=
    congrArg₂ (· - ·)
      (shift_test (safe j) (near k) (law k) (Eventually.of_forall fun _ ↦ le_rfl))
      (shift_test (safe j) (near k) (law k) (safe j).le)
  have en : move ρ (T j) (σ none) = T j := move_one ..
  calc (T j).gain (R none) = (move ρ (T j) (σ none)).gain (R none) := by rw [en]
    _ = (move ρ (T j) (σ (some i))).gain (R (some i)) := by
      rw [← eq none, ← eq (some i), agree none (some i) (j,true), agree none (some i) (j,false)]

/-! ## Collision lemma -/

/-- The evaluation is divisible through depth `b`. -/
def blackout (x : L ι) (b : ℕ) : Cell ι where
  carrier := {v | 2 ^ b ∣ v ⬝ᵥ x}
  add_mem' {v w} hv hw := by
    change 2 ^ b ∣ (v + w) ⬝ᵥ x
    rw [add_dotProduct]
    exact dvd_add hv hw
  zero_mem' := by change 2 ^ b ∣ (0 : L ι) ⬝ᵥ x; simp
  smul_mem' c v hv := by
    change 2 ^ b ∣ (c • v) ⬝ᵥ x
    rw [smul_dotProduct, smul_eq_mul]
    exact dvd_mul_of_dvd_right hv c

omit [DecidableEq ι] in
lemma blackout_cycle {x f : L ι} {b hi : ℕ} :
    cycle f hi ≤ blackout x b ↔ 2 ^ b ∣ 2 ^ hi * (f ⬝ᵥ x) := by
  rw [cycle_le]
  change 2 ^ b ∣ ((2 ^ hi : ℤ_[2]) • f) ⬝ᵥ x ↔ _
  rw [smul_dotProduct, smul_eq_mul]

/-- Conditions to read an unlock between `a` and `b` on a column `x`. -/
def Unlock (x : L ι) (a b : ℕ) (H : Cell ι) (f : L ι) (lo hi : ℕ) : Prop :=
  H ≤ blackout x b ∧
  2 ^ b ∣ 2 ^ hi * (f ⬝ᵥ x) ∧
  2 ^ lo * (f ⬝ᵥ x) ∣ 2 ^ a

/-- A cold row cannot have a translate that unlocks positive width on a hot column. -/
lemma CompareAt.collision (cmp : CompareAt ρ s D good d)
    (T : Test ι) (safe : Robust ρ s d T) (l p : ℕ)
    (g : ℕ → G) (x : ℕ → L ι)
    (cold : ∀ R, good R → Cold s R T.e l 0)
    (hot : ∀ R, good R → Hot s D R x p 0)
    {a b α β} (ra : Ratio s a α) (rb : Ratio s b β) (lt : α < β)
    (readable : ∀ᶠ n in s.u,
      T.hi n ≤ step s l n ∧ step s p n ≤ a n ∧ b n ≤ step s D n ∧
      Unlock (x n) (a n) (b n) (T.H n) (label ρ (g n) (T.e n)) (T.lo n) (T.hi n)) :
    False := by
  obtain ⟨R, R', law, good, -, good', trans⟩ :=
    cmp.transfer (fun _ : Unit ↦ g) (fun _ : Unit ↦ T) (fun _ ↦ safe)
  let U := move ρ T g
  have low : β - α - 0 ≤ U.gain (R' ()) := by
    apply hot _ (good' ()) ra rb
    filter_upwards [readable, safe.le, ra.ev_le rb lt]
      with n hn le ab
    obtain ⟨-, pa, bd, blk, hi, lo⟩ := hn
    refine ⟨pa, ab, bd, sup_le_sup_left (cycle_anti _ le) _, ?_, ?_⟩
    · have sub : U.atBits U.hi n ≤ blackout (x n) (b n) :=
        sup_le blk (blackout_cycle.mpr hi)
      exact fun _ hv ↦ sub hv
    · refine ⟨_, Submodule.mem_sup_right (cycle_mem (U.e n) (U.lo n)), ?_⟩
      rw [smul_dotProduct, smul_eq_mul]
      exact lo
  have high : T.gain R ≤ 0 :=
    (T.gain_le law safe.le).trans
      ((cold R good).onBand law _ (readable.mono fun _ h ↦ h.1))
  rw [show U.gain (R' ()) = T.gain R from (trans () ()).symm] at low
  linarith only [high, low, lt]

/-! ## Stable lattices -/

def layer (Y : Cell ι) (a : ℕ) : Cell ι :=
  Y.map (LinearMap.lsmul _ _ (2 ^ a))

omit [Fintype ι] [DecidableEq ι] in
lemma mem_layer {Y : Cell ι} {a : ℕ} {v} :
    v ∈ layer Y a ↔ ∃ y ∈ Y, (2 ^ a : ℤ_[2]) • y = v := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
lemma cycle_layer {Y : Cell ι} {x : L ι} (hx : x ∈ Y) (a : ℕ) :
    cycle x a ≤ layer Y a :=
  cycle_le.mpr (mem_layer.mpr ⟨_,hx,rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
lemma layer_zero (Y : Cell ι) : layer Y 0 = Y := by
  ext; simp [mem_layer]

omit [Fintype ι] [DecidableEq ι] in
lemma layer_span_le {σ : Type} (f : σ → L ι) (a) (H : Cell ι) :
    layer (span ℤ_[2] (Set.range f)) a ≤ H ↔ ∀ i, cycle (f i) a ≤ H := by
  simp_rw [cycle_le]
  rw [layer, Submodule.map_le_iff_le_comap, span_le, Set.range_subset_iff]
  rfl

lemma Stable.layer {Y : Cell ι} (h : Stable ρ Y) (a : ℕ) :
    Stable ρ (layer Y a) := by
  intro g v hv
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_layer.mp hx
  rw [map_smul]
  exact mem_layer.mpr ⟨_,h.apply g hy,rfl⟩

lemma Near.eval {d : ℕ} {h g : G} (near : Near ρ d h g) (x : L ι) (i) :
    2 ^ d ∣ (label ρ h x - label ρ g x) i := by
  simp only [Pi.sub_apply, label, vecMulLinear_apply, vecMul, dotProduct,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (near j i) _

/-- Inside a stable lattice any test with the canonical layer-mask is
safe up to losing a fixed number of bits in the comparison precision. -/
lemma layer_safe {Y : Cell ι} (stable : Stable ρ Y) :
    ∃ c : ℕ, ∀ (d lo hi : ℕ), lo ≤ hi → hi+c ≤ lo+d →
      ∀ x ∈ Y, Safe ρ (layer Y hi) x lo hi d := by
  obtain ⟨c, hc⟩ := defect Y
  refine ⟨c, fun d lo hi le room x hx ↦ ⟨le, stable.layer _, fun h g near ↦ ?_⟩⟩
  obtain ⟨z,hz,eq⟩ := hc lo hi d room _
    (Y.sub_mem (stable.apply h hx) (stable.apply g hx)) (near.eval x)
  exact mem_layer.mpr ⟨z,hz,eq.symm⟩

/-- Masking by a layer lets us move all short-band tests on rows in the
lattice. -/
lemma layer_robust {Y : Cell ι} (stable : Stable ρ Y) {δ} (rd : Ratio s d δ)
    {a b α β} (ra : Ratio s a α) (rb : Ratio s b β) (lt : α < β)
    (room : β < α + δ) {x} (hx : x ∈ Y) :
    Robust ρ s d ⟨fun n ↦ layer Y (b n), fun _ ↦ x, a, b⟩ := by
  obtain ⟨c,hc⟩ := layer_safe stable
  filter_upwards [ra.ev_le rb lt,
    (rb.add (ratio_const s c)).ev_le (ra.add rd) (by simpa)] with n le h
  exact hc _ _ _ le h _ hx

/-! ## Orbit lattice -/

variable (ρ)

/-- Inclusion from integers. -/
def zrow (e : ι → ℤ) : L ι := fun i ↦ e i

def orbit (e : ι → ℤ) (g : G) := label ρ g (zrow e)

def lattice (e : ι → ℤ) := span ℤ_[2] (Set.range (orbit ρ e))

lemma orbit_mem (e : ι → ℤ) (g : G) : orbit ρ e g ∈ lattice ρ e :=
  subset_span (Set.mem_range_self g)

lemma zrow_mem (e : ι → ℤ) : zrow e ∈ lattice ρ e := by
  simpa only [orbit,label_one] using orbit_mem ρ e 1

lemma lattice_stable (e : ι → ℤ) : Stable ρ (lattice ρ e) := by
  intro g
  rw [Submodule.map_le_iff_le_comap, lattice, span_le, Set.range_subset_iff]
  intro h
  change label ρ g (label ρ h (zrow e)) ∈ lattice ρ e
  rw [← label_mul]
  exact orbit_mem _ _ _

omit [Fintype ι] [DecidableEq ι] in
lemma up_zrow (e : ι → ℤ) : up (zrow e) = fun i ↦ (e i : ℚ_[2]) := by
  funext i; simp [up,zrow]

lemma dead_iff (e : ι → ℤ) (x : ι → ℚ_[2]) :
    Dead ρ e x ↔ ∀ g, up (orbit ρ e g) ⬝ᵥ x = 0 := by
  have eq (g : G) : up (orbit ρ e g) =
      (fun i ↦ (e i : ℚ_[2])) ᵥ* ((ρ g⁻¹).map (↑)) := by
    rw [← up_zrow]
    exact funext (PadicInt.Coe.ringHom.map_vecMul (ρ g⁻¹) (zrow e))
  simp only [Dead, eq, dotProduct_mulVec]
  exact (Equiv.inv G).forall_congr_right.symm

lemma dead_up (e : ι → ℤ) (x : L ι) :
    Dead ρ e (up x) ↔ ∀ g, orbit ρ e g ⬝ᵥ x = 0 := by
  simp only [dead_iff, ← cast_dot, PadicInt.coe_eq_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
