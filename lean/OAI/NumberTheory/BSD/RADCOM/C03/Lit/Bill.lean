module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector
import OAI.NumberTheory.ShaFiniteness.Green.Embeddings

/-! # Bills: allowances, a.k.a. real Arakelov divisors

Each bill at a rational place is a function of places above it. We require
finite support in rational places, finite field of definition. A bill may
be defined over multiple number fields. We keep the bill independent of this
choice; `d.Over g` specifies the property relative to a ground.

Usage: `d v` where `v : Abs r`. Inequalities pointwise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter

variable {r : RP} {F : NF} {g h : Ground}

namespace Ground

@[cases_eliminator]
def casesTopCoe {motive : Ground → Sort*} (top : motive ⊤)
    (coe : ∀ F : NF, motive F) (g : Ground) : motive g :=
  WithTop.recTopCoe top coe g

/-- Approach a ground from inside by finite number fields (or the ground itself). -/
def viaNF : Ground → Filter NF
  | ⊤ => atTop
  | (F : NF) => pure F

@[simp] lemma viaNF_top : viaNF ⊤ = atTop := rfl
@[simp] lemma viaNF_coe : viaNF ↑F = pure F := rfl

instance : NeBot g.viaNF := by
  cases g with
  | top => rw [viaNF_top]; infer_instance
  | coe => rw [viaNF_coe]; infer_instance

lemma viaNF_le (g : Ground) : ∀ᶠ (F : NF) in g.viaNF, ↑F ≤ g := by cases g <;> simp

lemma viaNF_ge (hf : ↑F ≤ g) : ∀ᶠ E in g.viaNF, F ≤ E := by
  cases g with
  | top => exact eventually_ge_atTop F
  | coe => simpa using hf

/-- Indistinguishable over the ground. -/
def Same : Ground → Abs r → Abs r → Prop
  | ⊤, v, w => v = w
  | (F : NF), v, w => v.restr F = w.restr F

variable {v w : Abs r}

@[simp] lemma same_top : Same ⊤ v w ↔ v = w := Iff.rfl
@[simp] lemma same_coe : Same ↑F v w ↔ v.restr F = w.restr F := Iff.rfl

lemma Same.mono (p : h.Same v w) (le : g ≤ h) : g.Same v w := by
  cases g <;> cases h <;> simp_all
  exact AV.restr_mono le p

end Ground

/-- A bill of allowances. Larger means looser condition. -/
structure Bill where
  fn : (r : RP) → Abs r → ℝ
  cofinite : ∀ᶠ r in Filter.cofinite, ∀ v, fn r v = 0
  field : ∃ F : NF, ∀ ⦃r v w⦄, AV.restr v F = AV.restr w F → fn r v = fn r w

namespace Bill

instance : CoeFun Bill (fun _ => ∀ {r}, Abs r → ℝ) := ⟨fun d {_} => d.fn _⟩

def Over (d : Bill) (g : Ground) : Prop :=
  ∀ ⦃r⦄ ⦃v w : Abs r⦄, g.Same v w → d v = d w

lemma fn_injective : Function.Injective fn := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

variable {a b : Bill}

@[ext] lemma ext (h : ∀ ⦃r⦄ (v : Abs r), a v = b v) : a = b :=
  fn_injective <| by funext; apply h

lemma exists_over (a : Bill) : ∃ F : NF, a.Over F := a.field

@[simp] lemma over_top (a : Bill) : a.Over ⊤ := by simp [Over]

lemma Over.mono (ha : a.Over g) (le : g ≤ h) : a.Over h :=
  fun _ _ _ p => ha (p.mono le)

lemma Over.mono_nf (ha : a.Over F) {E : NF} (le : F ≤ E) : a.Over E :=
  ha.mono (WithTop.coe_le_coe.mpr le)

lemma Over.eventually (ha : a.Over g) : ∀ᶠ (F : NF) in g.viaNF, a.Over F := by
  cases g with
  | top =>
    obtain ⟨F, hF⟩ := a.exists_over
    exact (eventually_ge_atTop F).mono fun _ => hF.mono_nf
  | coe => simpa using ha

lemma eventually_over (a : Bill) : ∀ᶠ (F : NF) in atTop, a.Over F :=
  a.over_top.eventually

lemma Over.restr (ha : a.Over F) {v w : Abs r} (eq : v.restr F = w.restr F) :
    a v = a w := ha eq

lemma Over.lift (ha : a.Over F) (v : Abs r) : a (v.restr F).lift = a v :=
  ha.restr (by simp)

instance : Zero Bill := ⟨⟨fun _ _ => 0, by simp, ⟨⊥, fun _ _ _ _ => rfl⟩⟩⟩

@[simp] lemma zero_apply (v : Abs r) : (0 : Bill) v = 0 := rfl
@[simp] lemma over_zero : (0 : Bill).Over g := fun _ _ _ _ => rfl

def zip (f : ℝ → ℝ → ℝ) (z : f 0 0 = 0) (a b : Bill) : Bill where
  fn _ v := f (a v) (b v)
  cofinite := by
    filter_upwards [a.cofinite, b.cofinite] with r ha hb v
    rw [ha, hb, z]
  field := by
    obtain ⟨F,h,k⟩ := (a.eventually_over.and b.eventually_over).exists
    exact ⟨F, fun _ _ _ e => congrArg₂ f (h e) (k e)⟩

instance : Add Bill := ⟨zip (· + ·) (by simp)⟩
instance : Sub Bill := ⟨zip (· - ·) (by simp)⟩
instance : Max Bill := ⟨zip (· ⊔ ·) (by simp)⟩
instance : Min Bill := ⟨zip (· ⊓ ·) (by simp)⟩
instance : Neg Bill := ⟨zip (fun _ x => -x) (by simp) 0⟩
instance : SMul ℕ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℤ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℝ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩

instance : AddCommGroup Bill :=
  fn_injective.addCommGroup _ rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

instance : Module ℝ Bill :=
  Function.Injective.module _ (AddMonoidHom.mk' fn fun _ _ => rfl)
    fn_injective (by intros; rfl)

@[simp] lemma add_apply (a b : Bill) (v : Abs r) : (a + b) v = a v + b v := rfl
@[simp] lemma sub_apply (a b : Bill) (v : Abs r) : (a - b) v = a v - b v := rfl
@[simp] lemma sup_apply (a b : Bill) (v : Abs r) : (a ⊔ b) v = a v ⊔ b v := rfl
@[simp] lemma inf_apply (a b : Bill) (v : Abs r) : (a ⊓ b) v = a v ⊓ b v := rfl
@[simp] lemma neg_apply (a : Bill) (v : Abs r) : (-a) v = -a v := rfl
@[simp] lemma nsmul_apply (c : ℕ) (a : Bill) (v : Abs r) : (c • a) v = c • a v := rfl
@[simp] lemma zsmul_apply (c : ℤ) (a : Bill) (v : Abs r) : (c • a) v = c • a v := rfl
@[simp] lemma smul_apply (c : ℝ) (a : Bill) (v : Abs r) : (c • a) v = c • a v := rfl

lemma Over.add (ha : a.Over g) (hb : b.Over g) : (a + b).Over g :=
  fun _ _ _ e => congrArg₂ (· + ·) (ha e) (hb e)

lemma Over.sub (ha : a.Over g) (hb : b.Over g) : (a - b).Over g :=
  fun _ _ _ e => congrArg₂ (· - ·) (ha e) (hb e)

lemma Over.sup (ha : a.Over g) (hb : b.Over g) : (a ⊔ b).Over g :=
  fun _ _ _ e => congrArg₂ (· ⊔ ·) (ha e) (hb e)

lemma Over.inf (ha : a.Over g) (hb : b.Over g) : (a ⊓ b).Over g :=
  fun _ _ _ e => congrArg₂ (· ⊓ ·) (ha e) (hb e)

lemma Over.neg (ha : a.Over g) : (-a).Over g := fun _ _ _ e => congrArg (-·) (ha e)

lemma Over.nsmul (ha : a.Over g) (c : ℕ) : (c • a).Over g :=
  fun _ _ _ e => congrArg (c • ·) (ha e)

lemma Over.zsmul (ha : a.Over g) (c : ℤ) : (c • a).Over g :=
  fun _ _ _ e => congrArg (c • ·) (ha e)

lemma Over.smul (ha : a.Over g) (c : ℝ) : (c • a).Over g :=
  fun _ _ _ e => congrArg (c • ·) (ha e)

instance : PartialOrder Bill where
  le a b := ∀ ⦃r⦄ (v : Abs r), a v ≤ b v
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ v := le_trans (h v) (k v)
  le_antisymm _ _ h k := ext fun _ v => le_antisymm (h v) (k v)

instance : DistribLattice Bill :=
  fn_injective.distribLattice _ Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)

lemma le_iff : a ≤ b ↔ ∀ ⦃r⦄ (v : Abs r), a v ≤ b v := Iff.rfl

instance : IsOrderedAddMonoid Bill where
  add_le_add_left _ _ h _ _ v := add_le_add_left (h v) _

instance : PosSMulMono ℝ Bill := by
  constructor
  intro x hx a b hab r v
  exact mul_le_mul_of_nonneg_left (hab v) hx

def eval (v : Abs r) : Bill →ₗ[ℝ] ℝ where
  toFun a := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (v : Abs r) (a : Bill) : eval v a = a v := rfl

variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (f : ι → Bill) (v : Abs r) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  map_sum (eval v) _ _

lemma over_sum {s : Finset ι} {f : ι → Bill} (hf : ∀ i ∈ s, (f i).Over g) :
    (∑ i ∈ s, f i).Over g := by
  intro r v w e
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i hi => hf i hi e

/-- Indicator over a rational place. -/
def atRP (r : RP) : Bill where
  fn q _ := if q = r then 1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne r] with q h v
    simp [h]
  field := ⟨⊥, fun _ _ _ _ => rfl⟩

lemma atRP_apply (q : RP) (v : Abs r) : atRP q v = if r = q then 1 else 0 := rfl

@[simp] lemma atRP_self (v : Abs r) : atRP r v = 1 := ite_eq_left rfl

@[simp] lemma over_atRP (r : RP) : (atRP r).Over g := fun _ _ _ _ => rfl

lemma atRP_nonneg (r : RP) : 0 ≤ atRP r := by
  intro q v
  simp [atRP_apply]
  split <;> simp

/-! ## Degree -/

open scoped BigOperators

lemma sum_weight_down {E : NF} (h : F ≤ E) (f : Sector F r → ℝ) :
    ∑ s : Sector E r, s.weight * f (s.down h) = ∑ t, t.weight * f t := by
  rw [AV.sum_weight_mul f, AV.sum_weight_mul (fun s : Sector E r => f (s.down h))]
  exact OAI.NumberTheory.ShaFiniteness.expect_embeddings_restrict (NF.incl h).toRingHom (fun σ : Emb F r => f σ.av)

def localDeg (a : Bill) (r : RP) : ℝ :=
  ∑ s : Sector a.exists_over.choose r, s.weight * a s.lift

private lemma sum_weight_lift {E : NF} (h : F ≤ E) (ha : a.Over F) (r : RP) :
    ∑ s : Sector E r, s.weight * a s.lift = ∑ t : Sector F r, t.weight * a t.lift := by
  refine Eq.trans ?_ (sum_weight_down h (fun t : Sector F r => a t.lift))
  apply Finset.sum_congr rfl
  intro s _
  rw [AV.down_eq, ha.lift]

lemma Over.localDeg_eq (ha : a.Over F) (r : RP) :
    a.localDeg r = ∑ s : Sector F r, s.weight * a s.lift :=
  (sum_weight_lift le_sup_left a.exists_over.choose_spec r).symm.trans
    (sum_weight_lift le_sup_right ha _)

lemma localDeg_const {c : ℝ} (h : ∀ v : Abs r, a v = c) :
    a.localDeg r = c := by simp [localDeg, h, ← Finset.sum_mul, AV.sum_weight]

@[simp] lemma localDeg_atRP (q r : RP) :
    (atRP q).localDeg r = if r = q then 1 else 0 :=
  localDeg_const fun _ => rfl

lemma localDeg_mono (h : ∀ v : Abs r, a v ≤ b v) : a.localDeg r ≤ b.localDeg r := by
  obtain ⟨F,ha,hb⟩ := (a.eventually_over.and b.eventually_over).exists
  rw [ha.localDeg_eq, hb.localDeg_eq]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) s.weight_pos.le

@[simp] lemma localDeg_add (a b : Bill) (r : RP) :
    (a + b).localDeg r = a.localDeg r + b.localDeg r := by
  obtain ⟨F,ha,hb⟩ := (a.eventually_over.and b.eventually_over).exists
  rw [(ha.add hb).localDeg_eq, ha.localDeg_eq, hb.localDeg_eq]
  simp [mul_add, Finset.sum_add_distrib]

@[simp] lemma localDeg_smul (c : ℝ) (a : Bill) (r : RP) :
    (c • a).localDeg r = c * a.localDeg r := by
  obtain ⟨F,h⟩ := a.exists_over
  rw [(h.smul c).localDeg_eq, h.localDeg_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma localDeg_cofinite (a : Bill) : ∀ᶠ r in Filter.cofinite, a.localDeg r = 0 :=
  a.cofinite.mono fun _ => localDeg_const

lemma summable (a : Bill) : Summable a.localDeg :=
  summable_of_hasFiniteSupport (eventually_cofinite.mp a.localDeg_cofinite)

def deg (a : Bill) : ℝ := ∑' r, a.localDeg r

lemma Over.deg_eq (ha : a.Over F) :
    a.deg = ∑' r, ∑ s : Sector F r, s.weight * a s.lift :=
  tsum_congr ha.localDeg_eq

@[simp] lemma deg_atRP (r : RP) : (atRP r).deg = 1 := by simp [deg]

lemma deg_mono : Monotone deg :=
  fun _ _ h => Summable.tsum_le_tsum (fun _ => localDeg_mono fun _ => h _) (summable _) (summable _)

@[simp] lemma deg_add (a b : Bill) : (a+b).deg = a.deg + b.deg := by
  simp_rw [deg, localDeg_add]
  exact a.summable.tsum_add b.summable

@[simp] lemma deg_smul (c : ℝ) (a : Bill) : (c • a).deg = c * a.deg := by
  simp [deg, tsum_mul_left]

def degLinear : Bill →ₗ[ℝ] ℝ where
  toFun := deg
  map_add' := deg_add
  map_smul' := deg_smul

@[simp] lemma deg_zero : (0 : Bill).deg = 0 := map_zero degLinear
@[simp] lemma deg_neg (a : Bill) : (-a).deg = -a.deg := map_neg degLinear _
@[simp] lemma deg_sub (a b : Bill) : (a-b).deg = a.deg - b.deg := map_sub degLinear _ _
@[simp] lemma deg_sum (s : Finset ι) (f : ι → Bill) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degLinear _ _

lemma deg_nonneg (ha : 0 ≤ a) : 0 ≤ a.deg := deg_zero ▸ deg_mono ha

lemma localDeg_le (ha : 0 ≤ a) (r : RP) : a.localDeg r ≤ a.deg := by
  apply a.summable.le_tsum
  intro s _
  rw [← localDeg_const (a := 0) (r := s) (c := 0) (by simp)]
  exact localDeg_mono (fun _ => ha _)

lemma Over.le_mul_deg (h : a.Over F) (ha : 0 ≤ a) (v : Abs r) :
    a v ≤ (Module.finrank ℚ F : ℝ) * a.deg := by
  have hp : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [← div_le_iff₀' hp, div_eq_mul_one_div, mul_comm]
  apply le_trans _ (localDeg_le ha r)
  rw [h.localDeg_eq]
  apply le_trans _ (Finset.single_le_sum
    (fun s _ => mul_nonneg s.weight_pos.le (ha _)) (Finset.mem_univ (v.restr F)))
  rw [h.lift]
  exact mul_le_mul_of_nonneg_right (AV.weight_lb _) (ha _)

lemma eq_zero (ha : 0 ≤ a) (h : a.deg ≤ 0) : a = 0 := by
  refine le_antisymm ?_ ha
  obtain ⟨F,hF⟩ := a.exists_over
  exact fun _ v => (hF.le_mul_deg ha v).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

lemma deg_strictMono : StrictMono deg := by
  intro a b lt
  by_contra! h
  exact lt.ne' (sub_eq_zero.mp (eq_zero (sub_nonneg.mpr lt.le) (by simpa)))

end Bill
end OAI.NumberTheory.BSD.RADCOM
