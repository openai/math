module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeType.TimeHaar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Real

namespace BSD.P2

namespace TimeType

variable {G : Type*}

lemma R_pos (z : TimeType G) : 0 < z.R := exp_pos _
@[simp] lemma R_ne_zero (z : TimeType G) : z.R ≠ 0 := (R_pos z).ne'

@[fun_prop] lemma continuous_R [TopologicalSpace G] : Continuous (@R G) :=
  continuous_exp.comp continuous_t

@[fun_prop] lemma measurable_t [TopologicalSpace G] : Measurable (@t G) :=
  continuous_t.measurable

@[fun_prop] lemma measurable_g [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] :
    Measurable (@g G) := continuous_g.measurable

@[fun_prop] lemma measurable_R [TopologicalSpace G] : Measurable (@R G) :=
  continuous_R.measurable

variable [Group G]

@[simp] lemma one_R : (1 : TimeType G).R = 1 := exp_zero
@[simp] lemma mul_R (x y : TimeType G) : (x*y).R = x.R * y.R := exp_add _ _
@[simp] lemma inv_R (x : TimeType G) : (x⁻¹).R = x.R⁻¹ := exp_neg _
@[simp] lemma div_R (x y : TimeType G) : (x/y).R = x.R / y.R := exp_sub _ _

end TimeType

@[simp] lemma Level.resTime_R (F : Level) (z) : (F.resTime z).R = z.R := rfl
@[simp] lemma Level.restrTime_R {F K : Level} (h : F ≤ K) (z) :
    (Level.restrTime h z).R = z.R := rfl

namespace Level

variable (F : Level)

def liftTime (z : F.Time) : TimeAxis :=
  ⟨z.t, (F.surjective_res z.g).choose⟩

@[simp] lemma liftTime_t (z) : (F.liftTime z).t = z.t := rfl

@[simp] lemma resTime_liftTime (z) : F.resTime (F.liftTime z) = z :=
  TimeType.ext rfl (F.surjective_res z.g).choose_spec

@[fun_prop] lemma continuous_liftTime : Continuous F.liftTime :=
  TimeType.continuous_mk TimeType.continuous_t
    ((continuous_of_discreteTopology (f := fun g => (F.surjective_res g).choose)).comp
      TimeType.continuous_g)

@[simp] lemma liftTime_R (z) : (F.liftTime z).R = z.R := rfl

end Level

namespace Profile

variable {G : Type*}

/-- Exponential tail bound of exponent `a` and constant `C`. -/
def Bound (a C : ℝ) (f : TimeType G → ℝ) : Prop :=
  ∀ z, exp (a * |z.t|) * |exp (z.t/2) * f z| ≤ C

def Tail (f : TimeType G → ℝ) : Prop :=
  ∃ a > (1/2 : ℝ), ∃ C, Bound a C f

lemma Bound.iff' {a C : ℝ} {f : TimeType G → ℝ} :
    Bound a C f ↔ ∀ z, exp (a * |z.t| + z.t/2) * |f z| ≤ C := by
  simp [Bound, exp_add, mul_assoc, abs_of_pos (exp_pos _)]

variable {a a' C C' : ℝ} {f g : TimeType G → ℝ}

lemma Bound.mono (h : Bound a C f) (ha : a' ≤ a) (hc : C ≤ C') :
    Bound a' C' f := by
  intro z
  exact le_trans (by gcongr) ((h z).trans hc)

lemma Bound.mono_fun (h : Bound a C f) (hg : ∀ z, |g z| ≤ |f z|) :
    Bound a C g := by
  rw [Bound.iff'] at *
  intro z
  exact le_trans (mul_le_mul_of_nonneg_left (hg z) (exp_pos _).le) (h z)

lemma Tail.mono (h : Tail f) (hg : ∀ z, |g z| ≤ |f z|) : Tail g :=
  let ⟨a,ha,C,hC⟩ := h
  ⟨a,ha,C,hC.mono_fun hg⟩

lemma Bound.add (hf : Bound a C f) (hg : Bound a C' g) :
    Bound a (C+C') (f+g) := by
  rw [Bound.iff'] at *
  intro z
  refine le_trans ?_ (add_le_add (hf z) (hg z))

  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (exp_pos _).le

lemma Tail.add (hf : Tail f) (hg : Tail g) : Tail (f+g) :=
  let ⟨a,ha,_,hC⟩ := hf
  let ⟨b,hb,_,hD⟩ := hg
  ⟨min a b, lt_min ha hb, _, (hC.mono (min_le_left ..) le_rfl).add
    (hD.mono (min_le_right ..) le_rfl)⟩

lemma Tail.abs (hf : Tail f) : Tail |f| :=
  hf.mono fun _ => (abs_abs _).le

lemma Bound.smul (hf : Bound a C f) (r : ℝ) : Bound a (|r| * C) (r • f) := by
  rw [Bound.iff'] at *
  intro z
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)

lemma Tail.smul (hf : Tail f) (r : ℝ) : Tail (r • f) :=
  let ⟨a,ha,_,hC⟩ := hf
  ⟨a,ha,_,hC.smul r⟩


lemma Tail.of_compact
    (hs : ∃ L, ∀ z, f z ≠ 0 → |z.t| ≤ L)
    (hb : ∃ C : ℝ, ∀ z, |f z| ≤ C) : Tail f := by
  obtain ⟨L,hL⟩ := hs
  obtain ⟨C,hC⟩ := hb
  refine ⟨1, by norm_num, exp (L + L/2) * |C|, ?_⟩
  rw [Bound.iff']
  intro z
  by_cases h : f z = 0
  · simp only [h, abs_zero, mul_zero]
    positivity
  refine mul_le_mul ?_ ((hC z).trans (le_abs_self _)) (abs_nonneg _) (exp_pos _).le
  have ht := hL z h
  rw [one_mul]
  gcongr
  exact (le_abs_self _).trans ht

end Profile

structure Profile where
  toFun : TimeAxis → ℝ
  level' : ∃ F : Level, Function.FactorsThrough toFun F.resTime
  meas : ∀ g, Measurable fun t => toFun ⟨t,g⟩
  tail : Profile.Tail toFun

namespace Profile

instance : CoeFun Profile (fun _ => TimeAxis → ℝ) := ⟨toFun⟩

lemma coe_injective : Function.Injective toFun := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

@[ext] lemma ext {p q : Profile} (h : ∀ z, p z = q z) : p = q := coe_injective (funext h)


variable (p q : Profile) (F K : Level)

def bal (z : TimeAxis) : ℝ := exp (z.t/2) * p z

def Compact : Prop := ∃ L, ∀ z, p z ≠ 0 → |z.t| ≤ L
def BV : Prop := ∀ g, BoundedVariationOn (fun t => p.bal ⟨t,g⟩) Set.univ

def mu : ℝ := ∫ z, p z
def nu : ℝ := ∫ z, z.R * p z

def AtLevel : Prop := Function.FactorsThrough p F.resTime

def down (z : F.Time) : ℝ := p (F.liftTime z)

lemma level : ∃ F, p.AtLevel F := p.level'

variable {p q F K}

lemma AtLevel.mono (hp : p.AtLevel F) (h : F ≤ K) : p.AtLevel K := by
  intro x y hxy
  apply hp
  simpa using congrArg (Level.restrTime h) hxy

lemma AtLevel.down_resTime (hp : p.AtLevel F) (z) : p.down F (F.resTime z) = p z :=
  hp (F.resTime_liftTime _)

lemma AtLevel.down_restrTime (hp : p.AtLevel F) (h : F ≤ K) (x) :
    p.down F (Level.restrTime h x) = p.down K x := by
  obtain ⟨z,rfl⟩ := K.surjective_resTime x
  rw [Level.restrTime_resTime, hp.down_resTime, (hp.mono h).down_resTime]

def ofLevel (F : Level) (f : F.Time → ℝ)
    (hm : ∀ g, Measurable fun t => f ⟨t,g⟩) (ht : Tail f) : Profile where
  toFun z := f (F.resTime z)
  level' := ⟨F, fun _ _ => congrArg f⟩
  meas g := hm (F.res g)

  tail := by
    obtain ⟨a,ha,C,hC⟩ := ht
    exact ⟨a,ha,C,fun z => hC (F.resTime z)⟩

@[simp] lemma ofLevel_apply (f : F.Time → ℝ) (hm ht z) :
    ofLevel F f hm ht z = f (F.resTime z) := rfl

lemma atLevel_ofLevel (f : F.Time → ℝ) (hm ht) :
    (ofLevel F f hm ht).AtLevel F := fun _ _ => congrArg f

@[simp] lemma down_ofLevel (f : F.Time → ℝ) (hm ht) :
    (ofLevel F f hm ht).down F = f := by ext; simp [down]

variable (p q)

@[fun_prop]
lemma measurable_down (F : Level) : Measurable (p.down F) := by
  have hm : Measurable fun z : ℝ × F.G => p.down F ⟨z.1,z.2⟩ :=
    measurable_from_prod_countable_left (fun g => p.meas (F.surjective_res g).choose)
  exact hm.comp TimeType.homeo.measurable

@[fun_prop]
lemma measurable : Measurable p := by
  obtain ⟨F,hF⟩ := p.level
  rw [← show p.down F ∘ F.resTime = p from funext hF.down_resTime]
  exact (p.measurable_down F).comp F.continuous_resTime.measurable

@[fun_prop]
lemma measurable_bal : Measurable p.bal := by
  exact ((TimeType.continuous_t.measurable.div_const _).exp).mul p.measurable

lemma common_level : ∃ F, p.AtLevel F ∧ q.AtLevel F := by
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨K,hK⟩ := q.level
  exact ⟨F ⊔ K, hF.mono le_sup_left, hK.mono le_sup_right⟩


instance : Zero Profile := ⟨{
  toFun := 0
  level' := ⟨Classical.ofNonempty, fun _ _ _ => rfl⟩
  meas _ := measurable_const
  tail := ⟨1, by norm_num, 0, by simp [Bound]⟩
}⟩

instance : Add Profile := ⟨fun p q => {
  toFun := p.toFun + q.toFun
  level' := by
    obtain ⟨F,hp,hq⟩ := p.common_level q
    exact ⟨F, fun _ _ e => congrArg₂ (· + ·) (hp e) (hq e)⟩
  meas g := (p.meas g).add (q.meas g)
  tail := p.tail.add q.tail
}⟩

instance : Neg Profile := ⟨fun p => {
  toFun := -p.toFun
  level' := by
    obtain ⟨F,hp⟩ := p.level
    exact ⟨F, fun _ _ e => congrArg Neg.neg (hp e)⟩
  meas g := (p.meas g).neg
  tail := p.tail.mono (fun _ => (abs_neg _).le)
}⟩

instance : Sub Profile := ⟨fun p q => p + -q⟩

instance : SMul ℝ Profile := ⟨fun r p => {
  toFun := r • p.toFun
  level' := by
    obtain ⟨F,hp⟩ := p.level
    exact ⟨F, fun _ _ e => congrArg (r * ·) (hp e)⟩
  meas g := (p.meas g).const_mul r
  tail := p.tail.smul r
}⟩


def copy (f : TimeAxis → ℝ) (h : p.toFun = f) : Profile where
  toFun := f
  level' := h ▸ p.level'
  meas := h ▸ p.meas
  tail := h ▸ p.tail

instance : SMul ℕ Profile :=
  ⟨fun n p => ((n : ℝ) • p).copy (n • p.toFun) (Nat.cast_smul_eq_nsmul ..)⟩

instance : SMul ℤ Profile :=
  ⟨fun n p => ((n : ℝ) • p).copy (n • p.toFun) (Int.cast_smul_eq_zsmul ..)⟩

instance : AddCommGroup Profile :=
  coe_injective.addCommGroup toFun rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ Profile :=
  Function.Injective.module ℝ ⟨⟨toFun,rfl⟩, fun _ _ => rfl⟩ coe_injective (fun _ _ => rfl)

instance : PartialOrder Profile := PartialOrder.lift toFun coe_injective

instance : IsOrderedAddMonoid Profile where
  add_le_add_left _ _ h _ z := add_le_add_left (h z) _

instance : PosSMulMono ℝ Profile where
  smul_le_smul_of_nonneg_left _ hr _ _ h z := mul_le_mul_of_nonneg_left (h z) hr


instance : Max Profile := ⟨fun p q => {
  toFun := p.toFun ⊔ q.toFun
  level' := by
    obtain ⟨F,hp,hq⟩ := p.common_level q
    exact ⟨F, fun _ _ e => congrArg₂ max (hp e) (hq e)⟩
  meas g := (p.meas g).sup (q.meas g)
  tail := (p.tail.abs.add q.tail.abs).mono fun z => by
    change |max (p z) (q z)| ≤ abs (|p z| + |q z|)
    refine le_trans ?_ (le_abs_self _)
    rcases max_choice (p z) (q z) with h|h <;> simp [h]
}⟩

instance : Min Profile :=
  ⟨fun p q => (-( -p ⊔ -q)).copy (p.toFun ⊓ q.toFun) (by
    change -( -p.toFun ⊔ -q.toFun) = _
    rw [neg_sup, neg_neg, neg_neg])⟩

instance : DistribLattice Profile :=
  coe_injective.distribLattice toFun Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedModule ℝ Profile := ⟨⟩

lemma le_def : p ≤ q ↔ ∀ z, p z ≤ q z := Iff.rfl
lemma nonneg_def : 0 ≤ p ↔ ∀ z, 0 ≤ p z := Iff.rfl

def eval (z : TimeAxis) : Profile →ₗ[ℝ] ℝ := ⟨⟨fun p => p z, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] lemma eval_apply (z) : eval z p = p z := rfl


@[simp] lemma zero_apply (z) : (0 : Profile) z = 0 := rfl
@[simp] lemma add_apply (z) : (p + q) z = (p z) + (q z) := rfl
@[simp] lemma neg_apply (z) : (-p) z = -(p z) := rfl
@[simp] lemma sub_apply (z) : (p - q) z = (p z) - (q z) := rfl
@[simp] lemma smul_apply (r : ℝ) (z) : (r • p) z = r * (p z) := rfl
@[simp] lemma nsmul_apply (n : ℕ) (z) : (n • p) z = n • (p z) := rfl
@[simp] lemma zsmul_apply (n : ℤ) (z) : (n • p) z = n • (p z) := rfl
@[simp] lemma sup_apply (z) : (p ⊔ q) z = max (p z) (q z) := rfl
@[simp] lemma inf_apply (z) : (p ⊓ q) z = min (p z) (q z) := rfl
@[simp] lemma abs_apply (z) : (|p|) z = |(p z)| := rfl
@[simp] lemma posPart_apply (z) : (p⁺) z = (p z)⁺ := rfl
@[simp] lemma negPart_apply (z) : (p⁻) z = (p z)⁻ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Profile) (z) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := map_sum (eval z) _ _

variable {p q}
namespace AtLevel

@[simp] lemma zero : AtLevel 0 F := fun _ _ _ => rfl
lemma add (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p + q).AtLevel F := fun _ _ h => by simp only [add_apply, hp h, hq h]

lemma neg (hp : p.AtLevel F) :
    (-p).AtLevel F := fun _ _ h => by simp only [neg_apply, hp h]

lemma sub (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p - q).AtLevel F := fun _ _ h => by simp only [sub_apply, hp h, hq h]

lemma smul (hp : p.AtLevel F) (r : ℝ) :
    (r • p).AtLevel F := fun _ _ h => by simp only [smul_apply, hp h]

lemma nsmul (hp : p.AtLevel F) (n : ℕ) :
    (n • p).AtLevel F := fun _ _ h => by simp only [nsmul_apply, hp h]

lemma zsmul (hp : p.AtLevel F) (n : ℤ) :
    (n • p).AtLevel F := fun _ _ h => by simp only [zsmul_apply, hp h]

lemma sup (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p ⊔ q).AtLevel F := fun _ _ h => by simp only [sup_apply, hp h, hq h]

lemma inf (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p ⊓ q).AtLevel F := fun _ _ h => by simp only [inf_apply, hp h, hq h]

lemma abs (hp : p.AtLevel F) :
    (|p|).AtLevel F := fun _ _ h => by simp only [abs_apply, hp h]

lemma posPart (hp : p.AtLevel F) :
    (p⁺).AtLevel F := fun _ _ h => by simp only [posPart_apply, hp h]

lemma negPart (hp : p.AtLevel F) :
    (p⁻).AtLevel F := fun _ _ h => by simp only [negPart_apply, hp h]

end AtLevel

def atLevelModule (F : Level) : Submodule ℝ Profile where
  carrier := {p | p.AtLevel F}
  zero_mem' := AtLevel.zero
  add_mem' := AtLevel.add
  smul_mem' r _ hp := AtLevel.smul hp r

@[simp] lemma mem_atLevelModule : p ∈ atLevelModule F ↔ p.AtLevel F := Iff.rfl

lemma AtLevel.sum {ι : Type*} {s : Finset ι} {f : ι → Profile}
    (h : ∀ i ∈ s, (f i).AtLevel F) :
    (∑ i ∈ s, f i).AtLevel F := (atLevelModule F).sum_mem h

lemma Bound.shift {f : TimeAxis → ℝ} {a C : ℝ}
    (h : Bound a C f) (ha : 0 ≤ a) (c : ℝ) (φ : TimeAxis → TimeAxis)
    (ht : ∀ z, (φ z).t = z.t - c) :
    Bound a (exp (a * |c| + c/2) * C) (fun z => f (φ z)) := by
  rw [Bound.iff'] at h ⊢
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (φ z)) (exp_pos _).le)
  rw [← mul_assoc, ← exp_add, ht]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
  have hz : |z.t| ≤ |z.t - c| + |c| := by simpa using abs_add_le (z.t - c) c
  linarith [mul_le_mul_of_nonneg_left hz ha]


lemma Tail.shift {f : TimeAxis → ℝ} (h : Tail f) (c : ℝ) (φ : TimeAxis → TimeAxis)
    (ht : ∀ z, (φ z).t = z.t - c) : Tail (fun z => f (φ z)) := by
  obtain ⟨a,ha,_,h⟩ := h
  exact ⟨a,ha,_, h.shift (by linarith) c φ ht⟩

lemma Bound.transpose {f : TimeAxis → ℝ} {a C : ℝ} (h : Bound a C f) :
    Bound a C (fun z => z⁻¹.R * f z⁻¹) := by
  intro z
  specialize h z⁻¹
  rw [TimeType.inv_t, abs_neg] at h
  rwa [← mul_assoc, TimeType.R, TimeType.inv_t, ← exp_add,
    show z.t/2 + -z.t = -z.t/2 by ring]

lemma AtLevel.transpose_fun (hF : p.AtLevel F) :
    Function.FactorsThrough (fun z : TimeAxis => z⁻¹.R * p z⁻¹) F.resTime := by
  intro x y h
  dsimp only
  have e : x.t = y.t := by simpa using congrArg TimeType.t h
  rw [hF (a := x⁻¹) (b := y⁻¹) (by rw [map_inv,map_inv,h])]
  simp [TimeType.R,e]

variable (p)

/-- Transpose replaces thickness at (a,b) by thickness at (b,a),
converting second to first-axis units. -/
def transpose : Profile where
  toFun z := z⁻¹.R * p z⁻¹
  level' := by
    obtain ⟨F,hF⟩ := p.level
    exact ⟨F,hF.transpose_fun⟩
  meas g := by
    exact (measurable_id.neg.exp).mul ((p.meas g⁻¹).comp measurable_id.neg)
  tail := by
    obtain ⟨a,ha,C,h⟩ := p.tail
    exact ⟨a,ha,C,h.transpose⟩


@[simp] lemma transpose_apply (z) : p.transpose z = z.R⁻¹ * p z⁻¹ := by
  change z⁻¹.R * _ = _
  rw [TimeType.inv_R]

lemma transpose_inv (z : TimeAxis) : p.transpose z⁻¹ = z.R * p z := by simp

@[simp] lemma transpose_transpose : p.transpose.transpose = p := by
  ext z
  rw [transpose_apply, transpose_inv, inv_mul_cancel_left₀ (TimeType.R_ne_zero _)]

lemma AtLevel.transpose {p} (h : AtLevel p F) : p.transpose.AtLevel F :=
  h.transpose_fun

variable (z : TimeAxis)

lemma AtLevel.left_fun {p} (hp : AtLevel p F) (z : TimeAxis) :
    Function.FactorsThrough (fun x => p (z⁻¹ * x)) F.resTime := by
  intro x y h
  exact hp (by rw [map_mul,map_mul,h])

def left (z : TimeAxis) : Profile where
  toFun x := p (z⁻¹ * x)
  level' := by
    obtain ⟨F,hF⟩ := p.level
    exact ⟨F,hF.left_fun z⟩
  meas g := p.measurable.comp (by fun_prop)
  tail := p.tail.shift z.t (fun x => z⁻¹ * x) (fun x => by simp [sub_eq_add_neg,add_comm])

@[simp] lemma left_apply (x) : p.left z x = p (z⁻¹ * x) := rfl

lemma AtLevel.left {p} (hp : AtLevel p F) (z) : (p.left z).AtLevel F := hp.left_fun _

lemma AtLevel.right_fun {p} (hp : AtLevel p F) (z : TimeAxis) :
    Function.FactorsThrough (fun x => p (x * z⁻¹)) F.resTime := by
  intro x y h
  exact hp (by rw [map_mul,map_mul,h])

def right (z : TimeAxis) : Profile where
  toFun x := p (x * z⁻¹)
  level' := by
    obtain ⟨F,hF⟩ := p.level
    exact ⟨F,hF.right_fun z⟩
  meas g := p.measurable.comp (by fun_prop)
  tail := p.tail.shift z.t (fun x => x * z⁻¹) (fun x => by simp [sub_eq_add_neg])

@[simp] lemma right_apply (x) : p.right z x = p (x * z⁻¹) := rfl

lemma AtLevel.right {p} (hp : AtLevel p F) (z) : (p.right z).AtLevel F := hp.right_fun _


/-- Right translation in balanced (signal) units. -/
def U : Profile := exp (-z.t/2) • p.right z

@[simp] lemma U_apply (x) : p.U z x = exp (-z.t/2) * p (x * z⁻¹) := rfl

lemma AtLevel.U {p} (hp : AtLevel p F) (z) : (p.U z).AtLevel F := (hp.right z).smul _

@[simp] lemma bal_transpose : p.transpose.bal z = p.bal z⁻¹ := by
  rw [bal, transpose_apply, TimeType.R, ← mul_assoc, ← exp_neg, ← exp_add, bal,
    TimeType.inv_t, show z.t/2 + -z.t = -z.t/2 by ring]

@[simp] lemma bal_U (x) : (p.U z).bal x = p.bal (x * z⁻¹) := by
  rw [bal, U_apply, ← mul_assoc, ← exp_add, bal, TimeType.mul_t, TimeType.inv_t, add_div]

end Profile
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
