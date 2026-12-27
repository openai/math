module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.Bound BSD.P3.Vol

namespace BSD.P6

namespace RList
variable (X : RList)

abbrev shape : Shape where
  ι := X
  d i := X.r i
  finite n := by
    simp only [Int.natAbs_natCast]
    exact (X.count_r.fin n).to_subtype
  moderate := by
    simp only [Int.natAbs_natCast]
    have h := X.count_r.poly
    change Moderate _ (fun n => Nat.card ↥{i | X.r i ≤ n})
    simp_rw [Nat.card_coe_set_eq]
    growth_bound

lemma nonneg : X.shape.Nonneg := fun _ => Int.natCast_nonneg _

variable {C : Type*}

abbrev seq (W : C) := X.shape.const W

variable [Category C] [Preadditive C] [CostCat C]

abbrev ent (W : C) := (X.seq W).ent

variable [HasTower C]

abbrev floor (W : C) := stage (X.ent W)
end RList

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C]
  {W : C} {X Y Z : RList}

namespace RList

/-- Input/output list indexing format of uniform estimates on the entries. -/
abbrev Pack (X Y : RList) (I : Type*) :=
  Entry (fun _ : I => X.shape) (fun _ => Y.shape)

variable {I : Type*}

lemma param_eq (u : I → ℝ) (e : Pack X Y I) :
    Entry.param u e = |u e.i| + RMat.size X Y (e.y,e.x) := by
  change |u e.i| + ell ((X.r e.x : ℤ) : ℝ) + ell ((Y.r e.y : ℤ) : ℝ) =
    |u e.i| + (ell (Y.r e.y) + ell (X.r e.x))
  push_cast
  ring

end RList

namespace RM

def table (f : RM W X Y) : Mat (X.seq W).formal (Y.seq W).formal :=
  ⟨f.mat⟩

@[simp] lemma table_apply (f : RM W X Y) (y x) : f.table y x = f y x := rfl

variable [CostLinear ℝ C]

private lemma entries {f : RM W X Y} {g : Y → X → ℝ} {a : ℝ} (hf : f.mat.Decay a g) :
    ∃ c : ℝ, 0 < c ∧
    EWeight (Entry.param (fun _ => 0)) (fun e : RList.Pack X Y Unit => - c * g e.y e.x)
      (fun e => f e.y e.x) := by
  obtain ⟨b,c,_,hc,h⟩ := Decays.pm hf
  refine ⟨c,hc, ((h.entire (.const ..) (.const ..)).reindex
    (fun e : RList.Pack X Y Unit => (e.y,e.x))).mono ?_⟩
  refine (Poly.refl _).congr fun e => ?_
  rw [RList.param_eq, abs_zero, zero_add]

lemma bound (f : RM W X Y) : ∃ l : Label, 0 ≤ l.a ∧ EBound l f.table := by
  obtain ⟨c,hc,h⟩ := entries f.regular.decay
  let l := Label.single 0 c⁻¹ (by positivity)
  refine ⟨l,le_refl _, Format.const .., Format.const .., Regular.const .., ?_⟩
  apply of_eweight
  refine h.of_le fun e => ?_
  change -c * |(Y.r e.y:ℝ)-X.r e.x| ≤
    0 + l.phi ((X.r e.x : ℤ) : ℝ) ((Y.r e.y : ℤ) : ℝ)
  push_cast
  rw [zero_add, Label.phi, Label.s_of_nonneg _ (by positivity)]
  dsimp [l, Label.single]
  rw [neg_zero, Real.exp_zero, one_mul, div_inv_eq_mul, mul_comm _ c,
    neg_mul, neg_le_neg_iff, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hc.le

def place (f : RM W X Y) : X.ent W ⟶ Y.ent W :=
  ⟨f.table, (f.bound.choose_spec.2).isPropagator⟩

@[simp] lemma place_apply (f : RM W X Y) (y x) : f.place y x = f y x := rfl

lemma place_delayed (f : RM W X Y) : Delayed 0 f.place :=
  ⟨f.bound.choose,(),f.bound.choose_spec⟩

@[simp] lemma place_zero : (0 : RM W X Y).place = 0 := rfl

@[simp] lemma place_add (f g : RM W X Y) : (f+g).place = f.place + g.place := rfl

@[simp] lemma place_neg (f : RM W X Y) : (-f).place = -f.place := rfl

@[simp] lemma place_sub (f g : RM W X Y) : (f-g).place = f.place - g.place := rfl

@[simp] lemma place_mul (f : RM W Y Z) (g : RM W X Y) :
    (f*g).place = g.place ≫ f.place := rfl

@[simp] lemma place_one : (1 : RM W X X).place = 𝟙 _ := by
  classical
  ext i j n
  by_cases h : i=j
  · subst j
    simp [RM.one_apply]
  · simp [RM.one_apply,h]
    rfl

lemma place_injective : Function.Injective (place : RM W X Y → _) := by
  intro f g h
  exact RM.ext fun i j => congrArg (fun F => F.mat i j) h

end RM
namespace RList

lemma level_eq (X : RList) (s : Speed) (i : X) :
    X.shape.level s i = (s:ℝ) * √(X.r i) := by
  change s.atDepth ((X.r i : ℤ) : ℝ) = _
  push_cast
  rw [Speed.atDepth, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (by positivity))]
  ring

lemma level_nonneg (X : RList) (s : Speed) : 0 ≤ X.shape.level s := fun i => by
  rw [level_eq]
  exact mul_nonneg s.pos.le (Real.sqrt_nonneg _)

end RList

namespace RM.Rapid

private lemma cmp {c : ℝ} (hc : 0 < c) (s : ℝ) (n : ℕ) :
    s * √n ≤ c * n + s^2/(4*c) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*c*√n - s),
    congrArg (fun x : ℝ => c^2 * x) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]

variable [CostLinear ℝ C] {f : RM W X Y}

lemma decays_general (hf : f.Rapid) (s : Speed)
    {p : X → ℝ} {q : Y → ℝ} (hp : p ≤ X.shape.level s) (hq : 0 ≤ q) :
    EDecays f.table p q := by
  obtain ⟨c,hc,h⟩ := entries hf.decay
  refine ⟨1,(),Format.const .., Format.const .., DecayRate.const _ zero_lt_one, ?_⟩
  apply of_eweight
  refine h.of_le_add (Poly.const _ (((s:ℝ)+1)^2/(4*c) + 1^2/(4*c))) fun e => ?_
  change -c * ((Y.r e.y : ℝ) + X.r e.x) ≤
    0 - 1 * (√|((X.r e.x : ℤ) : ℝ)| + √|((Y.r e.y : ℤ) : ℝ)|)
    - p e.x + q e.y + _
  push_cast
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hi := hp e.x
  rw [RList.level_eq] at hi
  linarith only [hi, show 0 ≤ q e.y from hq e.y,
    cmp hc ((s:ℝ)+1) (X.r e.x), cmp hc 1 (Y.r e.y)]

lemma decays (hf : f.Rapid) : EDecays f.table 0 0 :=
  hf.decays_general 1 (X.level_nonneg _) le_rfl

lemma decays_back (hf : f.Rapid) (s : Speed) :
    EDecays f.table (X.shape.level s) 0 :=
  hf.decays_general s le_rfl le_rfl

lemma decays_levels (hf : f.Rapid) (s t : Speed) :
    EDecays f.table (X.shape.level s) (Y.shape.level t) :=
  hf.decays_general s le_rfl (Y.level_nonneg _)

end RM.Rapid

variable [HasTower C]

namespace RM

/-- Emit between level-zero stages. -/
def EmitsFloor (f : RM W X Y) (g : X.floor W ⟶ Y.floor W) : Prop :=
  Emits f.table 0 0 g.series

lemma EmitsFloor.emits {f : RM W X Y} {g : X.floor W ⟶ Y.floor W}
    (h : f.EmitsFloor g) : Emits f.table 0 0 g.series := h

open Classical in
/-- Operator on level zero if it exists (in particular for rapid matrices). -/
def operator (f : RM W X Y) : X.floor W ⟶ Y.floor W :=
  if h : ∃ g, f.EmitsFloor g then h.choose else 0

/-- Existence of the operator on level zero. -/
def Works (f : RM W X Y) := f.EmitsFloor f.operator

lemma Works.emits {f : RM W X Y} (h : f.Works) : Emits f.table 0 0 f.operator.series := h

lemma EmitsFloor.works {f : RM W X Y} {g : X.floor W ⟶ Y.floor W} (h : f.EmitsFloor g) :
    f.Works := by
  have h' : ∃ g, f.EmitsFloor g := ⟨_,h⟩
  unfold Works operator
  rw [_root_.dite_eq_left h']
  exact h'.choose_spec

lemma EmitsFloor.operator_eq {f : RM W X Y} {g : X.floor W ⟶ Y.floor W}
    (h : f.EmitsFloor g) : f.operator = g :=
  Entire.ext (h.works.emits.unique h.emits)

lemma Works.onFloor {f : RM W X Y} (h : f.Works) :
    f.EmitsFloor f.operator := h

lemma EmitsFloor.zero : (0 : RM W X Y).EmitsFloor 0 := Emits.zero
lemma Works.zero : (0 : RM W X Y).Works := EmitsFloor.zero.works

@[simp] lemma operator_zero : (0 : RM W X Y).operator = 0 := EmitsFloor.zero.operator_eq

section

variable {f g : RM W X Y} {F G : X.floor W ⟶ Y.floor W}

omit [HasTower C] in
lemma table_add : (f + g).table = f.table + g.table := rfl

lemma EmitsFloor.add (hf : f.EmitsFloor F) (hg : g.EmitsFloor G) :
    (f + g).EmitsFloor (F + G) := by
  rw [EmitsFloor, table_add, Entire.add_series]
  exact hf.emits.add hg.emits

lemma Works.add (hf : f.Works) (hg : g.Works) : (f + g).Works :=
  (hf.onFloor.add hg.onFloor).works

lemma Works.operator_add (hf : f.Works) (hg : g.Works) :
    (f + g).operator = f.operator + g.operator :=
  (hf.onFloor.add hg.onFloor).operator_eq

omit [HasTower C] in
lemma table_sub : (f - g).table = f.table - g.table := rfl

lemma EmitsFloor.sub (hf : f.EmitsFloor F) (hg : g.EmitsFloor G) :
    (f - g).EmitsFloor (F - G) := by
  rw [EmitsFloor, table_sub, Entire.sub_series]
  exact hf.emits.sub hg.emits

lemma Works.sub (hf : f.Works) (hg : g.Works) : (f - g).Works :=
  (hf.onFloor.sub hg.onFloor).works

lemma Works.operator_sub (hf : f.Works) (hg : g.Works) :
    (f - g).operator = f.operator - g.operator :=
  (hf.onFloor.sub hg.onFloor).operator_eq

end

variable [CostLinear ℝ C]

omit [HasTower C] in
lemma table_one : (1 : RM W X X).table = Mat.id _ :=
  congrArg (fun F : X.ent W ⟶ X.ent W => F.mat) place_one

lemma EmitsFloor.one : (1 : RM W X X).EmitsFloor (𝟙 _) := by
  rw [EmitsFloor, table_one]
  exact Emits.id

lemma Works.one : (1 : RM W X X).Works := EmitsFloor.one.works

@[simp] lemma operator_one : (1 : RM W X X).operator = 𝟙 _ := EmitsFloor.one.operator_eq

variable [TowerCost C] {f : RM W X Y} {g : RM W Y Z}

omit [HasTower C] [TowerCost C] in
lemma table_mul : (g * f).table = f.table.comp g.table := rfl

lemma EmitsFloor.mul {F : X.floor W ⟶ Y.floor W} {G : Y.floor W ⟶ Z.floor W}
    (hg : g.EmitsFloor G) (hf : f.EmitsFloor F) :
    (g * f).EmitsFloor (F ≫ G) := by
  rw [EmitsFloor, table_mul, Entire.comp_series]
  exact hf.emits.comp hg.emits

lemma Works.mul (hg : g.Works) (hf : f.Works) : (g * f).Works :=
  (hg.onFloor.mul hf.onFloor).works

lemma Works.operator_mul (hg : g.Works) (hf : f.Works) :
    (g * f).operator = f.operator ≫ g.operator :=
  (hg.onFloor.mul hf.onFloor).operator_eq

lemma Rapid.emitsFloor (hf : f.Rapid) : f.EmitsFloor hf.decays.operator := hf.decays.emits

lemma Rapid.operator_eq (hf : f.Rapid) : f.operator = hf.decays.operator :=
  hf.emitsFloor.operator_eq

lemma Rapid.works (hf : f.Rapid) : f.Works := hf.emitsFloor.works

lemma Rapid.emits (hf : f.Rapid) : Emits f.table 0 0 f.operator.series :=
  hf.works.emits

end RM

variable [CostLinear ℝ C] [TowerCost C]
variable {D : Type*} [Category D] [Limits.HasColimitsOfShape Speed D]
  (F : Entire C ⥤ D)

namespace RA
omit [CostLinear ℝ C]
variable {A B E : EntCat C}
  {f : A ⟶ B} {g : B ⟶ E}
  {p : A.seq.ι → ℝ} {q : B.seq.ι → ℝ} {r : E.seq.ι → ℝ}
  {a : stage A ⟶ stage B} {b : stage B ⟶ stage E}

abbrev At (f : A ⟶ B) (p : A.seq.ι → ℝ) (q : B.seq.ι → ℝ)
    (a : stage A ⟶ stage B) :=
  Emits f.mat p q a.series

lemma comp (hf : At f p q a) (hg : At g q r b) : At (f ≫ g) p r (a ≫ b) :=
  hf.comp hg

omit [TowerCost C]

lemma eq {f' : A ⟶ B} {a' : stage A ⟶ stage B}
    (hf : At f p q a) (hf' : At f' p q a') (he : f = f') : a = a' := by
  subst f'
  exact Entire.ext (hf.unique hf')

lemma atActs {s t} (h : Acts f s t a) :
    At f (A.seq.level s) (B.seq.level t) a := h

end RA

namespace RList

def up (X : RList) (W : C) (s : Speed) : X.floor W ⟶ X.floor W :=
  widen (X.ent W) (X.level_nonneg s)

lemma emits_up (X : RList) (W : C) (s : Speed) :
    RA.At (𝟙 (X.ent W)) 0 (X.shape.level s) (X.up W s) :=
  emits_widen _

lemma up_raise (X : RList) (W : C) {s t : Speed} (h : s ≤ t) :
    X.up W s ≫ Depth.raise (X.ent W) h = X.up W t :=
  RA.eq (RA.comp (X.emits_up W s) (RA.atActs (acts_raise _ h)))
    (X.emits_up W t) (Category.id_comp _)

/-- Embed (not necessarily monomorphically) level zero into the growth union. -/
def start (X : RList) (W : C) :
    F.obj (X.floor W) ⟶ (growth F).obj (X.ent W) :=
  F.map (X.up W 1) ≫ growthι F (X.ent W) 1

@[reassoc]
lemma up_start (X : RList) (W : C) (s : Speed) :
    F.map (X.up W s) ≫ growthι F (X.ent W) s = start F X W := by
  rw [start, ← growthι_raise F _ (le_max_left s 1),
    ← growthι_raise F _ (le_max_right s 1)]
  rw [← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp, up_raise, up_raise]

instance start_one_isIso (W : C) : IsIso (start F 1 W) := by
  have he : (1 : RList).up W 1 = 𝟙 _ := by
    refine RA.eq ((1 : RList).emits_up W 1) ?_ rfl
    have : (1 : RList).shape.level 1 = 0 := by ext; simp [level_eq]
    rw [this]
    exact Emits.id
  rw [start, he, F.map_id, Category.id_comp]
  refine isIso_growthι_of_zero F ?_ _
  intro x
  change ((1 : RList).r x : ℤ) = 0
  simp

@[reassoc]
lemma start_naturality {W' : C} {f : X.ent W ⟶ Y.ent W'}
    {a : X.floor W ⟶ Y.floor W'} (ha : RA.At f 0 0 a) :
    start F X W ≫ (growth F).map f = F.map a ≫ start F Y W' := by
  obtain ⟨t,b,hb⟩ := f.exists_acts 1
  rw [← up_start F Y W' t, start, Category.assoc, hb.naturality,
    ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp]
  rw [RA.eq (RA.comp (X.emits_up W 1) (RA.atActs hb))
    (RA.comp ha (Y.emits_up W' t)) (by simp)]

end RList

namespace RM

variable {f : RM W X Y}

@[reassoc]
lemma Works.start_naturality (hf : f.Works) :
    RList.start F X W ≫ (growth F).map f.place =
      F.map f.operator ≫ RList.start F Y W :=
  RList.start_naturality F hf.emits

namespace Rapid

def pull (hf : f.Rapid) (s : Speed) : X.floor W ⟶ Y.floor W :=
  (hf.decays_back s).operator

lemma emits_pull (hf : f.Rapid) (s : Speed) :
    RA.At f.place (X.shape.level s) 0 (hf.pull s) :=
  (hf.decays_back s).emits

lemma pull_raise (hf : f.Rapid) {s t : Speed} (h : s ≤ t) :
    Depth.raise (X.ent W) h ≫ hf.pull t = hf.pull s :=
  RA.eq (RA.comp (RA.atActs (acts_raise _ h)) (hf.emits_pull t))
    (hf.emits_pull s) (Category.id_comp _)

/-- Lift of the induced map on growth unions back to level zero. -/
def back (hf : f.Rapid) : (growth F).obj (X.ent W) ⟶ F.obj (Y.floor W) :=
  growthDesc F _ (fun s => F.map (hf.pull s)) (fun _ => by rw [← F.map_comp, pull_raise])

@[reassoc]
lemma ι_back (hf : f.Rapid) (s : Speed) :
    growthι F (X.ent W) s ≫ hf.back F = F.map (hf.pull s) := by
  rw [back, growthι_desc]

@[reassoc]
lemma start_back (hf : f.Rapid) :
    RList.start F X W ≫ hf.back F = F.map f.operator := by
  rw [RList.start, Category.assoc, ι_back, ← F.map_comp]
  exact congrArg F.map (RA.eq (RA.comp (X.emits_up W 1) (hf.emits_pull 1))
    (show RA.At f.place 0 0 f.operator from hf.emits) (Category.id_comp _))

@[reassoc]
lemma back_start (hf : f.Rapid) :
    hf.back F ≫ RList.start F Y W = (growth F).map f.place := by
  refine growth_ext F fun s => ?_
  rw [ι_back_assoc, RList.start, ← Category.assoc, ← F.map_comp]
  have h : Acts f.place s 1 (hf.pull s ≫ Y.up W 1) := by
    have := RA.comp (hf.emits_pull s) (Y.emits_up W 1)
    rw [Category.comp_id] at this
    exact this
  exact (h.naturality F).symm

@[reassoc]
lemma back_naturality {W' : C} {X' Y' : RList} {g : RM W' X' Y'}
    (hf : f.Rapid) (hg : g.Rapid)
    {u : X.ent W ⟶ X'.ent W'} {v : Y.ent W ⟶ Y'.ent W'}
    {a : Y.floor W ⟶ Y'.floor W'} (ha : RA.At v 0 0 a)
    (h : f.place ≫ v = u ≫ g.place) :
    hf.back F ≫ F.map a = (growth F).map u ≫ hg.back F := by
  refine growth_ext F fun s => ?_
  obtain ⟨t,b,hb⟩ := u.exists_acts s
  rw [ι_back_assoc, hb.naturality_assoc, ι_back, ← F.map_comp, ← F.map_comp]
  exact congrArg F.map (RA.eq (RA.comp (hf.emits_pull s) ha)
    (RA.comp (RA.atActs hb) (hg.emits_pull t)) h)

end Rapid
end RM
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
