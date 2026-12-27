module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AtlanticObj

/-!
# Global rank points (meromorphic)

This file: define the total-rank completion across places, a
simultaneous closure of the global section columns. Only the
*per-object* construction is needed (no universe change over the
category).
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Atlantic

open Depth Depth.RCat Filter Topology
open Wide Laurent

variable {V : Type} {o : V} {h : V → ℝ}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {P : Pack C} [T.Packs P]
variable {A B D : Atlantic o h T P} {a b : Pole V} {R S U : C}

local notation "J" => RCat.core T Regime.L

variable (A) in
lemma split_column {b : Pole V} (v : V) (hb : A.wide.High b) :
    IsSplitMono (A.expand v hb) := by
  let d := lowerTo A.wide.floor b v
  obtain ⟨k,hk⟩ := exists_int_le (-b v)
  obtain ⟨l,hl⟩ := exists_int_ge (-d v)
  let D := A.frame.detect (lowerTo_deg ..) hb (lowerTo_bump _ b v)
  let S := (A.frame.band v).suffix hk (-d v)
  refine ⟨⟨⟨A.bandProj v k l ≫ (RCat.core T .L).map
    ((A.band v).tr le_rfl hl ≫ S.retraction ≫ D.retraction),?_⟩⟩⟩
  rw [← Category.assoc, A.expand_bandProj _ _ hk, ← Functor.map_comp,A.wide.read_tr_assoc,
    ← A.wide.read_tr v hb le_rfl hk (le_refl (-d v)),
    Category.assoc,S.id_assoc,D.id,CategoryTheory.Functor.map_id]

variable (A) in
@[reassoc]
lemma inc_expand (v : V) (ha : A.wide.High a) (h : a ≤ b) :
    (J).map (A.wide.inc ha h) ≫ A.expand v (ha.mono h) = A.expand v ha :=
  byLiteral (A.coords.inc_expand v ha h)

namespace G

open RankCat

private abbrev Streams (A : Atlantic o h T P) (R : C) :=
  ∀ v : V, Point R (A.LA v)

private def seed (ha : A.wide.High a) :
    (R ⟶ A.wide.E a) →+ Streams A R where
  toFun x v := Point.of ((J).map x ≫ A.expand v ha)
  map_zero' := funext fun _ => by rw [Functor.map_zero, Limits.zero_comp, map_zero]; rfl
  map_add' _ _ := funext fun _ => by rw [Functor.map_add, Preadditive.add_comp, map_add]; rfl

private lemma seed_apply (ha : A.wide.High a) (x : R ⟶ A.wide.E a) (v : V) :
    seed ha x v = Point.of ((J).map x ≫ A.expand v ha) := rfl

private lemma seed_total (ha : A.wide.High a) (x : R ⟶ A.wide.E a) (v : V) :
    (seed ha x v).total = rk x := by
  have := A.split_column v ha
  rw [seed_apply, ← Point.post_of, Point.total_post_split, Point.total_of_core]

private lemma seed_inc (ha : A.wide.High a) (h : a ≤ b) (x : R ⟶ A.wide.E a) :
    seed (ha.mono h) (x ≫ A.wide.inc ha h) = seed ha x :=
  funext fun v => by
    rw [seed_apply, seed_apply, Functor.map_comp, Category.assoc, A.inc_expand]

private def Joint (x : Streams A R) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ (a : Pole V) (ha : A.wide.High a) (y : R ⟶ A.wide.E a),
    ∀ v, (x v - seed ha y v).total < ε

private lemma seeded (ha : A.wide.High a) (x : R ⟶ A.wide.E a) :
    Joint (seed ha x) :=
  fun _ h => ⟨_,ha,x, fun _ => by simpa using h⟩

private def group (A : Atlantic o h T P) (R : C) : AddSubgroup (Streams A R) where
  carrier := {x | Joint x}
  zero_mem' := by
    let : Nonempty V := ⟨o⟩
    obtain ⟨_,ha,_⟩ := A.wide.exists_high_ge 0
    exact (map_zero (seed (R:=R) ha)) ▸ seeded ha 0
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨a,ha,y,e⟩ := hx hε
    exact ⟨a,ha,-y,fun v => by
      rw [map_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (x v), Point.total_neg]
      exact e _⟩
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨a,ha,f,e⟩ := hx (half_pos hε)
    obtain ⟨b,hb,g,d⟩ := hy (half_pos hε)
    refine ⟨a ⊔ b,ha.mono le_sup_left,
      f ≫ A.wide.inc ha le_sup_left + g ≫ A.wide.inc hb le_sup_right,fun v => ?_⟩
    rw [map_add, seed_inc,seed_inc, Pi.add_apply, Pi.add_apply,
      add_sub_add_comm, ← add_halves ε]
    exact (Point.total_add ..).trans_lt (add_lt_add (e _) (d _))

private lemma same {x : Streams A R} (hx : Joint x) (v w : V) :
    (x v).total = (x w).total := by
  suffices ∀ v w, (x v).total ≤ (x w).total by
    exact (this v w).antisymm (this w v)
  intro p q
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha,y,e⟩ := hx (half_pos hε)
  have a := Point.total_add (x p - seed ha y p) (seed ha y p)
  have b := Point.total_add (-(x q - seed ha y q)) (x q)
  rw [sub_add_cancel,seed_total] at a
  rw [Point.total_neg, neg_sub, sub_add_cancel,seed_total] at b
  linarith [e p, e q]

end G

/-- Total-rank completion of global section columns. -/
def G (A : Atlantic o h T P) (R : C) : Type _ := G.group A R

namespace G

private def mass (x : group A R) := (x.val o).total

private lemma mass_sep (x : group A R) (h : mass x = 0) : x = 0 :=
  Subtype.ext (funext fun v => Point.total_eq_zero _ |>.mp ((same x.property v o).trans h))

private lemma mass_add (x y : group A R) : mass (x+y) ≤ mass x + mass y :=
  Point.total_add ..

private lemma mass_comm (x y : group A R) : mass (x-y) = mass (y-x) := by
  rw [← neg_sub y x]
  exact Point.total_neg ..

private abbrev inst : NormedAddCommGroup (group A R) where
  norm := mass
  dist x y := mass (x - y)
  dist_self x := by rw [sub_self]; exact Point.total_zero
  dist_comm := mass_comm
  dist_triangle x y z := by simpa using mass_add (x-y) (y-z)
  eq_of_dist_eq_zero h := sub_eq_zero.mp (mass_sep _ h)
  dist_eq x y := by rw [add_comm, ← sub_eq_add_neg, mass_comm]

@[no_expose] instance : NormedAddCommGroup (A.G R) := inst

set_option backward.isDefEq.respectTransparency false

/-- Expansion at a place. -/
def localAt (v : V) : A.G R →+ Point R (A.LA v) where
  toFun x := x.val v
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma total_localAt (v : V) (x : A.G R) : (localAt v x).total = ‖x‖ :=
  same x.property v o

lemma lip_localAt (v : V) : LipschitzWith 1 (localAt (A:=A) (R:=R) v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm_sub, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm_sub, ← total_localAt v]
  exact Point.norm_le _

@[fun_prop] lemma continuous_localAt (v : V) :
    Continuous (localAt (A:=A) (R:=R) v) :=
  (lip_localAt v).continuous

lemma localAt_injective (v : V) : Function.Injective (localAt (A:=A) (R:=R) v) := by
  intro x y e
  rw [← sub_eq_zero, ← norm_eq_zero, ← total_localAt v, map_sub, e,sub_self]
  exact Point.total_zero

open RankCat

variable (A) in
/-- From sections. -/
def plant (ha : A.wide.High a) : (R ⟶ A.wide.E a) →+ A.G R where
  toFun x := ⟨_,seeded ha x⟩
  map_zero' := Subtype.ext (map_zero (seed ha))
  map_add' _ _ := Subtype.ext (map_add (seed ha) ..)

lemma localAt_plant (v : V) (ha : A.wide.High a) (x : R ⟶ A.wide.E a) :
    localAt v (plant A ha x) = Point.of ((J).map x ≫ A.expand v ha) := by
  exact seed_apply ..

@[simp] lemma norm_plant (ha : A.wide.High a) (x : R ⟶ A.wide.E a) :
    ‖plant A ha x‖ = rk x :=
  seed_total _ _ o

lemma plant_injective (ha : A.wide.High a) :
    Function.Injective (plant (R:=R) A ha) := by
  intro f g e
  rw [← sub_eq_zero, ← rk_eq_zero, ← norm_plant ha, map_sub, e,sub_self,norm_zero]

lemma plant_inc (ha : A.wide.High a) (h : a ≤ b) (x : R ⟶ A.wide.E a) :
    plant A (ha.mono h) (x ≫ A.wide.inc ha h) = plant A ha x :=
  Subtype.ext (seed_inc ..)

lemma approx (x : A.G R) {ε : ℝ} (h : 0 < ε) :
    ∃ (a : Pole V) (ha : A.wide.High a) (f : R ⟶ A.wide.E a),
      ‖x - plant A ha f‖ < ε := by
  obtain ⟨a,ha,y,e⟩ := x.property h
  exact ⟨a,ha,y,e o⟩

@[elab_as_elim] lemma induction {p : A.G R → Prop} (x : A.G R)
    (c : IsClosed {x | p x}) (h : ∀ {a : Pole V} ha (f : R ⟶ A.wide.E a), p (plant A ha f)) :
    p x := by
  refine c.closure_subset (Metric.mem_closure_iff.mpr fun ε e => ?_)
  obtain ⟨a,ha,y,e⟩ := approx x e
  exact ⟨_, h ha y, by simpa [dist_eq_norm_sub]⟩

lemma exists_global (x : ∀ v, Point R (A.LA v))
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, ∀ v, (x v - localAt v y).total ≤ ε) :
    ∃ y, ∀ v, localAt v y = x v := by
  refine ⟨⟨x,?_⟩, fun _ => rfl⟩
  intro ε e
  obtain ⟨y,b⟩ := h _ (half_pos e)
  obtain ⟨a,ha,f,d⟩ := approx y (half_pos e)
  refine ⟨a,ha,f,fun v => ?_⟩
  rw [← sub_add_sub_cancel _ (localAt v y), ← add_halves ε]
  rw [← total_localAt v, map_sub] at d
  exact (Point.total_add ..).trans_lt (add_lt_add_of_le_of_lt (b v) d)

instance : CompleteSpace (A.G R) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f c
  have g (v : V) := ((lip_localAt v).uniformContinuous.comp_cauchySeq c).tendsto_limUnder
  let x v := limUnder atTop (localAt v ∘ f)
  have u (ε : ℝ) (e : 0 < ε) :
      ∀ᶠ n in atTop, ∀ v, (x v - localAt v (f n)).total ≤ ε := by
    obtain ⟨n,b⟩ := Metric.cauchySeq_iff.mp c ε e
    filter_upwards [eventually_ge_atTop n] with m hm v
    refine (Point.isClosed_total_le ε).mem_of_tendsto ((g v).sub_const _) ?_
    filter_upwards [eventually_ge_atTop n] with i hi
    have w := (b i hi m hm).le
    rw [dist_eq_norm_sub, ← total_localAt v,map_sub] at w
    exact w

  obtain ⟨y,b⟩ := exists_global x (fun ε e => by
    obtain ⟨n,b⟩ := (u ε e).exists; exact ⟨_,b⟩)
  refine ⟨y, Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  filter_upwards [u _ (half_pos e)] with n hn
  rw [dist_comm,dist_eq_norm_sub,← total_localAt o,map_sub,b]
  exact (hn _).trans_lt (half_lt_self e)

/-- Precomposition in the source. -/
def pre (f : S ⟶ R) : A.G R →+ A.G S where
  toFun x := ⟨fun v => Point.pre f (localAt v x), by
    intro ε e
    obtain ⟨a,ha,g,w⟩ := approx x e
    refine ⟨a,ha,f ≫ g, fun v => ?_⟩
    rw [seed_apply,Functor.map_comp,Category.assoc, ← Point.pre_of, ← map_sub]
    rw [← total_localAt v,map_sub,localAt_plant] at w
    exact (Point.total_pre ..).trans_lt w⟩
  map_zero' := Subtype.ext (funext fun v =>
    show Point.pre f (localAt v 0) = 0 by simp)
  map_add' x y := Subtype.ext (funext fun v =>
    show Point.pre f (localAt v (x+y)) =
      Point.pre f (localAt v x) + Point.pre f (localAt v y) by rw [map_add,map_add])

variable (x : A.G R)

lemma localAt_pre (v : V) (f : S ⟶ R) :
    localAt v (pre f x) = Point.pre f (localAt v x) := by rfl

lemma pre_plant (ha : A.wide.High a) (f : S ⟶ R) (g : R ⟶ A.wide.E a) :
    pre f (plant A ha g) = plant A ha (f ≫ g) :=
  localAt_injective o (by rw [localAt_pre,localAt_plant,localAt_plant,
    Point.pre_of,Functor.map_comp,Category.assoc])

lemma norm_pre (f : S ⟶ R) : ‖pre f x‖ ≤ ‖x‖ := by
  rw [← total_localAt o, localAt_pre, ← total_localAt o]
  exact Point.total_pre ..

lemma norm_pre_rk (f : S ⟶ R) : ‖pre f x‖ ≤ rk f := by
  rw [← total_localAt o, localAt_pre]
  exact Point.total_pre_rk ..

lemma lip_pre (f : S ⟶ R) : LipschitzWith 1 (pre (A:=A) f) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by
    rw [dist_eq_norm_sub, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm_sub]
    exact norm_pre ..

@[fun_prop] lemma continuous_pre (f : S ⟶ R) : Continuous (pre (A:=A) f) :=
  (lip_pre f).continuous

@[simp] lemma pre_id : pre (𝟙 R) x = x :=
  localAt_injective o (by rw [localAt_pre, Point.pre_id])

lemma pre_comp (f : U ⟶ S) (g : S ⟶ R) :
    pre (f ≫ g) x = pre f (pre g x) :=
  localAt_injective o (by rw [localAt_pre,localAt_pre,localAt_pre,Point.pre_comp])

@[simp] lemma pre_zero : pre (0 : S ⟶ R) x = 0 :=
  localAt_injective o (by rw [localAt_pre, Point.pre_zero,map_zero])

lemma pre_add (f g : S ⟶ R) :
    pre (f+g) x = pre f x + pre g x :=
  localAt_injective o (by rw [map_add,localAt_pre,localAt_pre,localAt_pre,Point.pre_add])

lemma pre_sub (f g : S ⟶ R) :
    pre (f-g) x = pre f x - pre g x :=
  localAt_injective o (by rw [map_sub,localAt_pre,localAt_pre,localAt_pre,Point.pre_sub])

end G
end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
