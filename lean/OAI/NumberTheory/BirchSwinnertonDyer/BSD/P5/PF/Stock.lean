module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cabinet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Freezing by small cells

On a cell we compare the funded policy to a purely **rectangular**
one (a short path in ordinary boxes), all its cuts now unary poles.
In the rectangular model we can compute the operations in native
gauges. We give a pointwise comparison (in coefficient section
tests) between the product of raw moves on the original mark
and the expression that includes to a top rectangle, subdivides by
cells, uses those rectangular paths, reassembles, and projects back.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P5.PF
open SharedCat P2 P4 Box

structure Bar where
  pad : Cut Pole
  a : Cut Pole
  b : Cut Pole
  r : Cut Pole

def Bar.plan (b : Bar) : Plan :=
  ⟨poleMix b.pad,poleMix b.a,poleMix b.b,poleMix b.r⟩

structure Bar.Scaled (b : Bar) (m : ℝ) : Prop where
  first : apart b.a.val b.b.val
  last : apart b.r.val b.pad.val
  ab : b.a.val.width + b.b.val.width = m + b.pad.val.width
  r : b.r.val.width = m
  pad : b.pad.val.width ≤ m

variable {I : Type} {r : Pole} {D : Box I r} {j : I} {b : Bar}

def Bar.top (b : Bar) (D : Box I r) (j : I) := D.higher j b.pad

namespace Bar

lemma rise (b : Bar) (D : Box I r) (j) : Rise j b.pad D (b.top D j) :=
  .higher ..

abbrev Units (b : Bar) (D : Box I r) (j) := b.Scaled (D j).width

namespace Units
variable (h : b.Units D j)
include h


lemma one :
    Split j (b.top D j) ((b.top D j).lower j b.b) ((b.top D j).lower j b.a) :=
  Rise.split (.lower ..) (.lower ..) h.first (by rw [(b.rise D j).on_axis,Pole.width_add,h.ab])

lemma two :
    Split j (b.top D j) D ((b.top D j).lower j b.r) :=
  Rise.split (b.rise ..) (.lower ..) h.last (by rw [(b.rise D j).on_axis,Pole.width_add,h.r])

variable {A : Type*} [Category A] [Preadditive A] (V : Box I r ⥤ A) [Binary V]

def mid : V.obj D ⟶ V.obj (b.top D j) :=
  inc V h.two.left ≫ h.one.proj V ≫ inc V h.one.left

def op : End (V.obj D) := h.mid V ≫ h.two.proj V

end Units
end Bar


lemma Runs.variant {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C]
    {X : Sh I (Tw I) C} {B : C} {d e : Tw I} {v : Pair I}
    {x z : B ⟶ Alcove X d}
    (eq : e = d + Twist.unary v.j b.pad.val)
    (j : d ≤ e) (y : B ⟶ Alcove X e)
    (p : From (e - (unaryCut v.j b.a).val) (x ≫ up X j - y))
    (q : From (e - (unaryCut v.j b.b).val) y)
    (t : From (e - (unaryCut v.j b.r).val) (y - z ≫ up X j)) :
    Runs v b.plan x z := by
  have ee : e = v.top b.plan d := by
    rw [eq, Pair.top, Bar.plan, v.cut_poleMix]
    rfl
  clear eq
  subst e
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [show v.cut b.plan.a = _ from v.cut_poleMix b.a]; exact p
  · rw [show v.cut b.plan.b = _ from v.cut_poleMix b.b]; exact q
  · rw [show v.cut b.plan.r = _ from v.cut_poleMix b.r]; exact t


variable {C : Context} {J : Type} {v : Panel ℝ J}
variable {b₀ : P3.Raw.Cabin C} {M : ModuleCat.{0} ℤ}



lemma play_bar {F : C.R.Rect} (S : b₀.Screen M)
    (h : b₀.Housed v) (hf : b₀.Seated F) (K : Cut Pole) (x : J)
    (t : b.Units F (v.j x)) :
    S.Plays h hf K x b.plan (t.op C.specs) := by
  suffices Runs (h.panel.pair x) b.plan (S.read hf)
      ((C.R.eval.obj M).map (t.op C.specs) ≫ S.read hf) by
    unfold P3.Raw.Cabin.Screen.Plays P3.Raw.Cabin.Screen.flash
    rw [← Category.assoc]
    exact this.mark _
  have he := hf.rise (h.j x) (b.rise ..)
  apply Runs.variant (b₀.slab_add (h.j x) (b.rise ..)) (b₀.slab_mono t.two.left)
    ((C.R.eval.obj M).map (t.mid C.specs) ≫ S.read he)
  · have p := (S.peer (h.j x) t.one (.lower ..) he).comp
      ((C.R.eval.obj M).map (inc C.specs t.two.left))
    rw [← S.inc hf he t.two.left]
    simpa only [Bar.Units.mid,Functor.map_comp,Preadditive.sub_comp,
      Category.assoc,Category.id_comp,Preadditive.comp_sub] using p
  · rw [Bar.Units.mid,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]
    exact ((S.edge (h.j x) t.one (.lower ..) he).comp _).comp _

  · have p := (S.peer (h.j x) t.two (.lower ..) he).comp
      ((C.R.eval.obj M).map (t.mid C.specs))
    rw [Category.assoc,← S.inc hf he t.two.left]
    simpa only [Bar.Units.op,Functor.map_comp,Preadditive.sub_comp,
      Category.assoc,Category.id_comp,Preadditive.comp_sub] using p


/-- A path formula, starting and ending at D. -/
structure Stock (v : Panel ℝ J) (D : Box ℝ r) where
  mark : Cut Pole
  fee : Cut Pole
  ceiling : Box ℝ r
  slice : Slice v.i mark fee D ceiling
  mesh : Mesh (ceiling v.i).width
  bar : mesh.α → J → Bar
  units : ∀ u x, (bar u x).Units D (v.j x)

namespace Stock

variable {D : Box ℝ r} (T : Stock v D)

abbrev region (u : T.mesh.α) := T.mesh.area T.ceiling v.i u

lemma region_slice (u : T.mesh.α) :
    Slice v.i (T.mesh.cell u) (T.mesh.rest u) (T.region u) T.ceiling :=
  T.mesh.slice rfl u

lemma sized (u : T.mesh.α) (x) : (T.bar u x).Units (T.region u) (v.j x) := by
  unfold Bar.Units
  rw [(T.region_slice u).toRise.off' _ (v.ne x), T.slice.off _ (v.ne x)]
  exact T.units u x

variable {A : Type*} [Category A] [Preadditive A] (V : Box ℝ r ⥤ A) [Binary V]

def leaf (u : T.mesh.α) (x : J) : End (V.obj (T.region u)) :=
  (T.sized u x).op V

variable [Fintype J]

def round (u : T.mesh.α) :=
  nprod Finset.univ (T.leaf V u)


def batch : End (V.obj T.ceiling) :=
  ∑ u, (T.region_slice u).split.proj V ≫ T.round V u ≫
    inc V (T.region_slice u).toRise.le

def path : End (V.obj D) :=
  inc V T.slice.toRise.le ≫ T.batch V ≫ T.slice.split.proj V

lemma sim {D : C.R.Rect} (T : Stock v D) : C.Sim (T.path C.specs) (T.path C.native) :=
  .comp (.inc ..) (.comp (.sum _ (fun _ =>
    .comp (.proj ..) (.comp (.nprod _ (fun _ =>
      .comp (.comp (.inc ..) (.comp (.proj ..) (.inc ..))) (.proj ..))) (.inc ..))))
    (.proj ..))

/-- Geometric correctness of a stock for plans s. -/
structure Truth (s : J → Plan) (g : J → Bill) (η : ℝ) : Prop where
  bill : T.fee = total g
  fund (x) : Funded (s x) (g x) (D (v.j x)).width
  mark_fresh (x) : (g x).Fresh T.mark
  near (u x) : Plan.Near (T.mesh.cell u) (s x) (T.bar u x).plan η
  fresh (u x) : (g x).Fresh (T.mesh.cell u)


open scoped ENNReal

private lemma glue {L : Type*} [Category* L] [Abelian L] [LengthInf L]
    (P : A ⥤ L) [P.Additive] (p : End (V.obj D))
    (z : P.obj (V.obj D) ⟶ P.obj (V.obj T.ceiling))
    {m : ℝ≥0∞} {l : T.mesh.α → ℝ≥0∞}
    (mark : erk (z ≫ P.map (T.slice.split.proj V) - P.map p) ≤ m)
    (cell : ∀ u, erk (z ≫ P.map ((T.region_slice u).split.proj V) -
      P.map (inc V T.slice.toRise.le ≫ (T.region_slice u).split.proj V ≫ T.round V u)) ≤ l u) :
    erk (P.map (p - T.path V)) ≤ m + ∑ u, l u := by
  let d := inc V T.slice.toRise.le
  let i u := inc V (T.region_slice u).toRise.le
  let q u := (T.region_slice u).split.proj V
  let y := z - P.map (d ≫ T.batch V)
  have sum : (∑ u, q u ≫ i u) = 𝟙 _ := T.mesh.recovery rfl V
  have g :
      ∑ u, (z ≫ P.map (q u) - P.map (d ≫ q u ≫ T.round V u)) ≫ P.map (i u) = y := by
    simp only [Preadditive.sub_comp,Category.assoc,← P.map_comp,Finset.sum_sub_distrib,
      ← Preadditive.comp_sum, ← P.map_sum,sum,P.map_id,Category.comp_id]
    rfl

  have k : erk y ≤ ∑ u, l u := by
    rw [← g]
    exact (erk_sum_le ..).trans <| Finset.sum_le_sum fun u _ =>
      (erk_comp_le_left ..).trans (cell u)
  let a := P.map (T.slice.split.proj V)
  have e : P.map (p - T.path V) = y ≫ a - (z ≫ a - P.map p) := by
    refine P.map_sub.trans ?_
    simp only [path,a,y,d,Preadditive.sub_comp,← P.map_comp, Category.assoc]; abel
  rw [e,add_comm]
  exact (erk_sub_le ..).trans (add_le_add ((erk_comp_le_left ..).trans k) mark)
end Stock

namespace Stock
variable [Fintype J]
variable {D : C.R.Rect}

def loss (C : Context) {D : C.R.Rect} (T : Stock v D) (η : ℝ) :=
  PF.scale C D J * ((T.ceiling v.i).width * η)

lemma loss_nn (T : Stock v D) {η} (e : 0 ≤ η) : 0 ≤ T.loss C η := by
  have hd := T.slice.split.unary.nonneg_left
  have he := hd.trans (mass.monotone' (T.slice.toRise.le v.i))
  exact mul_nonneg (PF.scale_nn ..) (mul_nonneg he e)


variable {η : ℝ} {T : Stock v D} {s : J → Plan} {g : J → Bill}

theorem Truth.test [Finite M] (S : b₀.Screen M)
    (e : 0 ≤ η)
    (ok : T.Truth s g η)
    (h : b₀.Housed v) (hd : b₀.Seated D)
    (q : J → End (C.specs.obj D))
    (move : ∀ x, S.Plays h hd T.mark x (s x) (q x)) :
    erk ((C.R.eval.obj M).map (nprod Finset.univ q - T.path C.specs))
    ≤ ENNReal.ofReal (Real.log (Nat.card M) * T.loss C η) := by
  obtain ⟨z,H⟩ := S.shows h hd ok.fund (E := T.ceiling) (ok.bill ▸ T.slice.toRise)
  let l (u : T.mesh.α) :=
    Real.log (Nat.card M) * (PF.scale C D J * ((T.mesh.cell u).val.width * η))
  have log := P3.Raw.Cabin.logNN M
  have l0 (u) : 0 ≤ l u :=
    mul_nonneg log (mul_nonneg (PF.scale_nn ..)
      (mul_nonneg (map_nonneg mass (T.mesh.cell u).property) e))
  have cost : Real.log (Nat.card M) * T.loss C η = ∑ u, l u := by
    simp only [loss,l,← Finset.mul_sum,← Finset.sum_mul,T.mesh.widths]
  rw [cost, ENNReal.ofReal_sum_of_nonneg (fun u _ => l0 u), ← zero_add (∑ _ : T.mesh.α, _)]
  apply T.glue _ _ _ z
  · have n x : Plan.Near T.mark (s x) (s x) 0 := ⟨.refl ..,.refl ..,.refl ..,.refl ..⟩
    simpa only [T.slice.split.left_proj_assoc C.specs,mul_zero,ENNReal.ofReal_zero]
      using H T.slice hd q ok.mark_fresh n move
  · intro u
    have hr := (hd.rise h.i T.slice.toRise).split h.i (T.region_slice u).split
    exact H (T.region_slice u) hr (T.leaf C.specs u) (ok.fresh u) (ok.near u)
      (fun x => play_bar S h hr _ x (T.sized u x))

end Stock

/-- Correctness test for the starting raw operations. -/
def Scene (v : Panel ℝ J) {D : C.R.Rect} (K : Cut Pole) (t : J → Plan)
    (q : J → End (C.specs.obj D)) : Prop :=
  ∃ (b : P3.Raw.Cabin C) (h : b.Housed v) (hd : b.Seated D),
    ∀ (M : ModuleCat.{0} ℤ) [Finite M],
      ∃ (S : b.Screen M), ∀ x, S.Plays h hd K x (t x) (q x)

open Filter in
private lemma of_tests (R : Realization) {X Y : Log.Raw R.A}
    (f : X ⟶ Y) {b : ℝ} (nn : 0 ≤ b)
    (h : ∀ (M : ModuleCat.{0} ℤ) [Finite M],
      erk ((R.eval.obj M).map f) ≤ ENNReal.ofReal (Real.log (Nat.card M) * b)) :
    R.rankA.raw f ≤ b := by
  obtain ⟨A,r⟩ := R.erk_eval_lower f
  by_contra! t
  obtain ⟨m,hm,lt⟩ := ((eventually_gt_atTop 1).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (A / (R.rankA.raw f - b))))).exists
  have : NeZero m := ⟨by omega⟩
  have k := (r m hm).trans (h _)
  rw [show Nat.card (P3.CoeffMod.cyc m) = m from Nat.card_zmod m,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.log_nonneg (by exact_mod_cast hm.le)) nn)] at k
  have : A < Real.log m * (R.rankA.raw f - b) := (div_lt_iff₀ (sub_pos.mpr t)).mp lt
  linarith


theorem Scene.compare [Fintype J] {D : C.R.Rect} {T : Stock v D} {η : ℝ}
    {s : J → Plan} {g : J → Bill} {q : J → End (C.specs.obj D)}
    (scene : Scene v T.mark s q)
    (e : 0 ≤ η)
    (ok : T.Truth s g η) :
    C.R.rankA.raw (nprod Finset.univ q - T.path C.specs) ≤ T.loss C η := by
  apply of_tests _ _ (T.loss_nn e)
  intro M _
  obtain ⟨_,h,hd,k⟩ := scene
  obtain ⟨S,w⟩ := k M
  exact ok.test S e h hd q w
end BSD.P5.PF

end OAI.NumberTheory.BirchSwinnertonDyer
