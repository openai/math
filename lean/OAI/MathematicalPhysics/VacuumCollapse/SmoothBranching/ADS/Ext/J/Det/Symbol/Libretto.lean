module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol.Act
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.LongTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMACombat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core

/-!
# The prediction by plane interactions

Algebra for the WKB evaluation in a regular region. Each choice of
branches fixes a set of plane waves; tree currents predict the density,
and in particular use of a light-gauge solution at the minority labels
gives the trial metric for the leading expansion.

We also need the response to unary insertion factors. With a marker
variable (the `none` variable), each metric coefficient of the
prediction is augmented by attaching the marker with multiplier the
sum of single-leg responses. We prove this property by derivations in
squarefree series: it survives computation of both the density and the
action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Code

variable {ι : Type}

/-- Finset labels (used by Tree) from squarefree codes. -/
abbrev Bundle (ι : Type) := Finset (Option ι)

section

variable [Fintype ι]

def bundle (I : Code ι) : Bundle ι :=
  Finset.univ.filter fun a => I a ≠ 0

theorem pack {I : Code ι} (hI : I ≤ bout) : MI.mark (bundle I) = I := by
  classical
  funext a
  simp only [MI.mark_apply, bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : I a ≤ 1 := (hI a).trans_eq (bout_apply _)
  split <;> omega

theorem mem_bundle {I : Code ι} {a} : a ∈ bundle I ↔ I a ≠ 0 := by simp [bundle]

@[simp] theorem bundle_markMI (B : Bundle ι) : bundle (MI.mark B) = B := by
  classical
  ext a; simp [mem_bundle,MI.mark_apply]

@[simp] theorem bundle_zero : bundle (0 : Code ι) = ∅ := by ext; simp [mem_bundle]

theorem bundle_inj {I J : Code ι} (hI : I ≤ bout) (hJ : J ≤ bout) :
    bundle I = bundle J ↔ I = J := by
  rw [← MI.mark_inj, pack hI, pack hJ]

theorem bundle_mono {I J : Code ι} (h : I ≤ J) : bundle I ⊆ bundle J :=
  fun a ha => mem_bundle.mpr (Nat.ne_of_gt ((Nat.pos_of_ne_zero (mem_bundle.mp ha)).trans_le (h a)))

theorem bundle_code (s : Finset ι) : bundle (code s) = s.map Function.Embedding.some := by
  classical
  ext a; rw [mem_bundle]
  cases a with
  | none => simp [code_none]
  | some i => simp [code_some]

theorem bundle_war :
    bundle (war : Code ι) = Finset.univ.map Function.Embedding.some := by
  rw [← code_univ, bundle_code]

theorem none_notMem {I : Code ι} (h : I ≤ war) : none ∉ bundle I :=
  fun e => mem_bundle.mp e (none_eq_zero h)

@[simp] theorem leaves_zero : leaves (0 : Code ι) = ∅ := code_empty ▸ leaves_code ∅

@[simp] theorem leaves_add_mark (I : Code ι) : leaves (I + mark) = I.leaves := by
  classical
  ext; simp [mem_leaves,leg,mark,MI.basis_apply]

@[simp] theorem leaves_mark : leaves (mark : Code ι) = ∅ := by
  rw [← zero_add mark, leaves_add_mark, leaves_zero]

@[simp] theorem erase_bundle (I : Code ι) : Finset.eraseNone (bundle I) = I.leaves := by
  ext; simp [mem_bundle, mem_leaves, leg, Nat.pos_iff_ne_zero]

theorem sum_bundle {A : Type} [AddCommMonoid A] {v : Option ι → A} (hv : v none = 0)
    (I : Code ι) :
    ∑ i ∈ bundle I, v i = ∑ i ∈ I.leaves, v (some i) := by
  classical
  have m i : i ∈ I.leaves ↔ some i ∈ bundle I := by simp [mem_bundle, mem_leaves, leg, Nat.pos_iff_ne_zero]
  symm
  refine (Finset.sum_map I.leaves Function.Embedding.some v).symm.trans ?_
  refine Finset.sum_subset ?_ ?_
  · simp only [Finset.subset_iff, Finset.mem_map]
    rintro _ ⟨i,h,rfl⟩; exact (m i).mp h
  · rintro (_|i) h hn
    · exact hv
    · exact (hn (Finset.mem_map.mpr ⟨i,(m i).mpr h,rfl⟩)).elim

theorem bundle_append [DecidableEq ι] (I : Code ι) :
    bundle (I+mark) = insert none (bundle I) := by
  ext a; cases a <;> simp [mem_bundle, mark, MI.basis_apply]

omit [Fintype ι] in
theorem append_le {I : Code ι} (h : I ≤ war) : I+mark ≤ bout := add_le_add_left h _

theorem leaves_add [DecidableEq ι] (I J : Code ι) :
    leaves (I+J) = I.leaves ∪ J.leaves := by
  ext; simp [mem_leaves, leg]

theorem leaves_disjoint {I J : Code ι} (h : I+J ≤ bout) :
    Disjoint I.leaves J.leaves := by
  simp only [Finset.disjoint_left, mem_leaves, leg, MI.basis_le_iff]
  intro i
  have e := (h (some i)).trans_eq (bout_apply _)
  rw [Pi.add_apply] at e
  intro hi hj
  exact (by decide : ¬ 1+1 ≤ (1 : ℕ)) ((Nat.add_le_add hi hj).trans e)

end

variable [Zoom]

section
open Series
variable [Fintype ι]

/-- The marked coefficient is the unmarked one times an additive weight. -/
def Stamped (w : Option ι → KC) (f : Series (Option ι) KC) : Prop :=
  Agree (Set.Iic war) (lower none f) (weightD w f)

namespace Stamped

variable {w : Option ι → KC} {f g : Series (Option ι) KC}

theorem iff :
    Stamped w f ↔ ∀ I ≤ war, f (I+mark) = MI.weight w I * f I := by
  simp only [Stamped, Agree, Set.mem_Iic, lower_apply, weightD_apply]
  constructor
  · exact fun h I hi => by
      simpa only [none_eq_zero hi, zero_add, one_smul] using h hi
  · intro h I hi
    rw [none_eq_zero hi, zero_add, one_smul]
    exact h I hi

theorem add (hf : Stamped w f) (hg : Stamped w g) : Stamped w (f+g) := by
  unfold Stamped
  rw [lower_add, map_add]
  exact Agree.add hf hg

theorem neg (hf : Stamped w f) : Stamped w (-f) := by
  rw [iff] at *
  intro I hi; rw [neg_apply, hf _ hi, neg_apply, mul_neg]

theorem sub (hf : Stamped w f) (hg : Stamped w g) : Stamped w (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem mul (hf : Stamped w f) (hg : Stamped w g) : Stamped w (f*g) := by
  have down : MI.Down (Set.Iic (war : Code ι)) := ⟨fun _ => Nat.zero_le _, fun h l => l.trans h⟩
  unfold Stamped
  rw [lower_mul, add_comm, mul_comm _ g, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact Agree.add (.mul down (.refl _) hg) (.mul down (.refl _) hf)

theorem const (c : KC) : Stamped w (C c) := by
  unfold Stamped
  rw [lower_C]; intro I hi; rw [Series.zero_apply, weightD_apply]
  by_cases hz : I = 0
  · simp [hz]
  · rw [C_ne _ hz, mul_zero]

theorem zero : Stamped w 0 := by simpa only [map_zero] using const (w := w) 0
theorem one : Stamped w 1 := by simpa only [map_one] using const (w := w) 1
theorem half : Stamped w EE.half := const EE.half

theorem limit {F : ℕ → Series (Option ι) KC} (hs : ∀ n, Stamped w (F n))
    (settle : Settles F) : Stamped w (diagonal F) := by
  rw [iff]; intro I hi
  let k := max I.size (I+mark).size
  rw [← settle.agree k (show I.size ≤ k from le_max_left ..),
    ← settle.agree k (show (I+mark).size ≤ k from le_max_right ..)]
  exact iff.mp (hs k) I hi

theorem invert (hf : Stamped w f) (hz : f 0 = 0) : Stamped w (inv1 f) := by
  refine limit ?_ (inv1It_settles hz)
  intro n; induction n with
  | zero => rw [inv1It_zero]; exact .one
  | succ n ih => rw [inv1It_succ]; exact .sub .one (hf.mul ih)

theorem root (hf : Stamped w f) (hz : f 0 = 0) :
    Stamped w (sqrt1 EE.half f) := by
  refine add one (limit ?_ (sqrt1Tail_settles _ hz))
  intro n; induction n with
  | zero => rw [sqrt1Tail_zero]; exact .zero
  | succ n ih => rw [sqrt1Tail_succ]; exact half.mul (hf.sub (ih.mul ih))

theorem der (hf : Stamped w f) {p : Option ι → Tree.V KC} (hp : p none = 0) (j) :
    Stamped w (Tree.planeD p j f) := by
  change Stamped w (weightD (fun i => p i j) f)
  rw [iff]; intro I hi
  rw [weightD_apply, weightD_apply, iff.mp hf _ hi,
    MI.weight_add, MI.weight_basis, hp, Pi.zero_apply, add_zero, mul_left_comm]

/-- Relation for the algebra of stamps (second series dummy). -/
def rel (w : Option ι → KC) : EE.Rel (Series (Option ι) KC) (Series (Option ι) KC) where
  r _ f _ := Stamped w f
  mono h _ := h
  add := add
  mul := mul
  neg := neg
  zero := zero
  one := one
  half := half

end Stamped
end

/-! ### The score for one branch (pointwise) -/

structure Libretto (ι : Type) where
  p : Option ι → Tree.V KC
  Y : Bundle ι → KM
  vol : KC

namespace Libretto

variable [Fintype ι] (L : Libretto ι)

def cell (I : Code ι) : KM := L.Y (bundle I)
def mom (I : Code ι) := Tree.mom L.p (bundle I)

def current (I : Code ι) : KM :=
  L.vol • Tree.current L.p L.Y (bundle I)

def action (I : Code ι) : KC :=
  L.vol * Tree.action L.p L.Y (bundle I)

/-- Metric and plane jets for invoking polynomiality. -/
def manuscript : Invoice.File (Option ι) KC
  | .metric (.v i j) => Tree.series L.Y i j
  | .metric (.d a i j) => Tree.planeD L.p a (Tree.series L.Y i j)
  | .metric (.dd a b i j) => Tree.planeD L.p a (Tree.planeD L.p b (Tree.series L.Y i j))
  | .di => Tree.di L.Y
  | .vol => Series.C L.vol
  | _ => 0

variable {I : Code ι}

theorem value (hI : I ≤ bout) (i j) : Tree.series L.Y i j I = L.cell I i j := by
  change Series.squarefree L.Y I i j = L.cell I i j
  rw [← pack hI, cell, Series.squarefree_mark, bundle_markMI]

theorem der (hI : I ≤ bout) (f : Series (Option ι) KC) (j) :
    Tree.planeD L.p j f I = L.mom I j * f I := by
  simpa only [mom, pack hI] using Tree.planeD_apply L.p j f (bundle I)

theorem series_det : (Tree.series L.Y).det 0 = (L.cell 0).det := by
  rw [Series.det_zero]
  exact congrArg Matrix.det (Matrix.ext (L.value (fun _ => Nat.zero_le _)))

theorem ready (h : EE.IsMetric (L.cell 0)) : L.manuscript.Ready := by
  change Tree.di L.Y 0 * (Tree.series L.Y).det 0 = 1
  rw [Tree.di, Series.C_zero, L.series_det]
  have : L.cell 0 = L.Y ∅ := by rw [cell, bundle_zero]
  rw [← this, inv_mul_cancel₀ h.isUnit_det.ne_zero]

theorem mu (h : EE.IsMetric (L.cell 0)) :
    L.manuscript.mu = Series.C L.vol * Tree.vol L.Y := by
  rw [(L.ready h).mu_eq, Tree.vol, Series.volM, Series.volM, one_mul]
  rfl

theorem mv : L.manuscript.g.v = Tree.series L.Y := rfl
theorem md : L.manuscript.g.d = (Tree.planeD L.p).dm (Tree.series L.Y) := rfl
theorem mdd : L.manuscript.g.dd = (Tree.planeD L.p).ddm (Tree.series L.Y) := rfl
theorem mlam : L.manuscript .lam = 0 := rfl
theorem mdi : L.manuscript .di = Tree.di L.Y := rfl

theorem lagr (h : EE.IsMetric (L.cell 0)) (hI : I ≤ bout) :
    -L.manuscript.lagr I = L.action I := by
  rw [Invoice.File.lagr, (L.ready h).inv_eq, L.mu h, EE.lagr, mul_left_comm (-2),
    mul_assoc, Series.C_mul_apply, action]
  unfold Tree.action
  rw [pack hI, mul_neg, EE.lagr, L.mv, L.md, L.mdd, L.mlam, L.mdi, Tree.inv]

theorem density (h : EE.IsMetric (L.cell 0)) (hI : I ≤ bout) (i j) :
    -L.manuscript.density i j I = L.current I i j := by
  rw [Invoice.File.density, (L.ready h).inv_eq, L.mu h, EE.density, mul_left_comm 2,
    Matrix.smul_apply, smul_eq_mul, mul_assoc, Series.C_mul_apply,
    current, Matrix.smul_apply, smul_eq_mul]
  unfold Tree.current
  rw [pack hI, Matrix.neg_apply, mul_neg, Series.mat_apply,
    EE.density, Matrix.smul_apply, smul_eq_mul, L.mv, L.md, L.mdd, L.mlam, L.mdi, Tree.inv]

variable {L} {w : Option ι → KC}

theorem stamped_invoice {F : Invoice.File (Option ι) KC} (hs : ∀ a, Stamped w (F a)) :
    Stamped w F.lagr ∧ ∀ i j, Stamped w (F.density i j) := by
  let r := Stamped.rel w
  have hv : r.mat 0 F.g.v F.g.v := fun _ _ => hs (.metric (.v ..))
  have hd a : r.mat 0 (F.g.d a) (F.g.d a) := fun _ _ => hs (.metric (.d ..))
  have hdd a b : r.mat 0 (F.g.dd a b) (F.g.dd a b) := fun _ _ => hs (.metric (.dd ..))
  have hl : r.r 0 (F .lam) (F .lam) := hs .lam
  have hδ : Stamped w F.delta := by
    rw [Invoice.File.delta, Invoice.File.tail]; exact ((hs .di).mul (r.det hv)).sub (.const _)
  have hz : F.delta 0 = 0 := by rw [Invoice.File.delta, Invoice.File.tail,
    Series.sub_apply, Series.C_zero, sub_self]
  have hm : r.r 0 F.mu F.mu := by
    rw [Invoice.File.mu]; exact (hs .vol).mul (hδ.root hz)
  have hi : r.mat 0 F.inv F.inv := by
    intro i j
    rw [Invoice.File.inv, Matrix.smul_apply, smul_eq_mul]
    exact ((hs .di).mul (hδ.invert hz)).mul (r.adjugate hv i j)
  rw [Invoice.File.lagr, Invoice.File.density]
  exact ⟨r.lagr hl hm hi hd hdd, r.density hl hm hv hi hd hdd⟩

theorem stamped (hp : L.p none = 0)
    (hy : ∀ I ≤ war, L.cell (I+mark) = MI.weight w I • L.cell I)
    (port) : Stamped w (L.manuscript port) := by
  have hv i j : Stamped w (Tree.series L.Y i j) := by
    rw [Stamped.iff]; intro I hi
    rw [L.value (append_le hi), L.value (hi.trans war_le_bout),
      hy _ hi, Matrix.smul_apply, smul_eq_mul]
  cases port with
  | metric spot =>
      cases spot with
      | v => exact hv ..
      | d => exact (hv ..).der hp _
      | dd => exact ((hv ..).der hp _).der hp _
  | di => exact .const _
  | vol => exact .const _
  | lam | aux => exact .zero

theorem response (hg : EE.IsMetric (L.cell 0)) (hp : L.p none = 0)
    (hy : ∀ I ≤ war, L.cell (I+mark) = MI.weight w I • L.cell I)
    (hi : I ≤ war) :
    L.action (I+mark) = MI.weight w I * L.action I ∧
    L.current (I+mark) = MI.weight w I • L.current I := by
  obtain ⟨ha, hc⟩ := stamped_invoice (stamped hp hy)
  constructor
  · rw [← L.lagr hg (append_le hi), ← L.lagr hg (hi.trans war_le_bout),
      Stamped.iff.mp ha I hi, mul_neg]
  · ext i j : 1
    rw [Matrix.smul_apply, smul_eq_mul, ← L.density hg (append_le hi),
      ← L.density hg (hi.trans war_le_bout), Stamped.iff.mp (hc i j) I hi, mul_neg]

/-! ### Overwriting the top tensor -/

open Classical in
/-- Change the entry at a code. -/
def replace (L : Libretto ι) (I : Code ι) (b : KM) : Libretto ι :=
  { L with Y := fun A => if A = bundle I then b else L.Y A }

variable (L)

structure Shaped : Prop where
  metric : EE.IsMetric (L.cell 0)
  sym (B : Bundle ι) : (L.Y B).IsSymm

theorem replace_same (b : KM) :
    (L.replace I b).cell I = b := by simp [replace, cell]

theorem replace_diff (hi : I ≤ bout) {J : Code ι} (hj : J ≤ bout)
    (e : J ≠ I) (b : KM) : (L.replace I b).cell J = L.cell J := by
  simp [cell, replace, bundle_inj hj hi, e]

def principal (I : Code ι) (b : KM) : KM :=
  L.vol • EE.symbol (L.cell 0) (L.cell 0)⁻¹ (L.mom I) b

variable {L}

theorem Shaped.replace (h : L.Shaped) (hi : I ≤ bout) (hz : I ≠ 0)
    {b : KM} (hb : b.IsSymm) : (L.replace I b).Shaped where
  metric := by
    rw [L.replace_diff (J := 0) hi (fun _ => Nat.zero_le _) hz.symm]; exact h.metric
  sym B := by
    simp only [Libretto.replace]
    split
    · exact hb
    · exact h.sym B

theorem Shaped.field (h : L.Shaped) (A : Bundle ι) : Tree.FieldOK L.Y A :=
  ⟨by simpa only [cell,bundle_zero] using h.metric, fun B _ => h.sym B⟩

theorem Shaped.change [Tree.Theory] (h : L.Shaped) (hi : I ≤ bout) (hz : I ≠ 0)
    {b : KM} (hb : b.IsSymm) :
    (L.replace I b).current I - L.current I = L.principal I (b - L.cell I) := by
  let B := bundle I
  have hB : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => hz (by
    rw [← pack hi, show bundle I = ∅ from e, MI.mark_empty]))
  have e A (ha : A ⊂ B) : (L.replace I b).Y A = L.Y A :=
    ite_eq_right (ne_of_lt ha)
  change L.vol • Tree.current L.p (L.replace I b).Y B -
    L.vol • Tree.current L.p L.Y B = _
  rw [← smul_sub, (((h.replace hi hz hb).field B).fieldFacts L.p).change_top
      hB (h.field B) e, e ∅ (by simpa using hB),
    show (L.replace I b).Y B = b from L.replace_same _,
    principal, show L.cell 0 = _ from congrArg L.Y bundle_zero]
  rfl

end Libretto

/-! ### Prediction from leaves -/

/-- Data to make the prediction at one point for one set of branches.
`D`: minority labels. `w`: individual responses.
We only run the tree recursion on *unmarked* subsets. -/
structure Overture (ι : Type) where
  g : KM
  p : Option ι → Tree.V KC
  h : Option ι → KM
  D : Set (Bundle ι)
  w : Option ι → KC
  vol : KC

namespace Overture

variable (O : Overture ι)
open scoped Matrix

/-- Light gauge. -/
def gauge (B : Bundle ι) : Tree.V KC := Pi.single 1 (Tree.mom O.p B 1)⁻¹

variable [Fintype ι]

def build : Bundle ι → KM := Tree.build O.g O.p O.h O.D O.gauge

open Classical in
def plan : Libretto ι where
  p := O.p
  vol := O.vol
  Y B :=
    if none ∈ B then
      let A := B.erase none
      (∑ i ∈ A, O.w i) • O.build A
    else O.build B

structure Ready : Prop where
  input : Tree.Inputs O.g O.p O.h (bundle war)
  leaf (i) : Thin (O.h (some i))
  none : O.p none = 0
  lower : IsLowerSet O.D
  hard : Tree.Hard O.g O.p (bundle war) O.D
  charge : ∀ B, B ⊆ bundle war → B ∈ O.D → 2 ≤ B.card → Tree.mom O.p B 1 ≠ 0

variable {B : Bundle ι} {I : Code ι}

theorem build_zero (hn : 2 ≤ B.card) (hb : B ∉ O.D) : O.build B = 0 := by
  rw [build,Tree.build_eq, ite_eq_right _, ite_eq_right (by omega), ite_eq_right hb]
  rintro rfl; simp at hn

theorem unmarked (hb : B ⊆ bundle war) : O.plan.Y B = O.build B :=
  ite_eq_right (fun h => none_notMem le_rfl (hb h))

theorem cell_unmarked (hi : I ≤ war) : O.plan.cell I = O.build (bundle I) :=
  O.unmarked (bundle_mono hi)

theorem cell_append (hi : I ≤ war) :
    O.plan.cell (I+mark) = MI.weight O.w I • O.plan.cell I := by
  classical
  rw [O.cell_unmarked hi, Libretto.cell, bundle_append]
  have hw : MI.weight O.w I = ∑ i ∈ bundle I, O.w i :=
    by rw [← MI.weight_mark, pack (hi.trans war_le_bout)]
  simp [plan, Finset.erase_insert (none_notMem hi), hw]

@[simp] theorem head : O.plan.cell 0 = O.g := by
  rw [Libretto.cell, bundle_zero, O.unmarked (by simp), build, Tree.build_empty]

@[simp] theorem mark_cell : O.plan.cell mark = 0 := by
  simpa using O.cell_append (I := 0) (fun _ => Nat.zero_le _)

theorem leaf (i : ι) : O.plan.cell (leg i) = O.h (some i) := by
  rw [O.cell_unmarked (leg_le_war i), ← code_singleton, bundle_code,
    Finset.map_singleton, build, Tree.build_singleton]
  rfl

theorem cue_leaf (i : ι) :
    O.plan.cell (leg i + mark) = O.w (some i) • O.h (some i) := by
  rw [O.cell_append (leg_le_war i), O.leaf, MI.weight_basis]

namespace Ready

variable [Tree.Theory] {O}

omit [Tree.Theory] in
theorem input_sub (h : O.Ready) (hb : B ⊆ bundle war) :
    Tree.Inputs O.g O.p O.h B :=
  ⟨h.input.metric, fun _ hi => h.input.symm _ (hb hi), fun _ hi => h.input.symbol _ (hb hi)⟩

theorem build_thin (h : O.Ready) (hb : B ⊆ bundle war) (hn : B.Nonempty) :
    Thin (O.build B) := by
  rcases eq_or_lt_of_le (show 1 ≤ B.card from hn.card_pos) with h1|hm
  · obtain ⟨_|i,rfl⟩ := Finset.card_eq_one.mp h1.symm
    · exact (none_notMem le_rfl (hb (Finset.mem_singleton_self _))).elim
    · rw [build,Tree.build_singleton]; exact h.leaf i
  by_cases hd : B ∈ O.D
  · have hs : (O.build B).IsSymm := (h.input.inputFacts.field _ _).symm B hb
    refine ⟨hs, fun j => ?_⟩
    have nz := h.charge B hb hd hm
    have e := (h.input_sub hb).inputFacts.slice O.D O.gauge hm
      (by rw [gauge,dotProduct_single,mul_inv_cancel₀ nz])
    change O.build B *ᵥ Pi.single 1 _ = 0 at e
    have ee : O.build B j 1 * (Tree.mom O.p B 1)⁻¹ = 0 := by
      simpa only [Matrix.mulVec, dotProduct_single, Pi.zero_apply] using congrFun e j
    rw [hs.apply j]; exact (mul_eq_zero.mp ee).resolve_right (inv_ne_zero nz)
  · rw [O.build_zero hm hd]; exact .zero

theorem unmarked_thin (h : O.Ready) (hi : I ≤ war) (hz : I ≠ 0) : Thin (O.plan.cell I) := by
  rw [O.cell_unmarked hi]
  refine h.build_thin (bundle_mono hi) (Finset.nonempty_iff_ne_empty.mpr ?_)
  intro e; apply hz
  rw [← pack (hi.trans war_le_bout),e,MI.mark_empty]

theorem thin (h : O.Ready) (hi : I ≤ bout) (hz : I ≠ 0) : Thin (O.plan.cell I) := by
  rcases cases_bout hi with hw | ⟨J,hj,rfl⟩
  · exact h.unmarked_thin hw hz
  by_cases hj' : J = 0
  · rw [hj', zero_add, O.mark_cell]; exact .zero
  rw [O.cell_append hj]
  exact (h.unmarked_thin hj hj').smul _

theorem shaped (h : O.Ready) : O.plan.Shaped where
  metric := by rw [O.head]; exact h.input.metric
  sym B := by
    classical
    rw [← bundle_markMI B, ← Libretto.cell]
    by_cases e : MI.mark B = 0
    · rw [e,O.head]; exact h.input.metric.isSymm
    refine (h.thin ?_ e).sym
    intro a; rw [bout_apply,MI.mark_apply]; split <;> simp

end Ready

/-- No marker: ordinary build action and current. -/
theorem regular [Tree.Theory] (hi : I ≤ war) :
    O.plan.action I = O.vol * Tree.action O.p O.build (bundle I) ∧
    O.plan.current I = O.vol • Tree.current O.p O.build (bundle I) := by
  have m := Tree.maps_output (φ := RingHom.id KC) (p := O.p) (p' := O.p)
    (L := bundle I) (Y := O.plan.Y) (Y' := O.build) (fun _ _ => rfl)
    (fun A ha => (Matrix.map_id _).trans (O.unmarked (ha.trans (bundle_mono hi))))
  have a := m.action
  rw [RingHom.id_apply] at a
  have c := m.current
  rw [Libretto.action, Libretto.current, show O.plan.p = O.p from rfl,
    show O.plan.vol = O.vol from rfl, a]
  exact ⟨rfl, congrArg (O.vol • ·) ((Matrix.map_id _).symm.trans c)⟩

theorem Ready.response [Tree.Theory] {O : Overture ι} (h : O.Ready) (hi : I ≤ war) :
    O.plan.action (I+mark) = MI.weight O.w I * O.plan.action I ∧
    O.plan.current (I+mark) = MI.weight O.w I • O.plan.current I :=
  Libretto.response h.shaped.metric h.none (fun _ => O.cell_append) hi

theorem Ready.current_zero [Tree.Theory] {O : Overture ι} (h : O.Ready)
    (hi : I ≤ bout) (hd : bundle I ∈ O.D) :
    O.plan.current I = 0 := by
  have aux J (hj : J ≤ war) (hd' : bundle J ∈ O.D) : O.plan.current J = 0 := by
    rw [(O.regular hj).2, build,
      h.input.inputFacts.solve h.lower h.hard _ _ (bundle_mono hj) hd', smul_zero]
  rcases cases_bout hi with hw|⟨J,hj,rfl⟩
  · exact aux _ hw hd
  rw [(h.response hj).2, aux J hj (h.lower (bundle_mono le_self_add) hd), smul_zero]

omit [Fintype ι] in
/-- Extract the product of scalar factors. -/
theorem multi_smul {A : Bundle ι} {F : (Option ι → KM) → KC}
    (hf : Tree.Multi KC A F) (v : Option ι → KC) {h h' : Option ι → KM}
    (he : ∀ i ∈ A, h' i = v i • h i) :
    F h' = (∏ i ∈ A, v i) * F h := by
  classical
  let r (T : Bundle ι) := fun i => if i ∈ T then v i • h i else h i
  have eq : F h' = F (r A) := hf.congr (fun i hi => by simp [r,hi,he i hi])
  rw [eq]
  suffices e : ∀ T ⊆ A, F (r T) = (∏ i ∈ T, v i) * F h from e _ (by rfl)
  intro T ht
  induction T using Finset.induction with
  | empty => simp [r]
  | @insert i T hi ih =>
    obtain ⟨hi',ht⟩ := Finset.insert_subset_iff.mp ht
    have ee : F (r (insert i T)) = v i • F (r T) + (0 : KC) • F (r T) :=
      hf.lin hi' (by simp [r,hi]) (fun j _ hj => by simp [r,hj])
    rw [ee, ih ht, zero_smul, add_zero, Finset.prod_insert hi, smul_eq_mul,mul_assoc]

theorem factor [Tree.Theory] (v : ι → KC) (h' : Option ι → KM)
    (h : ∀ i, O.h (some i) = v i • h' (some i)) :
    O.plan.action war =
      O.vol * ((∏ i, v i) *
        Tree.action O.p (Tree.build O.g O.p h' O.D O.gauge) (bundle war)) := by
  rw [(O.regular le_rfl).1, build]
  let w := fun i => Option.elim i (1 : KC) v
  have e : ∀ i ∈ bundle war, O.h i = w i • h' i := by
    rintro (_|i) hi
    · exact (none_notMem le_rfl hi).elim
    · exact h i
  have prod : (∏ i ∈ bundle war, w i) = ∏ i, v i := by
    rw [bundle_war, Finset.prod_map]; rfl
  rw [← prod]
  exact congrArg (O.vol * ·)
    (multi_smul ((Tree.treeFacts O.g O.p (bundle war)).multi_action O.D O.gauge) w e)

end Overture

/-! ### Acting the libretto

Apply the polynomial recipe to the actual jets.
-/

namespace Pit
open Invoice

variable [Fintype ι] [DecidableEq ι] {P : Pit ι} {I : Code ι}

theorem recipe {f : X4 → File (Option ι) KC} {m : Cast ι → X4 → File (Option ι) KC}
    {d c : ℕ} {z : File (Option ι) KC → KC}
    (hz : Recipe I d c z) (hi : I ≤ bout)
    (h : ∀ J : Code ι, J ≤ I → ∀ a : Port,
      P.Acts J.leaves (fun X => P.step ^ a.weight * f X a J) (fun τ X => m τ X a J)) :
    P.Acts I.leaves (fun X => P.step ^ d * z (f X)) (fun τ X => z (m τ X)) := by
  induction hz with
  | atom => exact h _ le_rfl _
  | zero => simp only [mul_zero]; exact .zero
  | one => simp only [leaves_zero, pow_zero, one_mul]; exact .const .one
  | half =>
    simp only [leaves_zero, pow_zero, one_mul, EE.half, map_inv₀, map_ofNat]
    exact .const (by zprice [])
  | mono _ _ ih => exact ih hi h
  | neg _ ih => simp only [mul_neg]; exact (ih hi h).neg
  | add _ _ i j => simp only [mul_add]; exact (i hi h).add (j hi h)
  | mul _ _ i j =>
    simp only [leaves_add, pow_add]
    exact ((i (le_self_add.trans hi) (fun _ k => h _ (k.trans le_self_add))).mul
      (j (le_add_self.trans hi) (fun _ k => h _ (k.trans le_add_self))) (leaves_disjoint hi)).congr
      (fun _ _ => mul_mul_mul_comm ..) (fun _ _ _ => rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem double_beat [ArcTheory] {X : X4} {f : X4 → KC} (hf : HolAt f X) (a b) :
    P.beat a (P.beat b f) X = P.step ^ 2 * Cal.D a (Cal.D b f) X := by
  obtain ⟨_,h⟩ := hf
  let u := Cal.D b f
  have hu : HolAt u X := ⟨_,h.hol_difZ_const (.disc ..) (Pi.single b 1)⟩
  have e := ((HasDifZ.const P.step).mul (hu.hasDifZ (Pi.single a 1))).difZ
  change P.step * difZ (fun Y => P.step * u Y) X _ =
    P.step ^ 2 * difZ u X (Pi.single a 1)
  rw [e, zero_mul, zero_add, pow_two, mul_assoc]

/-- Calibration: volume and inverse determinant, cosmological
constant, momenta agree to leading order with the libretto. -/
structure Backing (P : Pit ι) (G : Rest) (lam : Series (Option ι) KC)
    (L : Cast ι → X4 → Libretto ι) : Prop where
  vol : P.Acts ∅ G.mu (fun τ X => (L τ X).vol)
  di : P.Acts ∅ (fun X => (G.gc X).det⁻¹) (fun τ X => ((L τ X).cell 0).det⁻¹)
  lamActs (I : Code ι) (hi : I ≤ bout) :
    P.Acts I.leaves (fun _ => P.step ^ 2 * lam I) (fun _ _ => 0)
  mom (τ X) (hx : X ∈ P.D) (I : Code ι) (j : Fin 4) :
    (L τ X).mom I j = ↑(P.k I.leaves τ X j)
  shaped (τ X) (hx : X ∈ P.D) : (L τ X).Shaped

variable {G : Rest} {lam : Series (Option ι) KC} {L : Cast ι → X4 → Libretto ι} {g : Duel ι}

theorem Backing.replace (k : P.Backing G lam L) (hi : I ≤ bout) (hz : I ≠ 0)
    {b : Cast ι → MF} (hb : ∀ τ X, X ∈ P.D → Thin (b τ X)) :
    P.Backing G lam (fun τ X => (L τ X).replace I (b τ X)) where
  vol := k.vol
  di := by
    simp only [Libretto.replace_diff _ hi (J := 0) (fun _ => Nat.zero_le _) hz.symm]
    exact k.di
  lamActs := k.lamActs
  mom := k.mom
  shaped τ X hx := (k.shaped τ X hx).replace hi hz (hb τ X hx).sym

theorem Acts.constant_series {f : X4 → KC} {m : Cast ι → X4 → KC}
    (h : P.Acts ∅ f m) :
    P.Acts I.leaves (fun X => Series.C (f X) I) (fun τ X => Series.C (m τ X) I) := by
  by_cases e : I = 0
  · simpa only [e, leaves_zero, Series.C_zero]
  · simp only [Series.C_ne _ e]; exact .zero

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem Backing.post (k : P.Backing G lam L) (hi : I ≤ bout)
    (h : P.ActsM I.leaves (g I) (fun τ X => (L τ X).cell I)) (s : Port) :
    P.Acts I.leaves
      (fun X => P.step ^ s.weight * G.post lam g X s I)
      (fun τ X => (L τ X).manuscript s I) := by
  cases s with
  | aux => simp only [Rest.post, Libretto.manuscript, Series.zero_apply, mul_zero]; exact .zero
  | lam => exact k.lamActs I hi
  | vol =>
    change P.Acts _ (fun X => P.step ^ 0 * _) _
    simp only [pow_zero, one_mul]
    exact k.vol.constant_series
  | di =>
    change P.Acts _ (fun X => P.step ^ 0 * _) _
    simp only [Rest.post, Libretto.manuscript, pow_zero, one_mul, Tree.di]
    apply Acts.constant_series
    simpa only [Libretto.cell, bundle_zero] using k.di
  | metric a =>
    cases a with
    | v i j =>
      change P.Acts _ (fun X => P.step ^ 0 * _) _
      simp only [pow_zero, one_mul, Libretto.manuscript, Libretto.value _ hi]
      exact h i j
    | d a i j =>
      change P.Acts _ (fun X => P.step ^ 1 * _) _
      rw [pow_one]
      refine ((h i j).beat a).congr (fun _ _ => rfl) ?_
      intro τ X hx
      rw [Libretto.manuscript, Libretto.der _ hi, Libretto.value _ hi, k.mom τ X hx]
    | dd a b i j =>
      refine (((h i j).beat b).beat a).congr
        (fun X hx => double_beat ((h i j).reg.holAt hx) a b) ?_
      intro τ X hx
      rw [Libretto.manuscript, Libretto.der _ hi, Libretto.der _ hi, Libretto.value _ hi,
        k.mom τ X hx, k.mom τ X hx]

end Pit

namespace Pit

/-- n⁻² -/
def norm (P : Pit ι) : KC := (↑(mon P.N) : KC) ^ 2

theorem neg_step_sq (P : Pit ι) : -(P.step ^ 2) = P.norm := by
  rw [step, norm, mul_pow, neg_sq, sq KC.I, KC.I_mul_I, neg_one_mul, neg_neg]

variable [Fintype ι] [DecidableEq ι] {P : Pit ι} {I : Code ι}
variable {G : Rest} {lam : Series (Option ι) KC} {L : Cast ι → X4 → Libretto ι} {g : Duel ι}

section
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem Backing.paper (k : P.Backing G lam L) (hi : I ≤ bout)
    (h : ∀ J : Code ι, J ≤ I → P.ActsM J.leaves (g J) (fun τ X => (L τ X).cell J)) :
    P.Acts I.leaves (fun X => P.norm * G.paper lam g I X) (fun τ X => (L τ X).action I) :=
  (recipe (Invoice.lagr I) hi (fun J hj => k.post (hj.trans hi) (h J hj))).neg.congr
    (fun X _ => by rw [← neg_step_sq, neg_mul]; rfl)
    (fun τ X hx => (L τ X).lagr (k.shaped τ X hx).metric hi)

theorem Backing.scrap (k : P.Backing G lam L) (hi : I ≤ bout)
    (h : ∀ J : Code ι, J ≤ I → P.ActsM J.leaves (g J) (fun τ X => (L τ X).cell J)) :
    P.ActsM I.leaves (P.norm • G.scrap lam g I) (fun τ X => (L τ X).current I) :=
  fun i j =>
    (recipe (Invoice.density I i j) hi (fun J hj => k.post (hj.trans hi) (h J hj))).neg.congr
      (fun X _ => by rw [← neg_step_sq, neg_smul]; rfl)
      (fun τ X hx => (L τ X).density (k.shaped τ X hx).metric hi i j)

end

end Pit

/-- Projection off the 1 row and column. -/
def off : KM →ₗ[KC] KM where
  toFun M := Matrix.of fun i j => if i = 1 ∨ j = 1 then 0 else M i j
  map_add' m n := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.add_apply]; split <;> simp
  map_smul' c m := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split <;> simp

theorem off_thin {m : KM} (h : m.IsSymm) : Thin (off m) := by
  refine ⟨.ext (fun i j => ?_), fun j => ?_⟩
  · simp only [off, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      or_comm, h.apply i j]
  · simp [off]

namespace Pit
variable {P : Pit ι} {G : Rest}

def criticism (P : Pit ι) (G : Rest) (u v : MF) : MF :=
  fun X => P.norm • off (G.L (v - u) X)

variable {X : X4} {u v z : MF}

theorem gc_symm (hg : G.Valid) (X : X4) : EE.Spot.IsSymmAt G.gc X := by
  refine ⟨?_, Filter.Eventually.of_forall fun Y => (hg.sym Y).map _⟩
  obtain ⟨r,h⟩ := hg.reg
  exact fun i j => ⟨r, fun _ ha hd => (h.hol X ha hd i j).ofK⟩

section
variable [Cal.ZoomTheory]

theorem criticism_thin (hg : G.Valid) (hu : HolAt u X) (hv : HolAt v X)
    (lu : Light u) (lv : Light v) : Thin (P.criticism G u v X) :=
  (off_thin ((gc_symm hg X).linDensity_isSymm _ _
    ⟨(Cal.niceM_zoom.mpr hv).sub (Cal.niceM_zoom.mpr hu),
      Filter.Eventually.of_forall fun Y => (lv.sym Y).sub (lu.sym Y)⟩)).smul _

theorem criticism_add (hu : Cal.niceM u X) (hv : Cal.niceM v X) (hz : Cal.niceM z X) :
    P.criticism G u (v+z) X = P.criticism G u v X + P.norm • off (G.L z X) := by
  have lin : EE.Spot.LocalLinear G.L := EE.Spot.linDensity_linear ..
  have e : G.L (v-u+z) X = G.L (v-u) X + G.L z X := lin.add (hv.sub hu) hz
  rw [criticism, add_sub_right_comm, e, map_add, smul_add, criticism]

theorem criticism_affine (hu : HolAt u X) (hv : HolAt v X) (hz : HolAt z X) (c : KC) :
    P.criticism G u (v + c • z) X = P.criticism G u v X +
      c • (P.criticism G u (v+z) X - P.criticism G u v X) := by
  rw [← Cal.niceM_zoom] at hu hv hz
  have hc : Cal.niceM (c • z) X := hz.smul (Cal.nice_const _)
  have lin : EE.Spot.LocalLinear G.L := EE.Spot.linDensity_linear ..
  have e : G.L (c • z) X = c • G.L z X := lin.smul c hz
  rw [criticism_add hu hv hc, criticism_add hu hv hz, add_sub_cancel_left,
    e, map_smul, smul_comm]

end

variable [Fintype ι]

/-- Expected criticism symbol on light tensors. -/
def pitchOp (L : Cast ι → X4 → Libretto ι) (I : Code ι) : MatrixMap ι :=
  fun τ X b => off ((L τ X).principal I b)

open Classical in
/-- Trial field in the slot. -/
def tryAt (g : Duel ι) (I : Code ι) (v : MF) : Duel ι :=
  ⟨fun J => if J = I then v else g J⟩

section

@[simp] theorem try_same (g : Duel ι) (I : Code ι) (v : MF) :
    tryAt g I v I = v := ite_eq_left rfl

theorem try_diff (g : Duel ι) {I J : Code ι} (h : J ≠ I) (v : MF) :
    tryAt g I v J = g J := ite_eq_right h

end

variable [DecidableEq ι] {lam : Series (Option ι) KC}
  {L : Cast ι → X4 → Libretto ι} {g : Duel ι} {I : Code ι}

theorem ActsM.off_admits {J : Finset ι} {b : Cast ι → MF} (h : P.ActsM J v b) :
    P.ActsM J (fun X => off (v X)) (fun τ X => off (b τ X)) := by
  intro i j
  simp only [off, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  by_cases e : i = 1 ∨ j = 1
  · simp only [ite_eq_left e]; exact .zero
  · simp only [ite_eq_right e]; exact h i j

theorem ActsM.congr {J : Finset ι} {b c : Cast ι → MF} (h : P.ActsM J v b)
    (f : ∀ X ∈ P.D, v X = z X) (e : ∀ τ X, X ∈ P.D → b τ X = c τ X) :
    P.ActsM J z c :=
  fun i j => (h i j).congr (fun X hx => by rw [f X hx]) (fun τ X hx => by rw [e τ X hx])

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [Tree.Theory] [Cal.ZoomTheory]

/-- Criticism equation realized by trying a field in the slot. -/
theorem Backing.scene (k : P.Backing G lam L) (hi : I ≤ bout) (hz : I ≠ 0)
    (h : ∀ J : Code ι, J < I → P.ActsM J.leaves (g J) (fun τ X => (L τ X).cell J))
    (hg : G.Valid)
    (hu : RatedM P.D P.N (g I)) (lu : Light (g I))
    (trial : ∀ v X, X ∈ P.D → HolAt v X →
      off (G.scrap lam (tryAt g I v) I X) = off (G.L (v - g I) X))
    (solo : P.Solo I.leaves (pitchOp L I))
    (thin : ∀ τ X, X ∈ P.D → Thin ((L τ X).cell I))
    (solved : ∀ τ X, X ∈ P.D → (L τ X).current I = 0) :
    P.Scene I.leaves (P.criticism G (g I)) (pitchOp L I) (fun τ X => (L τ X).cell I) where
  solo := solo
  prediction := thin
  thin _ hv lv _ hx := criticism_thin hg (hu.holAt hx) (hv.holAt hx) lu lv
  affine _ _ hv hj _ _ _ _ hx := criticism_affine (hu.holAt hx) (hv.holAt hx) (hj.holAt hx) _
  play v b hv _ hb := by
    let new τ X := (L τ X).replace I (b τ X)
    have acts (J : Code ι) (hj : J ≤ I) :
        P.ActsM J.leaves (tryAt g I v J) (fun τ X => (new τ X).cell J) := by
      rcases hj.eq_or_lt with rfl|lt
      · simp only [try_same, new, Libretto.replace_same]; exact hv
      · simp only [try_diff _ lt.ne, new, Libretto.replace_diff _ hi (hj.trans hi) lt.ne]
        exact h J lt
    refine ((k.replace hi hz hb).scrap hi acts).off_admits.congr ?_ ?_
    · intro X hx
      rw [Pi.smul_apply, map_smul, trial v X hx (hv.reg.holAt hx), criticism]
    · intro τ X hx
      rw [pitchOp, ← (k.shaped τ X hx).change hi hz (hb τ X hx).sym, solved τ X hx, sub_zero]

end Pit

/-! ### Light symbol inverse -/

open scoped Matrix

/-- Symbol data. -/
structure Box where
  g : KM
  u : KM
  vol : KC
  p : SW.Vec KC

namespace Box

variable (B : Box)

def v : SW.Vec KC := Pi.single (1 : Fin 4) (B.p 1)⁻¹
def sq := SW.sq B.u B.p

def op : KM →ₗ[KC] KM where
  toFun b := off (B.vol • EE.symbol B.g B.u B.p b)
  map_add' _ _ := by rw [(EE.symbol_linear ..).map_add, smul_add, map_add]
  map_smul' _ _ := by rw [(EE.symbol_linear ..).map_smul, smul_comm, map_smul, RingHom.id_apply]

def solve (b : KM) : KM := WF.offInv 1 B.g B.u B.p (B.vol⁻¹ • b)

structure Firm : Prop where
  sym : B.g.IsSymm
  inv : B.g * B.u = 1
  vol : Low 0 B.vol
  p : Low 0 (B.p 1)
  sq : Low 0 B.sq

variable [SW.Theory] {B} {b c : KM}

theorem Firm.op (h : B.Firm) (hb : Thin b) : Thin (B.op b) :=
  off_thin ((SW.Theory.symbol_slice h.sym h.inv _ hb.sym).1.smul _)

theorem Firm.solve (h : B.Firm) (b : KM) : Thin (B.solve b) := by
  obtain ⟨s,r⟩ := WF.offInv_clamp B.g B.u h.p.ne_zero (B.vol⁻¹ • b)
  exact ⟨s,r⟩

theorem Firm.eq (h : B.Firm) (hb : Thin b) : B.op (B.solve b) = b := by
  have hb' := hb.smul B.vol⁻¹
  have he := WF.symbol_offInv h.sym h.inv h.p.ne_zero h.sq.ne_zero hb'.sym
  change off (B.vol • EE.symbol B.g B.u B.p (B.solve b)) = b
  rw [map_smul]
  have e : off (EE.symbol B.g B.u B.p (B.solve b)) = B.vol⁻¹ • b :=
    he.trans (WF.Clamp.offMat_eq ⟨hb'.sym,hb'.row⟩)
  rw [e,smul_inv_smul₀ h.vol.ne_zero]

theorem Firm.left (h : B.Firm) (hb : Thin b) : B.solve (B.op b) = b := by
  change WF.offInv 1 B.g B.u B.p (B.vol⁻¹ • off (B.vol • EE.symbol B.g B.u B.p b)) = b
  rw [map_smul, inv_smul_smul₀ h.vol.ne_zero]
  exact WF.offInv_symbol h.sym h.inv h.p.ne_zero h.sq.ne_zero ⟨hb.sym,hb.row⟩

end Box

def FitM (D : Set X4) (w : ℝ) (v : MF) : Prop :=
  ∀ i j, Fit D w (fun X => v X i j)

variable {D : Set X4} {w : ℝ}

theorem Fit.half : Fit D w (fun _ => EE.half) :=
  .const (by rw [EE.half,map_inv₀,map_ofNat]; zprice [])

namespace FitM
variable {v u : MF}

theorem price (h : FitM D w v) {X} (hx : X ∈ D) : Price 0 (v X) :=
  fun i j => (h i j).price X hx

theorem const {c : KM} (hc : Price 0 c) : FitM D w (fun _ => c) :=
  fun i j => .const (hc.entry i j)

theorem add (h : FitM D w v) (g : FitM D w u) : FitM D w (fun X => v X + u X) :=
  fun i j => (h i j).add (g i j)

theorem sub (h : FitM D w v) (g : FitM D w u) : FitM D w (fun X => v X - u X) :=
  fun i j => (h i j).sub (g i j)

theorem mul (h : FitM D w v) (g : FitM D w u) : FitM D w (fun X => v X * u X) :=
  fun i j => .sum (u := Finset.univ) fun k _ => (h i k).mul (g k j)

theorem smul (h : FitM D w v) {f : X4 → KC} (hf : Fit D w f) :
    FitM D w (fun X => f X • v X) :=
  fun _ _ => hf.mul (h _ _)

theorem tr (h : FitM D w v) : FitM D w (fun X => (v X)ᵀ) := fun _ _ => h _ _

theorem one : FitM D w (fun _ => 1) := by
  refine const (fun i j => ?_)
  rw [Matrix.one_apply]; split
  · exact .one
  · exact .zero

theorem symm (h : FitM D w v) : FitM D w (fun X => SW.symm (v X)) :=
  (h.add h.tr).smul .half

theorem pair (h : FitM D w v) (g : FitM D w u) :
    Fit D w (fun X => EE.pair (v X) (u X)) :=
  .sum fun _ _ => .sum fun _ _ => (h _ _).mul (g _ _)

end FitM

structure Clear (D : Set X4) (w : ℝ) (B : X4 → Box) : Prop where
  stays : Stays D w
  g : FitM D w (fun X => (B X).g)
  u : FitM D w (fun X => (B X).u)
  p (i) : Fit D w (fun X => (B X).p i)
  vol : Fit D w (fun X => (B X).vol)
  firm (X) : X ∈ D → (B X).Firm

namespace Clear
variable [ArcTheory] {B : X4 → Box}

theorem v (h : Clear D w B) (i) : Fit D w (fun X => (B X).v i) := by
  simp only [Box.v,Pi.single_apply]
  by_cases e : i = 1
  · simp only [ite_eq_left e]; exact (h.p 1).inv h.stays (fun X hx => (h.firm X hx).p)
  · simp only [ite_eq_right e]; exact .const .zero

omit [ArcTheory] in
theorem sq (h : Clear D w B) : Fit D w (fun X => (B X).sq) :=
  .sum (u := Finset.univ) fun i _ => (h.p i).mul
    (.sum (u := Finset.univ) fun j _ => (h.u i j).mul (h.p j))

theorem proj (h : Clear D w B) :
    FitM D w (fun X => SW.proj (B X).p (B X).v) := by
  unfold SW.proj
  exact FitM.one.sub (fun i j => (h.v i).mul (h.p j))

theorem solve (h : Clear D w B) {f : MF} (hf : FitM D w f) :
    FitM D w (fun X => (B X).solve (f X)) := by
  have p := h.proj
  have v := hf.smul (h.vol.inv h.stays fun X hx => (h.firm X hx).vol)
  have t : FitM D w (fun X => SW.test (B X).p (B X).v ((B X).vol⁻¹ • f X)) :=
    (p.mul v.symm).mul p.tr
  have q := ((h.g.mul t).mul h.g).sub (h.g.smul (Fit.half.mul (h.g.pair t)))
  exact ((p.tr.mul q.symm).mul p).smul (h.sq.inv h.stays fun X hx => (h.firm X hx).sq)

omit [ArcTheory] in
theorem reflects [SW.Theory] (h : Clear D w B) {X} (hx : X ∈ D)
    {b c : KM} (hb : Thin b) (hc : Thin c) {r}
    (e : Price r ((B X).op b - (B X).op c)) : Price r (b-c) := by
  have k := h.firm X hx
  rw [← map_sub] at e
  rw [← k.left (hb.sub hc)]
  exact WF.offInv_price (h.g.price hx) (fun i => (h.p i).price X hx) k.p k.sq
    (by simpa only [neg_zero, zero_add] using k.vol.inv.smul e)

end Clear

namespace Pit

variable [SW.Theory] [ArcTheory] {P : Pit ι}

open Classical in
theorem solo {I : Finset ι} {S : MatrixMap ι} {B : Cast ι → X4 → Box}
    (h : ∀ τ, Clear P.D P.w (B τ)) (loc : On I B)
    (e : ∀ τ X, X ∈ P.D → ∀ b, S τ X b = (B τ X).op b) :
    P.Solo I S where
  thin τ X hx _ hb := by rw [e τ X hx]; exact ((h τ).firm X hx).op hb
  zero τ X hx := by rw [e τ X hx,map_zero]
  reflects τ X hx b c hb hc r := by
    rw [e τ X hx,e τ X hx]; exact (h τ).reflects hx hb hc
  solve b hb := by
    let c := fun τ X => if X ∈ P.D then (B τ X).solve (b τ X) else 0
    have eq τ X (hx : X ∈ P.D) : c τ X = (B τ X).solve (b τ X) := ite_eq_left hx
    refine ⟨c, ⟨fun τ X => ?_, fun i j => ⟨fun τ => ?_, ?_⟩⟩, fun τ X hx => ?_⟩
    · unfold c; split
      · exact ((h τ).firm X ‹_›).solve _
      · exact .zero
    · refine ((h τ).solve (f := b τ) (fun k l => (hb.good k l).fit τ) i j).congr (h τ).stays ?_
      intro X hx; simp only [eq τ X hx]
    · intro σ τ he; funext X
      have bb : b σ X = b τ X := Matrix.ext fun k l => congrFun ((hb.good k l).loc σ τ he) X
      simp only [c,loc σ τ he,bb]
    · rw [e τ X hx,eq τ X hx]; exact ((h τ).firm X hx).eq (hb.thin τ X)

end Pit

/-! ### Testing the parametrix by ellipticity -/

theorem RatedM.sub {u v : MF} (hu : RatedM D w u) (hv : RatedM D w v) :
    RatedM D w (u-v) :=
  fun i j => (hu i j).sub (hv i j)

namespace Pit

variable {P : Pit ι} {G : Rest}
open WF

/-- Local frequency condition for the slot `u`. `good` are
frequencies where one can apply an elliptic estimate (light
symbol; performing the Scene). -/
structure Lit (P : Pit ι) (I : Finset ι) (G : Rest)
    (good : X4 → X4 → Prop) (u : MF) : Prop where
  elliptic (v) (hr : RatedM P.D P.N v) (hl : Light v)
    (X) (hx : X ∈ P.D) (k) (hg : good X k) (r) (grab : GrabM P.N v X k r) :
      GrabM P.N (keepOff 1 (G.L v)) X k (r - 2*P.N)
  actual (X) (hx : X ∈ P.D) (k r) (grab : GrabM P.N u X k r) : good X k
  branch (X) (hx : X ∈ P.D) (Y) (hy : Y ∈ disc 0 X) (k τ)
    (near : P.k I τ Y ∈ disc 0 k) : good X k

variable {I : Finset ι} {u v : MF} {X k : X4} {r : ℝ}

theorem criticism_grab (hc : GrabM P.N (keepOff 1 (G.L (v-u))) X k (r-2*P.N)) :
    GrabM P.N (P.criticism G u v) X k r := by
  obtain ⟨i,j,h⟩ := hc
  have b : ExactPrice (2*P.N) P.norm := by unfold norm; zprice []
  have hh : Grab P.N (fun Y => P.norm⁻¹ * P.criticism G u v Y i j) X k (r-2*P.N) := by
    simp only [criticism,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ b.ne_zero]
    exact h
  refine ⟨i,j,?_⟩
  simpa only [sub_neg_eq_add,sub_add_cancel] using hh.scalar b.low.inv

theorem grab_sub {N} (h : GrabM N (v-u) X k r) : GrabM N v X k r ∨ GrabM N u X k r := by
  obtain ⟨i,j,h⟩ := h
  have e (a b : KC) : a - b = a + (-1)*b := by rw [neg_one_mul,sub_eq_add_neg]
  simp only [Pi.sub_apply,Matrix.sub_apply,e] at h
  rcases h.add with hv|hu
  · exact .inl ⟨i,j,hv⟩
  · exact .inr ⟨i,j, by simpa only [sub_zero] using hu.scalar Price.one.neg⟩

variable [Fintype ι] [DecidableEq ι]
variable [ArcTheory] [ElemTheory] [OscTheory] [PacketTheory]

theorem Scene.perform {S : MatrixMap ι} {b : Cast ι → MF} {good}
    (h : P.Scene I (P.criticism G u) S b)
    (lit : P.Lit I G good u)
    (hu : RatedM P.D P.N u) (lu : Light u) :
    P.ActsM I u b := by
  obtain ⟨m,hm,hv,e⟩ := h.candidate
  let v := P.chorus I m
  have hd := (h.play v b hv hm.light h.prediction).reg
  refine hv.adjust hu (fun X hx => Price.sub_symm ?_)
  have hr := hv.reg.sub hu
  intro i j
  by_contra bad
  obtain ⟨k,hk⟩ := ((hr i j).screen (P.stays X hx)).see P.pos bad
  have diff : GrabM P.N (v-u) X k (P.a+P.a) := ⟨i,j,hk⟩
  have pass : good X k := by
    rcases grab_sub diff with g|g
    · obtain ⟨τ,Y,hy,n⟩ := hm.chorus_grab hx g
      exact lit.branch X hx Y hy k τ n
    · exact lit.actual X hx k _ g
  have l : Light (v-u) := light_iff.mpr fun Y =>
    (light_iff.mp hm.light Y).sub (light_iff.mp lu Y)
  obtain ⟨s,t,g⟩ := criticism_grab (lit.elliptic _ hr l X hx k pass _ diff)
  obtain ⟨Y,hy,n⟩ := g.point ((hd s t).screen (P.stays X hx))
  exact n ((e Y (P.stays X hx hy)).entry s t)

end Pit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol
