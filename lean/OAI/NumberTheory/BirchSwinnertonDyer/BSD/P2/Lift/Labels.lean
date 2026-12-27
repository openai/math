module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LiftLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Axis


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open Grid Ops

variable {K : Type} [Fintype K]


/-! ## Increasing limits (for strict levels) -/

inductive Threshold
  | weak (x : ℝ)
  | strict (x : ℝ)

def Threshold.eval {L : Type*} [SupSet L] (x : Threshold) (f : ℝ → L) : L :=
  match x with
  | .weak z => f z
  | .strict z => ⨆ a : Set.Ioi z, f a

section
variable {C : Type*} [Category* C] [Abelian C]
  [SubobjectComplete C] [SubobjectUpper C]

lemma Threshold.eval_inf {X : C} (x) (f : ℝ → Subobject X) (h : Antitone f) (A) :
    Threshold.eval x f ⊓ A = x.eval (fun r => f r ⊓ A) := by
  cases x with
  | weak => rfl
  | strict z =>
    rw [inf_comm, eval, Subobject.inf_iSup_of_directed _ _
      (show Antitone (fun a : Set.Ioi z => f a) from fun _ _ l => h l).directed_le]
    exact iSup_congr fun _ => inf_comm ..

variable [LengthInf C] [Length.Complete (LengthInf.Fin C)]
  {d : Type} {P : Presentation d} {D : Finset d} {top : Box d}

lemma Good.iSup {ι : Type} [Nonempty ι] (v : ι → ℝ) (F : ι → Rule C P D)
    (h : ∀ i, Good top (v i) (F i))
    (dir : ∀ ⦃X : C⦄ (M : Realization P D X), Directed (· ≤ ·) (fun i => F i M)) :
    Good top (⨆ i, v i) (fun ⦃_⦄ M => ⨆ i, F i M) where
  le _ := iSup_le fun i => (h i).le _
  push_le e := (Subobject.push_iSup ..).trans_le (iSup_mono fun i => (h i).push_le e)
  mass {X} M := by
    let r : Roof X := ⟨_, M.fin_W top⟩
    let a (i) : UnderRoof r := ⟨_, (h i).le M⟩
    change rsize (⨆ i, (a i).cut) = _
    rw [← UnderRoof.cut_iSup, ← UnderRoof.size_eq, size_iSup (show Directed (· ≤ ·) a from dir M),
      Real.mul_iSup_of_nonneg (rsize_nonneg _)]
    exact iSup_congr fun i => (a i).size_eq.trans ((h i).mass M)
  reflect e := by
    rw [inf_comm, Subobject.inf_iSup_of_directed _ _ (dir _)]
    exact iSup_mono fun i => (inf_comm ..).trans_le ((h i).reflect e)

lemma Threshold.good (x : Threshold) (v : ℝ → ℝ) (F : ℝ → Rule C P D)
    (h : ∀ a, Good top (v a) (F a))
    (anti : ∀ ⦃X : C⦄ (M : Realization P D X), Antitone (fun a => F a M)) :
    Good top (x.eval v) (fun ⦃_⦄ M => x.eval fun a => F a M) := by
  cases x with
  | weak => exact h _
  | strict z =>
    exact Good.iSup _ (fun a : Set.Ioi z => F a) (fun _ => h _)
      (fun _ M => Antitone.directed_le fun _ _ l => anti M l)

end

structure Stage (K : Type) [Fintype K] where
  pens : K → Pencil
  a : K → ℚ
  wide : Wide a
  u : Factorial
  t : ℝ
  pos : 0 < t
  table : PairTable
  grid : FullGrid pens table

namespace Stage

variable (S : Stage K)

abbrev Small := Set.Iic (S.t • Pole.H)
abbrev high : S.Small := ⊤
def low : S.Small := ⟨0, smul_nonneg S.pos.le Pole.H_nonneg⟩

variable {S} in
def down (p : S.Small) {d : Pole} (hd : 0 < d) (x : ℝ) : S.Small :=
  ⟨p - x⁺ • d, (sub_le_self _ (smul_nonneg (posPart_nonneg _) hd.le)).trans p.prop⟩

abbrev Jet := Σ k, (S.pens k).Point

abbrev sheet {I} : Box (Coord I K) := Grid.sheet S.t S.a

abbrev page {I} : Page I K := Page.uniform I S.pos S.wide

abbrev Expr := Term (Marker S.pens)

variable {S} in
def ask (j : S.Jet) : Marker S.pens := .jet j.1 j.2

variable {S} in
def askExpr (j : S.Jet) : S.Expr := .atom (ask j)

variable {S} in
def both (e : S.Expr) (x) (f : S.Expr) (y) :=
  (e.shift (-x)).inf (f.shift (-y))

/-- Unary labels. Wire meets are wires; the jet-wire meets are jet levels. -/
inductive Uno where
  | wire (p : S.Small)
  | level (p : S.Small) (e : S.Expr) (x : Threshold)
  | wireJoin (p q : S.Small)
  | levelMeet (p : S.Small) (e : S.Expr) (x : Threshold) (f : S.Expr) (y : Threshold)
  | levelJoin (p : S.Small) (e : S.Expr) (x : Threshold) (f : S.Expr) (y : Threshold)
  | jetJoin (p q : S.Small) (h : q ≤ p) (j : S.Jet) (x : Threshold)

def wireMass (p : S.Small) := max p.val.width 0 / S.t

def law (p : S.Small) (e : S.Expr) (x) :=
  reference S.u S.pens S.a p.val.width e x

def levelMass (p : S.Small) (e : S.Expr) (x) := S.law p e x / S.t

def upperMass (p : S.Small) (e : S.Expr) (x : Threshold) := x.eval (S.levelMass p e)

def meetMass (p : S.Small) (e : S.Expr) (x : Threshold) (f : S.Expr) (y : Threshold) :=
  x.eval fun r => y.eval fun s => S.levelMass p (both e r f s) 0

/-- Prescribed fraction. -/
def one : S.Uno → ℝ
  | .wire p => S.wireMass p
  | .level p e x => S.upperMass p e x
  | .wireJoin p q => S.wireMass p + S.wireMass q - S.wireMass (p ⊓ q)
  | .levelMeet p e x f y => S.meetMass p e x f y
  | .levelJoin p e x f y =>
    S.upperMass p e x + S.upperMass p f y - S.meetMass p e x f y
  | .jetJoin p q _ j x =>
    S.upperMass p (askExpr j) x + S.wireMass q - S.upperMass q (askExpr j) x

abbrev Duo := PairTerm S.t

def two (d : S.Duo) := S.table S.t d / S.t^2

abbrev Label (I : Type) := Purify.Lab S.Uno S.Duo (fun _ => Empty) I

lemma budget {I} (i : I) : S.sheet.volOn (axis (K := K) i) = S.t * area S.a := by
  rw [Grid.sheet_axis, max_eq_left S.pos.le]

structure Scene (I : Type) [Fintype I] [DecidableEq (Coord I K)] where
  P : Presentation (Coord I K)
  r : Arithmetic P
  rigid : r.Rigid.{0,1} S.table
  C : Type 1
  [cat : Category.{0} C]
  [ab : Abelian C]
  [len : LengthInf C]
  [complete : SubobjectComplete C]
  [upperContinuous : SubobjectUpper C]
  [roof_complete : Length.Complete (LengthInf.Fin C)]
  almanac : Almanac C S.pens r
  amb : C
  grid : Realization P Finset.univ amb
  density_pos : 0 < grid.density
  entropy : EntropyLaw (almanac.flags grid S.page)

variable {I : Type} [Fintype I] [DecidableEq (Coord I K)]

instance [Nonempty I] : Nonempty (S.Scene I) := by
  obtain ⟨P, r, rigid, A, C, _, _, _, _, _, _, amb, grid, h, b⟩ := S.grid I
  exact ⟨⟨P, r, rigid, C, A C, amb, grid, by simp [h], b _⟩⟩

namespace Scene

attribute [instance] cat ab len complete upperContinuous roof_complete

variable {S} (G : S.Scene I)
  {i : I} {X Y : G.C} {K' M : Realization G.P (axis i) X}
  {N : Realization G.P (axis i) Y}

abbrev J := G.almanac.kit _ S.wide

def W (M : Realization G.P (axis i) X) (p : S.Small) := Grid.wire G.r M p S.a

lemma W_high (M : Realization G.P (axis i) X) :
    G.W M S.high = M.W S.sheet :=
  wire_H ..

lemma W_mono {p q : S.Small} (h : p ≤ q) : G.W M p ≤ G.W M q :=
  wire_mono _ _ h le_rfl

lemma W_inf (p q : S.Small) : G.W M p ⊓ G.W M q = G.W M (p ⊓ q) :=
  ((G.rigid _).wire_inf (by simp) _ _ _).symm

lemma good_W (p) :
    Good S.sheet (S.wireMass p) (fun ⦃_⦄ M => G.W (i := i) M p) := by
  have f : Profile S.sheet (S.wireMass p) (fun ⦃_⦄ M => G.W (i := i) M p) :=
    { le := fun M => (G.W_mono le_top).trans (G.W_high M).le
      push_le := fun h => h.push_wire ..
      mass := fun M => by
        rw [W, rsize_wire, wireMass, M.size_W, S.budget]
        field_simp [S.pos.ne'] }
  refine ⟨f, ?_⟩
  intro X Y K' M N q h
  apply (f.iff h).mpr
  simp only [W, Grid.wire, Arithmetic.wire, Realization.model_gauge, Realization.model_W,
    subGauge_push]
  rw [← Subobject.push_comp, h.map.comm_pole G.r (by simp), Subobject.push_comp, h.right]

def flag (M : Realization G.P (axis i) X) (p : S.Small) (e : S.Expr) :=
  e.eval (G.J.leaf M p)

def L (M : Realization G.P (axis i) X) (p : S.Small) (e : S.Expr) (x) :=
  ((G.flag M p e).level x).cut

lemma L_le (p e x) : G.L M p e x ≤ G.W M p :=
  ((G.flag M p e).level x).below

lemma L_jet_inf {q p : S.Small} (h : q ≤ p) (j : S.Jet) (x) :
    G.L M p (askExpr j) x ⊓ G.W M q = G.L M q (askExpr j) x :=
  (inf_comm ..).trans (G.J.restrict_jet M h _ _ _).symm

lemma L_both (p e x f y) :
    G.L M p e x ⊓ G.L M p f y = G.L M p (both e x f y) 0 := by
  simp [L, flag, both]

lemma profile_L (p e x) :
    Profile S.sheet (S.levelMass p e x) (fun ⦃_⦄ M => G.L (i := i) M p e x) where
  le M := (G.L_le ..).trans ((G.good_W p).le _)
  push_le h := G.J.push_leaf_eval h p e x
  mass M := by
    have eq := G.J.law M p S.u e x
    rw [UnderRoof.size_eq] at eq
    have g : rsize (G.L M p e x) = (M.density * area S.a) * S.law p e x := eq
    rw [g, M.size_W, S.budget, levelMass]
    field_simp [S.pos.ne']

lemma W_low (M : Realization G.P (axis i) X) : G.W M S.low = ⊥ :=
  wire_bot _ _ (by simp [low])

lemma L_const (p c x) :
    G.L M p (.const c) x = G.W M (if x ≤ c then p else S.low) := by
  rw [L, flag, Term.eval, Score.level_const]
  split
  · rfl
  · rw [W_low, UnderRoof.cut_bot]

lemma L_pin (p x) {d : Pole} (hd : d.IsPin ∧ 0 < d) :
    G.L M p (.atom (.pin d)) x = G.W M (down p hd.2 x) := by
  rw [L, flag, Term.eval, G.J.leaf_pin _ _ hd]; rfl

lemma L_invalid (p x) {d : Pole} (hd : ¬ (d.IsPin ∧ 0 < d)) :
    G.L M p (.atom (.pin d)) x = G.L M p (.const 0) x := by
  rw [L, flag, Term.eval, G.J.leaf_invalid _ _ hd]; rfl

lemma weight_L_inf (p e x f y) :
    Weight S.sheet (S.levelMass p (both e x f y) 0)
      (fun ⦃_⦄ M => G.L (i := i) M p e x ⊓ G.L M p f y) := by
  intro X M
  beta_reduce
  rw [L_both]
  exact (G.profile_L ..).mass _

lemma good_L (p e x) :
    Good S.sheet (S.levelMass p e x) (fun ⦃_⦄ M => G.L (i := i) M p e x) := by
  refine ⟨G.profile_L .., ?_⟩
  intro X Y K' M N q s
  exact ((G.profile_L ..).iff s).mpr (G.J.project s.map s.right p e x)


def upper (M : Realization G.P (axis i) X) (p : S.Small) (e : S.Expr) (x : Threshold) :=
  x.eval (G.L M p e)

lemma anti_L (p e) : Antitone (G.L M p e) :=
  fun _ _ l => (G.flag M p e).antitone l

lemma upper_inf (p e x) (A) :
    G.upper M p e x ⊓ A = x.eval (fun a => G.L M p e a ⊓ A) :=
  x.eval_inf _ (G.anti_L ..) _

lemma upper_jet_inf {p q : S.Small} (h : q ≤ p) (j x) :
    G.upper M p (askExpr j) x ⊓ G.W M q = G.upper M q (askExpr j) x := by
  simp only [upper_inf, G.L_jet_inf h]; rfl

lemma good_upper (p e x) :
    Good S.sheet (S.upperMass p e x) (fun ⦃_⦄ M => G.upper (i := i) M p e x) :=
  x.good _ (fun a ⦃_⦄ M => G.L M p e a) (G.good_L _ _) (fun _ _ => G.anti_L ..)

lemma good_meet (p e x f y) :
    Good S.sheet (S.meetMass p e x f y)
      (fun ⦃_⦄ M => G.upper (i := i) M p e x ⊓ G.upper M p f y) := by
  have r (a b) := (G.good_L (i := i) p e a).inf (G.good_L p f b) (G.weight_L_inf ..)
  simp_rw [upper_inf]
  refine x.good _ (fun a ⦃_⦄ M => G.L M p e a ⊓ G.upper M p f y) ?_
    (fun _ _ _ _ l => inf_le_inf (G.anti_L _ _ l) le_rfl)
  intro a
  simp_rw [inf_comm _ (G.upper ..), upper_inf, inf_comm _ (G.L _ p e a)]
  exact y.good _ (fun b ⦃_⦄ M => G.L M p e a ⊓ G.L M p f b) (r a)
    (fun _ _ _ _ l => inf_le_inf le_rfl (G.anti_L _ _ l))

def unary (M : Realization G.P (axis i) X) : S.Uno → Subobject X
  | .wire p => G.W M p
  | .level p e x => G.upper M p e x
  | .wireJoin p q => G.W M p ⊔ G.W M q
  | .levelMeet p e x f y => G.upper M p e x ⊓ G.upper M p f y
  | .levelJoin p e x f y => G.upper M p e x ⊔ G.upper M p f y
  | .jetJoin p q _ j x => G.upper M p (askExpr j) x ⊔ G.W M q

lemma good_unary (u) :
    Good S.sheet (S.one u) (fun ⦃_⦄ M => G.unary (i := i) M u) := by
  cases u with
  | wire => exact G.good_W _
  | level => exact G.good_upper ..
  | wireJoin p q =>
    refine (G.good_W p).sup_of_inf (G.good_W q) ?_
    intro X M
    beta_reduce; rw [W_inf]
    exact (G.good_W _).mass _
  | levelMeet => exact G.good_meet ..
  | levelJoin =>
    exact (G.good_upper ..).sup_of_inf (G.good_upper ..) (G.good_meet ..).weight
  | jetJoin p q h j x =>
    refine (G.good_upper p (askExpr j) x).sup_of_inf (G.good_W q) ?_
    intro X M
    beta_reduce; rw [G.upper_jet_inf h]
    exact (G.good_upper ..).mass _

section

variable {D : Finset (Coord I K)} {j : I}

def pair (i j : I) (M : Realization G.P D X) (d : S.Duo) : Subobject X :=
  G.r.pair M.model i j S.sheet d

lemma weight_pair (hi : axis i ⊆ D) (hj : axis j ⊆ D) (hne : i ≠ j) (d) :
    Weight S.sheet (S.two d) (fun ⦃_⦄ M => G.pair (D := D) i j M d) := by
  intro X M
  let T : Finset (Coord I K) := {(i, none), (j, none)}
  have hi' : (i, none) ∈ D := hi (by simp)
  have hj' : (j, none) ∈ D := hj (by simp)
  have sub : T ⊆ D := by simp [T, Finset.insert_subset_iff, hi', hj']
  have v : S.sheet.volOn T = S.t^2 := by
    simp [T, Box.volOn, Stage.sheet, hne, S.pos.le, pow_two]
  refine ((G.rigid M.model).size_pair hi' hj' hne S.pos rfl rfl d).trans ?_
  rw [Realization.model_density, M.size_W, Box.volOn_split sub, v, two]
  unfold T
  field_simp [S.pos.ne']

lemma pair_atom (hi : axis i ⊆ D) (hj : axis j ⊆ D) (M : Realization G.P D X)
    (b : Bool) (p : S.Small) :
    G.pair i j M (.atom (b,p)) =
      G.W (M.freeze (T := axis (cond b j i)) (by cases b <;> assumption) S.sheet) p :=
  (Grid.wire_freeze ..).symm

lemma good_pair (hi : axis i ⊆ D) (hj : axis j ⊆ D) (hne : i ≠ j) (d) :
    Good S.sheet (S.two d) (fun ⦃_⦄ M => G.pair (D := D) i j M d) := by
  induction d with
  | atom l =>
    obtain ⟨b,p⟩ := l
    have f : Good S.sheet (S.wireMass p)
        (fun ⦃_⦄ M => G.pair (D := D) i j M (.atom (b,p))) := by
      simp_rw [G.pair_atom hi hj]
      exact (G.good_W _).extend _
    exact { f with mass := fun M => G.weight_pair hi hj hne _ M }
  | inf d e ih jh => exact ih.inf jh (G.weight_pair hi hj hne (.inf d e))
  | sup d e ih jh => exact ih.sup jh (G.weight_pair hi hj hne (.sup d e))

end
end Scene

def support : S.Label I → Finset (Coord I K)
  | .one i _ => axis i
  | .many _ k => k.elim
  | .two i j _ => axis i ∪ axis j

open Classical in
def fraction {I} : S.Label I → ℝ
  | .one _ u => S.one u
  | .many _ k => k.elim
  | .two i j d => if i = j then 0 else S.two d

omit [Fintype I] in
lemma mem_support (l : S.Label I) (z : Coord I K) :
    z ∈ S.support l ↔ z.1 ∈ l.axes := by
  obtain ⟨i,k⟩ := z
  cases l with
  | many _ x => cases x
  | one | two => simp [support]

namespace Scene
variable {S} (G : S.Scene I)

open Classical in
def raw : (l : S.Label I) → Rule G.C G.P (S.support l)
  | .one _ u => fun ⦃_⦄ M => G.unary M u
  | .many _ k => k.elim
  | .two i j d => if i = j then fun ⦃_⦄ _ => ⊥ else fun ⦃_⦄ M => G.pair i j M d

def atlas : Atlas G.C G.P (S.Label I) S.sheet where
  support := S.support
  fraction := S.fraction
  raw := G.raw
  good l := by
    cases l with
    | one => exact G.good_unary _
    | many _ x => cases x
    | two i j d =>
      rw [raw, fraction]
      split
      · exact Good.bot
      · exact G.good_pair Finset.subset_union_left Finset.subset_union_right ‹_› d

def full := G.atlas.full G.grid

def solo (i) := G.grid.freeze (Finset.subset_univ (axis i)) S.sheet

lemma full_one (i) (u : S.Uno) :
    G.full (.one i u) = G.unary (G.solo i) u := rfl

lemma full_two {i j} (h : i ≠ j) (d : S.Duo) :
    G.full (.two i j d) = G.pair i j G.grid d := by
  change G.raw (.two i j d) (G.grid.freeze (Finset.subset_univ _) S.sheet) = _
  rw [raw, _root_.ite_eq_right h]
  change G.pair i j (G.grid.freeze (Finset.subset_univ (axis i ∪ axis j)) S.sheet) d = _
  rw [pair, Realization.freeze_model, G.r.pair_freeze G.grid.model (by simp) (by simp),
    Box.mix_self]
  rfl

lemma length_pos :
    0 < rsize (G.grid.W S.sheet) := by
  rw [Realization.size_W, ← Box.vol, Stage.sheet, sheet_volume]
  exact mul_pos G.density_pos (pow_pos (mul_pos (lt_max_of_lt_left S.pos) S.wide.area_pos) _)

end Scene
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift
