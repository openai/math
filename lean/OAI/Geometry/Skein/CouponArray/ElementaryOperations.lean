import OAI.Geometry.Skein.CouponArray.CouponCriterion
import OAI.Geometry.Skein.CouponArray.SupportWindows

/-!
Cutting a marked grid into rows and columns factors its operation through elementary slices.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CouponArray _root_.CategoryTheory

structure GridCondition (X : ArraySystem) where
  holds {P a} : X.atP P a → Prop
  pull {P Q a} (x : X.atP P a) (r : Q ⟶ P) : holds x → holds (X.pull r x)

variable {X : ArraySystem} {P : Topology.Prism} {a b : ArrayIdx}

namespace GridCondition

def any (X : ArraySystem) : GridCondition X where
  holds _ := True
  pull _ _ := id

def Under (s t : GridCondition X) : Prop := ∀ {P a} {x : X.atP P a}, s.holds x → t.holds x

def Core (s : GridCondition X) (y : X.atP P b) (x : X.atP P a) (p : BarFamily P a b) :=
  s.holds x ∧ p.Full ∧ X.act p x = y ∧
  ∀ {d} (w : X.atP P d) (f : BarFamily P d b), s.holds w → X.act f w = y →
    ∃! g, Bar.seq g p = f ∧ X.act g w = x

def Split (t s : GridCondition X) :=
  s.Under t ∧ ∀ {P b} (y : X.atP P b), t.holds y →
    ∃ (a : ArrayIdx) (x : X.atP P a) (p : BarFamily P a b), s.Core y x p

structure Slices (s : GridCondition X) (x : X.atP P a) where
  count : ℕ
  shape : ArrayIdx
  restriction (i : Fin count) : BarFamily P a shape
  inert (i) : (restriction i).Inert
  good (i) : s.holds (X.act (restriction i) x)
  cover (c : Cell a) : ∃! i, ∃ j, (restriction i).hit c j
  factor {Q d} (r : Q ⟶ P) (f : BarFamily Q a d) :
    s.holds (X.act f (X.pull r x)) →
      ∃! i, ∃ g, ((restriction i).pull r).seq g = f

def Slice (t s : GridCondition X) :=
  s.Under t ∧ ∀ {P a} (x : X.atP P a), t.holds x →
    Nonempty (s.Slices x)

end GridCondition

variable (G : GridSplitting X)

def row : GridCondition X where
  holds := G.Row
  pull _ _ := G.row_pull _ _

def singleRow : GridCondition X where
  holds {_ a} x := G.Row x ∧ a.2 = 1
  pull _ _ h := ⟨G.row_pull _ _ h.1, h.2⟩

-- Use inductive to recover dimensions.
inductive IsGeneratingRow : {a : ArrayIdx} → X.atP P a → Prop
  | intro {m} {x : X.atP P (m,1)} (h : G.GeneratingRow x) : IsGeneratingRow x

lemma IsGeneratingRow.spec {m} {x : X.atP P (m, 1)} : IsGeneratingRow G x → G.GeneratingRow x := by
  rintro ⟨h⟩
  exact h

def generatingRow : GridCondition X where
  holds := IsGeneratingRow G
  pull _ _ h := by cases h with | intro h => exact .intro (G.generatingRow_pull _ _ h)

def singleCell : GridCondition X where
  holds {_ a} x := IsGeneratingRow G x ∧ a.1 = 1
  pull _ _ h := ⟨(generatingRow G).pull _ _ h.1, h.2⟩

lemma generatingRow_under_singleRow : (generatingRow G).Under (singleRow G) := by
  rintro _ _ _ ⟨h⟩
  exact ⟨G.generatingRow_isRow _ h, rfl⟩

lemma dim_last {x : X.atP P a} (h : (singleCell G).holds x) : a = (1, 1) :=
  Prod.ext h.2 (generatingRow_under_singleRow G h.1).2

/-! ## Vertical split -/

variable {l m n : ℕ}

abbrev rows (m : ℕ) (v : VerticalBar (Height P) l n) : BarFamily P (m, l) (m, n) :=
  .rows _ _ v

private lemma rows_factor (x : X.atP P (m, l)) (v : VerticalBar (Height P) l n)
    (hx : G.Row x) (hv : v.Full)
    (w : X.atP P a) (f : BarFamily P a (m, n)) (hw : G.Row w)
    (e : X.act f w = X.act (rows m v) x) :
    ∃ p : VerticalBar (Height P) a.2 l, p.Inert ∧ p.seq v = f.vertical ∧
      X.act (b := (m, l)) ⟨f.horizontal, p⟩ w = x := by
  obtain ⟨k, p, v', hp, hv', d⟩ := f.vertical.trim
  let r : BarFamily P a (m, k) := ⟨f.horizontal, p⟩
  have hr := G.row_act r w hp hw
  have s : r.seq (rows m v') = f := Bar.ext (HorizontalBar.seq_id _) d
  rw [← s, ← X.act_act] at e
  have : k = l := G.length v' v _ _ hv' hv hr hx e
  subst k
  obtain ⟨u, t⟩ := G.vertical_unique v' v _ _ hv' hv hr hx e
  subst v'
  exact ⟨p, hp, d, t⟩

lemma row_vt (w : X.atP P a) (f : BarFamily P a b)
    (hw : G.Row w) (hx : G.Row (X.act f w)) :
    f.vertical.Inert := by
  obtain ⟨p, hp, d, _⟩ := rows_factor G _ (.id _ _) hx Incidence.Full.id w f hw
    (X.act_id _).symm
  exact d ▸ hp.seq .id

lemma rows_core (x : X.atP P (m, l)) (v : VerticalBar (Height P) l n)
    (hx : G.Row x) (hv : v.Full) :
    (row G).Core (X.act (rows m v) x) x (rows m v) := by
  refine ⟨hx, ⟨Incidence.Full.id, hv⟩, rfl, ?_⟩
  intro d w f hw e
  obtain ⟨p, hp, d, t⟩ := rows_factor G x v hx hv w f hw e
  refine ⟨⟨f.horizontal, p⟩, ⟨Bar.ext (HorizontalBar.seq_id _) d, t⟩, ?_⟩
  rintro g ⟨s, k⟩
  have hg := row_vt G w g hw (k.symm ▸ hx)
  exact Bar.ext
    (g.horizontal.seq_id.symm.trans (congrArg Bar.horizontal s))
    (VerticalBar.cancel_after hg hp ((congrArg Bar.vertical s).trans d.symm))

lemma rows_split : (GridCondition.any X).Split (row G) := by
  refine ⟨fun _ => trivial, ?_⟩
  rintro P ⟨m, n⟩ y _
  obtain ⟨l, v, x, hv, hx, rfl⟩ := G.vertical y
  exact ⟨_, x, rows m v, rows_core G x v hx hv⟩

abbrev columns (g : HorizontalBar (Disk P) m n) : BarFamily P (m, 1) (n, 1) :=
  .columns _ g 1

lemma columns_seq (p : HorizontalBar (Disk P) l m) (q : HorizontalBar (Disk P) m n) :
    (columns p).seq (columns q) = columns (p.seq q) :=
  Bar.ext rfl (VerticalBar.id_seq _)

lemma is_columns (w : X.atP P (m, 1)) (f : BarFamily P (m, 1) (n, 1))
    (hw : G.Row w) (hx : G.Row (X.act f w)) :
    columns f.horizontal = f :=
  Bar.ext rfl (row_vt G w f hw hx).end_eq.symm

private lemma cols_factor (x : X.atP P (l, 1)) (g : HorizontalBar (Disk P) l n)
    (hx : G.GeneratingRow x) (hg : g.Full)
    (w : X.atP P (m, 1)) (f : BarFamily P (m, 1) (n, 1)) (hw : G.GeneratingRow w)
    (e : X.act f w = X.act (columns g) x) :
    ∃ p : BarFamily P (m, 1) (l, 1), p.Inert ∧ p.seq (columns g) = f ∧ X.act p w = x := by
  have col := is_columns G w f (G.generatingRow_isRow _ hw)
    (e.symm ▸ G.row_act (columns g) x .id (G.generatingRow_isRow _ hx))
  obtain ⟨k, p, g', hp, hg', d⟩ := f.horizontal.trim
  have h' : G.GeneratingRow (X.act (columns p) w) := by
    obtain ⟨u, rfl⟩ := hp
    exact G.generatingRow_pick _ w hw
  rw [← col, ← d, ← columns_seq, ← X.act_act] at e
  obtain ⟨u, s, t⟩ := G.permutation g' g _ x hg' hg h' hx e
  refine ⟨columns (p.seq (.pick _ u.toEmbedding)), ⟨hp.seq ⟨_, rfl⟩, .id⟩, ?_, ?_⟩
  · rw [columns_seq, HorizontalBar.assoc, s, d, col]
  · rw [← columns_seq, ← X.act_act]; exact t

lemma inert_of_generatingRows (w : X.atP P a) (f : BarFamily P a b)
    (hw : IsGeneratingRow G w) (hx : IsGeneratingRow G (X.act f w)) : f.Inert := by
  rcases a with ⟨m, z⟩
  obtain rfl : z = 1 := (generatingRow_under_singleRow G hw).2
  have hw := IsGeneratingRow.spec G hw
  rcases b with ⟨n, z⟩
  obtain rfl : z = 1 := (generatingRow_under_singleRow G hx).2
  obtain ⟨p, hp, e, _⟩ := cols_factor G _ (.id _ _) (IsGeneratingRow.spec G hx) Incidence.Full.id w f hw
    (X.act_id _).symm
  exact e ▸ hp.seq (show (Bar.id _ _ _).Inert from .id)

lemma columns_core (x : X.atP P (l, 1)) (g : HorizontalBar (Disk P) l n)
    (hx : G.GeneratingRow x) (hg : g.Full) :
    (generatingRow G).Core (X.act (columns g) x) x (columns g) := by
  refine ⟨.intro hx, ⟨hg, Incidence.Full.id⟩, rfl, ?_⟩
  rintro ⟨m, z⟩ w f hw e
  obtain rfl : z = 1 := (generatingRow_under_singleRow G hw).2
  have hw := IsGeneratingRow.spec G hw
  obtain ⟨p, hp, d, t⟩ := cols_factor G x g hx hg w f hw e
  refine ⟨p, ⟨d, t⟩, ?_⟩
  rintro p' ⟨s, k⟩
  have i := inert_of_generatingRows G w p' (.intro hw) (k.symm ▸ IsGeneratingRow.intro hx)
  exact Bar.ext
    (HorizontalBar.cancel_after disk_away_self i.1 hp.1 hg (congrArg Bar.horizontal (s.trans d.symm)))
    (VerticalBar.cancel_after i.2 hp.2 (congrArg Bar.vertical (s.trans d.symm)))

lemma columns_split : (singleRow G).Split (generatingRow G) := by
  refine ⟨generatingRow_under_singleRow G, ?_⟩
  rintro P ⟨n, z⟩ y ⟨h, e⟩
  change z = 1 at e
  subst z
  obtain ⟨l, g, x, hg, hx, rfl⟩ := G.horizontal y h
  exact ⟨_, x, columns g, columns_core G x g hx hg⟩

private lemma verticalBar_one_hit (i j : Fin n) (v : Fin 1) :
    (VerticalBar.one (Height P) i).hit j v ↔ j = i := by
  obtain rfl : v = 0 := Subsingleton.elim ..
  exact Iff.rfl

lemma row_factor (f : BarFamily P (m, n) (l, 1)) (h : f.vertical.Inert) :
    ∃! i, ∃ g, (rows m (.one _ i)).seq g = f := by
  obtain ⟨i, p, _⟩ := h.left 0
  refine ⟨i, ⟨columns f.horizontal, Bar.ext (HorizontalBar.id_seq _) ((VerticalBar.seq_id _).trans
    (h.is_one p).symm)⟩, ?_⟩
  rintro j ⟨g, rfl⟩
  obtain ⟨v, t, _⟩ := p
  exact ((verticalBar_one_hit ..).mp t).symm

lemma slices_single : (row G).Slice (singleRow G) := by
  refine ⟨fun h => h.1, ?_⟩
  rintro P ⟨m, n⟩ x hx
  refine ⟨⟨n, (m, 1), fun i => rows m (.one _ i), fun _ => ⟨.id, ⟨_, rfl⟩⟩,
    fun i => ⟨G.row_act _ x ⟨_, rfl⟩ hx, rfl⟩,
    fun c => ⟨c.2, ⟨(c.1, 0), rfl, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro i ⟨k, _, p⟩
    exact ((verticalBar_one_hit ..).mp p).symm
  · rintro Q ⟨l, y⟩ r f ⟨h, e⟩
    change y = 1 at e
    subst y
    exact row_factor f (row_vt G _ f (G.row_pull _ x hx) h)

lemma col_factor (f : BarFamily P (m, 1) (1, 1)) (h : f.Inert) :
    ∃! i, ∃ g, (columns (.one _ i)).seq g = f := by
  obtain ⟨i, p, _⟩ := h.1.left 0
  refine ⟨i, ⟨.id .., (Bar.seq_id _).trans
    (Bar.ext (h.1.is_one p).symm h.2.end_eq.symm)⟩, ?_⟩
  rintro j ⟨g, rfl⟩
  obtain ⟨_, t, _⟩ := p
  exact (show i = j from t).symm

lemma slices_last : (generatingRow G).Slice (singleCell G) := by
  refine ⟨fun h => h.1, ?_⟩
  rintro P ⟨m, y⟩ x hx
  obtain rfl : y = 1 := (generatingRow_under_singleRow G hx).2
  refine ⟨⟨m, (1, 1), fun i => columns (.one _ i), fun _ => ⟨⟨_, rfl⟩, .id⟩,
    fun i => ⟨.intro (G.generatingRow_pick _ x (IsGeneratingRow.spec G hx)), rfl⟩,
    fun c => ⟨c.1, ⟨(0, c.2), rfl, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro i ⟨_, p, _⟩
    exact (show c.1 = i from p).symm
  · intro Q d r f h
    obtain rfl := dim_last G h
    exact col_factor f (inert_of_generatingRows G _ f ((generatingRow G).pull x r hx) h.1)

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

/-! Lift splitting and slicing lemmas to lists with decorations. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CouponArray _root_.CategoryTheory

namespace GridCondition

variable {X : ArraySystem} {s t : GridCondition X} {H : Decoration}
variable {P Q : Topology.Prism} {a b : ArrayIdx} {A B C : ArrayFamily}

abbrev All (s : GridCondition X) (x : X.Arrays P A) := ∀ i, s.holds (x i)

lemma all_pullArrays (s : GridCondition X) (x : X.Arrays P A) (r : Q ⟶ P) (h : s.All x) :
    s.All (X.pullArrays r x) :=
  fun _ => s.pull _ _ (h _)

private lemma core_phrase
    (v : DecoratedBar H P a b) {y : X.atP P b} {x : X.atP P a}
    (c : s.Core y x v.bar) (w : X.Arrays P C) (hw : s.All w)
    (f : Component H P C b) (ef : X.act f.decoratedBar.bar (w f.src) = y) :
    ∃! g : Component H P C a, g.tailBy v = f ∧ X.act g.decoratedBar.bar (w g.src) = x := by
  rcases f with ⟨i, f⟩
  obtain ⟨p, ⟨e, h⟩, u⟩ := c.2.2.2 (w i) f.bar (hw i) ef
  obtain ⟨g, rfl, eg⟩ := v.factor_before c.2.1 f p e
  refine ⟨⟨i, g⟩, ⟨congrArg (Component.mk i) eg, h⟩, ?_⟩

  rintro ⟨j, g'⟩ ⟨e', h'⟩
  change (⟨j, g'.seq v⟩ : Component H P C b) = ⟨i, f⟩ at e'
  injection e'
  subst j
  have eq : g'.seq v = f := by apply eq_of_heq; assumption
  exact congrArg (Component.mk i) (v.cancel_before c.2.1 (eq.trans eg.symm)
    (u _ ⟨congrArg DecoratedBar.bar eq, h'⟩))

lemma split_operation (split : t.Split s)
    (H : Decoration) (y : X.Arrays P B) (hy : t.All y) :
    ∃ (A : ArrayFamily) (x : X.Arrays P A) (p : ArrayMap H P A B),
      s.All x ∧ p.Linear ∧ p.Exhaust ∧ X.mapArrays p x = y ∧
      ∀ {C} (w : X.Arrays P C) (f : ArrayMap H P C B),
        s.All w → X.mapArrays f w = y →
          ∃! g, ArrayMap.seq g p = f ∧ X.mapArrays g w = x := by
  choose a x bar hx using fun j => split.2 _ (hy j)
  let A : ArrayFamily := ⟨B.idx, a⟩
  let p : ArrayMap H P A B := ⟨fun j => ⟨j, .plain H (bar j)⟩⟩
  refine ⟨A, x, p, fun j => (hx j).1,
    ArrayMap.linear_of_injective (by intro i j; exact id), ?_,funext fun j => (hx j).2.2.1,?_⟩
  · rintro ⟨i, d⟩
    obtain ⟨e, h⟩ := (hx i).2.1.hits d
    exact ⟨⟨i, e⟩, d, h, rfl⟩
  · intro C w f hw ef
    choose g hg u using fun j =>
      core_phrase (p.decoratedBar j) (hx j) w hw (f.part j) (congrFun ef j)
    refine ⟨⟨g⟩, ⟨ArrayMap.ext fun j => (hg j).1, funext fun j => (hg j).2⟩, ?_⟩
    rintro k ⟨ek, hk⟩
    exact ArrayMap.ext fun j => u j (k.part j)
      ⟨congrArg (fun q : ArrayMap H P C B => ArrayMap.part q j) ek, congrFun hk j⟩

variable (H : Decoration) {x : X.Arrays P A} (sl : ∀ i, s.Slices (x i))

private def splitShapes : ArrayFamily :=
  ⟨A.idx.rows (fun i => (sl i).count), fun j => (sl j.1).shape⟩

private def sliceOperation : ArrayMap H P A (splitShapes sl) :=
  ⟨fun j => ⟨j.1, .plain H ((sl j.1).restriction j.2)⟩⟩

private lemma slice_linear : (sliceOperation H sl).Linear := by
  rintro c ⟨⟨i, j⟩, d⟩ ⟨⟨i', j'⟩, d'⟩ h h'
  apply ArrayMap.unique_hit h h'
  rcases h with ⟨p, h, rfl⟩
  rcases h' with ⟨p', h', e⟩
  change (⟨i, p⟩ : A.Cells) = ⟨i', p'⟩ at e
  cases e
  obtain rfl : j = j' := ((sl i).cover p).unique ⟨d, h⟩ ⟨d', h'⟩
  rfl

private lemma slice_exhaust : (sliceOperation H sl).Exhaust := by
  rintro ⟨i, d⟩
  obtain ⟨j, ⟨c, h⟩, _⟩ := (sl i).cover d
  exact ⟨⟨⟨i, j⟩, c⟩, d, h, rfl⟩

private lemma slice_phrase
    (r : Q ⟶ P) (f : Component H Q A b)
    (h : s.holds (X.act f.decoratedBar.bar (X.pull r (x f.src)))) :
    ∃! g, ((sliceOperation H sl).pull r).precompose g = f := by
  rcases f with ⟨i, f⟩
  obtain ⟨j, ⟨p, e⟩, u⟩ := (sl i).factor r f.bar h
  let v (l : (splitShapes sl).idx) := ((sliceOperation H sl).pull r).decoratedBar l
  have hv : (v ⟨i, j⟩).bar.Inert := ((sl i).inert j).pull r
  obtain ⟨g, _, eg⟩ := (v ⟨i, j⟩).factor_after hv f p e
  refine ⟨⟨⟨i, j⟩, g⟩, congrArg (Component.mk i) eg, ?_⟩
  rintro ⟨⟨i', j'⟩, g'⟩ e'
  change (⟨i', (v ⟨i', j'⟩).seq g'⟩ : Component H Q A b) = ⟨i, f⟩ at e'
  injection e'
  subst i'
  have eq : (v ⟨i,j'⟩).seq g' = f := by apply eq_of_heq; assumption
  have : j' = j := u j' ⟨_, congrArg DecoratedBar.bar eq⟩
  subst j'
  exact congrArg (Component.mk (A := splitShapes sl) ⟨i, j⟩) ((v _).cancel hv (eq.trans eg.symm))

lemma slice_operation (slice : t.Slice s)
    (H : Decoration) (x : X.Arrays P A) (hx : t.All x) :
    ∃ (B : ArrayFamily) (p : ArrayMap H P A B),
      s.All (X.mapArrays p x) ∧ p.Linear ∧ p.Exhaust ∧ p.Select ∧
      ∀ {Q C} (r : Q ⟶ P) (f : ArrayMap H Q A C),
        s.All (X.mapArrays f (X.pullArrays r x)) → ∃! g, (p.pull r).seq g = f := by
  let sl := fun i => (slice.2 (x i) (hx i)).some
  refine ⟨_, sliceOperation H sl, fun j => (sl j.1).good j.2,
    slice_linear H sl, slice_exhaust H sl,
    fun j => ⟨(sl j.1).inert j.2, fun _ _ _ => rfl⟩, ?_⟩
  intro Q C r f h
  choose g hg u using fun i => slice_phrase H sl r (f.part i) (h i)
  refine ⟨⟨g⟩, ArrayMap.ext hg, ?_⟩
  intro k e
  exact ArrayMap.ext fun i => u i _ (congrArg (fun q : ArrayMap H Q A C => q.part i) e)

end GridCondition

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
