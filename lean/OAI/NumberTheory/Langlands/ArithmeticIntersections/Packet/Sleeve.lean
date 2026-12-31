module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsModel
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.ArrayBasic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import OAI.NumberTheory.Langlands.ArrayMaps
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

/-!
# The smaller word kit in chosen corners

Supplemental lemma for reading P1 results on horizontal extension in
the MS setting (:unit-corners etc). Any word kit induces the word kit
in unary corners of positive sizes. Thus e.g. after selecting epoch order
one may build the *corner* union completion also as a stabilization.
Nothing about heights is needed here.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Sleeve

open scoped Ac

@[expose] public section

variable (K : WordKit)

/-- Positive pieces, one per wire type. -/
structure Cutout where
  atWire (t : Tag) : (K.sys (.leaf t)).pred Mat.one
  pos (t : Tag) : 0 < (K.sys (.leaf t)).len (atWire t)

variable {K : WordKit} (d : Cutout K)

def Cutout.vol (X : Word) : ℝ :=
  ∏ i : X.pos, (K.sys (.leaf (X.lab i))).len (d.atWire (X.lab i))

def atIx (X : Word) (i : X.pos) : (Word.leaf (X.lab i)).Ar X :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim .., fun _ => rfl⟩

def Cutout.center (X : Word) : (K.sys X).pred Mat.one :=
  Finset.univ.inf fun i => K.cyl (atIx X i) (d.atWire (X.lab i))

def sheet (S : RawPP Mat) (a : Mat) (u : S.pred Mat.one) : S.pred a :=
  Finset.univ.inf fun i => S.pre (Mat.pr i) u

def Cutout.box (X : Word) (a : Mat) : (K.sys X).pred a :=
  sheet _ a (d.center X)

/-- `L` is exactly the word kit in these corners. -/
structure Kit (L : WordKit) where
  incl {X a} : (L.sys X).pred a → (K.sys X).pred a
  le_iff {X a} (p q : (L.sys X).pred a) : incl p ≤ incl q ↔ p ≤ q
  range_iff {X a} (p : (K.sys X).pred a) : (∃ q, incl q = p) ↔ p ≤ d.box X a
  map {X a b} (m : Mor a b) (p : (L.sys X).pred a) :
    incl ((L.sys X).map m p) = (K.sys X).map m (incl p)
  len {X a} (p : (L.sys X).pred a) : (L.sys X).len p = (K.sys X).len (incl p) / d.vol X
  extn {X Y : Word} (f : X.Ar Y) {a} (p : (L.sys X).pred a) :
    incl (L.cyl f p) = K.cyl f (incl p) ⊓ d.box Y a
  rect {X Y : Word} {a b} (p : (L.sys X).pred a) (q : (L.sys Y).pred b) :
    incl ((L.sys _).rect (L.cyl (X.inl Y) p) (L.cyl (X.inr Y) q)) =
      (K.sys _).rect (K.cyl (X.inl Y) (incl p)) (K.cyl (X.inr Y) (incl q))

end

variable {a b : Mat} {K : WordKit} (d : Cutout K)

-- Predicates below a fixed unary corner

private theorem sheet_one (S : PP Mat) (u : S.pred Mat.one) :
    sheet S Mat.one u = u := by
  have h : ∀ i : Idx Mat.one, Mat.pr i = aid Mat.one := by
    intro i
    apply Mat.ext; intro j k
    simp [Mat.get_pr, Subsingleton.elim i j]
  simp [sheet, h]

private theorem sheet_map (S : UnitPP ℝ) (u : S.pred Mat.one) (m : Mor a b) :
    sheet S a u ≤ S.pre m (sheet S b u) := by
  refine (S.block_le (Mat.byCoord a) _).2 fun i => S.map_le_iff.1 ?_
  refine (S.le_block (Mat.byCoord b) _).2 fun j => ?_
  change S.map (Mat.pr j) (S.map m (S.map (Mat.iota i) u)) ≤ u
  rw [← S.map_seq m, ← S.map_seq, Mat.entry]
  exact S.map_scalar_le _ _

abbrev Tenant (X : Word) (a : Mat) : Type := Set.Iic (d.box X a)

private def inward (X : Word) : RawPP Mat where
  pred := Tenant d X
  latt := inferInstance
  bound := inferInstance
  map m p := ⟨(K.sys X).map m p.1, (K.sys X).map_le_iff.2
    (p.2.trans (sheet_map _ _ _))⟩
  pre m q := ⟨(K.sys X).pre m q.1 ⊓ _, inf_le_right⟩

private theorem sound (X : Word) : (inward d X).Sound :=
  let M := (K.sys X).model
  ⟨{
    El a := M.subgroup (d.box X a)
    act m := AddMonoidHom.mk' (fun x => ⟨M.act m x.1, (M.mem_pre _ _ _).mp
      (M.mono (sheet_map _ _ _) x.2)⟩) (fun x y => Subtype.ext (map_add _ _ _))
    act_aid x := Subtype.ext (M.act_aid x.1)
    act_seq m n x := Subtype.ext (M.act_seq m n x.1)
    act_add m n x := Subtype.ext (M.act_add m n x.1)
    mem p x := M.mem p.1 x.1
    le_iff p q := ⟨fun h _ => M.mono h, fun h => (M.le_iff _ _).mpr
      fun _ hx => h ⟨_, M.mono p.2 hx⟩ hx⟩
    mem_top x := x.2
    mem_bot x := (M.mem_bot _).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    mem_inf p q x := M.mem_inf _ _ _
    mem_sup p q x := by
      refine (M.mem_sup _ _ _).trans ⟨?_, ?_⟩
      · rintro ⟨y, z, hy, hz, e⟩
        exact ⟨⟨_, M.mono p.2 hy⟩, ⟨_, M.mono q.2 hz⟩, hy, hz, Subtype.ext e⟩
      · rintro ⟨y, z, hy, hz, e⟩
        exact ⟨_, _, hy, hz, congrArg Subtype.val e⟩
    mem_map m p y := by
      refine (M.mem_map _ _ _).trans ⟨?_, ?_⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨⟨_, M.mono p.2 hx⟩, hx, Subtype.ext e⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨_, hx, congrArg Subtype.val e⟩
    mem_pre m q x := (M.mem_inf _ _ _).trans <| (and_iff_left x.2).trans (M.mem_pre _ _ _)
    mem_neg p x := M.mem_neg _ _
  }⟩

namespace Cutout

variable {X Y : Word}

public theorem vol_pos (X : Word) : 0 < d.vol X :=
  Finset.prod_pos fun _ _ => d.pos _

private theorem atIx_trans (f : X.Ar Y) (i : X.pos) :
    K.cyl f (K.cyl (atIx X i) (d.atWire (X.lab i))) =
    K.cyl (atIx Y (f i)) (d.atWire (Y.lab (f i))) := by
  have aux {t} (e : (Word.leaf t).Ar Y) (ht : Y.lab (f i) = t) (h : e () = f i) :
      K.cyl e (d.atWire t) = K.cyl (atIx Y (f i)) (d.atWire (Y.lab (f i))) := by
    subst t
    rw [show e = atIx Y (f i) from Ctx.Emb.ext (by rintro ⟨⟩; exact h)]
  rw [← K.cyl_seq]
  exact aux _ (f.lab i) rfl

private theorem le_center (f : X.Ar Y) (p : _) :
    p ≤ K.cyl f (d.center X) ↔ ∀ i, p ≤ K.cyl (atIx Y (f i)) (d.atWire (Y.lab (f i))) := by
  simp [center, (K.cyl f).app_finset_inf, atIx_trans]

private theorem le_home (p : _) :
    p ≤ d.center Y ↔ ∀ i, p ≤ K.cyl (atIx Y i) (d.atWire (Y.lab i)) := by
  simp [center]

private theorem cyl_box (f : X.Ar Y) :
    K.cyl f (d.box X a) = sheet _ a (K.cyl f (d.center X)) := by
  simp [box, sheet, (K.cyl f).app_finset_inf]

private theorem box_le (f : X.Ar Y) : d.box Y a ≤ K.cyl f (d.box X a) := by
  rw [cyl_box]
  exact Finset.inf_mono_fun fun _ _ => (K.sys Y).pre_mono _
    ((d.le_center _ _).2 fun i => (d.le_home _).1 le_rfl _)

private theorem box_surj (f : X.Ar Y) (h : Function.Surjective f) :
    K.cyl f (d.box X a) ≤ d.box Y a := by
  rw [cyl_box]
  refine Finset.inf_mono_fun fun _ _ => (K.sys Y).pre_mono _ ((d.le_home _).2 fun i => ?_)
  obtain ⟨i, rfl⟩ := h i
  exact (d.le_center _ _).1 le_rfl _

private theorem vol_surj (f : X.Ar Y) (h : Function.Surjective f) :
    d.vol X = d.vol Y := by
  apply Fintype.prod_equiv (Equiv.ofBijective f ⟨f.injective, h⟩)
  intro i
  erw [Equiv.ofBijective_apply, f.lab]

private theorem center_pair (X Y : Word) :
    d.center (X.pair Y) =
      K.cyl (X.inl Y) (d.center X) ⊓ K.cyl (X.inr Y) (d.center Y) := by
  apply eq_of_forall_le_iff
  intro p
  rw [d.le_home, le_inf_iff, d.le_center, d.le_center]
  exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨ha, hb⟩ i => by
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i⟩

private theorem box_pair (X Y : Word) :
    d.box (X.pair Y) a = K.cyl (X.inl Y) (d.box X a) ⊓ K.cyl (X.inr Y) (d.box Y a) := by
  rw [cyl_box, cyl_box, box, d.center_pair]
  apply eq_of_forall_le_iff
  intro p
  simp [sheet, PP.pre_inf, forall_and]

private theorem vol_pair (X Y : Word) : d.vol (X.pair Y) = d.vol X * d.vol Y :=
  Fintype.prod_sum_type _

private theorem center_leaf (t : Tag) : d.center (.leaf t) = d.atWire t := by
  exact (show d.center (.leaf t) =
    Finset.univ.inf (fun _ : Unit => K.cyl (Word.refl (.leaf t)) (d.atWire t)) from rfl).trans
    (by simp)

private theorem vol_leaf (t : Tag) :
    d.vol (.leaf t) = (K.sys (.leaf t)).len (d.center (.leaf t)) := by
  rw [d.center_leaf]
  change (∏ _ : Unit, _) = _
  simp

private theorem le_sheet (S : PP Mat) (p : S.pred a) (u : S.pred Mat.one) :
    p ≤ sheet S a u ↔ ∀ i, S.map (Mat.pr i) p ≤ u :=
  S.le_block (Mat.byCoord a) _

private theorem cols_sheet (S : PP Mat) (u : S.pred Mat.one) :
    S.cols b (sheet S a u) = sheet S (Mat.prod a b) u := by
  apply eq_of_forall_le_iff
  intro p
  rw [S.le_cols, le_sheet]
  simp only [le_sheet, ← S.map_seq, Mat.col_pr]
  exact ⟨fun h => Mat.prodCases fun i j => h j i, fun h _ _ => h _⟩

private theorem rows_sheet (S : PP Mat) (u : S.pred Mat.one) :
    S.rows a (sheet S b u) = sheet S (Mat.prod a b) u := by
  apply eq_of_forall_le_iff
  intro p
  rw [S.le_rows, le_sheet]
  simp only [le_sheet, ← S.map_seq, Mat.row_pr]
  exact ⟨fun h => Mat.prodCases fun i j => h i j, fun h _ _ => h _⟩

private theorem len_fold (S : UnitPP ℝ) (p : S.pred a) (u : S.pred Mat.one) :
    S.len (S.rect p u) = S.len (p ⊓ sheet S a u) := by
  have h : S.rows a u = S.cols Mat.one (sheet S a u) := by
    rw [cols_sheet, ← rows_sheet, sheet_one]
  rw [RawPP.rect, h, ← S.cols_inf, S.len.cols]
  simp

-- Cylinders inside the corners

private def raise (f : X.Ar Y) (p : Tenant d X a) : Tenant d Y a :=
  ⟨K.cyl f p.1 ⊓ _, inf_le_right⟩

private def fee (p : Tenant d X a) : ℝ := (K.sys X).len p.1 / d.vol X

private theorem raise_top (f : X.Ar Y) : d.raise (a := a) f ⊤ = ⊤ :=
  Subtype.ext (inf_eq_right.mpr (d.box_le f))

private theorem raise_seq {Z : Word} (f : X.Ar Y) (g : Y.Ar Z) (p : Tenant d X a) :
    d.raise (f.seq g) p = d.raise g (d.raise f p) := by
  apply Subtype.ext
  simp [raise, K.cyl_seq, inf_assoc, inf_eq_right.mpr (d.box_le g)]

private theorem fee_one (t : Tag) (p : Tenant d X a) :
    d.fee (d.raise (X.inl (.leaf t)) p) = d.fee p := by
  simp only [fee, raise]
  rw [d.box_pair, ← inf_assoc, inf_eq_left.mpr ((K.cyl _).mono p.2),
    d.cyl_box, ← len_fold, K.len_rect, d.vol_pair, ← d.vol_leaf]
  exact mul_div_mul_right _ _ (d.vol_pos _).ne'

private theorem fee_raise (f : X.Ar Y) (p : Tenant d X a) :
    d.fee (d.raise f p) = d.fee p := by
  induction h : Fintype.card Y.pos - Fintype.card X.pos using Nat.strong_induction_on
      generalizing X with
  | h n ih =>
    by_cases hs : Function.Surjective f
    · simp only [fee, raise]
      rw [inf_eq_left.mpr (((K.cyl f).mono p.2).trans (d.box_surj f hs)), K.len_cyl,
        d.vol_surj f hs]
    unfold Function.Surjective at hs
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    let Z := Word.leaf (Y.lab i)
    let g : (X.pair Z).Ar Y :=
      ⟨Sum.elim f (fun _ => i), by
        rintro (x | x) (y | y) e
        · exact congrArg Sum.inl (f.injective e)
        · exact absurd e (hi x)
        · exact absurd e.symm (hi y)
        · rfl, by
        rintro (x | x)
        · exact f.lab x
        · rfl⟩
    have hc : Fintype.card (X.pair Z).pos = Fintype.card X.pos + 1 := by
      change Fintype.card (X.pos ⊕ Unit) = _
      simp
    have hk : Fintype.card Y.pos - Fintype.card (X.pair Z).pos < n := by
      have := Fintype.card_le_of_injective g g.injective
      omega
    rw [show f = (X.inl Z).seq g from rfl, raise_seq, ih _ hk g _ rfl]
    exact d.fee_one _ _

private theorem fee_top (X : Word) : d.fee (⊤ : Tenant d X Mat.one) = 1 := by
  obtain ⟨i⟩ := X.ne
  rw [← d.raise_top (atIx X i), d.fee_raise]
  change (K.sys _).len (d.box _ _) / _ = _
  rw [box, sheet_one, ← d.vol_leaf, div_self (d.vol_pos _).ne']

private def floorSys (X : Word) : UnitPP ℝ where
  toRawPP := inward d X
  sound := sound d X
  len := {
    val := d.fee
    bot := by
      intro a
      change (K.sys X).len ⊥ / _ = 0
      rw [(K.sys X).len.bot, zero_div]
    add m p := by
      let S := K.sys X
      change S.len p.1 / _ =
        S.len (p.1 ⊓ (S.pre m ⊥ ⊓ d.box X _)) / _ + S.len (S.map m p.1) / _
      rw [← add_div, ← inf_assoc, inf_eq_left.mpr (inf_le_of_left_le p.2), ← S.len.add]
  }
  strict := by
    intro a p q h
    exact div_lt_div_of_pos_right ((K.sys X).strict h) (d.vol_pos X)
  len_one := d.fee_top X

-- It suffices to preserve meets, lengths, pullbacks.
private def ofMeets (S T : UnitPP ℝ)
    (g : ∀ {a}, S.pred a → T.pred a)
    (ht : ∀ {a}, @g a ⊤ = ⊤) (hb : ∀ {a}, @g a ⊥ = ⊥)
    (hi : ∀ {a} (p q : S.pred a), g (p ⊓ q) = g p ⊓ g q)
    (hl : ∀ {a} (p : S.pred a), T.len (g p) = S.len p)
    (hp : ∀ {a b} (m : Mor a b) q, g (S.pre m q) = T.pre m (g q)) :
    S.Hom T :=
  have force {a} {p q : T.pred a} (h : q ≤ p) (e : T.len p = T.len q) : p = q := by
    by_contra hn
    exact (T.strict (lt_of_le_of_ne h (Ne.symm hn))).ne e.symm
  have mo {a} : Monotone (@g a) := by
    intro p q h
    exact inf_eq_left.mp (by rw [← hi, inf_eq_left.mpr h])
  { app := g
    app_top := ht
    app_bot := hb
    app_inf := hi
    app_pre := hp
    app_sup p q := by
      apply force (sup_le (mo le_sup_left) (mo le_sup_right))
      apply add_right_cancel (b := T.len (g p ⊓ g q))
      rw [T.len.sup_add_inf, ← hi, hl, hl, hl, hl, S.len.sup_add_inf]
    app_map m p := by
      apply force (T.map_le_iff.mpr (by rw [← hp]; exact mo (S.le_pre_map m p)))
      apply add_left_cancel (a := T.len (g p ⊓ T.pre m ⊥))
      rw [← T.len.add, ← hb, ← hp, ← hi, hl, hl, hl, ← S.len.add]
  }

private def floorCyl (f : X.Ar Y) : (d.floorSys X).Hom (d.floorSys Y) :=
  ofMeets _ _ (d.raise f) (d.raise_top f)
    (by
      intro a
      apply Subtype.ext
      change K.cyl f ⊥ ⊓ _ = ⊥
      simp)
    (by
      intro a p q
      apply Subtype.ext
      change K.cyl f (p.1 ⊓ q.1) ⊓ _ = (K.cyl f p.1 ⊓ _) ⊓ (K.cyl f q.1 ⊓ _)
      rw [(K.cyl f).app_inf]
      rw [inf_inf_inf_comm (K.cyl f p.1) (d.box _ _), inf_idem])
    (d.fee_raise f)
    (by
      intro a b m q
      apply Subtype.ext
      change K.cyl f ((K.sys X).pre m q.1 ⊓ _) ⊓ _ =
        (K.sys Y).pre m (K.cyl f q.1 ⊓ _) ⊓ _
      rw [(K.cyl f).app_inf, (K.cyl f).app_pre, (K.sys Y).pre_inf, inf_assoc,
        inf_eq_right.mpr (d.box_le f), inf_assoc,
        inf_eq_right.mpr (show d.box Y a ≤ (K.sys Y).pre m (d.box Y b) from sheet_map _ _ _)])

-- Since maps are literal, rectangle membership on smaller tests is direct.
private theorem raised_rect_le (p : (d.floorSys X).pred a) (q : (d.floorSys Y).pred b)
    (r : (d.floorSys (X.pair Y)).pred (Mat.prod a b)) :
    r ≤ (d.floorSys _).rect (d.floorCyl (X.inl Y) p) (d.floorCyl (X.inr Y) q) ↔
      r.1 ≤ (K.sys _).rect (K.cyl (X.inl Y) p.1) (K.cyl (X.inr Y) q.1) := by
  rw [RawPP.rect, RawPP.rect]
  rw [le_inf_iff, le_inf_iff]
  rw [(d.floorSys _).le_cols, (d.floorSys _).le_rows, (K.sys _).le_cols, (K.sys _).le_rows]
  exact and_congr
    (forall_congr' fun j => @le_inf_iff _ _ ((d.floorSys _).map (Mat.col j) r).1 _ _ |>.trans
      (and_iff_left ((d.floorSys _).map (Mat.col j) r).2))
    (forall_congr' fun i => @le_inf_iff _ _ ((d.floorSys _).map (Mat.row i) r).1 _ _ |>.trans
      (and_iff_left ((d.floorSys _).map (Mat.row i) r).2))

private theorem raised_rect (p : (d.floorSys X).pred a) (q : (d.floorSys Y).pred b) :
    ((d.floorSys _).rect (d.floorCyl (X.inl Y) p) (d.floorCyl (X.inr Y) q)).1 =
      (K.sys _).rect (K.cyl (X.inl Y) p.1) (K.cyl (X.inr Y) q.1) := by
  have h : (K.sys _).rect (K.cyl (X.inl Y) p.1) (K.cyl (X.inr Y) q.1) ≤ d.box (X.pair Y) _ := by
    apply le_trans ((K.sys _).rect_mono ((K.cyl _).mono p.2) ((K.cyl _).mono q.2))
    simp [box_pair, cyl_box, RawPP.rect, cols_sheet, rows_sheet]
  exact le_antisymm ((d.raised_rect_le _ _ _).1 le_rfl)
    ((d.raised_rect_le p q ⟨_, h⟩).2 le_rfl)

private def kit : WordKit where
  sys := d.floorSys
  cyl := d.floorCyl
  cyl_refl p := by
    apply Subtype.ext
    change K.cyl (Word.refl _) p.1 ⊓ _ = _
    rw [K.cyl_refl, inf_eq_left.mpr p.2]
  cyl_seq f g _ p := d.raise_seq f g p
  len_cyl f _ p := d.fee_raise f p
  len_rect p q := by
    change (K.sys _).len ((d.floorSys _).rect _ _).1 / d.vol _ =
      (K.sys _).len p.1 / _ * ((K.sys _).len q.1 / _)
    rw [d.raised_rect, K.len_rect, d.vol_pair, div_mul_div_comm]

end Cutout

public theorem exists_kit : ∃ L, Nonempty (Kit d L) :=
  ⟨d.kit, ⟨{
    incl p := p.1
    le_iff _ _ := Iff.rfl
    range_iff p := ⟨by rintro ⟨q, rfl⟩; exact q.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
    map _ _ := rfl
    len _ := rfl
    extn _ _ _ := rfl
    rect p q := d.raised_rect p q
  }⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Sleeve
