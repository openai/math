module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink.Epic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

/-- Strict activation/shrink at unchanged base. -/
structure Pinch (C : Context) (X Y : Ribbon) : Prop extends X.Restrict Y where
  same : X.base = Y.base
  hx : X.Valid C
  hy : Y.Valid C
  gap : ∀ i ∈ Y.leaves, i ∉ X.leaves → (Y.star.spoke i).mass < Y.width i

lemma Shrink.pinch {X Y : Ribbon} (s : X.Shrink Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Pinch C X Y where
  toRestrict := s.restrict
  same := s.base
  hx := hx
  hy := hy
  gap _ hi h := (h (s.leaves ▸ hi)).elim

namespace Pinch

/-- Widen old leaves, making both stars fat simultaneously. -/
def widen (X Y : Ribbon) (i) :=
  if i ∈ X.leaves then max (X.raised i) (Y.raised i) else X.width i

def fee (X Y : Ribbon) (v : Place ℚ) : ℝ :=
  max ((X.reset v (widen X Y)).resetFee v X.width)
    ((Y.reset v (widen X Y)).resetFee v Y.width)

section
variable {X Y : Ribbon} (s : Pinch C X Y)

include s

lemma axes : X.axes C ⊆ Y.axes C :=
  fun _ h => h.imp (fun e => s.star.1 e) (by rw [s.same]; exact id)

lemma width : X.width = Y.width := by ext; simp [Ribbon.width, s.same]

omit s in
lemma old_x {i} (hi : i ∈ X.leaves) :
    X.scale ≤ widen X Y i - (X.star.spoke i).mass :=
  (X.gap_raised hi).trans (by rw [widen,ite_eq_left hi]; gcongr; exact le_max_left ..)

lemma old_y {i} (hi : i ∈ X.leaves) :
    Y.scale ≤ widen X Y i - (Y.star.spoke i).mass :=
  (Y.gap_raised (s.leaves hi)).trans (by rw [widen,ite_eq_left hi]; gcongr; exact le_max_right ..)

def src (s : Pinch C X Y) (v : Place ℚ) : Leg C X where
  hx := s.hx
  v := v
  b := widen X Y
  le := fun i => by
    unfold widen
    split
    · exact (X.le_raised i).trans (le_max_left ..)
    exact le_rfl
  fixed _ := fun h => ite_eq_right h
  fat := by
    intro i hi
    rw [star_reset, width_reset]
    exact sub_pos.mp (s.hx.pos.trans_le (old_x hi))
  q := fee X Y v
  pay := le_max_left ..

def dst (s : Pinch C X Y) (v : Place ℚ) : Leg C Y where
  hx := s.hy
  v := v
  b := widen X Y
  le := s.width ▸ (s.src v).le
  fixed := fun i h => by
    rw [widen, ite_eq_right (fun e => h (s.leaves e)), s.width]
  fat := by
    intro i hi
    rw [star_reset, width_reset]
    by_cases e : i ∈ X.leaves
    · exact sub_pos.mp (s.hy.pos.trans_le (s.old_y e))
    rw [widen, ite_eq_right e, s.width]
    exact s.gap _ hi e
  q := fee X Y v
  pay := le_max_right ..

abbrev twin (s : Pinch C X Y) : Twin C Y :=
  ⟨s.dst .two, s.dst (.infinite ()), by simp [dst, Place.two]⟩

lemma across (v) : (s.dst v).R.Restrict (s.src v).Y := by
  change Restrict ((Y.reset ..).rectangle) (X.reset ..)
  refine ⟨P3.Stars.Aster.le_root ?_ s.root.symm ?_, s.root.symm, s.coeff.symm, ?_⟩
  · rw [face_rectangle, star_reset, star_reset, ← s.root]
    exact Finset.singleton_subset_iff.mpr X.star.root_mem
  · simp
  · intro i
    change (Y.reset ..).base i ≤ _
    rw [base_reset, base_reset, s.same, s.width]
    exact le_rfl

lemma from_link (v) : Link C (s.dst v).R X :=
  (s.src v).linkAny (s.dst v).hr (s.across v)

abbrev acrossMap (v : Place ℚ) {a : Pole (Place ℚ)}
    (ka : (X.wide C).High a)
    (ha : (s.dst v).cost ≤ deg ((s.dst v).lower a)) :=
  (res C (s.dst v).R X).onE ((s.dst v).rect_le.trans ha) ka
    ((s.src v).allowsAny (s.dst v).hr (s.across v) _)

lemma across_res (v) {a} (ka : (X.wide C).High a) (ha) :
    s.acrossMap v ka ha ≫ (res C X Y).onE ka ((s.dst v).high ha)
      ((s.fits s.hx s.hy).refl _) = (s.dst v).drop ha := by
  rw [acrossMap, Hom.onE_onE, Hom.congr_onE ((s.from_link v).comp (s.link s.hx s.hy))]

/-- Tame epicity structure by two rectangles. -/
def epic (s : Pinch C X Y) : Epic (res C X Y) where
  fits := s.fits s.hx s.hy
  ceil := max (X.wide C).ceil s.twin.roof
  x := le_max_left ..
  y := s.twin.le_roof.trans (le_max_right ..)
  split h :=
    have k := (le_max_left ..).trans h
    have t := (le_max_right ..).trans h
    ⟨s.twin.leftLift t ≫ s.acrossMap .two k (s.twin.left t) +
      s.twin.rightLift t ≫ s.acrossMap (.infinite ()) k (s.twin.right t), by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc (s.twin.rightLift t),
          across_res, across_res]
        exact s.twin.total t⟩
end

/-! ## Estimates -/

section

variable {X Y : I → Ribbon}

def Fresh (u : I → ℝ) (X Y : I → Ribbon) : Prop :=
  ExpLin (fun x : Fringe Y => u x.1.1)
    (fun x => let i := x.1.1; let j := x.1.2
              if j ∈ (X i).leaves then 0 else
                ((Y i).width j - ((Y i).star.spoke j).mass)⁻¹)

lemma Fresh.reindex (h : Fresh u X Y) {K : Type} {v : K → ℝ} (r : K → I)
    (p : Lin v (fun k => u (r k))) :
    Fresh v (fun k => X (r k)) (fun k => Y (r k)) :=
  let t (x : Fringe (fun k => Y (r k))) : Fringe Y := ⟨(r x.1.1, x.1.2), x.2⟩
  (ExpLin.comp h t).mono (p.comp (fun x : Fringe (fun k => Y (r k)) => x.1.1))

lemma Fresh.shrink (u : I → ℝ) (s : ∀ i, (X i).Shrink (Y i)) :
    Fresh u X Y :=
  (ExpLin.const _ 0).congr fun x => (ite_eq_left ((s _).leaves ▸ x.2)).symm

structure Test (u : I → ℝ) (X Y : I → Ribbon) : Prop where
  hx : Geo u X
  hy : Geo u Y
  card : ExpLin u (fun i => (Y i).leaves.card)
  fresh : Fresh u X Y

namespace Test

variable (t : Test u X Y)
include t

lemma b :
    ExpLin (fun x : I × ℝ => u x.1) (fun x => widen (X x.1) (Y x.1) x.2) := by
  exact ((t.hx.raised.max t.hy.raised).ite (fun x : I × ℝ => x.2 ∈ (X x.1).leaves)
    t.hx.widths).congr (fun x => by rfl)

variable (s : ∀ i, Pinch C (X i) (Y i)) {v : I → Place ℚ}

include s

lemma xcard : ExpLin u (fun i => (X i).leaves.card) :=
  t.card.of_le' fun i => by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact Finset.card_le_card (s i).leaves

lemma q (hv : ExpLin u (fun i => (v i).sizeR)) :
    ExpLin u (fun i => fee (X i) (Y i) (v i)) :=
  ((t.hx.reset hv t.b).resetFee (t.xcard s) hv t.hx.widths).max
    ((t.hy.reset hv t.b).resetFee t.card hv t.hy.widths)

lemma src (hv : ExpLin u (fun i => (v i).sizeR)) :
    Leg.Basic u (fun i => (s i).src (v i)) := by
  refine ⟨hv,t.b,t.q s hv,?_⟩
  unfold Gapped
  refine (t.hx.inv_scale.comp (fun x : Fringe X => x.1.1)).of_le' ?_
  rintro ⟨⟨i,j⟩,hj⟩
  have e := old_x (X := X i) (Y := Y i) hj
  simp only [Leg.Y, Pinch.src, width_reset, star_reset]
  rw [abs_of_pos (inv_pos.mpr ((s i).hx.pos.trans_le e))]
  exact inv_anti₀ (s i).hx.pos e

lemma dst (hv : ExpLin u (fun i => (v i).sizeR)) :
    Leg.Basic u (fun i => (s i).dst (v i)) := by
  refine ⟨hv,t.b,t.q s hv,?_⟩
  unfold Gapped
  have hf := ExpLin.abs t.fresh
  refine ((t.hy.inv_scale.comp (fun x : Fringe Y => x.1.1)).max hf).of_le' ?_
  rintro ⟨⟨i,j⟩,hj⟩
  simp only [Leg.Y, Pinch.dst, width_reset, star_reset]
  split
  next h =>
    apply le_max_of_le_left
    have e := (s i).old_y h
    rw [abs_of_pos (inv_pos.mpr ((s i).hy.pos.trans_le e))]
    exact inv_anti₀ (s i).hy.pos e
  next h =>
    rw [widen, ite_eq_right h, (s i).width]
    exact le_max_right ..

lemma twin : Twin.Basic u (fun i => (s i).twin) :=
  ⟨t.dst s (.const ..),t.dst s (.const ..)⟩

lemma ceil : ExpLin u (fun i => (s i).epic.ceil) :=
  (t.hx.ceil (t.xcard s) C).max ((t.twin s).roof t.hy t.card)

end Test

variable (hx : Ctrl C u X) (hy : Ctrl C u Y) (s : ∀ i, Pinch C (X i) (Y i))
  (g : Fresh u X Y)
include hx hy g

private lemma test : Test u X Y := ⟨hx.toGeo,hy.toGeo,hy.leaves_card.expLin,g⟩

private lemma across_cheap (v)
    {a} (ha : SmallPole Place.sizeR u a) (k : ∀ i, ((X i).wide C).High (a i))
    (h : ∀ i, ((s i).dst v).cost ≤ deg (((s i).dst v).lower (a i))) :
    Cheap C u (fun i => (Y i).axes C) (fun i => (s i).acrossMap v (k i) (h i)) := by
  have t := test hx hy g
  have hv := ExpLin.const u v.sizeR
  have d := t.dst s (v := fun _ => v) hv
  have r := (t.src s (v := fun _ => v) hv).resAny hx (d.R hy) (fun i => (s i).across v)
  refine ⟨?_,r.here.onE (d.lower ha) ha _ _ _⟩
  exact fun i => (((s i).src v).overAny ((s i).dst v).hr ((s i).across v)
    ((s i).dst v).ar (s i).axes).onE _ _ _

lemma cheap {a} (ha : SmallPole Place.sizeR u a) (h : ∀ i, (s i).epic.ceil ≤ deg (a i)) :
    Cheap C u (fun i => (Y i).axes C) (fun i => ((s i).epic.split (h i)).section_) :=
  have t i : (s i).twin.roof ≤ deg (a i) := (le_max_right ..).trans (h i)
  have k i := (s i).epic.x.trans (h i)
  have e := (test hx hy g).twin s
  ((e.leftLift hy ha t).comp
    (across_cheap hx hy s g .two ha k fun i => (s i).twin.left (t i))).add
  ((e.rightLift hy ha t).comp
    (across_cheap hx hy s g (.infinite ()) ha k fun i => (s i).twin.right (t i)))

lemma tame : Epic.Tame C.tame Place.sizeR u (fun i => (s i).epic) := by
  intro K v r p
  refine ⟨((((test hx hy g).ceil s).moderate).comp r).mono p, ?_⟩
  intro a ha h
  obtain ⟨_,pr,sv,l⟩ := ((boost_poly v).and ((boost_lin v).and p.boost)).exists
  exact (cheap (hx.reindex r l) (hy.reindex r l) (fun i => s (r i)) (g.reindex r l)
    (ha.mono sv.poly) h).tame.mono pr

end
end Pinch
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
