module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RoofEquiv
public import OAI.NumberTheory.BirchSwinnertonDyer.Upper


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject

universe v u

namespace BSD.P2.Grid

open SharedCat Ops

variable {I K : Type} [Fintype K] {P : Presentation (Coord I K)}

section

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] [SubobjectComplete C]
  {X : C} {i : I} {M : Realization P (axis i) X} {pens : K → Pencil}
  {r : Arithmetic P} {p : Pole} {a : K → ℚ}

open Classical in
/-- Leaf interpretation in unary law comparison. Invalid pin gives zero. -/
def readLeaf (jets : (k : K) → (pens k).Point → Score (UnderRoof (canopy r M p a))) :
    Marker pens → Score (UnderRoof (canopy r M p a))
  | .pin d => if h : d.IsPin ∧ 0 < d then depth r M p a h.2 else 0
  | .jet k z => jets k z

end

variable (C : Type u) [Category.{v} C] [Abelian C] [LengthInf C]
  [SubobjectComplete C] [Length.Complete (LengthInf.Fin C)]

structure JetKit (pens : K → Pencil) (r : Arithmetic P) (a : K → ℚ) where
  jet {X : C} {i : I} (M : Realization P (axis i) X) (p) (k : K) :
    (pens k).Point → Score (UnderRoof (canopy r M p a))
  jet_bounds {X : C} {i : I} (M : Realization P (axis i) X) (p k z) :
    Score.const 0 ≤ jet M p k z ∧ jet M p k z ≤ Score.const (a k)
  reference_law (u : Factorial) {X : C} {i : I} (M : Realization P (axis i) X) (p)
      (e : Term (Marker pens)) (t) :
    size ((e.eval (readLeaf (jet M p))).level t) =
      (M.density * area a) * reference u pens a p.width e t
  restrict_jet {X : C} {i : I} (M : Realization P (axis i) X)
      {q p : Pole} (h : q ≤ p) (k z t) :
    ((jet M q k z).level t).cut =
      wire r M q a ⊓ ((jet M p k z).level t).cut
  push_jet {X Y : C} {i : I} {M : Realization P (axis i) X}
      {N : Realization P (axis i) Y} {f : X ⟶ Y} (h : Intertwines M N f) (p k z t) :
    push f ((jet M p k z).level t).cut ≤ ((jet N p k z).level t).cut
  reflect_jet {X Y : C} {i : I} {M : Realization P (axis i) X}
      {N : Realization P (axis i) Y} {f : X ⟶ Y} [Mono f]
      (h : Intertwines M N f) (p k z t) :
    wire r M p a ⊓ pull f ((jet N p k z).level t).cut ≤
      ((jet M p k z).level t).cut
  projection {X Y : C} {i : I} {M : Realization P (axis i) X}
      {N : Realization P (axis i) Y} {f : X ⟶ Y}
      (h : Intertwines M N f) (epi : ∀ B, push f (M.W B) = N.W B)
      (p) (e : Term (Marker pens)) (t) :
    push f ((e.eval (readLeaf (jet M p))).level t).cut =
      ((e.eval (readLeaf (jet N p))).level t).cut

variable {C} {X Y : C} {i : I} {pens : K → Pencil}
  {r : Arithmetic P} {a : K → ℚ}

namespace JetKit

variable (J : JetKit C pens r a)

section Unary

variable (M : Realization P (axis i) X) (p : Pole)

lemma bounded_jet (k z) : (J.jet M p k z).Bounded :=
  ⟨_,_,J.jet_bounds M p k z⟩

def leaf := readLeaf (J.jet M p)

@[simp] lemma leaf_jet (k z) : J.leaf M p (.jet k z) = J.jet M p k z := rfl

lemma leaf_pin {d : Pole} (h : d.IsPin ∧ 0 < d) :
    J.leaf M p (.pin d) = depth r M p a h.2 :=
  _root_.dite_eq_left h

lemma leaf_invalid {d : Pole} (h : ¬ (d.IsPin ∧ 0 < d)) :
    J.leaf M p (.pin d) = 0 :=
  _root_.dite_eq_right h

lemma bounded_leaf (m) : (J.leaf M p m).Bounded := by
  cases m with
  | pin _ =>
    simp only [leaf,readLeaf]
    split
    · exact depth_bounded ..
    · exact Score.Bounded.zero
  | jet k z => exact J.bounded_jet M p k z

lemma law (u : Factorial) (e : Term (Marker pens)) (t) :
    size ((e.eval (J.leaf M p)).level t) =
      (M.density * area a) * reference u pens a p.width e t :=
  J.reference_law u M p e t

end Unary

end JetKit

/-! ## Score calculus directly on ambient cuts -/

section
variable {R : Roof X} {S : Roof Y}

/-- Ambient subobject comparison to a level of flag sum. -/
lemma le_add_cut_iff {v w : Score (UnderRoof R)} {t} {T : Subobject X} :
    T ≤ ((v+w).level t).cut ↔
      ∀ a b : ℝ, a+b < t → T ≤ (v.level a).cut ⊔ (w.level b).cut := by
  constructor
  · intro h a b hab
    exact h.trans (UnderRoof.le_iff.mp (Score.level_add_le_sup hab.le))
  · intro h
    let x : UnderRoof R := ⟨T,(h (t-1) 0 (by linarith)).trans
      (sup_le (v.level _).below (w.level _).below)⟩
    change x ≤ _
    exact Score.le_level_add_iff.mpr h

/-- Strict-level upper bound. -/
lemma strict_add_cut_le_iff {v w : Score (UnderRoof R)} {t} {T : Subobject X} :
    ((v+w).strict t).cut ≤ T ↔
      ∀ a b : ℝ, t < a+b → (v.level a).cut ⊓ (w.level b).cut ≤ T := by
  let x : UnderRoof R := ⟨R.cut ⊓ T,by simp⟩
  have eq (y : UnderRoof R) : y.cut ≤ T ↔ y ≤ x := by simp [UnderRoof.le_iff,x,y.below]
  rw [eq,Score.strict_add_le_iff]
  simp_rw [← eq]
  rfl

omit [Length.Complete (LengthInf.Fin C)] in
lemma le_level_cut {v : Score (UnderRoof R)} {t} {T : Subobject X}
    (h : ∀ s < t, T ≤ (v.level s).cut) : T ≤ (v.level t).cut := by
  rw [v.left]
  obtain ⟨s,hs⟩ := exists_lt t
  let x : UnderRoof R := ⟨T,(h s hs).trans (v.level s).below⟩
  change x ≤ _
  exact le_iInf₂ fun u hu ↦ UnderRoof.le_iff.mpr (h u hu)

omit [Length.Complete (LengthInf.Fin C)] in
lemma push_const_cut {f : X ⟶ Y} (hf : push f R.cut ≤ S.cut) (c t : ℝ) :
    push f (((Score.const c : Score (UnderRoof R)).level t).cut) ≤
      ((Score.const c : Score (UnderRoof S)).level t).cut := by
  rw [Score.level_const,Score.level_const]; split
  · exact hf
  · simp

lemma push_eval {α : Type*} {v : α → Score (UnderRoof R)} {w : α → Score (UnderRoof S)}
    {f : X ⟶ Y} (hf : push f R.cut ≤ S.cut)
    (h : ∀ i t, push f ((v i).level t).cut ≤ ((w i).level t).cut)
    (e : Term α) (t) :
    push f ((e.eval v).level t).cut ≤ ((e.eval w).level t).cut := by
  induction e generalizing t with
  | atom i => exact h i t
  | const => exact push_const_cut hf _ _
  | shift _ _ ih => simpa using ih _
  | scale _ c ih =>
    simp only [Term.eval]
    rcases le_or_gt c 0 with h|h
    · rw [Score.scale_of_nonpos _ h,Score.scale_of_nonpos _ h]
      exact push_const_cut hf _ _
    · rw [Score.level_scale _ h,Score.level_scale _ h]
      exact ih _
  | inf _ _ ih jh =>
    simp only [Term.eval,Score.level_inf,UnderRoof.cut_inf]
    exact le_inf ((push_mono _ inf_le_left).trans (ih _))
      ((push_mono _ inf_le_right).trans (jh _))
  | add _ _ ih jh =>
    simp only [Term.eval]
    apply le_add_cut_iff.mpr
    intro a b hab
    refine (push_mono f (le_add_cut_iff.mp le_rfl a b hab)).trans ?_
    rw [push_sup]
    exact sup_le_sup (ih _) (jh _)

end

/-! ## All-axis entropy -/

/-- Read either a reference marker, or a general depth flag. -/
abbrev Query (pens : K → Pencil) := Marker pens ⊕ {d : Pole // 0 < d}

namespace JetKit

variable (J : JetKit C pens r a)
  {M : Realization P (axis i) X} {N : Realization P (axis i) Y}
  {f : X ⟶ Y}

lemma push_leaf (h : Intertwines M N f) (p m t) :
    push f ((J.leaf M p m).level t).cut ≤ ((J.leaf N p m).level t).cut := by
  cases m with
  | pin d =>
    by_cases hd : d.IsPin ∧ 0 < d
    · rw [J.leaf_pin _ _ hd,J.leaf_pin _ _ hd,depth_cut,depth_cut]
      exact h.push_wire ..
    · rw [J.leaf_invalid _ _ hd,J.leaf_invalid _ _ hd]
      exact push_const_cut (R := canopy r M p a) (S := canopy r N p a) (h.push_wire r p a) 0 _
  | jet k z => exact J.push_jet h p k z t

lemma push_leaf_eval (h : Intertwines M N f) (p) (e : Term (Marker pens)) (t) :
    push f ((e.eval (J.leaf M p)).level t).cut ≤ ((e.eval (J.leaf N p)).level t).cut :=
  push_eval (v := J.leaf M p) (w := J.leaf N p) (h.push_wire r p a) (J.push_leaf h p) e t

/-- Epiprojection on all marker expressions. -/
lemma project (h : Intertwines M N f) (epi : ∀ B, push f (M.W B) = N.W B)
    (p) (e : Term (Marker pens)) (t) :
    push f ((e.eval (J.leaf M p)).level t).cut = ((e.eval (J.leaf N p)).level t).cut :=
  J.projection h epi p e t

def query (M : Realization P (axis i) X) (p) :
    Query pens → Score (UnderRoof (canopy r M p a))
  | .inl m => J.leaf M p m
  | .inr d => depth r M p a d.prop

lemma bounded_query (p m) : (J.query M p m).Bounded := by
  cases m
  · exact J.bounded_leaf ..
  · exact depth_bounded ..

lemma push_query (h : Intertwines M N f) (p m t) :
    push f ((J.query M p m).level t).cut ≤ ((J.query N p m).level t).cut := by
  cases m
  · exact J.push_leaf h ..
  · simp only [query,depth_cut]; exact h.push_wire ..

end JetKit

section
variable {R S : Roof X} (h : R = S)

def recast : Score (UnderRoof R) → Score (UnderRoof S) :=
  fun v ↦ h ▸ v

omit [Length.Complete (LengthInf.Fin C)] in
lemma recast_cut (v) (t) :
    ((recast h v).level t).cut = (v.level t).cut := by
  cases h; rfl

omit [Length.Complete (LengthInf.Fin C)] in
lemma recast_bounded (v) : (recast h v).Bounded ↔ v.Bounded := by
  cases h; rfl

lemma recast_eval {α : Type*} (v : α → Score (UnderRoof R)) (e : Term α) :
    recast h (e.eval v) = e.eval (fun m ↦ recast h (v m)) := by
  cases h; rfl

end

variable (C) in
structure Almanac (pens : K → Pencil) (r : Arithmetic P) where
  kit (a : K → ℚ) (h : Wide a) : JetKit C pens r a
  widen {X : C} {i : I} (M : Realization P (axis i) X) (p : Pole)
    {a b : K → ℚ} (h : Wide a) (le : a ≤ b) (k z t) :
    (((kit a h).jet M p k z).level t).cut ≤
      (((kit b (h.mono le)).jet M p k z).level t).cut

namespace Almanac

variable (A : Almanac C pens r) [DecidableEq (Coord I K)]
  [Fintype I] (M : Realization P Finset.univ X) (π : Page I K)

/-- Simultaneous flags on the axes. -/
def flags (m : I × Query pens) : Score (UnderRoof (M.roof π.box)) :=
  recast (canopy_freeze r M _ π)
    ((A.kit _ (π.wide m.1)).query (M.freeze (Finset.subset_univ (axis m.1)) π.box)
      (π.x m.1 • Pole.H) m.2)

lemma cut (i m t) :
    ((A.flags M π (i,m)).level t).cut =
      (((A.kit _ (π.wide i)).query
        (M.freeze (Finset.subset_univ (axis i)) π.box) (π.x i • Pole.H) m).level t).cut :=
  recast_cut ..

lemma bounded (m) : (A.flags M π m).Bounded := by
  rw [flags,recast_bounded]
  exact JetKit.bounded_query ..

end Almanac

def FullGrid (pens : K → Pencil) (table : PairTable) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq (Coord I K)],
    ∃ (P : Presentation (Coord I K)) (r : Arithmetic P),
    r.Rigid.{0,1} table ∧
    ∃ A : (C : Type 1) → [Category.{0} C] → [Abelian C] → [LengthInf C] →
        [SubobjectComplete C] → [SubobjectUpper C] → [Length.Complete (LengthInf.Fin C)] → Almanac C pens r,
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : LengthInf C)
      (_ : SubobjectComplete C) (_ : SubobjectUpper C)
      (_ : Length.Complete (LengthInf.Fin C))
      (X : C) (M : Realization P Finset.univ X),
      M.density = 1 ∧ ∀ π, EntropyLaw ((A C).flags M π)

end BSD.P2.Grid

end OAI.NumberTheory.BirchSwinnertonDyer
