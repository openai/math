import OAI.Geometry.Skein.SeamGrammar.MarkedLift
import OAI.Geometry.Skein.SeamGrammar.WordEvaluation

/-!
Assigning values to marked inputs extends the interpretation of unmarked seam words and respects
substitution.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Function _root_.CategoryTheory Category

universe u u' v

open Inset

variable {C : Type u} [WordGrammar C] {c : C} {x y : TermContext C}

theorem KeyFree.substitute {t : Expr y c} (ht : KeyFree t) {f : x ⟶ y} (hf : KeyFreeHom f) :
    KeyFree (Inset.substitute t f) :=
  ht.sub hf f.apart

theorem KeyColors.allDrop (L : KeyColors C) (k : Key C) (x : TermContext C) :
    KeyFreeHom (L.drop k x) :=
  fun i => keyFree_var (L.extendContext k x) i.succ

theorem KeyFreeHom.lift {f : x ⟶ y} (hf : KeyFreeHom f) (L : KeyColors C) (k : Key C) :
    KeyFreeHom (L.lift k f) := by
  intro i
  cases i using Fin.cases with
  | zero => exact keyFree_var (L.extendContext k x) (first x)
  | succ i => exact (hf i).substitute (L.allDrop k x)

namespace KeyColors
variable (L : KeyColors C) (k j : Key C)

abbrev switch (x : TermContext C) :
    L.extendContext k (L.extendContext j x) ⟶ L.extendContext j (L.extendContext k x) :=
  Inset.switch id (L.color k) (L.color j) x

theorem allSwitch (x : TermContext C) :
    KeyFreeHom (L.switch k j x) := by
  intro i
  let u := L.extendContext k (L.extendContext j x)
  cases i using Fin.cases with
  | zero => exact keyFree_var u (first x).succ
  | succ i =>
    cases i using Fin.cases with
    | zero => exact keyFree_var u (first (L.extendContext j x))
    | succ i => exact keyFree_var u i.succ.succ

theorem lift_plug (x : TermContext C) :
    L.lift j (L.plug k x) =
      L.plug k (L.extendContext j x) ≫ L.switch k j x :=
  Inset.lift_plug id (L.color k) (L.key k _) (L.color j) x

theorem plug_lift (f : x ⟶ y) :
    L.plug k x ≫ L.lift k f = f ≫ L.plug k y :=
  Inset.plug_lift id (L.color k) (L.key k _) (x := x) (y := y) f

end KeyColors

variable {D : Type u'} [SubstitutionSystem.{v} D]

structure PartialInterpretation (π : C → D) where
  term {x : TermContext C} {c : C} (t : Expr x c) (ht : KeyFree t) :
    SubstitutionSystem.Term (x.post π) (π c)
  support {x : TermContext C} {c : C} (t : Expr x c) (ht) :
    SubstitutionSystem.used (term t ht) = t.used
  variable_eq (x : TermContext C) (i) :
    term (.var x i) (keyFree_var x i) = SubstitutionSystem.var (x.post π) i
  substitution {x y : TermContext C} {c : C} (t : Expr y c) (ht : KeyFree t)
      (f : ∀ i, Expr x (y.color i)) (p : ∀ i, KeyFree (f i)) (hf k) :
    term (t.sub f hf) (ht.sub p hf) =
      SubstitutionSystem.sub (term t ht) (fun i => term (f i) (p i)) k

variable {π : C → D}
namespace PartialInterpretation
variable (M : PartialInterpretation π)

def arrow (f : x ⟶ y) (hf : KeyFreeHom f) : x.post π ⟶ y.post π where
  term i := M.term _ (hf i)
  apart := by simp only [M.support]; exact f.apart

theorem term_substitute (t : Expr y c) (ht : KeyFree t) (f : x ⟶ y) (hf : KeyFreeHom f) :
    M.term (substitute t f) (ht.substitute hf) =
      substitute (M.term t ht) (M.arrow f hf) :=
  M.substitution _ _ _ _ _ (M.arrow f hf).apart

variable (L : KeyColors C) (k : Key C)

theorem arrow_drop (x : TermContext C) :
    M.arrow (L.drop k x) (L.allDrop k x) = drop π (L.color k) x :=
  TermContext.hom_ext fun i => M.variable_eq (L.extendContext k x) i.succ

theorem arrow_lift (f : x ⟶ y) (hf : KeyFreeHom f) :
    M.arrow (L.lift k f) (hf.lift L k) = lift π (L.color k) (M.arrow f hf) := by
  apply TermContext.hom_ext
  intro i
  cases i using Fin.cases with
  | zero => exact M.variable_eq (L.extendContext k x) (first x)
  | succ i =>
    have e := M.term_substitute _ (hf i) _ (L.allDrop k x)
    rw [M.arrow_drop] at e
    exact e

theorem arrow_switch (j) (x : TermContext C) :
    M.arrow (L.switch k j x) (L.allSwitch k j x) = switch π (L.color k) (L.color j) x := by
  apply TermContext.hom_ext
  intro i
  let u := L.extendContext k (L.extendContext j x)
  cases i using Fin.cases with
  | zero => exact M.variable_eq u (first x).succ
  | succ i =>
    cases i using Fin.cases with
    | zero => exact M.variable_eq u (first (L.extendContext j x))
    | succ i => exact M.variable_eq u i.succ.succ

end PartialInterpretation

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Function _root_.CategoryTheory Category

universe u u' v

open Inset

variable {C : Type u} [WordGrammar C] {c : C} {x y : TermContext C}
variable {D : Type u'} [SubstitutionSystem.{v} D] {π : C → D}

abbrev Values (π : C → D) (L : KeyColors C) :=
  (k : Key C) → SubstitutionSystem.Term TermContext.nil (π (L.color k))

abbrev insertKey {L : KeyColors C} (w : Values π L) (k : Key C) (x : TermContext C) :
    x.post π ⟶ (L.extendContext k x).post π :=
  plug π (L.color k) (w k) x

namespace PartialInterpretation
variable {L : KeyColors C}

inductive Realizes (M : PartialInterpretation π) (w : Values π L) :
    {x : TermContext C} → {c : C} → Expr x c → SubstitutionSystem.Term (x.post π) (π c) → Prop
  | plain {x : TermContext C} {c : C} (t : Expr x c) (p : KeyFree t) :
      Realizes M w t (M.term t p)
  | plug (k : Key C) {x : TermContext C} {c : C} {s : Expr (L.extendContext k x) c} {u} (p : Realizes M w s u) :
      Realizes M w (substitute s (L.plug k x)) (substitute u (insertKey w k x))

namespace Realizes

variable {M : PartialInterpretation π} {w : Values π L}
variable {t : Expr x c} {u : SubstitutionSystem.Term (x.post π) (π c)}

theorem support (p : M.Realizes w t u) : SubstitutionSystem.used u = t.used := by
  induction p with
  | plain => exact M.support ..
  | @plug k x c s u _ ih =>
    unfold insertKey
    rw [used_plug]
    apply Set.ext
    intro i
    rw [Set.mem_ofPred, ih]
    exact (L.plug_used k s i).symm

theorem read_plain (p : M.Realizes w t u) (f : y ⟶ x) (hf : KeyFreeHom f) :
    M.Realizes w (substitute t f) (substitute u (M.arrow f hf)) := by
  induction p generalizing y with
  | plain t ht =>
    rw [← M.term_substitute]
    exact .plain _ _
  | @plug k x c s u _ ih =>
    have h := ih (L.lift k f) (hf.lift L k)
    rw [M.arrow_lift] at h
    have e := Realizes.plug k h
    unfold insertKey at *
    rw [←substitute_comp, ←substitute_comp, L.plug_lift, plug_lift, substitute_comp,
        substitute_comp] at e
    exact e

theorem read_switch (k j : Key C) {s : Expr (L.extendContext j (L.extendContext k x)) c} {v}
    (p : M.Realizes w s v) :
    M.Realizes w (substitute s (L.switch k j x))
      (substitute v (switch π (L.color k) (L.color j) x)) := by
  rw [← M.arrow_switch]
  exact p.read_plain ..

theorem lift_occurrence (p : M.Realizes w t u)
    (f : Edge c) (n : ℕ) (j : Key C) (h : Hit t f n (.key j)) :
    ∃ (s : Expr (L.extendContext j x) c) (v : SubstitutionSystem.Term ((L.extendContext j x).post π)
        (π c)),
      Hit s f n (L.top j x) ∧ M.Realizes w s v ∧
      substitute s (L.plug j x) = t ∧ substitute v (insertKey w j x) = u := by
  induction p with
  | plain _ ht => exact (h.not_keyFree ht).elim
  | @plug k x c s u p ih =>
    rcases L.hit_plug k h with ⟨hs,rfl⟩ | hs
    · exact ⟨_, _, hs, p, rfl, rfl⟩
    obtain ⟨s', v, hit, q, e, e'⟩ := ih _ hs
    refine ⟨substitute s' (L.lift j (L.plug k x)),
      substitute v (lift π (L.color j) (insertKey w k x)),
      L.hit_under _ _ _ hit, ?_, ?_, ?_⟩
    · unfold insertKey
      rw [L.lift_plug, lift_plug, substitute_comp, substitute_comp]
      exact Realizes.plug k (q.read_switch k j)
    · rw [← substitute_comp, L.plug_lift, substitute_comp, e]
    · unfold insertKey at *
      rw [← substitute_comp, plug_lift, substitute_comp, e']

theorem eq_plain (p : M.Realizes w t u) (h : KeyFree t) : u = M.term t h := by
  induction p with
  | plain => rfl
  | @plug k x c s v _ ih =>
    have hi := M.term_substitute _ h _ (L.allDrop k x)
    have eq := L.lift_keyFree k s h
    rw [←eq] at ih
    rw [ih (h.substitute (L.allDrop k x)), hi, M.arrow_drop]
    unfold insertKey
    rw [← substitute_comp, plug_drop, substitute_id]

theorem unique (p : M.Realizes w t u) {u'} (p' : M.Realizes w t u') :
    u = u' := by
  induction hn : totalKeyCount t using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h : KeyFree t
    · exact (p.eq_plain h).trans (p'.eq_plain h).symm
    obtain ⟨f, n, k, hk⟩ := hit_key h
    obtain ⟨s, v, h, q, e, ev⟩ := p.lift_occurrence _ _ _ hk
    obtain ⟨s', v', h', q', e', ev'⟩ := p'.lift_occurrence _ _ _ hk
    cases L.plug_inj_hit k s s' h h' (e.trans e'.symm)
    have lt := L.totalKeyCount_plug_lt k s h.used
    rw [e, hn] at lt
    rw [←ev, ←ev', ih _ lt q q' rfl]

end Realizes

variable (M : PartialInterpretation π) (w : Values π L)

theorem exists_realizes (t : Expr x c) : ∃ u, M.Realizes w t u := by
  induction hn : totalKeyCount t using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h : KeyFree t
    · exact ⟨_, .plain t h⟩
    obtain ⟨k, s, h0, rfl⟩ := L.uncover t h
    obtain ⟨_, q⟩ := ih _ ((L.totalKeyCount_plug_lt k s h0).trans_eq hn) s rfl
    exact ⟨_, .plug k q⟩

def evaluate (t : Expr x c) := (M.exists_realizes w t).choose

theorem realizes (t : Expr x c) : M.Realizes w t (M.evaluate w t) :=
  (M.exists_realizes w t).choose_spec

theorem evaluate_plain (t : Expr x c) (p : KeyFree t) :
    M.evaluate w t = M.term t p :=
  (M.realizes w t).eq_plain p

theorem evaluate_plug (k) (t : Expr (L.extendContext k x) c) :
    M.evaluate w (substitute t (L.plug k x)) = substitute (M.evaluate w t) (insertKey w k x) :=
  (M.realizes ..).unique (.plug k (M.realizes w t))

theorem evaluate_support (t : Expr x c) :
    SubstitutionSystem.used (M.evaluate w t) = t.used :=
  (M.realizes w t).support

def all (f : x ⟶ y) : x.post π ⟶ y.post π where
  term i := M.evaluate w (f.term i)
  apart := by simp only [M.evaluate_support]; exact f.apart

theorem evaluate_substitute (t : Expr y c) :
    ∀ {x} (f : x ⟶ y),
      M.evaluate w (substitute t f) = substitute (M.evaluate w t) (M.all w f) := by
  apply L.generate
  · intro x f hf
    rw [show M.all w f = M.arrow f hf from
      TermContext.hom_ext fun i => M.evaluate_plain w _ (hf i)]
    exact (M.realizes ..).unique ((M.realizes w t).read_plain f hf)
  · intro k x f ih
    rw [substitute_comp, M.evaluate_plug, ih,
      show M.all w (L.plug k x ≫ f) = insertKey w k x ≫ M.all w f from
        TermContext.hom_ext fun i => M.evaluate_plug w _ (f.term i),
      substitute_comp]

def extend : SubstitutionMap π where
  term := M.evaluate w
  support := M.evaluate_support w
  variable_eq x i := (M.evaluate_plain w _ (keyFree_var x i)).trans (M.variable_eq x i)
  substitution t f hf _ := M.evaluate_substitute w t ⟨f, hf⟩

theorem extend_plain (t : Expr x c) (p : KeyFree t) :
    (M.extend w).term t = M.term t p :=
  M.evaluate_plain w t p

theorem extend_key (k) (x : TermContext C) :
    (M.extend w).term (L.key k x) = weakenClosed (x.post π) (w k) := by
  have e := M.evaluate_plug w k (.var (L.extendContext k x) (first x))
  rw [show substitute (Expr.var (L.extendContext k x) (first x)) (L.plug k x) = _ from substitute_var (a := L.extendContext k x) (first x) (L.plug k x),
    L.plug_term, M.evaluate_plain w _ (keyFree_var _ _), M.variable_eq, substitute_var] at e
  exact e

end PartialInterpretation

namespace KeyColors

theorem induction_plug (L : KeyColors C)
    (P : {x : TermContext C} → Expr x c → Prop)
    (plain : ∀ {x} (t : Expr x c), KeyFree t → P t)
    (plug : ∀ (k) {x} (t : Expr (L.extendContext k x) c), P t → P (substitute t (L.plug k x))) :
    ∀ {x} (t : Expr x c), P t := by
  intro x t
  induction hn : totalKeyCount t using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h : KeyFree t
    · exact plain t h
    obtain ⟨k, s, h0, rfl⟩ := L.uncover t h
    exact plug k s (ih _ ((L.totalKeyCount_plug_lt k s h0).trans_eq hn) s rfl)

/-- Term induction by generators+substitution. -/
theorem induction (L : KeyColors C)
    (P : {x : TermContext C} → {c : C} → Expr x c → Prop)
    (plain : ∀ {x c} (t : Expr x c), KeyFree t → P t)
    (key : ∀ k, P (L.key k TermContext.nil))
    (sub : ∀ {x y c} (t : Expr y c) (f : ∀ i, Expr x (y.color i)) (hf),
      P t → (∀ i, P (f i)) → P (t.sub f hf)) :
    ∀ {x c} (t : Expr x c), P t := by
  intro x c t
  refine L.induction_plug (fun t : Expr _ c => P t) plain ?_ t
  intro k x s h
  apply sub s _ _ h
  intro i
  cases i using Fin.cases with
  | zero =>
      change P (weakenClosed x (L.key k _))
      exact sub (y := TermContext.nil) _ _ (fun {i} => Fin.elim0 i) (key k) (fun i => Fin.elim0 i)
  | succ i => exact plain _ (keyFree_var x i)

/-- A `SubstitutionMap` is determined by generators. -/
theorem term_ext (L : KeyColors C) {a b : SubstitutionMap π}
    (plain : ∀ {x c} (t : Expr x c), KeyFree t → a.term t = b.term t)
    (key : ∀ k, a.term (L.key k TermContext.nil) = b.term (L.key k TermContext.nil)) :
    ∀ {x c} (t : Expr x c), a.term t = b.term t := by
  refine L.induction _ plain key ?_
  intro x y c t f hf eq ih
  let g : x ⟶ y := ⟨f, hf⟩
  have e : a.arrow g = b.arrow g := TermContext.hom_ext ih
  refine (a.substitution t f hf (a.arrow g).apart).trans
    (Eq.trans ?_ (b.substitution t f hf (b.arrow g).apart).symm)
  exact congrArg₂ substitute eq e

end KeyColors

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

namespace Realization
variable {h : PhaseMode} (G : Realization r h)
variable {t : Expr x c} {y : TermContext C} {f : ∀ i, Expr y (x.color i)}

theorem placement_leg (a : Schedule r t) (i hi) :
    (G.placement a).leg (i := i) hi = G.embedding (a.edgeLayout i hi) := rfl

theorem placement_var (x : TermContext C) (i) :
    G.placement (.var r x i) = .var (G.inputColors x) i := by
  apply Placement.ext
  · exact Finset.coe_singleton i
  · intro j h h'
    obtain rfl : j = i := h'
    rw [placement_leg, Schedule.var_edgeLayout, embedding_id]
    rfl

theorem placement_sub (a : Schedule r t) (b : ∀ i, Schedule r (f i)) (hf) :
    G.placement (a.sub b hf) =
      (G.placement a).sub (fun i => G.placement (b i)) hf := by
  apply Placement.ext
  · rw [Placement.used_sub]
    exact Set.ext fun _ => Finset.mem_biUnion
  · intro j hj _
    obtain ⟨i, hi, k⟩ := Finset.mem_biUnion.mp hj
    exact (show G.embedding _ = (G.embedding _).seq (G.embedding _) from
      (congrArg _ (a.sub_edgeLayout b hf j hj i hi k)).trans (G.embedding_trans ..)).trans
      ((G.placement a).leg_sub (fun i => G.placement (b i)) hf (i := i) hi (j := j) k).symm

theorem placement_same (a a' : Schedule r t) : (G.placement a).Equivalent (G.placement a') where
  used := rfl
  leg i hi hi' := G.embedding_same
    (p := a.edgeLayout i hi) (p' := a'.edgeLayout i hi')
    (funext fun _ => by rw [a.dest, a'.dest])
  align i hi _ j hj _ := G.align a ⟨i, hi⟩ ⟨j, hj⟩ a'

def keyFreePlacementClass (t : Expr x c) (ht : KeyFree t) :
    PlacementClass (G.inputColors x) (G.boundaryColor c) :=
  (G.placement (ht.schedule r).some).erase

theorem placement_erase (a : Schedule r t) :
    (G.placement a).erase = G.keyFreePlacementClass t a.keyFree :=
  (G.placement_same ..).erase_eq

theorem keyFree_used (ht : KeyFree t) : (G.keyFreePlacementClass t ht).used = t.used :=
  Placement.used_erase _

theorem keyFree_var (x : TermContext C) (i) :
    G.keyFreePlacementClass (.var x i) (SeamGrammar.keyFree_var _ _) =
      .var (G.inputColors x) i := by
  rw [←G.placement_erase (.var r x i), placement_var, Placement.erase_var]

theorem keyFree_sub (ht : KeyFree t) (h : ∀ i, KeyFree (f i)) (hf) (k) :
    G.keyFreePlacementClass (t.sub f hf) (ht.sub h hf) =
      (G.keyFreePlacementClass t ht).sub (fun i => G.keyFreePlacementClass (f i) (h i)) k := by
  let a := (ht.schedule r).some
  let b i := ((h i).schedule r).some
  rw [← G.placement_erase (a.sub b hf), placement_sub]
  exact (G.placement a).erase_sub _ hf k

end Realization

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

namespace Realization

variable {h : PhaseMode} (G : Realization r h)

def partialInterpretation : PartialInterpretation G.boundaryColor where
  term := G.keyFreePlacementClass
  support _ ht := G.keyFree_used ht
  variable_eq := G.keyFree_var
  substitution _ ht _ := G.keyFree_sub ht

variable {L : KeyColors C} (w : Values G.boundaryColor L)

def rename : SubstitutionMap G.boundaryColor :=
  G.partialInterpretation.extend w

theorem rename_keyFree (t : Expr x c) (p : KeyFree t) :
    (G.rename w).term t = G.keyFreePlacementClass t p :=
  G.partialInterpretation.extend_plain w t p

theorem erase_eq {t : Expr x c} (a : Schedule r t) :
    (G.placement a).erase = (G.rename w).term t :=
  (G.placement_erase a).trans (G.rename_keyFree w t a.keyFree).symm

theorem rename_key (k) (x : TermContext C) :
    (G.rename w).term (L.key k x) = Inset.weakenClosed (x.post _) (w k) :=
  G.partialInterpretation.extend_key w k x

end Realization

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open EnhancedSewing Collar OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar
  _root_.CategoryTheory

universe u
variable {h : PhaseMode} {C : Type u} [WordGrammar C]
  {r : AnchorSystem C} {L : KeyColors C}
  {x y : TermContext C} {c : C}

abbrev NullaryRealizable {d : BoundaryColor h} (u : SubstitutionSystem.Term TermContext.nil d) :=
  ∃ t : Placement TermContext.nil.color d, t.erase = u

namespace Realization

variable (G : Realization r h) (w : Values G.boundaryColor L)

def Realizable (t : Expr x c) :=
  ∃ a : Placement (G.inputColors x) (G.boundaryColor c), a.erase = (G.rename w).term t ∧
    ∀ i (hi : i ∈ a.used), ∃ p : EdgeLayout r (x.color i) c, a.leg hi = G.embedding p

lemma realizable_keyFree {t : Expr x c} (h : KeyFree t) : G.Realizable w t := by
  obtain ⟨a⟩ := h.schedule r
  exact ⟨_, G.erase_eq w a, fun _ _ => ⟨_, G.placement_leg ..⟩⟩

lemma realizable_key (k) (h : NullaryRealizable (w k)) (x : TermContext C) :
    G.Realizable w (L.key k x) := by
  obtain ⟨b, e⟩ := h
  let f (i : Fin 0) : Placement (G.inputColors x) (TermContext.nil.color i) := Fin.elim0 i
  refine ⟨b.sub f (by intro i; exact Fin.elim0 i), ?_, ?_⟩
  · let g : x.post G.boundaryColor ⟶ TermContext.nil := ⟨fun i => (f i).erase, by intro i; exact Fin.elim0 i⟩
    rw [G.rename_key, b.erase_sub _ _ g.apart]
    change Inset.substitute b.erase g = _
    rw [e, Inset.weakenClosed]
    exact congrArg _ (TermContext.hom_ext fun i => Fin.elim0 i)
  · rintro _ ⟨i, _⟩
    exact Fin.elim0 i.val

lemma realizable_sub (t : Expr y c) (f : ∀ i, Expr x (y.color i)) (hf)
    (ht : G.Realizable w t) (hd : ∀ i, G.Realizable w (f i)) :
    G.Realizable w (t.sub f hf) := by
  obtain ⟨b, eb, pb⟩ := ht
  choose d ed pd using hd
  let g := (G.rename w).arrow (⟨f, hf⟩ : x ⟶ y)
  have ds : (fun i => (d i).erase) = g.term := funext ed
  have a := ds.symm ▸ g.apart
  refine ⟨b.sub d ((Placement.disjointUses_erase_iff _).mp a), ?_, ?_⟩
  · rw [Placement.erase_sub _ _ _ a]
    change Inset.substitute b.erase ⟨_, a⟩ = _
    rw [eb]
    exact (congrArg _ (show (⟨_, a⟩ : x.post G.boundaryColor ⟶ y.post G.boundaryColor) = g from
      TermContext.hom_ext ed)).trans ((G.rename w).substitution t f hf g.apart).symm
  · rintro i ⟨⟨j, hj⟩, hi⟩
    obtain ⟨p, P⟩ := pd j i hi
    obtain ⟨q, Q⟩ := pb j hj
    refine ⟨p.trans q, ?_⟩
    rw [Placement.leg_sub _ _ _ hj hi, P, Q, G.embedding_trans]

lemma realizable (t : Expr x c) (h : ∀ e a, a ∈ t.word e →
    ∀ k, a.sym = .key k → NullaryRealizable (w k)) :
    G.Realizable w t := by
  induction hn : totalKeyCount t using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases ht : KeyFree t
    · exact G.realizable_keyFree w ht
    obtain ⟨k, s, hk, rfl⟩ := L.uncover t ht
    have step (e a) (ha : a ∈ s.word e) (j)
        (hj : L.substituteKey k a.sym = .key j) : NullaryRealizable (w j) :=
      h e (L.trim k a) (by rw [L.plug_word]; exact List.mem_map.mpr ⟨a, ha, rfl⟩) j hj
    have recS : G.Realizable w s :=
      ih _ ((L.totalKeyCount_plug_lt k s hk).trans_eq hn) s
        (fun e a ha j hj => step e a ha j (by rw [hj]; rfl)) rfl
    obtain ⟨e,a,ha⟩ := (s.support_iff (Inset.first x) (L.edge k)).mp hk
    have hk' := step e _ ha k rfl
    refine G.realizable_sub w s _ _ recS ?_
    intro i
    cases i using Fin.cases with
    | zero =>
      change G.Realizable w ((L.plug k x).term (Inset.first x))
      rw [L.plug_term]
      exact G.realizable_key w k hk' x
    | succ i => exact G.realizable_keyFree w (SeamGrammar.keyFree_var x i)

end Realization

end

end OAI.Geometry.Skein.SeamGrammar
