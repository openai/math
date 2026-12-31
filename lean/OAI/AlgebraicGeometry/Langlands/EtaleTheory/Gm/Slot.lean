module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Frames

/-! # Affine-point evaluation of a unit cocycle -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC Function

variable {S T : Site} {X Y U V : Spc}
variable {A B : CommAlgCat.{0} ℤ} {L M : Line X} {P : Family X} {Q : Family Y}

namespace Gm

structure Slot (P : Family X) {A : _} (x : X A) where
  i : P.I
  y : P.U i A
  eqn : (P.u i).app y = x

namespace Slot

variable {x : X A} {u : U ⟶ X}

def slice (s : Slot P x) : P.Slice (ofPoint x) :=
  ⟨s.i, ofPoint s.y, by rw [ofPoint_comp, s.eqn]⟩

def base (s : P.Slice u) (a : U A) (h : u.app a = x) : Slot P x :=
  ⟨s.i, s.map.app a, (congrArg (·.app a) s.over).trans h⟩

def map (s : Slot P x) {x' : X B} (φ : A ⟶ B) (h : X.map φ x = x') : Slot P x' :=
  ⟨s.i, _, ((P.u s.i).naturality φ s.y).trans (by rw [s.eqn, h])⟩

def frame (s : Slot P x) (E : Frames L P) : L.Frame x :=
  (E.win _).get _ s.eqn

lemma frame_map (s : Slot P x) (E : Frames L P) {x' : X B} (φ : A ⟶ B) (h : X.map φ x = x') :
    (s.map φ h).frame E = (s.frame E).map φ h :=
  ((E.win _).natural φ rfl ..).symm

def ratio (z : (Gm X).Cocycle P) (s t : Slot P x) : Additive Aˣ :=
  eval (𝟙 _) (z.val s.slice t.slice)


variable (z : (Gm X).Cocycle P)

private lemma congr_val {v : U ⟶ X} (e : u = v) {i j} {a c : U ⟶ P.U i} {b d : U ⟶ P.U j}
    (f : a = c) (g : b = d) {ha hb hc hd} :
    (z.val (u := u) ⟨i,a,ha⟩ ⟨j,b,hb⟩ : Section U) = z.val (u := v) ⟨i,c,hc⟩ ⟨j,d,hd⟩ := by
  subst_vars; rfl

lemma ratio_base (s t : P.Slice u) (a : U A) (h : u.app a = x) :
    ratio z (base s a h) (base t a h) = eval a (z.val s t) := by
  have hz := z.natural s t (ofPoint a)
  have k : z.val (s.pull (ofPoint a)) (t.pull (ofPoint a)) =
      z.val (base s a h).slice (base t a h).slice :=
    congr_val z (by rw [ofPoint_comp, h]) (ofPoint_comp ..) (ofPoint_comp ..)
  unfold ratio
  rw [← k, ← hz]
  change eval (U.map (𝟙 _) a) _ = _
  rw [U.map_id]

lemma trans (s t v : Slot P x) : ratio z s t + ratio z t v = ratio z s v := by
  unfold ratio
  rw [← map_add, z.cocycle]

lemma refl (s : Slot P x) : ratio z s s = 0 :=
  add_left_cancel ((trans z s s s).trans (add_zero _).symm)

lemma natural (s t : Slot P x) {x' : X B} (φ : A ⟶ B) (h : X.map φ x = x') :
    (ratio z (s.map φ h) (t.map φ h)).toMul.val = φ (ratio z s t).toMul.val := by
  have he := ratio_base z s.slice t.slice φ h
  change ratio z (s.map φ h) (t.map φ h) = _ at he
  rw [he]
  exact (Func.eval_map (X := Spec A) φ (𝟙 _) (show Section (Spec A) from z.val s.slice t.slice).toMul.val).symm

lemma self (s : Slot P x) : base s.slice (𝟙 _) (X.map_id x) = s := by
  change (⟨s.i, (P.U s.i).map (𝟙 _) s.y, _⟩ : Slot P x) = s
  generalize_proofs e
  revert e
  rw [Space.map_id]
  intro; rfl

lemma value_base (E : Frames L P) (s t : P.Slice u) (a : U A) (h : u.app a = x) :
    (eval a (E.cocycle.val s t)).toMul.val =
      ((base s a h).frame E).coeff ((base t a h).frame E).vec := by subst x; rfl

lemma value (E : Frames L P) (s t : Slot P x) :
    (ratio E.cocycle s t).toMul.val = (s.frame E).coeff (t.frame E).vec := by
  have e := value_base E s.slice t.slice (𝟙 _) (X.map_id x)
  rwa [self, self] at e

lemma determines (w : (Gm X).Cocycle P)
    (h : ∀ {A} {x : X A} (s t : Slot P x), (ratio z s t).toMul.val = (ratio w s t).toMul.val) :
    z = w := by
  apply Psh.Cocycle.ext
  funext U u s t
  refine Frames.ext fun _ a => ?_
  rw [← ratio_base _ _ _ _ rfl, ← ratio_base _ _ _ _ rfl]
  exact h ..

variable (d : (Gm X).LocalData P)

def weight (s : Slot P x) : Additive Aˣ :=
  eval s.y (-d.val (P.slice s.i))

lemma weight_map (s : Slot P x) {x' : X B} (φ : A ⟶ B) (h : X.map φ x = x') :
    (weight d (s.map φ h)).toMul.val = φ (weight d s).toMul.val :=
  (Func.eval_map φ s.y _).symm

private lemma res {u : U ⟶ X} {v : V ⟶ X} (f : U ⟶ V) (h : f ≫ v = u) (r) :
    (Gm X).res f h r = Gm.res f r := by subst u; rfl

lemma negative (s : Slot P x) : eval (𝟙 _) (d.val s.slice) = -weight d s := by
  erw [← d.from_slice, res, eval_res, weight, map_neg, neg_neg]
  change eval ((P.U s.i).map (𝟙 _) s.y) _ = _
  rw [Space.map_id]; rfl

lemma ratio_diff (s t : Slot P x) : ratio d.diff s t = weight d s - weight d t := by
  change eval (𝟙 _) (d.val t.slice - d.val s.slice) = _
  rw [map_sub, negative, negative]; abel

end Slot
end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
