module

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Split

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill.Brisk
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MVProd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Film

/-!
# Mending a diagram by Čech fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill

open DC Film

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

structure Knot (D : Type) [AddCommGroup D] [PartialOrder D] where
  a : D
  b : D
  ha : 0 ≤ a
  hb : 0 ≤ b

namespace Knot

variable (k : Knot D)

lemma l (d) : d ≤ d + k.a := le_add_of_nonneg_right k.ha

lemma r (d) : d ≤ d + k.b := le_add_of_nonneg_right k.hb

lemma x (d) : d + k.a ≤ d + k.a + k.b := k.r _

lemma y (d) : d + k.b ≤ d + k.a + k.b := add_le_add_left (k.l d) _

variable (X : Film E.R D)

def Square (d : D) : Prop :=
  MV (X.arr (k.l d)) (X.arr (k.r d)) (X.arr (k.x d)) (X.arr (k.y d))

def subtract (d : D) : ((X.X (d + k.a)).prod (X.X (d + k.b))) ⟶d X.X (d + k.a + k.b) :=
  (X.arr (k.x d)).coprod (-(X.arr (k.y d)))

abbrev stitch : Film E.R D where
  X d := (k.subtract X d).fiber
  arr {d e} h :=
    (k.subtract X d).fiberMap (k.subtract X e)
      ((X.arr (add_le_add_left h _)).prodMap (X.arr (add_le_add_left h _)))
      (X.arr (add_le_add_left (add_le_add_left h _) _))
      (by simp [subtract])
  arr_self := by simp
  arr_arr := by simp

def insert : X ⟶f k.stitch X where
  app d := (k.subtract X d).intoFiber
    ((X.arr (k.l d)).prod (X.arr (k.r d))) (by simp [subtract])
  naturality := by dsimp only [stitch]; simp

variable {X} {Y : Film E.R D}

def map (f : X ⟶f Y) : k.stitch X ⟶f k.stitch Y where
  app d := (k.subtract X d).fiberMap (k.subtract Y d)
    ((f.app _).prodMap (f.app _)) (f.app _) (by simp [subtract,f.naturality])
  naturality := by dsimp only [stitch]; simp [f.naturality]

lemma insert_quasi {d} (h : k.Square X d) : ((k.insert X).app d).Quasi :=
  Hom.intoFiber_quasi _ _ (MV.prod_ses h)

lemma map_quasi (f : X ⟶f Y) {d}
    (ha : (f.app (d + k.a)).Quasi) (hb : (f.app (d + k.b)).Quasi)
    (hz : (f.app (d + k.a + k.b)).Quasi) :
    ((k.map f).app d).Quasi :=
  (Hom.quasi_shift ..).mpr (Hom.coneMap_quasi _ _ _ _ _ (Hom.prodMap_quasi ha hb) hz)

end Knot

def Pack (X : Film E.R D) (S : Set D) : Prop :=
  ∃ (Y Z : Film E.R D) (f : X ⟶f Y) (g : Z ⟶f Y),
    ∀ d ∈ S, (f.app d).Quasi ∧ (g.app d).Quasi ∧ Brisk (Z.X d)

variable {X : Film E.R D} {S T : Set D}

omit [AddCommGroup D] [IsOrderedAddMonoid D] in
lemma Pack.polished (h : Pack X S) {d} (hd : d ∈ S) : (X.X d).Polished := by
  obtain ⟨Y,Z,f,g,e⟩ := h
  obtain ⟨hf,hg,hz⟩ := e d hd
  exact (polished_quasi hf).mpr ((polished_quasi hg).mp hz.polished)

lemma Pack.stitch (h : Pack X S) (k : Knot D)
    (sq : ∀ d, k.Square X d)
    (shifts : ∀ d ∈ T, d+k.a ∈ S ∧ d+k.b ∈ S ∧ d+k.a+k.b ∈ S) :
    Pack X T := by
  obtain ⟨Y,Z,f,g,e⟩ := h
  refine ⟨_,_,(k.map f).comp (k.insert X),k.map g,fun d hd => ?_⟩
  obtain ⟨ha,hb,hc⟩ := shifts d hd
  obtain ⟨af,ag,az⟩ := e _ ha
  obtain ⟨bf,bg,bz⟩ := e _ hb
  obtain ⟨cf,cg,cz⟩ := e _ hc
  exact ⟨(k.map_quasi f af bf cf).comp (k.insert_quasi (sq d)),
    k.map_quasi g ag bg cg,(az.prod bz).fiber cz _⟩

omit [AddCommGroup D] [IsOrderedAddMonoid D]

abbrev rim (X : Film E.R D) : Film E.R D where
  X d := single 0 (.of _ ((X.X d).cycles 0))
  arr h := singleMap 0 _ _ ((X.arr h).cycles 0)
  arr_self d x := Subtype.ext (X.arr_self d x.val)
  arr_arr a b x := Subtype.ext (X.arr_arr a b x.val)

def rimMap (X : Film E.R D) : rim X ⟶f X where
  app d := fromSingle 0 _ _ ((X.X d).cycles 0).subtype (fun x => x.2.1) (fun x => x.2.2)
  naturality _ _ := rfl

/-- Acyclic above zero; well-behaved sections. -/
def Calm (C : DC E.R) : Prop :=
  C.AtMost 0 ∧ Ice E (C.H 0)

open Function

lemma pack_of (h : ∀ d ∈ S, (X.X d).Nonneg ∧ Calm (X.X d)) : Pack X S := by
  refine ⟨_,_,X.id,rimMap X, fun d hd => ?_⟩
  obtain ⟨hn,hc,hj⟩ := h d hd
  have hi := hj.of_equiv (LinearEquiv.ofBijective _ hn.bij)
  refine ⟨quasi_id _, fun i => ?_, Brisk.single hi⟩
  let A := Ob.of E.R ((X.X d).cycles 0)
  let f : single 0 A ⟶d _ := (rimMap X).app d
  change Bijective (f.H i)
  by_cases e : i = 0
  · subst i
    apply ((singleEquiv 0 A).bijective.of_comp_iff _).mp
    have eq : (f.H 0) ∘ singleEquiv 0 A = (X.X d).mkH 0 := by
      funext x
      rw [Function.comp_apply,singleEquiv_apply,f.H_cls _ rfl]
      exact (X.X d).cls_val _ x
    rw [eq]
    exact hn.bij
  · have h1 := hn.pure hc i e
    have h2 := single_van 0 A i e
    exact ⟨fun _ _ _ => h2.elim _ _, fun _ => ⟨0,h1.elim _ _⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill


namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {E : Point} {t : Bed P S B}

lemma reach (ok : t.OK) (X : Film E.R D)
    (sq : ∀ (i : ℕ) (a b : P) (ha : 0 ≤ a) (hb : 0 ≤ b), a ⊓ b = 0 →
      ∀ d, (Knot.mk (mark i a) (mark i b) (mark_nonneg.mpr ha) (mark_nonneg.mpr hb)).Square X d)
    (d : D) (v : ℕ →₀ B) (hv : 0 ≤ v)
    (h : ∀ e : D, e.2 = d.2 → (∀ i, t.w d i + v i ≤ t.w e i) →
      (X.X e).Nonneg ∧ Calm (X.X e)) :
    (X.X d).Polished := by
  let U (s : Finset ℕ) : Set D := {e | e.2 = d.2 ∧
    (∀ j, t.w d j ≤ t.w e j) ∧ (∀ j ∉ s, t.w d j + v j ≤ t.w e j)}
  suffices H : ∀ s, Pack X (U s) by
    exact (H v.support).polished ⟨rfl, fun _ => le_rfl, fun _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi,add_zero]⟩
  intro s
  induction s using Finset.induction with
  | empty => exact pack_of fun e he => h e he.1 fun j => he.2.2 j (by simp)
  | @insert i s _ ih =>
    obtain ⟨a,b,ha,hb,ab,ea,eb⟩ := ok.split (hv i)
    refine ih.stitch _ (sq i a b ha hb ab) ?_
    rintro e ⟨ee,he,he'⟩
    have aux (p) (hp : v i ≤ t.pole p) : e + mark i p ∈ U s := by
      have w j : t.w e j ≤ t.w (e + mark i p) j := by
        rw [t.w_add,t.shift_mark]
        exact le_add_of_nonneg_right
          (Finsupp.single_nonneg.mpr ((hv i).trans hp) j)
      refine ⟨by simpa using ee, fun j => (he j).trans (w j), fun j hj => ?_⟩
      by_cases hji : j = i
      · subst j
        rw [t.w_add,t.shift_mark,Finsupp.single_eq_same]
        exact add_le_add (he i) hp
      · exact (he' j (by simp [hji,hj])).trans (w j)
    refine ⟨aux _ ea.ge,aux _ eb.ge,?_⟩
    change e + mark i a + mark i b ∈ _
    rw [add_assoc, ← map_add]
    apply aux
    rw [map_add,ea,eb]
    exact le_add_of_nonneg_right (hv i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill
