import OAI.Geometry.Skein.Lee.HomogeneousDiagrams
import OAI.Geometry.Skein.LeePhase.BraidSorting

/-!
Ordered boundary inversions and loop colors determine the orientation sign of a planar pairing.
We compute how this sign changes when a cup or cap is attached.
-/

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase
open Lee.ModFour hiding flipColoring
open scoped Matrix Classical
noncomputable section
section
variable {A B C : Type}[Fintype A][Fintype B][Fintype C]

def inversionSign (i j k l : ℕ) : ℤˣ := if i < j ∧ l < k then -1 else 1

def orderSign (p : A→ℕ) (q : B→ℕ) (e : A≃ B) : ℤˣ :=
  ∏ i : A, ∏ j : A, inversionSign (p i) (p j) (q (e i)) (q (e j))

variable (p : A→ℕ) (q : B→ℕ) (r : C→ℕ)
open _root_.Equiv.Perm

private lemma orderSign_fin {n} (e : Perm (Fin n)) :
    orderSign (fun i : Fin n => i.val) (fun i : Fin n => i.val) e = Equiv.Perm.sign e := by
 rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
 unfold orderSign
 refine Finset.prod_congr rfl fun x _ => ?_
 rw [show (Finset.Ioi x) = Finset.univ.filter (fun i => i.val > x.val) from Finset.ext
     fun j => by simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def], Finset.prod_filter]
 refine Finset.prod_congr rfl fun y _ => ?_
 by_cases h : x.val < y.val
 · have k : (e x).val ≠ (e y).val := mt Fin.ext (e.injective.ne (Fin.ne_of_val_ne (by omega)))
   simp only [inversionSign, Fin.lt_def]
   split_ifs<;> first | rfl | omega
 simp [inversionSign, h]

omit [Fintype B] in
private lemma orderSign_eq_sign {n} (f : A≃ Fin n) (g : B≃ Fin n) (u : ∀ i j, p i < p j ↔ f i < f j)
    (v : ∀ i j, q i < q j ↔ g i < g j) (e : A≃B) :
 orderSign p q e = Equiv.Perm.sign ((f.symm.trans e).trans g) := by
 rw [← orderSign_fin]
 unfold orderSign; rw [← f.symm.prod_comp]
 refine Finset.prod_congr rfl (fun i _ => ?_)
 rw [← f.symm.prod_comp (fun j => inversionSign _ (p j) _ (q (e j)))]
 refine Finset.prod_congr rfl (fun j _ => ?_); simp only [inversionSign, u, v, f.apply_symm_apply, Fin.lt_def]; rfl

private lemma exists_ordered_enumeration (u : Injective p) {n : ℕ} (d : Fintype.card A = n) :
    ∃ f : A≃ Fin n, ∀i j, p i < p j ↔ f i < f j := by
 let := LinearOrder.lift' p u
 let f := Fintype.orderIsoFinOfCardEq A d
 exact ⟨f.symm.toEquiv, fun i j => f.symm.lt_iff_lt.symm⟩

lemma orderSign_mul (u : Injective p) (v : Injective q) (e f : A≃ B) :
 orderSign p q e * orderSign p q f = Equiv.Perm.sign (e.trans f.symm) := by
 classical
 obtain ⟨g, t⟩ := exists_ordered_enumeration p u rfl; obtain ⟨w, h⟩ := exists_ordered_enumeration q v (card_congr e.symm)
 let E := (g.symm.trans e).trans w; let F := (g.symm.trans f).trans w
 rw [orderSign_eq_sign p q g w t h, orderSign_eq_sign p q g w t h];
 have q: E.trans F.symm=g.permCongr (e.trans f.symm):= by ext i; dsimp [E,F]; simp
 change Equiv.Perm.sign E * Equiv.Perm.sign F = _ ; rw [mul_comm, ← Equiv.Perm.sign_inv F, ← map_mul, show F⁻¹*E = g.permCongr _ from q, Equiv.Perm.sign_permCongr]

end

variable {m n : ℕ}

abbrev InputEnds (m n : ℕ) := (boundary m).incoming ⊕ (boundary n).outgoing

abbrev endIndex (m n : ℕ) (x : InputEnds m n) : ℕ :=
  Sum.elim (fun i => i.val.val) (fun i => m+i.val.val) x

lemma endIndex_injective : Injective (endIndex m n) := by
 rintro (⟨x,i⟩|⟨x,i⟩) (⟨y,j⟩|⟨y,j⟩) k
 · cases (Fin.ext k); rfl
 · have : x.val = m+y.val := k; omega
 · have : m+x.val = y.val := k; omega
 cases Fin.ext (Nat.add_left_cancel k); rfl

open Lee.ModFour.Orientation hiding rel
open Lee.Complexes.Matching (StateMatrix SameEnds boundaryFactor)
variable {M N : Diagram.Resolution m n}

open Classical

section

def complexSign (v : ℤˣ) : ℂ := (v.val : ℂ)

@[simp] lemma complexSign_one : OrientationGauge.complexSign 1 = 1 := by
  simp [OrientationGauge.complexSign]

@[simp] lemma complexSign_neg_one : OrientationGauge.complexSign (-1) = -1 := by
  simp [OrientationGauge.complexSign]

@[simp] lemma complexSign_mul (i j) :
    OrientationGauge.complexSign (i*j) = OrientationGauge.complexSign i *
      OrientationGauge.complexSign j := by
  simp [OrientationGauge.complexSign]

end
open Lee.ModFour.Orientation

private lemma orderSign_product_eq_local {A B : Type} {x : A→Color} {y : B→Color}
    (p : NegativeFiber x≃NegativeFiber y) (d : NegativeFiber x≃NegativeFiber y) (l : A→ℕ) (n : B→ℕ)
    [Fintype A][Fintype B][DecidableEq A] (υ : Injective l) (ν : Injective n) :
 OrientationGauge.complexSign (orderSign (l ∘ Subtype.val) (n ∘ Subtype.val) p) *
   OrientationGauge.complexSign (orderSign (l ∘ Subtype.val) (n ∘ Subtype.val) d) =
   Orientation.relativeSign p * Orientation.relativeSign d := by

  rw [← ModFour.Orientation.rel, ← complexSign_mul, orderSign_mul (l ∘ Subtype.val) (n ∘ Subtype.val) (υ.comp Subtype.val_injective) (ν.comp Subtype.val_injective)]; unfold ModFour.complexSign OrientationGauge.complexSign; congr 5; exact Subsingleton.elim ..

def coloredInversion (P : Decomposition M) (x : Matching.State M) (i j : InputEnds m n) : ℤˣ :=
  if x.L i = false ∧ x.L j = false then inversionSign (endIndex m n i) (endIndex m n j)
    (endIndex n m (P.boundaryEquiv i)) (endIndex n m (P.boundaryEquiv j)) else 1

def pairingSign (P : Decomposition M) (x : Matching.State M) :=
  OrientationGauge.complexSign (∏ i, ∏ j, coloredInversion P x i j)

lemma pairingSign_eq_orderSign (P : Decomposition M) (x : Matching.State M) :
   pairingSign P x = OrientationGauge.complexSign (orderSign (endIndex m n ∘ Subtype.val)
       (endIndex n m ∘ Subtype.val) (restrictEquiv P.boundaryEquiv _ _
         (P.components.across x))) := by
 classical
 apply congrArg OrientationGauge.complexSign; unfold orderSign coloredInversion

 have o(D) [Fintype D](p : D→Prop)[DecidablePred p](f : D→D→ℤˣ) :
     (∏ i, ∏ j, (if p i ∧ p j then f i j else 1))=∏ i : {i//p i},∏ j : {j//p j}, f i j := by
   rw [show ∏ i, ∏ j, _=∏ i : {i//p i}, ∏ j, (if p j then f i j else 1) from ?_]
   refine Finset.prod_congr rfl (fun i _ => ?_)
   rw [← Finset.prod_subtype (Finset.univ.filter p) (f := fun j => f i j) (by simp),
       Finset.prod_filter]
   rw [← Finset.prod_subtype (Finset.univ.filter p) (f := fun i => ∏ j, if p j then f i j else 1)
       (by simp), Finset.prod_filter]
   refine Finset.prod_congr rfl (fun i _ => ?_)
   by_cases h : p i<;> simp only [h, true_and, ite_true, false_and, ite_false, Finset.prod_const_one]
 exact o (InputEnds m n) (fun i => x.L i = false) (fun i j => inversionSign (endIndex m n i)
     (endIndex m n j) (endIndex n m (P.boundaryEquiv i)) (endIndex n m (P.boundaryEquiv j)))

lemma pairingSign_product (P : Decomposition M) (Q : Decomposition N) (x : Matching.State M)
    (y : Matching.State N) (t : Matching.SameEnds x y) :
 pairingSign P x * pairingSign Q y = Orientation.relativeSign (restrictEquiv P.boundaryEquiv _ _
     (P.components.across x)) * Orientation.relativeSign (restrictEquiv Q.boundaryEquiv _ _
     (Q.components.across y)) := by
 rw [pairingSign_eq_orderSign, pairingSign_eq_orderSign];

 let u := restrictEquiv P.boundaryEquiv _ _ (P.components.across x)
 let p := t.1; let q := t.2
 have κ (a : Colors (InputEnds m n)) (b : Colors (InputEnds n m)) (c : y.L = a)(d : y.R = b) :
   let k : NegativeFiber a ≃ NegativeFiber b :=
     restrictEquiv Q.boundaryEquiv a b (c ▸ d ▸ Q.components.across y)
   let g := restrictEquiv Q.boundaryEquiv _ _ (Q.components.across y)
   orderSign (endIndex m n ∘ Subtype.val) (endIndex n m ∘ Subtype.val) k=orderSign (endIndex m n ∘ Subtype.val) (endIndex n m ∘ Subtype.val) g ∧ Orientation.relativeSign k=Orientation.relativeSign g := by subst a b; exact ⟨rfl,rfl⟩
 let k := κ _ _ p.symm q.symm
 rw [←k.1, ←k.2]
 exact orderSign_product_eq_local u _ _ _ endIndex_injective endIndex_injective

open Lee.ModFour.Orientation
variable (M)

def loopSign (P : Decomposition M) (x : Matching.State M) := ∏ k, Lee.sign (P.components.loop x k)

def componentSign (P : Decomposition M) (x : Matching.State M) := pairingSign P x * loopSign M P x

def evenFalseCount (m : ℕ) (x : (boundary m).Points→Bool) : ℕ :=
  ∑ i : (boundary m).incoming, if x (.inl i) = false then 1 else 0

abbrev boundarySign (x y : ℕ) := (-1 : ℂ)^(x*y+y)

def planSign (P : Decomposition M) (x : Matching.State M) :=
  boundarySign (evenFalseCount m (Boundary.sourceColors x)) (evenFalseCount n
      (Boundary.targetColors x))* componentSign M P x

variable {M}

lemma planSign_product (P : Decomposition M) (Q : Decomposition N) (x : Matching.State M)
    (y : Matching.State N) (t : Matching.SameEnds x y) :
    planSign M P x * planSign N Q y = Orientation.correctionSign P x*Orientation.correctionSign Q
      y := by
 obtain ⟨a, b⟩ := (sameEnds_iff ..).mp t
 unfold planSign
 rw [a, b, mul_mul_mul_comm]
 rw [show boundarySign _ _ * boundarySign (evenFalseCount m (Boundary.sourceColors y)) (evenFalseCount n (Boundary.targetColors y)) = 1 from (by unfold boundarySign;rw [←mul_pow]; simp), one_mul]
 unfold componentSign; rw [mul_mul_mul_comm, pairingSign_product P Q _ _ t];unfold Orientation.correctionSign
 rw [mul_mul_mul_comm (Orientation.relativeSign _) (Finset.prod ..)]
 rfl

lemma planSign_sq (P : Decomposition M) (x : Matching.State M) :
    planSign M P x * planSign M P x = 1 := by
  rw [planSign_product P P _ _ (.refl _), correctionSign_sq]

open Lee.QuarterTurnSigns

abbrev orientationSign (x : Matching.State M) := planSign _ (Decomposition.choose M) x

lemma orientationSign_glue {k} {M' N' : Diagram.Resolution n k} (a : Matching.State (M◆M'))
    (b : Matching.State (N◆N')) (q : Lee.Complexes.Matching.SameEnds (Boundary.components a).1 (Boundary.components b).1)
    (r : Lee.Complexes.Matching.SameEnds (Boundary.components a).2 (Boundary.components b).2) :
 orientationSign a * orientationSign b = orientationSign (Boundary.components a).1 *
   orientationSign (Boundary.components b).1 * (orientationSign (Boundary.components a).2 *
     orientationSign (Boundary.components b).2) := by
 obtain ⟨e, g⟩ := (sameEnds_iff ..).mp q
 have K := (sameEnds_iff ..).mp r
 have h : Lee.Complexes.Matching.SameEnds a b :=
   (sameEnds_iff ..).mpr ⟨(colors_components a).1.trans (e.trans (colors_components b).1.symm),
       (colors_components a).2.trans (K.2.trans (colors_components b).2.symm)⟩
 unfold orientationSign; rw [planSign_product _ _ _ _ h, planSign_product _ _ _ _ q, planSign_product _ _ _ _ r]; exact sign_product_horizontal _ _ _ _ _ _ q r

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair)
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B U : Type}
section
variable [Fintype A] [Finite B] {M : Matching A B} {α β γ : Type}

def colorJoin (a b : Coloring M Bool):= BasedTangle.zipColorings (· || ·) a b

def LoopRecoloring (a : Matching.State M) :=
  {b : Matching.State M// b.L = (fun _ => true) ∧ colorJoin a b = b}

omit [Fintype A] [Finite B] in
private lemma loop_map₂ (P : Decomposition M) (f : α→β→γ) (x : Coloring M α) (y : Coloring M β) :
    P.components.loop (BasedTangle.zipColorings f x y) = fun i => f (P.components.loop x i)
      (P.components.loop y i) := by
 let L : α×β→γ := fun t => f t.1 t.2
 let z := BasedTangle.zipColorings Prod.mk x y
 have T(v : Type)(w : Type)(f : v→w)(X : Coloring M v) :
     P.components.loop (X.recolor f) = f∘P.components.loop X := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (P.components.coloringEquiv v).surjective X
    rw [P.components.natural]; unfold Components.loop; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
 rw [show BasedTangle.zipColorings f x y = z.recolor L from rfl, T]
 have l : Prod.fst∘P.components.loop z = P.components.loop x := (T _ _ Prod.fst z).symm; have r : Prod.snd ∘ P.components.loop z = P.components.loop y := (T _ _ Prod.snd z).symm
 funext i; exact congrArg₂ f (congrFun l i) (congrFun r i)

omit [Fintype A] [Finite B] in
private lemma output_true (P : Decomposition M) (b : Matching.State M) (h : b.L = (fun _ => true)) :
    b.R = fun _ => true := by
  rw [P.components.right_eq, h];rfl

omit [Fintype A] [Finite B] in
private lemma colorJoin_lift_eq (P : Decomposition M) (x : Matching.State M) (f : P.circles→Bool)
    (h : ∀i, P.components.loop x i = true → f i = true) :
 let y := P.components.coloringEquiv Bool ((fun _ => true), f)
 colorJoin x y = y := by
 intro y
 apply P.components.coloring_ext
 · change (fun i=>x.L i || y.L i)=_
   rw [show y.L = (fun _ => true) from P.components.left_extend ..];simp
 unfold colorJoin; rw [loop_map₂]
 rw [show P.components.loop y = f from P.components.loop_at _ f];ext i
 cases e : P.components.loop x i<;> simp [*]

omit [Fintype A] [Finite B] in
lemma card_loopRecoloring (P : Decomposition M) (x : Matching.State M) :
    Nat.card (LoopRecoloring x) = 2^Fintype.card {i : P.circles//P.components.loop x i =
        false} := by
 classical
 let D : Type := {i : P.circles//P.components.loop x i = false}
 let g (y : LoopRecoloring x) (i : D) := P.components.loop y.val i.val
 have V(a : LoopRecoloring x)(i : P.circles)(h : P.components.loop x i = true) :
     P.components.loop a.val i = true := by
    have t := congrArg (fun y => P.components.loop y i) a.prop.2
    unfold colorJoin at t
    rw [loop_map₂] at t; simp [h] at t;exact t
 have B : Bijective g := by
   constructor
   · intro a b k
     refine Subtype.ext (P.components.coloring_ext (a.prop.1.trans b.prop.1.symm)
         (funext fun i => ?_))
     cases e : P.components.loop x i
     · exact congrFun k ⟨i, e⟩
     exact (V _ _ e).trans (V _ _ e).symm
   intro y
   let f (i : P.circles) := if h : P.components.loop x i = false then y (⟨i, h⟩ : D) else true
   have h := colorJoin_lift_eq P x f (by intro i e; simp [f, e])
   refine ⟨⟨_, P.components.left_extend _ f, h⟩, funext fun i : D => ?_⟩
   exact (congrFun (P.components.loop_at _ f) i.val).trans (dite_eq_left i.prop)
 simp [Nat.card_congr (Equiv.ofBijective _ B), D]

end

variable {M : Diagram.Resolution m n}

variable {i : Position n}

private abbrev cupTrack (i : Position n) := Diagram.cupResolution i

private abbrev capTrack (i : Position n) := Diagram.capResolution i

lemma exists_cup_color (x : Matching.State (Diagram.cupResolution i)) :
    ∃ t, Position.extendColoring i (Diagram.sourceColors x) t = Diagram.targetColors x := by
 have H:= counts_pos_of_state x; rw [counts_cup,cupMatrix_apply] at H; split at H<;> first | assumption|omega

lemma exists_cap_color (x : Matching.State (Diagram.capResolution i)) :
    ∃ t, Position.extendColoring i (Diagram.targetColors x) t = Diagram.sourceColors x := by
 have H:= counts_pos_of_state x; rw [counts_cap,Diagram.capMatrix,Matrix.transpose_apply,cupMatrix_apply] at H;split at H<;> first | assumption|omega

lemma exists_cup_colors (a : Fin n→Bit) (v : Bit) :
    ∃ x : Matching.State (cupTrack i), Diagram.sourceColors x = a ∧ Diagram.targetColors x =
      Position.extendColoring i a v := by
 obtain ⟨⟨w, l, r⟩⟩ := counts_pos_iff.mp (show 0 < counts (cupTrack i) a (Position.extendColoring i a v) by rw [counts_cup, cupMatrix_apply, ite_eq_left ⟨v, rfl⟩]; norm_num); exact ⟨w, l, r⟩

lemma exists_cap_colors (a : Fin n→Bit) (v : Bit) :
    ∃ x : Matching.State (capTrack i), Diagram.sourceColors x = Position.extendColoring i a v ∧
      Diagram.targetColors x = a := by
 obtain ⟨⟨w, l, r⟩⟩ := counts_pos_iff.mp (show 0 < counts (capTrack i) (Position.extendColoring i a v) a by rw [counts_cap, Diagram.capMatrix, Matrix.transpose_apply, cupMatrix_apply, ite_eq_left ⟨v, rfl⟩]; norm_num); exact ⟨w, l, r⟩

lemma cup_ext {x y : Matching.State (cupTrack i)} (t : Diagram.sourceColors x =
      Diagram.sourceColors y) (u : Diagram.targetColors x = Diagram.targetColors y) :
    x = y := by
  obtain ⟨_, ⟨Q⟩⟩ := exists_throughMatching (x := cupTrack i) (counts_cup i ▸ multiplicityFree_cup i); exact Q.unique ((aligned_iff x y).mpr ⟨t, u⟩).1

lemma cap_ext {x y : Matching.State (capTrack i)} (t : Diagram.sourceColors x =
      Diagram.sourceColors y) (u : Diagram.targetColors x = Diagram.targetColors y) :
    x = y := by
  obtain ⟨_, ⟨Q⟩⟩ := exists_throughMatching (x := capTrack i) (counts_cap i ▸ multiplicityFree_cap i); exact Q.unique ((aligned_iff x y).mpr ⟨t, u⟩).1

lemma cup_skip {x : Matching.State (cupTrack i)} :
    Diagram.targetColors x∘ Position.skipPair i = Diagram.sourceColors x := by
  obtain ⟨a, h⟩ := exists_cup_color x; exact (exists_extension_iff (i := i)).mp ⟨a, h⟩|>.2

lemma cap_skip {x : Matching.State (capTrack i)} :
    Diagram.sourceColors x∘ Position.skipPair i = Diagram.targetColors x := by
  obtain ⟨a, h⟩ := exists_cap_color x; exact (exists_extension_iff (i := i)).mp ⟨a, h⟩|>.2

lemma cup_pair {x : Matching.State (cupTrack i)} :
    Diagram.targetColors x (top i) = Diagram.targetColors x (bot i) := by
  obtain ⟨a, h⟩ := exists_cup_color x; exact (exists_extension_iff (i := i)).mp ⟨a, h⟩|>.1

lemma cap_pair {x : Matching.State (capTrack i)} :
    Diagram.sourceColors x (top i) = Diagram.sourceColors x (bot i) := by
  obtain ⟨a, h⟩ := exists_cap_color x; exact (exists_extension_iff (i := i)).mp ⟨a, h⟩|>.1

private lemma before_join {M N:Boundary}{X: Boundary.Resolution M N}(x y:Matching.State X)(i): Boundary.sourceColors (colorJoin x y) i=(Boundary.sourceColors x i || sourceColors y i):=by cases i<;>rfl

private lemma after_join {M N:Boundary}{X: Boundary.Resolution M N}(x y:Matching.State X)(i): Boundary.targetColors (colorJoin x y) i=(Boundary.targetColors x i || targetColors y i):=by cases i<;>rfl

private lemma left_join (x y:Matching.State M): Diagram.sourceColors (colorJoin x y)=fun i=> Diagram.sourceColors x i || sourceColors y i:= funext fun i=>before_join x y ((endpointEquiv _).symm i)

private lemma right_join {x y:Matching.State M}: Diagram.targetColors (colorJoin x y)=fun i=> Diagram.targetColors x i || targetColors y i:= funext fun i=>after_join x y ((endpointEquiv _).symm i)

private lemma input_true_iff {X : Diagram.Resolution m n} {x : Matching.State X} :
    x.L = (fun _ => true) ↔ Diagram.sourceColors x = (fun _ => true) ∧ Diagram.targetColors x =
      (fun _ => true) := by
 let y := positiveColoring X
 have L : Diagram.sourceColors y = fun _ => true := by
   let e : Boundary.sourceColors y=fun _=>true:= funext (by rintro (_|_)<;>rfl)
   change colorVector m _ = _;rw [e];rfl
 have R : Diagram.targetColors y = fun _ => true := by
   let e : Boundary.targetColors y=fun _=>true:= funext (by rintro (_|_)<;>rfl)
   change colorVector n _ = _;rw [e];rfl
 rw [←L, ←R, ←aligned_iff]
 exact ⟨fun h => ⟨h, output_true (Decomposition.choose X) _ h⟩, fun h => h.1⟩

lemma left_glue {k} {p : Diagram.Resolution m n} {q : Diagram.Resolution n k}
    (x : Matching.State (p◆q)) :
    Diagram.sourceColors x = Diagram.sourceColors (Boundary.components x).1 :=
  congrArg (colorVector _) (colors_components x).1

lemma right_glue {k} {p : Diagram.Resolution m n} {q : Diagram.Resolution n k}
    (x : Matching.State (p◆q)) :
    Diagram.targetColors x = Diagram.targetColors (Boundary.components x).2 :=
  congrArg (colorVector _) (colors_components x).2

lemma matching_colors {k} {p : Diagram.Resolution m n} {q : Diagram.Resolution n k}
    (x : Matching.State (p◆q)) :
    Diagram.targetColors (Boundary.components x).1 = Diagram.sourceColors
      (Boundary.components x).2 :=
  congrArg (colorVector _) (compatible x)

private lemma split_join {k} {p : Diagram.Resolution m n} {q : Diagram.Resolution n k}
    (x y : Matching.State (p◆q)) :
 Boundary.components (colorJoin x y) = (colorJoin (Boundary.components x).1
     (Boundary.components y).1, colorJoin (Boundary.components x).2 (Boundary.components y).2) := by
 ext i<;> first| rfl| cases i<;> rfl

lemma card_recoloring_cup (x : Matching.State (M◆cupTrack i)) :
    Nat.card (LoopRecoloring x) = Nat.card (LoopRecoloring (Boundary.components x).1) := by
 apply Nat.card_congr
 have T(s:Matching.State (M◆cupTrack i)): Diagram.targetColors s ∘ Position.skipPair i=Diagram.targetColors (Boundary.components s).1:= by rw [right_glue,cup_skip,matching_colors]
 let f (k : LoopRecoloring x) : LoopRecoloring (Boundary.components x).1 :=
   ⟨(Boundary.components k.val).1, by
    obtain ⟨d, g⟩ := (input_true_iff.mp k.prop.1); refine ⟨input_true_iff.mpr ⟨(left_glue _).symm.trans d, (T _).symm.trans (congrArg (fun v => v∘Position.skipPair i) g)⟩, ?_⟩
    exact (Eq.trans (congrArg Prod.fst (split_join x k.val).symm) (congrArg (fun w => (Boundary.components w).1) k.prop.2))⟩
 apply Equiv.ofBijective f
 refine ⟨fun u v k => ?_, ?_⟩
 · have i := congrArg Subtype.val k; change (Boundary.components u.val).1 = (Boundary.components v.val).1 at i
   have V := input_true_iff.mp u.prop.1; have Q := input_true_iff.mp v.prop.1
   exact Subtype.ext (Tangle.state_ext (Prod.ext i (cup_ext ((matching_colors _).symm.trans
           (i.symm ▸ matching_colors _)) (((right_glue _).symm.trans V.2).trans
           ((right_glue v.val).symm.trans Q.2).symm))))
 intro v
 obtain ⟨r, p, q⟩ := exists_cup_colors (i := i) (Diagram.targetColors v.val) true
 let y := glueColorings v.val r ((colorVector _).injective p.symm)
 have w : Diagram.targetColors r = fun _ => true := by
    rw [q,(input_true_iff.mp v.prop.1).2]; ext j; obtain h|h|⟨x,h⟩:=Position.cover i j
    · rw [h, add_top]
    · rw [h, add_bot]
    rw [h, add_go]
 have B : Boundary.components y = (v.val, r) := components_glue ..
 refine ⟨⟨y, input_true_iff.mpr ⟨by rw [left_glue y, B]; exact (input_true_iff.mp v.prop.1).1, by rw [right_glue y, B]; exact w⟩, Tangle.state_ext ?_⟩, Subtype.ext (congrArg Prod.fst B)⟩
 rw [split_join, B]
 refine Prod.ext v.prop.2 (cup_ext ?_ ?_)
 · change Diagram.sourceColors (colorJoin _ r) = Diagram.sourceColors r
   rw [left_join, p, (input_true_iff.mp v.prop.1).2]; simp
 change Diagram.targetColors (colorJoin _ r) = Diagram.targetColors r
 rw [right_join, w]; simp

lemma loopSign_cup (P : Decomposition M) (Q : Decomposition (M◆cupTrack i))
    (x : Matching.State (M◆cupTrack i)) :
    loopSign _ Q x = loopSign M P (Boundary.components x).1 := by
 have h : 2^Fintype.card _ = _ :=
   (card_loopRecoloring Q _).symm.trans ((card_recoloring_cup x).trans (card_loopRecoloring P _))
 unfold loopSign;rw [prod_σ, prod_σ, Nat.pow_right_injective (by decide : 1 < 2) h]

local notation "Φ"=> ((M◆cupTrack i)◆capTrack i)
local notation "X0"=> (M◆ cupTrack i)

variable (x : Matching.State Φ)

abbrev removeLoop (x : Matching.State Φ) : Matching.State M :=
  (Boundary.components (Boundary.components x).1).1

abbrev cupPrefix (x : Matching.State Φ) : Matching.State X0 := (Boundary.components x).1

abbrev finalCap (x : Matching.State Φ) : Matching.State (capTrack i) := (Boundary.components x).2

lemma left_removeLoop (x : Matching.State Φ) :
    Diagram.sourceColors x = Diagram.sourceColors (removeLoop x) :=
  (left_glue x).trans (left_glue _)

lemma right_removeLoop (x : Matching.State Φ) :
    Diagram.targetColors x = Diagram.targetColors (removeLoop x) := by
 rw [right_glue, ← cap_skip];
 change Diagram.sourceColors (finalCap x) ∘ Position.skipPair i = _
 rw [←show _ = Diagram.sourceColors (finalCap x) from matching_colors x, right_glue, cup_skip]
 exact (matching_colors _).symm

private lemma loop_ext (x y : Matching.State Φ) (h : removeLoop x = removeLoop y)
    (u : Diagram.targetColors (cupPrefix x) (top i) = Diagram.targetColors (cupPrefix y) (top i)) :
    x = y := by
 have e :
     Diagram.sourceColors (Boundary.components (cupPrefix x)).2 = Diagram.sourceColors
       (Boundary.components (cupPrefix y)).2 :=
   ((matching_colors _).symm.trans ((congrArg (fun v : Matching.State M => Diagram.targetColors v)
           h).trans (matching_colors _)))
 have l : Diagram.targetColors (cupPrefix x) = Diagram.targetColors (cupPrefix y) := by
   ext j
   obtain s|s|⟨k,s⟩:=Position.cover i j
   · rw [s]; exact u
   · rw [s, right_glue, right_glue (cupPrefix y), ←cup_pair, ← cup_pair (x := (Boundary.components (cupPrefix y)).2), ← right_glue, ← right_glue]; exact u
   rw [s, right_glue, right_glue (cupPrefix y)]; exact congrFun (show Diagram.targetColors (Boundary.components (cupPrefix x)).2 ∘Position.skipPair i = Diagram.targetColors (Boundary.components (cupPrefix y)).2 ∘ Position.skipPair i from cup_skip.trans (e.trans cup_skip.symm)) k
 have V : cupPrefix x = cupPrefix y :=
   Tangle.state_ext (Prod.ext h (cup_ext e ((right_glue (cupPrefix x)).symm.trans
           (l.trans (right_glue _)))))
 exact Tangle.state_ext (Prod.ext V (cap_ext ((matching_colors x).symm.trans
         (l.trans (matching_colors _))) (((right_glue x).symm.trans (right_removeLoop _)).trans
         ((congrArg (fun v : Matching.State M => Diagram.targetColors v) h).trans
         ((right_removeLoop _).symm.trans (right_glue _))))))

lemma extend_by_loop (v : Matching.State M) (t : Bit) :
    ∃x : Matching.State Φ, removeLoop x = v ∧ Diagram.targetColors (cupPrefix x) (top i) = t := by
 obtain ⟨r, h, k⟩ := exists_cup_colors (i := i) (Diagram.targetColors v) t
 obtain ⟨w, p, _⟩ := exists_cap_colors (i := i) (Diagram.targetColors v) t
 let Y := glueColorings v r ((colorVector _).injective h.symm)
 have H : Boundary.components Y = (v, r) := components_glue ..
 have N : Diagram.targetColors Y = Diagram.targetColors r :=
   (right_glue _).trans (congrArg (fun d => Diagram.targetColors (d : Matching.State (cupTrack i)))
       (congrArg Prod.snd H))
 let W := glueColorings Y w ((colorVector _).injective (N.trans (k.trans p.symm)))
 have K : cupPrefix W = Y := congrArg Prod.fst (components_glue ..)
 refine ⟨W, (show (Boundary.components (cupPrefix _)).1 = _ by rw [K, H]), ?_⟩
 rw [K, N, k, Position.add_top]

private lemma removeLoop_join (x y : Matching.State Φ) :
    removeLoop (colorJoin x y) = colorJoin (removeLoop x) (removeLoop y) := by
 unfold removeLoop; rw [split_join];dsimp only;rw [split_join]

private abbrev loopColor (x : Matching.State Φ) := Diagram.targetColors (cupPrefix x) (top i)

private lemma loopColor_join (x y:Matching.State Φ):loopColor (colorJoin x y)=(loopColor x || loopColor y):= by unfold loopColor cupPrefix; rw [split_join,right_join]

lemma card_recoloring_loop (x : Matching.State Φ) :
    Nat.card (LoopRecoloring x) = Nat.card (LoopRecoloring (removeLoop x))*(if loopColor x then 1
        else 2) := by
 let V:Type:={t:Bool // (loopColor x||t) = t}
 have w:Nat.card V=if loopColor x then 1 else 2:= by dsimp only [V]; cases loopColor x<;> norm_cast<;> rw [Nat.card_eq_fintype_card]<;> decide
 rw [← w, ← Nat.card_prod]
 apply Nat.card_congr
 let F (v : LoopRecoloring x) : LoopRecoloring (removeLoop x)×V :=
   (⟨removeLoop v.val, input_true_iff.mpr ⟨ (left_removeLoop _).symm.trans
           (input_true_iff.mp v.prop.1).1, (right_removeLoop _).symm.trans
           (input_true_iff.mp v.prop.1).2⟩, (removeLoop_join x v.val).symm.trans
         (congrArg removeLoop v.prop.2)⟩, ⟨loopColor v.val, (loopColor_join x v.val).symm.trans
         (congrArg loopColor v.prop.2)⟩)
 refine Equiv.ofBijective F ⟨fun a b e => Subtype.ext (loop_ext _ _
       (congrArg (fun z => Subtype.val (z : LoopRecoloring _)) (congrArg Prod.fst e))
       (congrArg (fun z : V => @Subtype.val _ _ z) (congrArg Prod.snd e))), ?_⟩
 rintro ⟨a, ⟨g, t⟩⟩
 obtain ⟨b, p, d⟩ := extend_by_loop a.val g (i := i)
 have V : (removeLoop x) = (removeLoop x) := rfl
 have H:b.L=(fun _=>true):=by rw [input_true_iff,left_removeLoop,right_removeLoop,p];exact input_true_iff.mp a.prop.1
 have i : colorJoin x b = b := by
   apply loop_ext
   rw [removeLoop_join, p]; exact a.prop.2
   change loopColor _ = loopColor _; rw [loopColor_join, (show loopColor b = g from d)]; exact t
 exact ⟨⟨b, H, i⟩, Prod.ext (Subtype.ext p) (Subtype.ext d)⟩

lemma loopSign_loop (P : Decomposition Φ) (Q : Decomposition M) (x : Matching.State Φ) :
    loopSign _ P x = (Lee.sign (loopColor x))*loopSign _ Q (removeLoop x) := by
 have t : 2^Fintype.card _ = _ := (card_loopRecoloring P _).symm.trans (card_recoloring_loop x); rw [card_loopRecoloring Q] at t
 unfold loopSign; rw [prod_σ, prod_σ]
 cases Q0 : loopColor x
 · erw [ite_eq_right (Q0 ▸ Bool.false_ne_true)] at t
   rw [←pow_succ] at t
   rw [Nat.pow_right_injective (by decide : 1 < 2) t, pow_succ', sign_false]
 erw [ite_eq_left Q0, mul_one] at t
 rw [Nat.pow_right_injective (by decide : 1 < 2) t, sign_true, one_mul]

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

/-! ## Ordered boundary gauge at insertion -/

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair)
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {V : Diagram.Resolution m n} {i : Position n}
open Sum

private lemma strictMono_skip (i : Position n) : StrictMono (Position.skipPair i) := by
  intro j k h; unfold Position.skipPair; rw [Fin.lt_def]; dsimp only;rw [Fin.lt_def] at h; split_ifs<;>omega

def skipEven (i : Position n) (p : (boundary n).incoming) : (boundary (n+2)).incoming :=
  ⟨Position.skipPair i p.val, (checkerboard_skipPair i p.val).symm ▸ p.prop⟩

def skipOdd (i : Position n) (p : (boundary n).outgoing) : (boundary (n+2)).outgoing :=
  ⟨Position.skipPair i p.val, (checkerboard_skipPair i p.val).symm ▸ p.prop⟩

def newEven (i : Position n) : (boundary (n+2)).incoming :=
  if e : checkerboard (top i) then ⟨top i, e⟩ else ⟨bot i, by simp [edge_opp, e]⟩

def newOdd (i : Position n) : (boundary (n+2)).outgoing :=
  if e : checkerboard (top i) then ⟨bot i, by simp [edge_opp, e]⟩ else ⟨top i, e⟩

lemma newEven_mem_pair : (newEven i).val=top i∨(newEven i).val=bot i:=by unfold newEven; by_cases h : checkerboard (top i) = true <;> first | (erw [dite_eq_left h]; simp) | (erw [dite_eq_right h]; simp)

lemma newOdd_mem_pair : (newOdd i).val=top i∨(newOdd i).val=bot i:=by unfold newOdd; by_cases h : checkerboard (top i) = true <;> first | (erw [dite_eq_left h]; simp) | (erw [dite_eq_right h]; simp)

lemma skipEven_injective (i : Position n) : Injective (skipEven i) :=
  fun _ _ h => Subtype.ext (Position.injective i (congrArg Subtype.val h))

lemma skipOdd_injective (i : Position n) : Injective (skipOdd i) :=
  fun _ _ h => Subtype.ext (Position.injective i (congrArg Subtype.val h))

lemma skipEven_ne_new (i : Position n) (x) : skipEven i x ≠ newEven i := by
 intro h; replace h := congrArg Subtype.val h
 rcases newEven_mem_pair (i:=i) with t|t;exacts [Position.not_top _ _ (h.trans t),Position.not_bot _ _ (h.trans t)]

lemma skipOdd_ne_new (i : Position n) (x) : skipOdd i x ≠ newOdd i := by
 intro h; replace h := congrArg Subtype.val h
 rcases newOdd_mem_pair (i:=i) with t|t;exacts [Position.not_top _ _ (h.trans t),Position.not_bot _ _ (h.trans t)]

lemma eq_newEven_or_mem_range (i : Position n) (x : (boundary (n+2)).incoming) :
    x = newEven i ∨ ∃ y, x = skipEven i y := by
 obtain ⟨x, e⟩ := x
 obtain rfl|rfl|⟨y,rfl⟩:= Position.cover i x
 · exact .inl (by unfold newEven;erw [dite_eq_left (show checkerboard (top i) = true from e)])
 · exact .inl (by unfold newEven;erw [dite_eq_right (show checkerboard (top i) ≠ true from fun p => Bool.noConfusion (e.symm.trans ((edge_opp _).trans (congrArg Bool.not p))))])
 exact .inr ⟨⟨y, (checkerboard_skipPair i y) ▸ e⟩, rfl⟩

lemma eq_newOdd_or_mem_range (i : Position n) (x : (boundary (n+2)).outgoing) :
    x = newOdd i ∨ ∃ y, x = skipOdd i y := by
 obtain ⟨x, e⟩ := x
 obtain rfl|rfl|⟨y,rfl⟩:= Position.cover i x
 · exact .inl (by unfold newOdd;erw [dite_eq_right (show ¬checkerboard (top i) = true from e)])
 · exact .inl (by unfold newOdd;change ¬checkerboard _ = true at e; erw [dite_eq_left (by simp only [edge_opp] at e; simpa using e)])
 exact .inr ⟨⟨y, (checkerboard_skipPair i y) ▸ e⟩, rfl⟩

private lemma skip_lt_iff (i : Position n) (x y) (a : y = top i ∨ y = bot i) :
    Position.skipPair i x < y ↔ x.val < i.val := by
  obtain rfl|rfl:=a<;> unfold Position.skipPair <;> rw [Fin.lt_def] <;> simp only [top,bot] <;> split_ifs<;>omega

private def sumUnitEquiv {Z Y : Type} (f : Z→Y) (x : Y) (u : Injective f) (v : ∀ y, f y ≠ x)
    (z : ∀ y, y = x ∨ ∃ a, y = f a) :
    Z⊕Unit≃Y := by
 refine Equiv.ofBijective (Sum.elim f (fun _ => x)) ⟨?_, ?_⟩
 · rintro (m|a) (n|c) t; exacts [congrArg inl (u t),((v m) t).elim,((v n) t.symm).elim,congrArg inr (Subsingleton.elim _ _)]
 intro y; obtain rfl|⟨a,rfl⟩:=z y;exacts [⟨.inr (),rfl⟩,⟨.inl a,rfl⟩]

def evenInsertEquiv (i : Position n) : (boundary n).incoming⊕Unit ≃ (boundary (n+2)).incoming :=
  sumUnitEquiv _ _ (skipEven_injective i) (skipEven_ne_new i) (eq_newEven_or_mem_range i)

abbrev skipInput (m : ℕ) (i : Position n) (x : InputEnds m n) : InputEnds m (n+2) :=
  Sum.map id (skipOdd i) x

abbrev skipOutput (m : ℕ) (i : Position n) (x : InputEnds n m) : InputEnds (n+2) m :=
  Sum.map (skipEven i) id x

def newInput (m : ℕ) (i : Position n) := inr (newOdd i) (α := (boundary m).incoming)

def newOutput (m : ℕ) (i : Position n) := inl (newEven i) (β := (boundary m).outgoing)

noncomputable def inputInsertEquiv (m : ℕ) (i : Position n) :
    InputEnds m n⊕ Unit≃InputEnds m (n+2) := by
 refine sumUnitEquiv (skipInput m i) (newInput m i) (Sum.map_injective.mpr ⟨injective_id,
       skipOdd_injective i⟩) (fun z => ?_) ?_
 · rcases z with x|y; exacts [by simp [skipInput,newInput],Sum.inr_injective.ne (skipOdd_ne_new i y)]
 rintro (a|b);exact .inr ⟨.inl _,rfl⟩
 obtain rfl|⟨b,rfl⟩:=eq_newOdd_or_mem_range i b;exacts [.inl rfl,.inr ⟨.inr b,rfl⟩]

lemma color_skipInput (x : Matching.State (V◆Diagram.cupResolution i)) (t) :
    x.L (skipInput m i t) = (Boundary.components x).1.L t := by
 have v := (colors_components x)
 have K: Diagram.targetColors x∘ Position.skipPair i=Diagram.targetColors (Boundary.components x).1 := by rw [right_glue x, cup_skip]; exact (matching_colors _).symm

 have Q (p X : ℕ)(z : Diagram.Resolution p X)(Y : Matching.State z)(c : (boundary X).outgoing) :
     Diagram.targetColors Y c.val = Y.L (.inr c) :=
   congrArg (Boundary.targetColors Y) ((endpointEquiv X).symm_apply_apply (.inr c))
 cases t with
 | inl a=>exact congrFun v.1 (.inl a)
 | inr a=>exact (Q _ _ _ _ (skipOdd i a)).symm.trans ((congrFun K a.val).trans (Q _ _ _ _ a))

lemma color_skipOutput (x : Matching.State (V◆Diagram.cupResolution i)) (t) :
    x.R (skipOutput m i t) = (Boundary.components x).1.R t := by
 have v := (colors_components x)
 have K: Diagram.targetColors x∘ Position.skipPair i=Diagram.targetColors (Boundary.components x).1 := by rw [right_glue x,cup_skip]; exact (matching_colors _).symm
 have Q (p X : ℕ)(z : Diagram.Resolution p X)(Y : Matching.State z)(c : (boundary X).incoming) :
     Diagram.targetColors Y c.val = Y.R (.inl c) :=
   congrArg (Boundary.targetColors Y) ((endpointEquiv X).symm_apply_apply (.inl c))
 cases t with
 | inr a=> exact congrFun v.1 (.inr a)
 | inl a=>exact (Q _ _ _ _ (skipEven i a)).symm.trans ((congrFun K a.val).trans (Q _ _ _ _ a))

lemma color_newInput (x : Matching.State (V◆Diagram.cupResolution i)) :
    x.L (newInput m i) = Diagram.targetColors x (top i) := by
 let b :=
   congrArg (Boundary.targetColors x) ((endpointEquiv _).symm_apply_apply (Sum.inr (newOdd i)))
 change Diagram.targetColors x (newOdd i).val = x.L (newInput m i) at b
 rw [←b, right_glue]
 rcases newOdd_mem_pair (i:=i) with t|t <;>rw [t]
 exact cup_pair.symm

lemma color_newOutput (x : Matching.State (V◆Diagram.cupResolution i)) :
    x.R (newOutput m i) = Diagram.targetColors x (top i) := by
 let b :=
   congrArg (Boundary.targetColors x) ((endpointEquiv _).symm_apply_apply (Sum.inl (newEven i)))
 change Diagram.targetColors x (newEven i).val = x.R (newOutput m i) at b
 rw [←b, right_glue]
 rcases newEven_mem_pair (i:=i) with t|t <;>rw [t]
 exact cup_pair.symm

lemma pairing_skip (P : Decomposition V) (Q : Decomposition (V◆Diagram.cupResolution i)) (j) :
    Q.boundaryEquiv (skipInput m i j) = skipOutput m i (P.boundaryEquiv j) := by
 apply Q.boundaryEquiv.symm.injective
 rw [Q.boundaryEquiv.symm_apply_apply]
 suffices ∀ c :
     InputEnds m (n+2)→Bool, c (skipInput m i j) = c (Q.boundaryEquiv.symm
         (skipOutput m i (P.boundaryEquiv j))) by
   have H := this (fun k => decide (k = (skipInput m i j)))
   exact Eq.symm (by simpa using H.symm)
 intro c; let x := Q.components.coloringEquiv Bool (c, fun _ => false); have W : x.L = c := Q.components.left_extend ..
 rw [← W, color_skipInput, P.components.across, ← color_skipOutput x (P.boundaryEquiv j),
     Q.components.right_eq]
 rfl

lemma pairing_new (Q : Decomposition (V◆Diagram.cupResolution i)) :
    Q.boundaryEquiv (newInput m i) = newOutput m i := by
 apply Q.boundaryEquiv.symm.injective
 rw [Q.boundaryEquiv.symm_apply_apply]
 let d(k : InputEnds m (n+2)) := decide (k = newInput m i)
 let x := Q.components.coloringEquiv Bool (d, fun _ => false); have W : x.L = d := Q.components.left_extend ..
 have v := (color_newOutput x).trans (color_newInput x).symm
 rw [Q.components.right_eq, W] at v; exact Eq.symm (by simpa [d] using v)

abbrev EvenEnd (v : ℕ) : Type := (boundary v).incoming

abbrev OddEnd (v : ℕ) : Type := (boundary v).outgoing

variable (P : Decomposition V) (Q : Decomposition (V◆Diagram.cupResolution i))
  (x : Matching.State (V◆Diagram.cupResolution i))

lemma skipInput_lt_iff (t u) :
    endIndex m (n+2) (skipInput m i t) < endIndex m (n+2) (skipInput m i u) ↔ endIndex m n t <
      endIndex m n u := by
 cases t with
 | inl a=> cases u with
   | inl b=> rfl
   | inr b=> change a.val.val < m+_↔_ < _; simp only [endIndex,Sum.elim_inl,Sum.elim_inr]; have v:= a.val.isLt;omega
 | inr a=> cases u with
   | inl b=> change m+(skipOdd i a).val.val < b.val.val ↔_; simp only [endIndex,Sum.elim_inl,Sum.elim_inr]; have v:= b.val.isLt;omega
   | inr b=>change m+(skipOdd i a).val.val < m+(skipOdd i b).val.val↔ m+a.val.val < m+b.val.val; simp only [Nat.add_lt_add_iff_left]; exact (strictMono_skip i).lt_iff_lt

lemma skipOutput_lt_iff (t u) :
    endIndex (n+2) m (skipOutput m i t) < endIndex (n+2) m (skipOutput m i u) ↔ endIndex n m t <
      endIndex n m u := by
 cases t with
 | inl a=> cases u with
   | inl b=>change (skipEven i a).val.val < (skipEven i b).val.val ↔ a.val.val < b.val.val; exact (strictMono_skip i).lt_iff_lt
   | inr b=> change (skipEven i a).val.val < (n+2)+b.val.val ↔ a.val.val < n+b.val.val; have v:=a.val.isLt; have u:=(Position.skipPair i a.val).isLt;change (skipEven i a).val.val < (n+2) at u;omega
 | inr a=> cases u with
   | inr b=> change (n+2)+a.val.val < (n+2)+b.val.val ↔ n+a.val.val < n+b.val.val;simp only [Nat.add_lt_add_iff_left]
   | inl b=> change n+2+a.val.val < (skipEven i b).val.val ↔ n+a.val.val < b.val.val; have y:= b.val.isLt;have u:=(Position.skipPair i b.val).isLt;change (skipEven i b).val.val < (n+2) at u;omega

lemma coloredInversion_skip (t u) :
    coloredInversion Q x (skipInput m i t) (skipInput m i u) = coloredInversion P
      (Boundary.components x).1 t u := by
 simp only [coloredInversion, color_skipInput, inversionSign, pairing_skip P Q, skipOutput_lt_iff,
     skipInput_lt_iff]

local notation "Λ"=> newInput m i
local notation "Λ'"=> newOutput m i

def priorFalseCount (v : Diagram.Resolution m n) (i : Position n) (u : Matching.State v) : ℕ :=
   ∑j : Fin n, if (Diagram.targetColors u j = false ∧ j.val < i.val) then 1 else 0

private abbrev negUnit := (-1 : ℤˣ)

private lemma skipEven_lt_new (a : EvenEnd n) :
    (skipEven i a).val.val < (newEven i).val.val ↔ a.val.val < i.val :=
  skip_lt_iff i a.val _ newEven_mem_pair

private lemma skipOdd_lt_new (a : OddEnd n) :
    (skipOdd i a).val.val < (newOdd i).val.val ↔ a.val.val < i.val :=
  skip_lt_iff i a.val _ newOdd_mem_pair

local notation "β"=> endIndex m (n+2)
local notation "δ"=> endIndex (n+2) m

def priorInput (x : Matching.State (V◆Diagram.cupResolution i)) (a : InputEnds m n) : ℕ :=
  if ((Boundary.components x).1.L a = false ∧ β (skipInput m i a) < β Λ) then 1 else 0

def priorOutput (x : Matching.State (V◆Diagram.cupResolution i)) (a : InputEnds n m) : ℕ :=
  if ((Boundary.components x).1.R a = false ∧ δ (skipOutput m i a) < δ Λ') then 1 else 0

variable (t : x.L (newInput m i) = false)

include t in
lemma coloredInversion_new (a : InputEnds m n) :
 coloredInversion Q x Λ (skipInput m i a) * coloredInversion Q x (skipInput m i a) Λ =
   negUnit^(priorInput x a + priorOutput x (P.boundaryEquiv a)) := by
 have k : skipInput m i a ≠ Λ :=
   (inputInsertEquiv m i).injective.ne (show Sum.inl a ≠ Sum.inr () from Sum.inl_ne_inr)
 have e: Q.boundaryEquiv (skipInput m i a)≠Λ':=by rw [← pairing_new Q]; exact Q.boundaryEquiv.injective.ne k
 rw [pairing_skip P Q] at e
 have W := endIndex_injective.ne k; have E := endIndex_injective.ne e
 unfold coloredInversion; simp only [t, true_and, and_true, color_skipInput]; unfold inversionSign
 unfold priorInput priorOutput; rw [pairing_skip P Q, pairing_new Q, ← P.components.across]

 have f (a b c d : ℕ)(p : Bit)(Y : b ≠ a)(Z : d ≠ c) :
     (if p = false then (if a < b ∧ d < c then (-1 : ℤˣ) else 1) else 1)*(if p =
         false then (if b < a ∧ c < d then -1 else 1) else 1) =
       (-1 : ℤˣ)^((if p = false ∧ b < a then 1 else 0)+(if p = false ∧ d < c then 1 else 0) :
         ℕ) := by
   cases p
   · simp only [true_and, ite_true]
     rcases lt_or_gt_of_ne Y with y|y <;> rcases lt_or_gt_of_ne Z with z|z <;> simp only [lt_asymm y,lt_asymm z,y,z,and_true,and_false,ite_true,ite_false] <;> decide
   simp
 exact f _ _ _ _ _ W E

private lemma evenFalseCount_input {j} {k} (p : Diagram.Resolution j k) (x : Matching.State p) :
    ∑ i : EvenEnd j, (if x.L (.inl i) = false then (1 : ℕ) else 0) = evenFalseCount j
      (Boundary.sourceColors x) := rfl

private lemma evenFalseCount_output {j} {k} (p : Diagram.Resolution j k) (x : Matching.State p) :
    ∑ i : EvenEnd k, (if x.R (.inl i) = false then (1 : ℕ) else 0) = evenFalseCount k
      (Boundary.targetColors x) := rfl

private lemma right_even (u : Matching.State V) (i : (boundary n).incoming) :
    u.R (.inl i) = Diagram.targetColors u i.val :=
  (congrArg (Boundary.targetColors u) ((endpointEquiv _).symm_apply_apply (.inl i))).symm

private lemma right_odd (u : Matching.State V) (i : (boundary n).outgoing) :
    u.L (.inr i) = Diagram.targetColors u i.val :=
  (congrArg (Boundary.targetColors u) ((endpointEquiv _).symm_apply_apply (.inr i))).symm

lemma sum_prior :
    (∑ a : InputEnds m n, priorInput x a) + ∑ a : InputEnds n m, priorOutput x a =
      evenFalseCount m (Boundary.sourceColors x)+priorFalseCount V i (Boundary.components x).1 := by
 unfold priorFalseCount
 rw [← (endpointEquiv n).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
 have r (a) :
     priorInput x (.inl a) = if (Boundary.components x).1.L (.inl a) = false then 1 else 0 := by
    unfold priorInput; have v: β (skipInput m i (.inl a)) < β Λ:= by change a.val.val < m+_; have g:a.val.val < m:=a.val.isLt;omega
    simp only [v, and_true]
 have s (a) :
     priorInput x (.inr a) = if Diagram.targetColors (Boundary.components x).1
       ((endpointEquiv n) (.inr a)) = false ∧ ((endpointEquiv n) (.inr a)).val <
       i.val then 1 else 0 := by
    unfold priorInput; rw [right_odd];
    have v : (β (skipInput m i (.inr a)) < β Λ) ↔ a.val.val < i.val :=
                                                (Nat.add_lt_add_iff_left).trans (skipOdd_lt_new a)
    simp only [v];rfl
 have t (a) :
     priorOutput x (.inl a) = if Diagram.targetColors (Boundary.components x).1
       ((endpointEquiv n) (.inl a)) = false ∧ ((endpointEquiv n) (.inl a)).val <
       i.val then 1 else 0 := by
    unfold priorOutput; rw [right_even];
    have v : (δ (skipOutput m i (.inl a)) < δ Λ') ↔ a.val.val < i.val := skipEven_lt_new _
    simp only [v];rfl
 have o (a) : priorOutput x (.inr a) = 0 := by
    unfold priorOutput; refine ite_eq_right (fun ⟨_, p⟩ => ?_)
    change n+2+a.val.val < (newEven i).val.val at p
    have : (newEven i).val.val <  n+2 := (newEven i).val.isLt;omega
 simp_rw [r, s, t, o];rw [evenFalseCount_input V (Boundary.components x).1, (colors_components x).1, Finset.sum_const_zero];omega

lemma pairingSign_cup :
    pairingSign Q x = pairingSign P (Boundary.components x).1 *
      (OrientationGauge.complexSign (if x.L Λ = false then negUnit^(evenFalseCount m
            (Boundary.sourceColors x)+priorFalseCount V i (Boundary.components x).1) else 1)) := by
 classical
 let e := inputInsertEquiv m i
 let k(s t : InputEnds m (n+2)) := coloredInversion Q x s t
 let f(a : InputEnds m n) := skipInput m i a
 unfold pairingSign
 rw [← complexSign_mul]
 apply congrArg
 rw [←e.prod_comp (fun v=>∏ t, k v t), Fintype.prod_sum_type]

 change (∏ a : InputEnds m n, ∏ j, k (f a) j)*(∏ a : Unit, ∏ j, k (e (.inr a)) j) = _
 have H(a) : ∏t, k a t = (∏ r : InputEnds m n, k a (f r))* k a Λ := by
    rw [← e.prod_comp (k a), Fintype.prod_sum_type]; simp; rfl
 simp_rw [H]

 have w: k Λ Λ=1:=by unfold k coloredInversion inversionSign; split_ifs <;> grind
 rw [Fintype.prod_unique (f := fun x : Unit => _), show e (.inr (default : Unit))=Λ from rfl, w,
     mul_one,
    Finset.prod_mul_distrib]
 unfold k f
 simp_rw [coloredInversion_skip P Q]
 rw [mul_assoc, mul_comm (∏ i : InputEnds m n, _) (∏ i : InputEnds m n, _),
     ← Finset.prod_mul_distrib]
 split_ifs with g
 · congr 1

   simp_rw [coloredInversion_new P Q x g]; erw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, P.boundaryEquiv.sum_comp (priorOutput x), sum_prior]
 suffices t :
     ∀ a : InputEnds m n, coloredInversion Q x Λ (f a) = 1 ∧ coloredInversion Q x (f a) Λ = 1 by

   simp only [show ∀ a : InputEnds m n, coloredInversion Q x Λ (skipInput m i a) =
       1 from fun a => (t a).1,
      show ∀ a : InputEnds m n, coloredInversion Q x (skipInput m i a) Λ = 1 from fun a => (t a).2, mul_one, Finset.prod_const_one]
 intro a; simp [coloredInversion, g]

lemma evenFalseCount_cup :
 evenFalseCount (n+2) (Boundary.targetColors x) = evenFalseCount n
   (Boundary.targetColors (Boundary.components x).1)+ (if x.L Λ = false then 1 else 0) := by
 rw [← evenFalseCount_output _ x, ← evenFalseCount_output V (Boundary.components x).1]
 erw [← (evenInsertEquiv i).sum_comp, Fintype.sum_sum_type, Fintype.sum_unique
     (f := fun x : Unit => _)]
 change ∑ i' : EvenEnd n, (if (x.R (skipOutput m i (inl i'))) = false then 1 else 0) +
   (if x.R Λ' = false then _ else _) = _
 simp_rw [color_skipOutput, color_newInput, color_newOutput]

lemma complexSign_negUnit_pow (n:ℕ): OrientationGauge.complexSign (negUnit^n)=(-1:ℂ)^n:= by induction n with
 | zero=> erw [pow_zero,pow_zero]; exact complexSign_one
 | succ n h=> erw [pow_succ negUnit,pow_succ (a:=(-1:ℂ)),complexSign_mul,h,complexSign_neg_one]

private lemma boundarySign_succ (x y z : ℕ) :
    boundarySign x (y+1) * (-1 : ℂ)^(x+z) = boundarySign x y * (-1 : ℂ)^(1+z) := by
 unfold boundarySign; rw [←pow_add,←pow_add, show x*(y+1)+(y+1)+(x+z)= x*y+y+(1+z)+2*x by ring
     , pow_add, pow_mul]; norm_num

lemma planSign_cup :
    planSign _ Q x = planSign _ P (Boundary.components x).1 * (if Diagram.targetColors x (top i) =
        false then (-1 : ℂ)^(1+priorFalseCount V i (Boundary.components x).1) else 1) := by
 rw [planSign, componentSign, pairingSign_cup P Q x, loopSign_cup P Q x, evenFalseCount_cup, color_newInput, (colors_components x).1];
 unfold planSign componentSign
 by_cases r : Diagram.targetColors x (top i) = false
 · simp only [ite_eq_left r]
   rw [complexSign_negUnit_pow];

   let X := evenFalseCount m (Boundary.sourceColors (Boundary.components x).1); let Y := evenFalseCount n (Boundary.targetColors (Boundary.components x).1); let Z := priorFalseCount V i (Boundary.components x).1
   generalize hp : pairingSign _ _ = p; generalize hl : loopSign _ _ _ = l
   change boundarySign X (Y+1)*(p*(-1 : ℂ)^(X+Z)*l) = boundarySign X Y*(p*l)*(-1 : ℂ)^(1+Z)
   calc _=boundarySign X (Y+1) * ((-1:ℂ)^(X+Z))*(p*l):=by ring
        _=_:= by rw [boundarySign_succ]; ring
 simp only [ite_eq_right r, complexSign_one, Nat.add_zero, mul_one]

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

/-! Tracks flips in crossingless words. -/

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair)
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {V : Diagram.Resolution m n} {i : Position n}
open Sum
section loop

variable (x : Matching.State ((V◆Diagram.cupResolution i)◆Diagram.capResolution i))
  (P : Decomposition V) (Q : Decomposition ((V◆Diagram.cupResolution i)◆Diagram.capResolution i))

private lemma aligned_removeLoop : Matching.SameEnds x (removeLoop x) :=
  (aligned_iff ..).mpr ⟨left_removeLoop _, right_removeLoop _⟩

private lemma pairing_removeLoop : P.boundaryEquiv = Q.boundaryEquiv := by
 ext k
 apply Q.boundaryEquiv.symm.injective
 rw [Q.boundaryEquiv.symm_apply_apply]
 let d(z : InputEnds m n) := decide (z = k)
 let y := Q.components.coloringEquiv Bool (d, fun _ => false); have W : y.L = d := Q.components.left_extend ..
 let e : SameEnds y (removeLoop y) := aligned_removeLoop y
 have a := P.components.across (removeLoop y) k
 rw [←e.1, ← e.2, Q.components.right_eq, W] at a
 simpa [d] using a.symm

lemma sign_removeLoop :
    orientationSign x = Lee.sign (Diagram.targetColors (cupPrefix x) (top i))*orientationSign
      (removeLoop x) := by
 classical
 unfold orientationSign planSign componentSign
 let u := (sameEnds_iff ..).mp (aligned_removeLoop x)
 rw [loopSign_loop (Decomposition.choose ((V◆Diagram.cupResolution i)◆Diagram.capResolution i))
     (Decomposition.choose V), u.1, u.2]
 have h :
     pairingSign (Decomposition.choose ((V◆Diagram.cupResolution i)◆Diagram.capResolution i)) x =
       pairingSign (Decomposition.choose V) (removeLoop x) := by
    unfold pairingSign; simp_rw [coloredInversion, (aligned_removeLoop x).1, pairing_removeLoop (Decomposition.choose V) (Decomposition.choose ((V◆Diagram.cupResolution i)◆Diagram.capResolution i))]
 rw [h]; ring

end loop

variable {W : Diagram.Resolution m (n+2)}

private lemma output_cap (p : Matching.State (W ◆ Diagram.capResolution i)) :
  Diagram.targetColors p = Diagram.targetColors (Boundary.components p).1 ∘ Position.skipPair i := by rw [matching_colors,right_glue,cap_skip]

lemma sign_cap (p : Matching.State (W◆Diagram.capResolution i)) :
    orientationSign p = orientationSign (Boundary.components p).1*(if Diagram.sourceColors
        (Boundary.components p).2 (top i) then 1 else (-1 : ℂ)^(priorFalseCount
          (W◆Diagram.capResolution i) i p)) := by
 classical
 let M := W◆Diagram.capResolution i; let Y := Diagram.cupResolution i
 let b := Diagram.sourceColors (Boundary.components p).2 (top i)
 let Q := (Boundary.components p).2
 have L : Position.extendColoring i (Diagram.targetColors p) b = Diagram.sourceColors Q := by
    change Position.extendColoring i (Diagram.targetColors p) b = Diagram.sourceColors
      (Boundary.components p).2
    rw [output_cap, matching_colors]; exact (exists_add i cap_pair).symm
 obtain ⟨x, e, k⟩ := exists_cup_colors (i := i) (Diagram.targetColors p) b
 let D := glueColorings p x ((colorVector _).injective e.symm)
 have a : Boundary.components D = (p, x) := components_glue ..
 have t : Diagram.targetColors D = Diagram.sourceColors Q :=
   (right_glue _).trans ((congrArg (fun v => Diagram.targetColors (v : Matching.State Y))
         (congrArg Prod.snd a)).trans (k.trans L))
 let G := glueColorings D Q ((colorVector _).injective t)
 have w : Boundary.components G = (D, Q) := components_glue ..
 have H : SameEnds D (Boundary.components p).1 :=
   (aligned_iff ..).mpr ⟨(left_glue _).trans ((a ▸ (left_glue p) : Diagram.sourceColors
           (Boundary.components D).1 = Diagram.sourceColors (Boundary.components p).1)),
       t.trans (matching_colors _).symm⟩
 have i0 :=
   orientationSign_glue G p (w ▸ H) (show SameEnds (Boundary.components G).2
       (Boundary.components p).2 from (congrArg Prod.snd w).symm ▸ SameEnds.refl _)
 have C : removeLoop G = p :=
   (Eq.trans (congrArg (fun v => (Boundary.components (show Matching.State ((W◆_)◆_) from v)).1)
         (congrArg Prod.fst w)) (congrArg Prod.fst a))
 have g: orientationSign D=orientationSign p*(if b=false then (-1:ℂ)^(1+priorFalseCount M i p) else 1):= by rw [orientationSign,planSign_cup, a,t]
 have V : orientationSign G = Lee.sign b*orientationSign p := by
    change _ = Lee.sign (Diagram.sourceColors Q _)*_; rw [sign_removeLoop, C]; exact congrArg₂ _ (congrArg Lee.sign ((show Diagram.targetColors (cupPrefix _) _ = Diagram.targetColors D _ from (by rw [cupPrefix, w])).trans (congrFun t _))) rfl
 rw [w, g, V, mul_assoc] at i0
 let u := planSign_sq (Decomposition.choose M) p; let v := planSign_sq (Decomposition.choose _) Q; change orientationSign p*orientationSign p = 1 at u; change orientationSign Q*orientationSign Q = 1 at v
 change _ = orientationSign (Boundary.components p).1*(if b then _ else _)
 cases e : b
 · rw [e, sign_false, ite_eq_left rfl] at i0
   change (-1 : ℂ)*(orientationSign p*orientationSign p) = (orientationSign p *
       (-1 : ℂ)^(1+priorFalseCount M i p))* orientationSign
     (Boundary.components p).1*(orientationSign Q*orientationSign Q) at i0
   rw [v, pow_add] at i0
   rw [ite_eq_right (by decide)]
   apply mul_left_cancel₀ (a := -orientationSign p) (neg_ne_zero.mpr
       (left_ne_zero_of_mul (u.symm ▸ one_ne_zero)))
   linear_combination i0
 rw [e, sign_true, ite_eq_right (by decide)] at i0
 change (1 : ℂ)*(orientationSign p*orientationSign p) = (orientationSign p*1)*orientationSign
   (Boundary.components p).1*(orientationSign Q * orientationSign Q) at i0
 rw [v] at i0
 rw [ite_eq_left rfl, mul_one]
 exact mul_left_cancel₀ (left_ne_zero_of_mul (ne_zero_of_eq_one u)) (by simpa using i0)

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge
