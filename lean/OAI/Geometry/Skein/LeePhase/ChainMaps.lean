import OAI.Geometry.Skein.LeePhase.ColorPaths

/-!
A table of dotted entries on the selected strands defines a map on the full complexes. The
Gaussian coefficients, Koszul signs and grading tests give the chain map identity.
-/

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y}

abbrev I := Complex.I

abbrev sqrtTwo : ℂ := ↑(Real.sqrt 2)

private lemma I_sq : I^2 = -1 := Complex.I_sq

private lemma I_pow_add (i j : ℕ) : I^(i+j) = I^i * I^j := pow_add ..

theorem I_pow_double (j : ℕ) : I ^ (j * 2) = (-1 : ℂ) ^ j := by
  rw [Nat.mul_comm, pow_mul, I_sq]

private lemma ite_zero_one (a : Bit) : (if a then (0 : ℕ) else 1) = (!a).toNat := by cases a<;>rfl

private lemma root_eq_phase (a : Bit) : leeRoot a = sqrtTwo * I^( (!a).toNat) := by
  cases a <;> simp [leeRoot, I, sqrtTwo, mul_comm]

private lemma twist_square (w : Program) (s t : ResolutionBits) :
 let j := I^koszulExponent w s t
 j*j = 1 := by
 intro j; unfold j
 induction w generalizing s t with
 | nil=> change I^(0:ℕ)*I^(0:ℕ)=1;simp
 | cons x v ih =>
   cases s <;> cases t
   any_goals change I^(0 : ℕ)*I^(0 : ℕ) = 1
   any_goals simp only [pow_zero, mul_one]
   rw [koszulExponent, pow_add, mul_mul_mul_comm, ih, mul_one, I_pow_double, ← mul_pow, neg_mul,
       mul_neg, one_mul, neg_neg, one_pow]

namespace RestrictedStep
variable {V : Step A B} {op : Op} (a : RestrictedStep p q V op)
include a
private lemma degree_eq_bit_sub_base (v : BasedTangle.State V.basedComplex.complex) :
    Diagram.homologicalDegree _ v = (pointBit V v).toNat-( (BaseResolution.bit V).toNat : ℤ) := by
 cases a with
 | cup=> rfl
 | cap=> rfl
 | @cross m n i k p x y h e t =>
   let X := Step.cross k e x y h
   change (if pointBit X v then 1 else (0 : ℤ))-(if BaseResolution.bit X then 1 else (0 : ℤ)) = _
   have y (b:Bit): (if b then 1 else (0:ℤ))=(b.toNat:ℤ):= by cases b<;>rfl
   rw [y, y]

lemma differential_eq (x y : BasedTangle.State V.basedComplex.complex) :
    V.basedComplex.complex.d y x = if pointBit V x = false ∧ pointBit V y = true ∧
      LeePhase.leftColors V.basedComplex x = LeePhase.leftColors V.basedComplex y ∧
      LeePhase.rightColors V.basedComplex x = LeePhase.rightColors V.basedComplex y then sqrtTwo *
      I^(if (p.restrictCore (LeePhase.leftColors _ x))[op.position]?.getD false then (0 : ℕ) else 1)
      else 0 := by
 cases a with
 | @cross m n i k p X Y h e A=>
   let W := Step.cross k e X Y h
   let Q := shiftedCrossing k e (CrossingStates.crossingShift k e X)
   let g := Diagram.sourceColors x.snd; let f := Diagram.sourceColors y.snd; let s := Diagram.targetColors x.snd; let t := Diagram.targetColors y.snd
   change crossingDifferential k e _ y x = (if pointBit W x = false ∧ pointBit W y = true ∧ g = f ∧
       s = t then _ else _)
   unfold crossingDifferential
   erw [Matrix.of_apply]
   split
   · rename_i p';erw [saddleMatrix_apply]; split
     · rename_i q
       let v := (aligned_iff ..).mp q
       rw [ite_eq_left ⟨p'.1, p'.2, v⟩, root_eq_phase]
       congr 2
       have w : (p.restrictCore g)[i.val]?.getD false = g (top k) := by
          erw [getD_ofFn (x := top i)]; exact congrArg g A.mapFirst
       change (!g (top k)).toNat = (if (p.restrictCore g)[i.val]?.getD false then _ else _)
       rw [w, ite_zero_one]
     rename_i q; rw [ite_eq_right (fun d => q ((aligned_iff _ _).mpr d.2.2))]
   · rename_i q; erw [ite_eq_right (fun d => q ⟨d.1, d.2.1⟩)]
 | cup=> rw [ite_eq_right]; rfl; intro v; exact Bool.noConfusion (show false=true from v.2.1)
 | cap=> rw [ite_eq_right]; rfl; intro v; exact Bool.noConfusion (show false=true from v.2.1)

lemma degree_sign (w : BasedTangle.State V.basedComplex.complex) :
    χ (1*Diagram.homologicalDegree V.basedComplex.complex w) =
 GaussianCoeff.toComplex (GaussianCoeff.iPow (2*(pointBit V w).toNat)) *
   I^((BaseResolution.bit V).toNat*2) := by
 rw [GaussianCoeff.toComplex_iPow, degree_eq_bit_sub_base a w, one_mul]
 generalize pointBit V w = x; generalize BaseResolution.bit V = y
 cases x <;> cases y <;> simp [I, χ, Complex.I_sq]

end RestrictedStep
namespace RestrictedWord
variable {v : Word A B} {w : Program} (u : RestrictedWord p q v w)

def koszulSign (x : BasedTangle.State v.basedComplex.complex) :=
  I^koszulExponent w (baseBits v) (u.vertexBits x.1)

lemma koszulSign_sq (x : BasedTangle.State v.basedComplex.complex) :
    u.koszulSign x*u.koszulSign x = 1 :=
  twist_square ..

lemma koszulSign_eq (x : BasedTangle.State v.basedComplex.complex) :
    u.koszulSign x = I^koszulExponent w (baseBits v) (resolutionBits (u.path x)) := by
  rw [bits_path]; rfl

variable {k : ℕ} {C : OrientedBoundary}

private lemma koszulSign_cons {x : Word B C} {a : Step A B} {p q r w V}
    (t:@RestrictedStep Y m n A B p q a w) (l : RestrictedWord (Y := Y) (n := k) q r x V)
    (Z : BasedTangle.State (a.basedComplex⋆x.basedComplex).complex) :
    I^koszulExponent (w::V) (baseBits (.cons a x)) (vertexBits (.cons t l) Z.1) =
      I^((BaseResolution.bit a).toNat*(cubeHeight V (l.vertexBits
            (secondState Z).1))*2)*l.koszulSign (secondState Z) :=
  I_pow_add _ _

private lemma even_phase_sq (o : ℕ) : I^(o*2)*I^(o*2) = 1 := by
  rw [I_pow_double, ← mul_pow]; ring_nf

private lemma adjacent_sign_mul (p j k : ℕ) (h : k = j+1) : I^(p*j*2)* I^(p*k*2) = I^(p*2) := by
 rw [h, Nat.mul_add, Nat.mul_one, Nat.add_mul, I_pow_add, ←mul_assoc, even_phase_sq _, one_mul]

theorem differential_apply (x y : BasedTangle.State v.basedComplex.complex) :
    v.basedComplex.complex.d y x =
   if u.leftSpectators x = u.leftSpectators y then koszulSign u x * koszulSign u y * sqrtTwo *
     GaussianCoeff.toComplex (differentialEntry w (path u x) (path u y)) else 0 := by
 induction u with
 | nil=> split<;> first| rfl | rw [show differentialEntry [] _ _=0 from rfl,GaussianCoeff.toComplex_zero,mul_zero];rfl
 | @cons m n k A B C p q r t V O W a b ih=>
   let X := firstState x; let Y := firstState y; let P := secondState x; let Q := secondState y
   have L(j) :
       leftSpectators (.cons a b) j = p.restrictSpectators (LeePhase.leftColors t.basedComplex
           (firstState j)) :=
     congrArg (fun k => p.restrictSpectators (strandColors k)) (BasedTangle.colors_comp j).1
   have S (j) : leftSpectators (.cons a b) j = b.leftSpectators (secondState j) :=
     (L j).trans ((a.transition _).2.trans (congrArg (fun k => q.restrictSpectators
             (strandColors k)) (BasedTangle.middle_eq j)))
   split
   · rename_i E
     erw [path_cons, path_cons]
     let u := b.path P; let v := b.path Q
     let c := pointBit t X; let d := pointBit t Y
     let g := LeePhase.leftColors t.basedComplex X; let h := LeePhase.leftColors t.basedComplex Y
     have Γ : p.restrictSpectators g = p.restrictSpectators h := (L x).symm.trans (E.trans (L y)); have M : b.leftSpectators P = b.leftSpectators Q := (S x).symm.trans (E.trans (S y))
     have T : u.input = q.restrictCore (LeePhase.rightColors t.basedComplex X) :=
       congrArg (fun k => q.restrictCore (strandColors k)) (middle_eq x).symm
     have D : v.input = q.restrictCore (LeePhase.rightColors t.basedComplex Y) :=
       congrArg (fun k => q.restrictCore (strandColors k)) (middle_eq y).symm
     have N : p.restrictCore g = p.restrictCore h ↔ g = h :=
       ⟨fun e => (p.restrictions_eq_iff (g := _) (h := _)).mp ⟨e, Γ⟩, fun i => i ▸ rfl⟩
     have F:u.input=v.input ↔ LeePhase.rightColors t.basedComplex X=LeePhase.rightColors t.basedComplex Y:=by rw [T,D]; exact ⟨fun e=>(q.restrictions_eq_iff (g:=_) (h:=_)).mp ⟨e,(a.transition _).2.symm.trans (Γ.trans (a.transition _).2)⟩, fun i=> congrArg q.restrictCore i⟩
     let m := (BaseResolution.bit t).toNat
     let C0 := I^(m*cubeHeight W (b.vertexBits P.1)*2); let C1 := I^(m*cubeHeight W (b.vertexBits Q.1)*2)
     change (tensorMap 0 t.basedComplex.complex.d (1 : ChainComplex.Matrices V.basedComplex.complex
           V.basedComplex.complex)+tensorMap 1 (1 : ChainComplex.Matrices t.basedComplex.complex
           t.basedComplex.complex) V.basedComplex.complex.d) y x = _* GaussianCoeff.toComplex
       (differentialEntry (O::W) ⟨p.restrictCore g, (c, u.input)::u.steps⟩ ⟨p.restrictCore h,
           (d, v.input)::v.steps⟩)
     rw [koszulSign, koszulSign, koszulSign_cons a b x, koszulSign_cons a b y]
     erw [Matrix.add_apply, tensorMap_at, tensorMap_at, Matrix.one_apply, Matrix.one_apply]
     change χ (0*_)*(t.basedComplex.complex.d Y X*(if Q = P then 1 else 0)) +
       χ (1*Diagram.homologicalDegree t.basedComplex.complex X) *
       ((if Y = X then 1 else 0)* V.basedComplex.complex.d Q P) = C0*_* (C1*_)*sqrtTwo*_
     by_cases n : p.restrictCore g = p.restrictCore h ∧ u.input = v.input
     · rw [differentialEntry, ite_eq_left n]; by_cases i : c = d
       · rw [ite_eq_left i]
         have W0 : Y = X :=
           RestrictedStep.unique _ _ _ i.symm ((colorVector A.n).injective (N.mp n.1).symm)
             ((colorVector B.n).injective (F.mp n.2).symm)
         have o : t.basedComplex.complex.d Y X=0:= by rw [W0];exact by_contra fun h=> (differential_support h).1.1 rfl
         rw [o, ite_eq_left W0, (show (1 : ℂ)*V.basedComplex.complex.d Q P = _ from one_mul _),
             (show (0 : ℂ)*(if Q = P then 1 else 0) = 0 from zero_mul _), mul_zero, zero_add]
         have d := ih P Q; rw [ite_eq_left M] at d
         rw [GaussianCoeff.toComplex_mul]
         change χ (1*Diagram.homologicalDegree t.basedComplex.complex X) *
           V.basedComplex.complex.d Q P = _*(GaussianCoeff.toComplex _*GaussianCoeff.toComplex
             (differentialEntry _ u v))
         by_cases h : GaussianCoeff.toComplex (differentialEntry W u v) = 0
         · rw [d, h];simp
         have e: V.basedComplex.complex.d Q P ≠0 := by rw [d]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_eq_one (koszulSign_sq b _))) (left_ne_zero_of_mul (ne_zero_of_eq_one (koszulSign_sq b _)))) (by unfold sqrtTwo;norm_num)) h
         have pay := (GradedSum.preserves V.basedComplex.complex.d_filtered e).height
         rw [(b.bidegree _).1, (b.bidegree _).1] at pay
         rw [a.degree_sign, d]
         rw [show I^_ = C0*C1 from (adjacent_sign_mul (BaseResolution.bit t|>.toNat) _ _
               (by omega)).symm]
         ring
       rw [ite_eq_right i]
       have w : Y ≠ X := fun e => i (congrArg (pointBit _) e.symm)
       rw [ite_eq_right w, (show (0 : ℂ)*V.basedComplex.complex.d Q P = _ from zero_mul _),
           (show (0 : ℤ)*t.basedComplex.complex.gradedSum.h (firstState x).fst = _ from zero_mul _),
           mul_zero, add_zero, a.differential_eq]
       split
       · rename_i p
         have D0 : u.steps = v.steps ↔ Q = P :=
           ⟨fun h => (point_ext _ ((show ∀ x y : ColorPath, x.input = y.input→x.steps = y.steps→x =
                   y from fun ⟨_, _⟩ ⟨_, _⟩ a b => congrArg₂ ColorPath.mk a b) _ _ n.2 h) M).symm,
               fun h => congrArg (fun x => (path b x).steps) h.symm⟩
         by_cases Z : Q = P
         · have D := D0.mpr Z
           rw [ite_eq_left Z]
           have v:(!c && (d:Bool) && (u.steps==v.steps))=true := by simp [(show c=false from p.1), (show d=true from p.2.1),D]
           rw [ite_eq_left v, GaussianCoeff.toComplex_iPow]
           have d' : P = Q := (D0.mp D).symm

           have H : C0 = C1 :=
             congrArg (fun P : BasedTangle.State _ => I^(m*cubeHeight _ (b.vertexBits P.1)*2)) d'
           have k : b.koszulSign P*b.koszulSign Q = 1 := d' ▸ koszulSign_sq b Q
           dsimp only []
           change _ = C0*b.koszulSign P*(C1*b.koszulSign Q)*sqrtTwo*(I^_)
           rw [H, mul_mul_mul_comm C1 (b.koszulSign P), k, show C1*C1 = 1 from even_phase_sq _,
               one_mul, one_mul, χ_zero, one_mul, mul_one]
         have h : u.steps ≠ v.steps := Z ∘ D0.mp
         rw [ite_eq_right Z, ite_eq_right (show ¬(!c && d && (u.steps==v.steps)) = true from by simp [h]), GaussianCoeff.toComplex_zero];ring
       rename_i h
       have r0 : (!c && (d : Bool) && (u.steps==v.steps)) = false := by
          by_contra! v
          simp at v; exact h ⟨v.1, v.2.1, N.mp n.1, F.mp n.2⟩
       rw [r0, ite_eq_right Bool.false_ne_true, GaussianCoeff.toComplex_zero]; ring
     rw [differentialEntry, ite_eq_right n]
     have G : t.basedComplex.complex.d Y X=0:= by rw [a.differential_eq, ite_eq_right (fun k=>n ⟨N.mpr k.2.2.1,F.mpr k.2.2.2⟩)]
     have f : Y ≠ X :=
       fun h => n ⟨N.mpr (congrArg (LeePhase.leftColors t.basedComplex) h.symm),
           F.mpr (congrArg _ h.symm)⟩
     rw [G, ite_eq_right f, GaussianCoeff.toComplex_zero]; ring
   rename_i e; exact by_contra fun d => e (congrArg (fun k => p.restrictSpectators (strandColors k)) (differential_support d).2.2.1)

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

structure DottedEntry where
  source : ResolutionBits
  target : ResolutionBits
  dotIndices : List Nat
  dots : ColorList
  phase : Nat
  deriving DecidableEq

def ColorPath.colorList (x : ColorPath) : ColorList := x.input++ (x.steps.flatMap (·.2))

def dotColors (p : DottedEntry) (x y : ColorPath) : ColorList :=
  p.dotIndices.map fun i => ((x.colorList++y.colorList)[i]?.getD false)

def Matches (p : DottedEntry) (x y : ColorPath) :=
  resolutionBits x = p.source ∧ resolutionBits y = p.target ∧ x.input = y.input ∧ outputColors x =
    outputColors y

def matchesBool (p : DottedEntry) (x y : ColorPath) : Bool :=
  resolutionBits x==p.source && resolutionBits y==p.target && x.input==y.input && outputColors
    x==outputColors y

lemma matchesBool_iff (p : DottedEntry) (x y : ColorPath) : matchesBool p x y ↔ Matches p x y := by
  simp [matchesBool, Matches, and_assoc]

def matchingPairs (m : DottedEntry) (a b : List ColorPath) :=
  a.flatMap fun x => (b.filter (matchesBool m x)).map fun y => (x, y)

lemma mem_matchingPairs (k : DottedEntry) (x y : ColorPath) (M N : List ColorPath) :
    (x, y) ∈ matchingPairs k M N ↔ x ∈ M ∧ y ∈ N ∧ Matches k x y := by
  simp [matchingPairs, matchesBool_iff]

def DottedEntry.ValidColors (p : DottedEntry) (X Y : List ColorPath) : Prop :=
  let A := matchingPairs p X Y
  (∀a ∈ A, ∀ i ∈ p.dotIndices, i < (a.1.colorList++a.2.colorList).length) ∧
  (∀ x ∈ colorLists p.dotIndices.length, ∃ a ∈ A, dotColors p a.1 a.2 = x) ∧
  ∀a ∈ A, ∀b ∈ A, dotColors p a.1 a.2 = dotColors p b.1 b.2→a = b

instance(k : DottedEntry) (X Y : List ColorPath) : Decidable (k.ValidColors X Y) := by
  unfold DottedEntry.ValidColors;infer_instance

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.Complexes.Matching (StateMatrix CompatiblePair SameEnds)
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y}
variable {v x : Word A B} {w s : Program}

namespace RestrictedWord

lemma aligned_iff (u : RestrictedWord p q v w) (V : RestrictedWord p q x s)
    (i : BasedTangle.State v.basedComplex.complex) (j : BasedTangle.State x.basedComplex.complex) :
    SameEnds i.2 j.2 ↔ (u.path i).input = (V.path j).input ∧ outputColors (u.path i) =
      outputColors (V.path j) ∧ u.leftSpectators i = V.leftSpectators j := by
 rw [sameEnds_iff]
 constructor
 · rintro ⟨l, r⟩; rw [path_output, path_output]; exact ⟨congrArg (fun t => p.restrictCore (strandColors t)) l, congrArg (fun t => q.restrictCore (strandColors t)) r, congrArg (fun t => p.restrictSpectators (strandColors t)) l⟩
 rintro ⟨l, r, i⟩
 rw [path_output, path_output] at r
 exact ⟨(colorVector _).injective ((p.restrictions_eq_iff (g := _) (h := _)).mp ⟨l, i⟩),
     (colorVector _).injective ((q.restrictions_eq_iff (g := _) (h := _)).mp
       ⟨r, (u.left_eq_right _).symm.trans (i.trans (V.left_eq_right _))⟩)⟩

variable (u : RestrictedWord p q v w) (b : RestrictedWord p q x s)
  {F : v.basedComplex.complex.gradedSum.Vertex} {G : x.basedComplex.complex.gradedSum.Vertex}
local notation "T"=> v.basedComplex.complex.gradedSum.resolution
local notation "U"=>x.basedComplex.complex.gradedSum.resolution
variable (M : DottedEntry)
variable (i : u.vertexBits F = M.source) (j : b.vertexBits G = M.target)

include i j in
lemma paths_mem_matchingPairs (a : CompatiblePair (T F) (U G) Bool) :
    (u.path ⟨F, a.source⟩, b.path ⟨G, a.target⟩) ∈ matchingPairs M (colorPaths w m)
      (colorPaths s m) :=
  (mem_matchingPairs M _ _ _ _).mpr ⟨path_mem u _, path_mem b _, ((bits_path ..).trans i),
      (bits_path ..).trans j, ((RestrictedWord.aligned_iff u b ⟨F, a.source⟩ ⟨G, a.target⟩).mp
        ⟨a.left_eq, a.right_eq⟩).1, ((RestrictedWord.aligned_iff u b ⟨F, a.source⟩ ⟨G, a.target⟩).mp
        ⟨a.left_eq, a.right_eq⟩).2.1⟩

include i j in
lemma lift_matchingPairs {X K} (z : (X, K) ∈ matchingPairs M (colorPaths w m) (colorPaths s m))
    (Y : Colors Y) :
    ∃d : CompatiblePair (T F) (U G) Bool, u.path ⟨F, d.source⟩ = X ∧ b.path ⟨G, d.target⟩ = K ∧
      u.leftSpectators ⟨F, d.source⟩ = Y := by
 obtain ⟨l, r, I, J, K0, L0⟩ := (mem_matchingPairs ..).mp z
 obtain ⟨⟨a, x⟩, m, e⟩ := u.exists_point _ Y l
 obtain ⟨⟨a', y⟩, f, k⟩ := b.exists_point _ Y r
 subst X K
 rw [bits_path u ..] at I; rw [bits_path b ..] at J
 cases vertexBits_injective _ (i.trans I.symm); cases vertexBits_injective _ (j.trans J.symm)
 exact ⟨⟨x, y, (sameEnds_iff .. |>.mpr ((sameEnds_iff ..).mp
         ((RestrictedWord.aligned_iff u b ⟨_, x⟩ ⟨_, y⟩).mpr ⟨K0, L0, e.trans k.symm⟩))).1,
       (((RestrictedWord.aligned_iff u b ⟨_, x⟩ ⟨_, y⟩).mpr ⟨K0, L0, e.trans k.symm⟩)).2⟩, rfl, rfl,
     e⟩

lemma spectators_agree (d : CompatiblePair (T F) (U G) Bool) :
    u.leftSpectators ⟨F, d.source⟩ = b.leftSpectators ⟨G, d.target⟩ :=
  (RestrictedWord.aligned_iff .. |>.mp (show SameEnds d.source d.target from ⟨d.left_eq,
          d.right_eq⟩)).2.2

variable (e : M.ValidColors (colorPaths w m) (colorPaths s m))

def componentColors :
    CompatiblePair (T F) (U G) Bool → Colors (Fin M.dotIndices.length ⊕ Y) := fun a =>
 Sum.elim (fun k : Fin M.dotIndices.length => ((u.path ⟨F, a.source⟩).colorList++(b.path
         ⟨G, a.target⟩).colorList)[M.dotIndices[k]]?.getD false) (u.leftSpectators ⟨F, a.source⟩)

lemma restrict_dotColors (d : CompatiblePair (T F) (U G) Bool) :
    ofFn (componentColors u b M d ∘ Sum.inl) = dotColors M (u.path ⟨F, d.source⟩)
      (b.path ⟨G, d.target⟩) := by
 rw [dotColors]
 conv_rhs => arg 2;rw [← ofFn_get M.dotIndices]
 rw [List.map_ofFn];rfl

include e i j in
lemma componentColors_bijective : Bijective (componentColors u b (F := F) (G := G) M) := by
 constructor
 · intro x y H
   have l :=
     e.2.2 _ (paths_mem_matchingPairs u b M i j x) _ (paths_mem_matchingPairs u b M i j y)
       (Eq.trans (restrict_dotColors u b M _).symm ((congrArg (fun t => ofFn (t ∘ Sum.inl)) H).trans
           (restrict_dotColors u b M _)))
   have w : u.leftSpectators ⟨F, x.source⟩ = u.leftSpectators ⟨F, y.source⟩ :=
     funext (fun i => congrFun H (.inr i))
   obtain ⟨Y, u₀⟩ := Prod.mk.inj l
   exact CompatiblePair.ext_of_eq (eq_of_heq (Sigma.mk.inj (point_ext u Y w)).2)
     (eq_of_heq (Sigma.mk.inj (point_ext b u₀ ((spectators_agree u b x).symm.trans
           (w.trans (spectators_agree u b y))))).2)
 intro x
 obtain ⟨⟨r, t⟩, v, h⟩ := e.2.1 (ofFn (x∘Sum.inl)) (mem_colorLists.mpr List.length_ofFn)
 obtain ⟨d, l, s, h'⟩ := lift_matchingPairs u b M i j v (x∘Sum.inr)
 rw [←l, ←s, ←restrict_dotColors] at h
 refine ⟨d,funext ?_⟩; rintro (a|a)
 · exact congrFun (ofFn_injective h) a
 exact congrFun h' a

variable {E : Type}

def colorList {F : v.basedComplex.complex.gradedSum.Vertex} (x : Matching.Coloring (T F) E) :=
  p.restrictCore (strandColors (Boundary.sourceColors x)) ++ (u.colorSteps F x).flatMap (·.2)

lemma colorList_map {D} (d : E→D) {F} (x : Matching.Coloring (T F) E) :
    colorList u (x.recolor d) = (colorList u x).map d := by
 unfold colorList; rw [colorSteps_map, List.map_append];congr 1
 · unfold StrandEmbedding.restrictCore;rw [map_ofFn];apply congrArg ofFn
   funext i; let j := p.core i
   have l(v):Boundary.sourceColors (x.recolor d) v=d (Boundary.sourceColors x v):= by cases v<;>rfl
   exact l ((endpointEquiv A.n).symm j)
 rw [List.flatMap_map, List.map_flatMap]; rfl

include e i j in
lemma dotIndex_lt (z : CompatiblePair (T F) (U G) E) (m : Fin M.dotIndices.length) :
    M.dotIndices[m] < (colorList u z.source ++ colorList b z.target).length := by
 let d : E→Bool := fun _ => false
 let q :=
   e.1 (u.path ⟨F, (z.recolor d).source⟩, b.path ⟨G, (z.recolor d).target⟩)
     (paths_mem_matchingPairs u b M i j (z.recolor d)) (M.dotIndices[m]) (getElem_mem ..)
 change M.dotIndices[m] < (colorList u (z.source.recolor d)++ colorList b
     (z.target.recolor d)).length at q
 rwa [colorList_map, colorList_map, ←List.map_append, List.length_map] at q

def componentLabels (z : CompatiblePair (T F) (U G) E) : Fin M.dotIndices.length ⊕ Y→ E :=
 Sum.elim (fun t => (colorList u z.source ++ colorList b z.target)[M.dotIndices[t]]'(dotIndex_lt u b
       M i j e z t)) (p.restrictSpectators (strandColors (Boundary.sourceColors z.source)))

lemma componentLabels_eq (z:CompatiblePair (T F) (U G) Bool) : componentLabels u b M i j e z=componentColors u b M z:= by funext x; cases x with
 | inr =>rfl
 | inl k =>
   let l := M.dotIndices[k]
   have y := dotIndex_lt u b M i j e z k
   change (colorList u z.source ++ colorList b z.target)[l] =
     ((colorList u z.source++colorList b z.target)[l]?.getD false)
   rw [getElem?_eq_getElem y];rfl

lemma componentLabels_map {D} (d : E→D) (z : CompatiblePair (T F) (U G) E) :
    componentLabels u b M i j e (z.recolor d) = d ∘ componentLabels u b M i j e z := by
 funext x; cases x with
 | inl k=>
   change (colorList u (z.source.recolor d) ++ colorList b
       (z.target.recolor d))[M.dotIndices[k]]'(dotIndex_lt u b M i j e (z.recolor d) k) =
     d ((colorList u z.source++colorList b z.target)[M.dotIndices[k]]'(dotIndex_lt u b M i j e z k))
   have x := dotIndex_lt u b M i j e z k; have X : (M.dotIndices[k] < (colorList u (z.source.recolor d) ++ colorList b (z.target.recolor d)).length) := dotIndex_lt u b M i j e (z.recolor d) k
   apply Option.some.inj
   erw [←getElem?_eq_getElem X, colorList_map, colorList_map, ←List.map_append, List.getElem?_map, getElem?_eq_getElem x];rfl
 | inr k=>
   have w(x): Boundary.sourceColors (z.source.recolor d) x=d (Boundary.sourceColors z.source x):=by cases x<;>rfl
   exact w ((endpointEquiv A.n).symm (p.spectator k))

include i j e in
lemma componentEquiv_exists (P : ((T F).pairSystem (U G)).Coordinates E) :
 ∃ f : Fin M.dotIndices.length ⊕ Y≃ E, ∀x : E→Bool, componentColors u b M (P.equiv Bool x) = x ∘
   f := by
 let f := componentLabels u b M i j e (P.equiv E id)
 have h (v : E→Bool) : componentColors u b M (P.equiv Bool v) = v∘ f := by
   erw [← componentLabels_eq (i := i) (j := j) (e := e), show P.equiv Bool v = _ from Lee.ColoringSystem.NaturalEquiv.natural P v id]; exact componentLabels_map ..
 have B : Bijective (fun v : E→Bool => v∘f) := by
    have w : Bijective ((componentColors u b M) ∘ P.equiv Bool) :=
      (componentColors_bijective u b M i j e).comp (P.equiv Bool).bijective
    exact Eq.mp (congrArg (fun f : (E→Bool)→_ => Bijective f) (funext h)) w
 exact ⟨Equiv.ofBijective f ⟨surjective_comp_right_iff_injective.mp B.2,
       injective_comp_right_iff_surjective.mp B.1⟩, h⟩

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase

/-! ## Quantum weight for each entry -/

namespace OAI.Geometry.Skein.LeePhase

open Function List

def boundaryExponent (e p : Bool) := if e then if p then 0 else 1 else (0 : ℕ)

def dotExponent (d p : Bool) := if p then 0 else if d then 1 else (3 : ℕ)

def boundarySum (e p : ColorList) := (e.zipWith boundaryExponent p).sum

def dotSum (x y : ColorList) := (x.zipWith dotExponent y).sum

def DottedEntry.exponent (p : DottedEntry) (e f : ColorList) (x y : ColorPath) :=
  p.phase+ boundarySum e x.input+ boundarySum (f.map Bool.not) (outputColors x) +
    dotSum p.dots (dotColors p x y)

def DottedEntry.coeff (p : DottedEntry) (e f : ColorList) (x y : ColorPath) : GaussianCoeff :=
  if matchesBool p x y then GaussianCoeff.iPow (p.exponent e f x y) else 0

def dotDegree (d : Bool) : ℤ := if d then 1 else -1

def dotDegreeSum (p : DottedEntry) : ℤ := (p.dots.map dotDegree).sum

def countTrue (e : ColorList) : ℕ := (e.map Bool.toNat).sum

abbrev boundaryDegree (e f : ColorList) : ℕ := countTrue e+countTrue (f.map Bool.not)

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.Complexes.Matching (StateMatrix CompatiblePair SameEnds boundaryFactor)
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y} {v x : Word A B} {w s : Program}

lemma root_eq_boundary_pow (B : Bool) : leeRoot B = I^ boundaryExponent true B*sqrtTwo := by
  cases B<;> simp [boundaryExponent, I, leeRoot, sqrtTwo]

private lemma cancel_phase(X H : ℂ) (E : ℂ) (h₀ : E ≠ 0) (k l w z : ℕ) :
    X*I^k*I^l*H / (sqrtTwo^w * (I^k*I^l)*E) = (X*sqrtTwo^z/sqrtTwo^w)*(H*(sqrtTwo^z)⁻¹*E⁻¹) := by
    have e:sqrtTwo≠0:=by unfold sqrtTwo; simp
    unfold I; field_simp

lemma factor_eq_dot_pow (b p : Bool) : factor b p = I ^ dotExponent b p * sqrtTwo⁻¹ := by
 have m: I^3= -I:= by norm_num [I,pow_succ];
 have e:sqrtTwo≠0:=by unfold sqrtTwo; simp
 have h : I ≠ 0 := Complex.I_ne_zero
 cases b<;>cases p <;> rw [factor, root_eq_boundary_pow] <;> norm_num [dotExponent, boundaryExponent, I]
 · exact mul_comm ..
 rw [div_eq_mul_inv, _root_.mul_inv_rev]; simp [mul_comm]

lemma zipWith_ofFn {D} {C} {W} (f : D→C→W) (g : Fin n→D) (c : Fin n→C) :
    List.zipWith f (ofFn g) (ofFn c) = ofFn (fun i => f (g i) (c i)) := by
 induction n with
 | zero => simp only [ofFn_zero];rfl
 | succ n ih=> rw [List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,ih, List.ofFn_succ]

lemma sum_eq_list_sum {C} (h : Fin n→C) [AddCommMonoid C] : ∑ i, h i = (ofFn h).sum :=
  (List.sum_ofFn ..).symm

lemma pow_zipWith_sum {D} {C} (f : D→C→ℕ) (g : Fin n→D) (c : Fin n→C) :
    I^(((ofFn g).zipWith f (ofFn c)).sum) = ∏ i, I^f (g i) (c i) := by
 rw [zipWith_ofFn, ← sum_eq_list_sum]
 exact Finset.prod_pow_eq_pow_sum .. |>.symm

namespace RestrictedWord
variable (u : RestrictedWord p q v w) (b : RestrictedWord p q x s)
  {F : v.basedComplex.complex.gradedSum.Vertex} {G : x.basedComplex.complex.gradedSum.Vertex}
local notation "T"=> v.basedComplex.complex.gradedSum.resolution
local notation "U"=>x.basedComplex.complex.gradedSum.resolution
variable (M : DottedEntry)

abbrev marks (p : StrandEmbedding m n Y) := p.restrictCore checkerboard

variable [Fintype Y]

include u in
omit [Fintype Y] in
lemma spectator_parity (c : Y) : checkerboard (p.spectator c) = checkerboard (q.spectator c) := by
 induction u with
 | nil=>rfl
 | cons a b ih=>
   refine Eq.trans ?_ ih
   cases a with
   | cup k=> rw [k.mapSpectator, checkerboard_skipPair]
   | cap k=> rw [k.mapSpectator,checkerboard_skipPair]
   | cross=> rfl

private lemma count_split {m n : ℕ} {Z : Type}[Fintype Z] (p : StrandEmbedding m n Z)
    (g : Fin n→Bool) (P : Fin n→Prop) [DecidablePred P] [Fintype (Subtype P)]
    (h : ∀i, P i ↔ g i = true) :
    Fintype.card (Subtype P) = countTrue (p.restrictCore g)+∑ a : Z, (g (p.spectator a)).toNat := by
 classical
 calc
 _=∑ _:Subtype P, (1:ℕ) := by simp
 _=∑ i, (g i).toNat := by
      rw [← Finset.sum_subtype (Finset.univ.filter P) (p := P) (by simp) (fun _ => (1 : ℕ))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_); by_cases e : g i = true
      · rw [ite_eq_left ((h _).mpr e)];simp [e]
      rw [ite_eq_right (mt (h i).mp e)]; simp [Bool.eq_false_iff.mpr e]
 _=_:= by rw [← p.equiv.sum_comp (fun x=>(g x).toNat),Fintype.sum_sum_type]; unfold countTrue StrandEmbedding.restrictCore; rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma not_marks {k} {Z} (q : StrandEmbedding n k Z) :
    (marks q).map Bool.not = q.restrictCore (fun i => !(checkerboard i)) := by
  unfold marks StrandEmbedding.restrictCore; rw [List.map_ofFn]; rfl

include u in
lemma boundaryDegree_add_card :
    boundaryDegree (marks p) (marks q)+Fintype.card Y = Fintype.card
      (A.basedBoundary.incoming ⊕ B.basedBoundary.outgoing) := by
 classical
 unfold boundaryDegree; rw [Fintype.card_sum, not_marks]
 rw [show Fintype.card A.basedBoundary.incoming = _ from count_split p checkerboard
     (fun i => checkerboard i) (fun _ => Iff.rfl),
      show Fintype.card B.basedBoundary.outgoing=_ from count_split q (Bool.not ∘checkerboard) (fun i=> ¬(checkerboard i=true)) (by simp)]
 have h :
     ∑ c : Y, (checkerboard (p.spectator c)).toNat+∑ c : Y,
       (!(checkerboard (q.spectator c))).toNat = Fintype.card Y := by
     rw [← Finset.sum_add_distrib]
     exact Eq.trans (Finset.sum_congr rfl (g := fun c => 1) (fun i _ => by rw [spectator_parity u i]; cases checkerboard _ <;>decide)) (by simp)
 dsimp [Function.comp_apply] at *
 rw [show (Bool.not ∘ checkerboard (n := B.n)) = fun i => !(checkerboard i) from rfl]
 unfold marks; omega

private lemma root_product_split {m n : ℕ} {Z : Type}[Fintype Z] (p : StrandEmbedding m n Z)
    (g : Fin n→Bool) (c : Fin n→Bool)
    (P : Fin n→Prop)[DecidablePred P][Fintype (Subtype P)](h : ∀i, P i ↔ g i = true) :
 (∏ i : Subtype P, leeRoot (c i.val)) = sqrtTwo^countTrue (p.restrictCore g) *
   I^boundarySum (p.restrictCore g) (p.restrictCore c) * ∏ y : Z, if g (p.spectator y) then leeRoot
   (c (p.spectator y)) else 1 := by
 classical
 rw [← Finset.prod_subtype (Finset.univ.filter P) (by simp) (fun i => leeRoot (c i)),
     Finset.prod_filter]
 simp only [h]
 rw [← p.equiv.prod_comp (fun i => if g i then leeRoot (c i) else (1 : ℂ)), Fintype.prod_sum_type]
 congr 1
 unfold boundarySum countTrue StrandEmbedding.restrictCore
 rw [List.map_ofFn, List.sum_ofFn, pow_zipWith_sum, ← Finset.prod_pow_eq_pow_sum,
     ← Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl (fun i _ => ?_)
 change (if g (p.core i) then leeRoot (c _) else 1 : ℂ) =
   sqrtTwo^(g (p.core i)).toNat*I^boundaryExponent (g (p.core i)) (c _)
 cases e : g (p.core i)<;> simp [boundaryExponent, root_eq_boundary_pow, mul_comm]

lemma boundary_weight (z : CompatiblePair (T F) (U G) Bool) :
 boundaryFactor z.source.L = sqrtTwo^(boundaryDegree (marks p) (marks q))*
   (I ^ (boundarySum (marks p) (path u ⟨F, z.source⟩).input + boundarySum ((marks q).map Bool.not)
       (outputColors (path u ⟨F, z.source⟩)))) *
   (boundaryFactor (u.leftSpectators ⟨F, z.source⟩)) := by
 classical
 let x : BasedTangle.State v.basedComplex.complex := ⟨F, z.source⟩; let w := LeePhase.leftColors v.basedComplex x; let y := LeePhase.rightColors v.basedComplex x
 rw [Matching.boundaryFactor, Fintype.prod_sum_type, path_output]; unfold boundaryDegree
 rw [not_marks q]
 have l(i : A.basedBoundary.incoming) : w i.val = z.source.L (.inl i) :=
   congrArg (Boundary.sourceColors z.source) ((endpointEquiv A.n).symm_apply_apply (.inl i))
 have r(i : B.basedBoundary.outgoing) : y i.val = z.source.L (.inr i) :=
   congrArg (Boundary.targetColors z.source) ((endpointEquiv B.n).symm_apply_apply (.inr i))
 simp_rw [← l, ← r]
 let f : Y→Bool := checkerboard∘p.spectator; let g : Y→Bool := checkerboard∘ q.spectator
 let H := p.restrictSpectators w
 have U' : f = g := funext (spectator_parity u)
 have V : H = q.restrictSpectators y := left_eq_right u _
 have i := root_product_split p checkerboard w (fun i => checkerboard i) (fun _ => Iff.rfl)
 have d :=
   root_product_split q (fun i => (!(checkerboard i))) y (fun i => ¬checkerboard i = true) (by simp)

 erw [i, d];

 let j := (marks q).map Bool.not
 let κ(α : ColorList)(η : ℕ) := sqrtTwo ^ countTrue α*I^η
 change κ _ _ * (∏ i : Y, if f i then leeRoot (H i) else (1 : ℂ)) *
   (κ _ _ * (∏ i : Y, if Bool.not (g i) then leeRoot ((q.restrictSpectators y) i) else (1 : ℂ))) =
   sqrtTwo^( _+_) * I^(_+_)*boundaryFactor H
 rw [←V, ←U', mul_mul_mul_comm, ← Finset.prod_mul_distrib, show (∏ i : Y, _) =
     boundaryFactor H from ?_]
 · unfold κ;rw [mul_mul_mul_comm (sqrtTwo^_) (I^_), ←pow_add, ←pow_add]; rfl
 unfold boundaryFactor
 refine Finset.prod_congr rfl (fun i _ => ?_)
 cases f i<;> simp

variable (Z : DottedEntry)

omit [Fintype Y] in
lemma dotDegree_eq (j : Fin Z.dotIndices.length→Bit) (h : ofFn j = Z.dots) :
    degree j = dotDegreeSum Z := by
  unfold degree dotDegreeSum;rw [← h, List.map_ofFn, List.sum_ofFn];rfl

lemma dotted_coeff (z : CompatiblePair (T F) (U G) Bool) (j : Fin Z.dotIndices.length→Bit)
    (h : ofFn j = Z.dots) :
 GaussianCoeff.toComplex (GaussianCoeff.iPow (Z.exponent (marks p) (marks q) (u.path ⟨F, z.source⟩)
       (b.path ⟨G, z.target⟩)))/boundaryFactor z.source.L =
   (I^Z.phase * sqrtTwo^ Z.dotIndices.length / sqrtTwo^(boundaryDegree (marks p)
         (marks q)))*monomial (Sum.elim j (fun _ : Y => false)) (u.componentColors b Z z) := by
 classical
 rw [GaussianCoeff.toComplex_iPow]; simp only [DottedEntry.exponent, pow_add]; rw [u.boundary_weight z, pow_add (a := I), ← h, ← restrict_dotColors, dotSum, pow_zipWith_sum]
 let f := u.componentColors b Z z; let e := (path u ⟨F, z.source⟩).input; let k := boundarySum (marks p) e; let L := boundarySum ((marks q).map Bool.not) (outputColors (path u ⟨F, z.source⟩)); let X := I ^Z.phase
 let g : Fin Z.dotIndices.length→Bit := f∘Sum.inl; let r := u.leftSpectators ⟨F, z.source⟩
 let H := (∏ i, I^dotExponent (j i) (g i))
 have Y' :
     monomial (Sum.elim j (fun _ : Y => false)) f = H * (sqrtTwo ^ Z.dotIndices.length)⁻¹ *
       (boundaryFactor r)⁻¹ := by
   unfold monomial; rw [Fintype.prod_sum_type]
   congr 1
   · change ∏ i : Fin Z.dotIndices.length, factor (j i) (g i) = _
     simp_rw [factor_eq_dot_pow]
     rw [Finset.prod_mul_distrib]; simp
     rfl
   change ∏ i : Y, factor false (r i) = _
   simp_rw [factor_unit]; rw [Finset.prod_inv_distrib];rfl
 rw [show monomial _ _ = _ from Y']
 have h₁ : sqrtTwo≠0:=by unfold sqrtTwo;simp
 have h₂ : boundaryFactor r ≠ 0 := Matching.boundaryFactor_ne_zero _
 change X * I^k * I^L * H / (sqrtTwo^_ * (I^k * I^L) * boundaryFactor r) = _
 rw [←pow_add sqrtTwo]
 exact cancel_phase X H (boundaryFactor r) h₂ _ _ (boundaryDegree ..) _

def unsignedCoeff (C : DottedEntry) (i : BasedTangle.State v.basedComplex.complex)
    (j : BasedTangle.State x.basedComplex.complex) :=
  if u.leftSpectators i = b.leftSpectators j then GaussianCoeff.toComplex
    (C.coeff (marks p) (marks q) (u.path i) (b.path j)) else 0

lemma matches_of_ne_zero {i : BasedTangle.State v.basedComplex.complex}
    {j : BasedTangle.State x.basedComplex.complex} (t : unsignedCoeff u b Z i j ≠ 0) :
    Matches Z (path u i) (path b j) ∧ u.leftSpectators i = b.leftSpectators j := by
  unfold unsignedCoeff at t; split at t; swap; contradiction; unfold DottedEntry.coeff at t; split at t;exact ⟨(matchesBool_iff ..).mp ‹_›,‹_›⟩; simp at t

def entryMap (C : DottedEntry) : v.basedComplex.complex.Matrices x.basedComplex.complex :=
  Matrix.of fun j i => u.koszulSign i*b.koszulSign j*unsignedCoeff u b C i j

lemma entryMap_apply (j i) :
    entryMap u b Z j i = u.koszulSign i * b.koszulSign j * unsignedCoeff u b Z i j := rfl

variable (D : ℤ)

omit [Fintype Y] in
lemma exists_ofFn (a : ResolutionBits) (h : a.length = m) : ∃ b : Fin m→Bit, ofFn b = a := by
  subst m;exact ⟨a.get, List.ofFn_get a⟩

lemma entryMap_graded (ok : Z.ValidColors (colorPaths w m) (colorPaths s m))
    (δ : Z.dots.length = Z.dotIndices.length)
  (α : cubeHeight w Z.source-(weight (baseBits v) : ℤ) = (cubeHeight s Z.target :
        ℤ)-(weight (baseBits x) : ℤ))
  (β : dotDegreeSum Z ≤ crossingShift w Z.source+ 3*(weight (baseBits v) :
        ℤ)-(crossingShift s Z.target+3*(weight (baseBits x) : ℤ))-boundaryDegree (marks p)
      (marks q)) :
 entryMap u b Z ∈ v.basedComplex.complex.gradedSum.filteredMaps x.basedComplex.complex.gradedSum 0
   0 := by
 classical
 have sub (k : BasedTangle.State v.basedComplex.complex)(l :
       BasedTangle.State x.basedComplex.complex)(t : entryMap u b Z l k ≠ 0) :
     u.vertexBits k.1 = Z.source ∧ b.vertexBits l.1 = Z.target := by
    rw [entryMap_apply] at t
    obtain ⟨⟨i, j, _⟩, _⟩ := matches_of_ne_zero u b Z (right_ne_zero_of_mul t); exact ⟨(u.bits_path k).symm.trans i, (b.bits_path l).symm.trans j⟩
 apply GradedSum.mem_filteredMaps_iff.mpr
 constructor
 · intro j i d
   ext a c
   change entryMap u b Z ⟨j, a⟩ ⟨i, c⟩ = 0
   by_contra h
   obtain ⟨l, p⟩ := sub ⟨_, _⟩ ⟨_, _⟩ h
   apply d; erw [zero_add, (bidegree b _).1, (bidegree u _).1]; exact (congrArg (fun S => ((cubeHeight s S : ℤ)-weight (baseBits x))) p).trans (α.symm.trans (congrArg (fun S => ((cubeHeight w S : ℤ)-weight (baseBits v))) l).symm)
 intro j i
 by_cases sH : u.vertexBits i = Z.source ∧ b.vertexBits j = Z.target
 · refine Matching.mem_filteredMaps_iff.mpr ⟨?_, ?_⟩
   · intro a c w
     change entryMap u b Z ⟨j, c⟩ ⟨i, a⟩ = 0
     by_contra k; rw [entryMap_apply] at k
     obtain ⟨⟨_, _, l, r⟩, m⟩ := matches_of_ne_zero u b Z (right_ne_zero_of_mul k)
     exact w ((RestrictedWord.aligned_iff u b _ _).2 ⟨l, r, m⟩)
   let P := Matching.orbitCoordinates (T i) (U j)
   let M : Type := OrbitColoring.Orbits (Matching.closurePermutation (T i) (U j))
   obtain ⟨d, e⟩ := u.componentEquiv_exists b Z sH.1 sH.2 ok P
   erw [knownFiltration P, Coordinates.filtration_eq_pullback P]
   obtain ⟨g, k⟩ := exists_ofFn Z.dots δ
   let V := (Sum.elim g (fun _ : Y => false))
   let N : ℤ :=
     (0+v.basedComplex.complex.gradedSum.q i-x.basedComplex.complex.gradedSum.q j)-(Fintype.card
         (A.basedBoundary.incoming⊕ B.basedBoundary.outgoing) : ℤ)
   let W := Matching.normalizedEntry (GradedSum.row (entryMap u b Z) j i)
   have h₀ : degree (V ∘ d.symm) ≤ N := by
      rw [degree_reindex]; unfold degree; rw [Fintype.sum_sum_type]
      change degree g + (∑ _ : Y, Lee.dotDegree false) ≤ _
      rw [dotDegree_eq Z g k];
      simp only [Finset.sum_const, Finset.card_univ, Lee.dotDegree, Bool.false_eq_true, ite_false,
          nsmul_eq_mul, mul_neg, mul_one]
      unfold N; rw [(u.bidegree i).2, (b.bidegree j).2, sH.1, sH.2, zero_add, ← boundaryDegree_add_card u, Nat.cast_add]; linarith
   let t := I^koszulExponent w (baseBits v) (u.vertexBits i); let t' := I^koszulExponent s (baseBits x) (b.vertexBits j)
   let c :=
     (I^Z.phase * sqrtTwo^ Z.dotIndices.length / sqrtTwo^(boundaryDegree (marks p) (marks q)))
   change Coordinates.pull P W ∈ _
   rw [show Coordinates.pull P W = ((t*t')*c) • monomial (V∘d.symm) from ?_]
   · exact Submodule.smul_mem _ _ (monomial_mem_filtration _ _ h₀)
   ext l
   let r := P.equiv Bool l; let B := u.componentColors b Z r
   have h : Matches Z (path u ⟨_, r.source⟩) (path b ⟨_, r.target⟩) :=
     ((mem_matchingPairs ..).mp (paths_mem_matchingPairs u b Z sH.1 sH.2 r)).2.2
   change (t*t'* u.unsignedCoeff b Z _ _)/boundaryFactor r.source.L = (t*t'*c)*monomial _ l
   unfold unsignedCoeff DottedEntry.coeff; rw [ite_eq_left (u.spectators_agree b r), ite_eq_left ((matchesBool_iff ..).mpr h), mul_div_assoc, u.dotted_coeff b Z r g k, show u.componentColors b Z r = _ from e l]
   have t : monomial (V∘d.symm) l = monomial V (l ∘ d) :=
     (monomial_reindex d (V∘d.symm) l).symm.trans (by simp [comp_assoc])
   rw [t]; unfold c;simp only [mul_assoc]; rfl
 have q : GradedSum.row (entryMap u b Z) j i = 0 := by
    ext a b; by_contra t
    exact sH (sub ⟨i, b⟩ ⟨j, a⟩ t)
 rw [q]; exact Submodule.zero_mem _

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

def tableCoeff (l : List DottedEntry) (e d : ColorList) (x y : ColorPath) : GaussianCoeff :=
  (l.map fun p => p.coeff e d x y).sum

def preDiff (l : Program) (E : List ColorPath) (x : ColorPath) (k : ColorPath→GaussianCoeff) : GaussianCoeff := ((E.filterMap fun z => let u := differentialEntry l x z; if u = 0 then none else some (k z*u))).sum

def postDiff (l : Program) (E : List ColorPath) (x : ColorPath) (k : ColorPath→GaussianCoeff) : GaussianCoeff := ((E.filterMap fun z => let u := differentialEntry l z x; if u = 0 then none else some (u*k z))).sum

def IsGradedChainMap (l : List DottedEntry) (w s : Program) (e f : ColorList) (D : ℤ)
    (a b : List ColorPath) :
    Prop :=
 (∀ p ∈ l, DottedEntry.ValidColors p a b ∧ p.dots.length = p.dotIndices.length ∧
      (cubeHeight w p.source : ℤ)-(cubeHeight s p.target : ℤ) = D ∧ dotDegreeSum p ≤ crossingShift w p.source - crossingShift s p.target + 3*D-boundaryDegree e f) ∧
 a.Nodup ∧ b.Nodup ∧ ∀ x ∈ a, ∀ y ∈ b, sameBoundary x y = true →
    preDiff w (a.filter (sameBoundary x ·)) x (fun U => tableCoeff l e f U y) =
      postDiff s (b.filter (sameBoundary · y)) y (fun u => tableCoeff l e f x u)

instance (l : List DottedEntry) (w s : Program) (e f : ColorList) (D : ℤ) (a b : List ColorPath) :
    Decidable (IsGradedChainMap l w s e f D a b) := by
  unfold IsGradedChainMap; infer_instance

namespace GaussianCoeff

lemma toComplex_preDiff (E : List ColorPath) (a : Program) (x : ColorPath)
    (k : ColorPath→GaussianCoeff) :
    toComplex (preDiff a E x k) = (E.map fun z => GaussianCoeff.toComplex
        (k z)*GaussianCoeff.toComplex (differentialEntry a x z)).sum := by
 unfold preDiff
 induction E with
 | nil=> simp
 | cons b l ih=>
    dsimp only
    by_cases u : differentialEntry a x b = 0 <;>simp [u, ih]

lemma toComplex_postDiff (E : List ColorPath) (a : Program) (x : ColorPath)
    (k : ColorPath→GaussianCoeff) :
    toComplex (postDiff a E x k) = (E.map fun z => toComplex (differentialEntry a z x)*toComplex
        (k z)).sum := by
 unfold postDiff
 induction E with
 | nil=> simp
 | cons b l ih=>
    dsimp only; by_cases u : differentialEntry a b x = 0 <;>simp [u, ih]

end GaussianCoeff
open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.Complexes.Matching (StateMatrix CompatiblePair SameEnds boundaryFactor)
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y} {v x : Word A B} {w s : Program}
namespace RestrictedWord
variable (u : RestrictedWord p q v w) (b : RestrictedWord p q x s)
variable [Fintype Y]

def tableMap (l : List DottedEntry) : v.basedComplex.complex.Matrices x.basedComplex.complex :=
  (l.map (entryMap u b)).sum

lemma tableMap_apply (l : List DottedEntry) (i j) :
    tableMap u b l j i = u.koszulSign i*b.koszulSign j*(if u.leftSpectators i =
        b.leftSpectators j then GaussianCoeff.toComplex (tableCoeff l (marks p) (marks q) (path u i)
          (path b j)) else 0) := by
 induction l with
 | nil=> split<;>simp [tableCoeff,tableMap]
 | cons k l h=>
   change (entryMap u b k+tableMap u b l) j i = _
   simp only [Matrix.add_apply, entryMap_apply, h, unsignedCoeff, tableCoeff, map_cons, List.sum_cons]; split
   · rw [GaussianCoeff.toComplex_add];ring
   ring

lemma tableMap_graded (l : List DottedEntry) {D} (δ : (weight (baseBits v) : ℤ)-
      (weight (baseBits x) : ℤ) = D) (ok : IsGradedChainMap l w s (marks p) (marks q) D
      (colorPaths w m) (colorPaths s m)) :
    tableMap u b l ∈ v.basedComplex.complex.gradedSum.filteredMaps x.basedComplex.complex.gradedSum
      0 0 := by
 unfold tableMap; refine list_sum_mem (fun z h => ?_); obtain ⟨k, u, rfl⟩ := List.mem_map.mp h; obtain ⟨H, K, M, N⟩ := ok.1 _ u; exact entryMap_graded _ _ _ H K (by omega) (by omega)

omit [Fintype Y] in
lemma sameBoundary_of_aligned (k j : BasedTangle.State v.basedComplex.complex)
    (h : v.basedComplex.complex.d j k ≠ 0) :
    sameBoundary (path u k) (path u j) = true ∧ leftSpectators u k = u.leftSpectators j := by
 let v := (u.aligned_iff u _ _).mp (GradedSum.preserves v.basedComplex.complex.d_filtered h).ends
 exact ⟨decide_eq_true ⟨v.1, v.2.1⟩, v.2.2⟩

section sum
variable {X : Type} [Fintype X] {f : X→ℂ}

lemma sum_fiber_eq_list_sum {T : List ColorPath} (N : T.Nodup) (g : X→ColorPath) (C : X→Prop)
    (r : ∀x : {x//x ∈ T}, ∃! y, g y = x ∧ C y) (q : ColorPath→ℂ) (h : ∀ x, f x ≠ 0→ g x ∈ T ∧ C x)
    (a : ∀ y, g y ∈ T→ C y→ f y = q (g y)) :
    ∑ z, f z = (T.map q).sum := by
 classical
 let L := Finset.univ.filter (fun x => g x ∈ T ∧ C x)
 have H(x): x∈ L↔g x∈ T∧C x:=by simp [L]
 conv_lhs => rw [← Finset.sum_subset (s₁ := L) (Finset.subset_univ _) (fun i _ m => not_not.mp ((mt (fun u => (H _).2 (h i u))) m))]
 rw [show (T.map q).sum = ∑ x ∈ T.toFinset, q x from ?_]
 refine Finset.sum_bij (fun x _ => g x) (fun x h => List.mem_toFinset.mpr ((H _).mp h).1) ?_ ?_ ?_
 · intro x h y t e; let v : {x//x ∈ T} := ⟨g y, ((H _).mp t).1⟩
   exact (r v).unique ⟨e, ((H _).mp h).2⟩ ⟨rfl, ((H _).mp t).2⟩
 · intro z k; obtain ⟨d, ⟨u, w⟩, _⟩ := r ⟨z, List.mem_toFinset.mp k⟩
   exact ⟨d, (H _).mpr ⟨u.symm ▸ List.mem_toFinset.mp k, w⟩, u⟩
 exact fun y h => a _ ((H _).mp h).1 ((H _).mp h).2
 exact (List.sum_toFinset q N).symm

end sum
variable (l : List DottedEntry) {D : ℤ} (δ : (weight (baseBits v) : ℤ)- (weight (baseBits x) : ℤ) =
    D) (ok : IsGradedChainMap l w s (marks p) (marks q) D (colorPaths w m) (colorPaths s m))

omit [Fintype Y] in
lemma existsUnique_point {T : List ColorPath} (t : ∀x ∈ T, x ∈ colorPaths w m) (Y : Colors Y)
    (k : {x//x ∈ T}) :
    ∃! i : BasedTangle.State v.basedComplex.complex, path u i = k ∧ u.leftSpectators i = Y := by
 obtain ⟨i, v, c⟩ := exists_point u k Y (t _ k.prop)
 exact ⟨i, ⟨v, c⟩, fun x ⟨p, h⟩ => point_ext u (p.trans v.symm) (h.trans c.symm)⟩

private lemma mul_list_sum {T} (S : List T) (g : T→ℂ) (c : ℂ) :
    (S.map fun z => c*g z).sum = c*(S.map g).sum := by
  induction S<;>simp [*, mul_add]
include ok δ
omit δ in
lemma tableMap_mul_diff (i : BasedTangle.State v.basedComplex.complex)
    (j : BasedTangle.State x.basedComplex.complex) (A : SameEnds i.2 j.2) :
      let E := (colorPaths w m).filter (sameBoundary (u.path i) ·);
     (tableMap u b l * v.basedComplex.complex.d) j i =
       u.koszulSign i*b.koszulSign j*sqrtTwo*GaussianCoeff.toComplex
         (preDiff w E (u.path i) (fun k => tableCoeff l (marks p) (marks q) k (path b j))) := by
 intro E
 rw [Matrix.mul_apply, GaussianCoeff.toComplex_preDiff]
 let x := path u i; let y := path b j
 obtain ⟨L, R, S⟩ := (RestrictedWord.aligned_iff ..).mp A
 let g (z : ColorPath) :=
   GaussianCoeff.toComplex (tableCoeff l (marks p) (marks q) z y)*GaussianCoeff.toComplex
     (differentialEntry w x z)
 let w0 := u.koszulSign i*b.koszulSign j*sqrtTwo
 rw [show w0*(E.map g).sum = (E.map (fun z => w0*g z)).sum from (mul_list_sum E g w0).symm]
 apply sum_fiber_eq_list_sum (List.Nodup.filter _ ok.2.1) (u.path) (fun v => u.leftSpectators v =
     u.leftSpectators i) (existsUnique_point u (fun _ h => (List.mem_filter.mp h).1) _)
   (fun z => w0*g z)
 · intro v h
   have ⟨L, S⟩ := sameBoundary_of_aligned u i v (right_ne_zero_of_mul h)
   exact ⟨List.mem_filter.mpr ⟨u.path_mem _, L⟩, S.symm⟩
 intro v _ H; rw [u.differential_apply i v, ite_eq_left H.symm, tableMap_apply, ite_eq_left (H.trans S)]
 change _ * _ = _*(GaussianCoeff.toComplex _ * GaussianCoeff.toComplex _)
 unfold w0
 linear_combination u.koszulSign i*b.koszulSign j*sqrtTwo* (GaussianCoeff.toComplex (tableCoeff l (marks p) (marks q) (path u v) y)*GaussianCoeff.toComplex (differentialEntry w x (path u v))) * koszulSign_sq u v

omit δ in
lemma diff_mul_tableMap (i : BasedTangle.State v.basedComplex.complex)
    (j : BasedTangle.State x.basedComplex.complex) (A : SameEnds i.2 j.2) :
      let E := (colorPaths s m).filter (sameBoundary · (b.path j));
     (x.basedComplex.complex.d * tableMap u b l) j i =
       u.koszulSign i*b.koszulSign j*sqrtTwo*GaussianCoeff.toComplex
         (postDiff s E (b.path j) (fun k => tableCoeff l (marks p) (marks q) (u.path i) k)) := by
 intro E
 rw [Matrix.mul_apply, GaussianCoeff.toComplex_postDiff]
 let X := path u i; let y := path b j
 obtain ⟨L, R, S⟩ := (RestrictedWord.aligned_iff ..).mp A
 let g (z : ColorPath) :=
   GaussianCoeff.toComplex (differentialEntry s z y)*GaussianCoeff.toComplex
     (tableCoeff l (marks p) (marks q) X z)
 let w := u.koszulSign i*b.koszulSign j*sqrtTwo
 rw [show w*(E.map g).sum = (E.map (fun z => w*g z)).sum from (mul_list_sum E g w).symm]
 apply sum_fiber_eq_list_sum (List.Nodup.filter _ ok.2.2.1) (b.path) (fun v => b.leftSpectators v =
     b.leftSpectators j) (existsUnique_point b (fun _ h => (List.mem_filter.mp h).1) _)
   (fun z => w*g z)
 · intro v h
   have ⟨L, S⟩ := sameBoundary_of_aligned b v j (left_ne_zero_of_mul h)
   exact ⟨List.mem_filter.mpr ⟨b.path_mem _, L⟩, S⟩
 intro v _ H; rw [b.differential_apply v j, ite_eq_left H, tableMap_apply, ite_eq_left (S.trans H.symm)]
 change _ * _ = _*(GaussianCoeff.toComplex _ * GaussianCoeff.toComplex _); unfold w
 linear_combination u.koszulSign i*b.koszulSign j*sqrtTwo* (GaussianCoeff.toComplex (differentialEntry s (path b v) y)*GaussianCoeff.toComplex (tableCoeff l (marks p) (marks q) X (path b v))) * koszulSign_sq b v

lemma tableMap_chainMap :
    tableMap u b l ∈ Hom v.basedComplex.complex x.basedComplex.complex 0 0 := by
 classical
 have H := tableMap_graded u b l δ ok
 refine (ChainComplex.mem_hom_iff ..).mpr ⟨H, ?_⟩
 suffices Q :
     x.basedComplex.complex.d * tableMap u b l = tableMap u b l* v.basedComplex.complex.d from ?_
 · rw [ChainComplex.homDifferential_apply, χ_zero, one_smul, Q, sub_self]
 ext ⟨i, a⟩ ⟨j, c⟩
 let I : BasedTangle.State x.basedComplex.complex := ⟨i, a⟩; let J : BasedTangle.State v.basedComplex.complex := ⟨j, c⟩
 by_cases Y0 : SameEnds c a
 · rw [diff_mul_tableMap u b l ok J I (show _ from Y0), tableMap_mul_diff u b l ok J I
       (show _ from Y0)]
   obtain ⟨L, R, _⟩ := (u.aligned_iff b J I).mp Y0
   exact congrArg (fun P => u.koszulSign J*b.koszulSign I*sqrtTwo*P)
     (congrArg GaussianCoeff.toComplex ((ok.2.2.2 (u.path J) (u.path_mem _) (b.path I)
           (b.path_mem _) (decide_eq_true ⟨L, R⟩)).symm))
 have t {w : v.basedComplex.complex.Matrices x.basedComplex.complex}{j₀ l₀ : ℤ}(h : w ∈
       GradedSum.filteredMaps _ _ j₀ l₀) :
     w I J = 0 :=
   by_contra fun v => Y0 (GradedSum.preserves h v).ends
 exact (t (GradedSum.mul_filtered x.basedComplex.complex.d_filtered H)).trans
   (t (GradedSum.mul_filtered H v.basedComplex.complex.d_filtered)).symm

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase
