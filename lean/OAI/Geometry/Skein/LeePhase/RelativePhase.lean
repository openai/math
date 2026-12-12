import OAI.Geometry.Skein.Lee.NormalizedTransport
import OAI.Geometry.Skein.LeePhase.ChainMaps

/-!
The exponent of the relative Lee phase splits into a local term and contributions from
spectator strands. Finite identities for a move imply phase preservation at arbitrary width.
-/

namespace OAI.Geometry.Skein.LeePhase

open Function List

def crossExponent (a b p q e w : ℕ) :=
  2*b*e*w + 2*a*e*w + 2*a*b + 2*a*p*q + 2*a*b*w + a*w + 2*b*p + 2*a*b*p*q + b*w + 2*a*b*p +
    2*b*p*q + 2*a*q + 2*a*p + 3*b + 2*a*e

def crossSpectatorExponent (a b p q w x y : ℕ) (above : Bool) : ℕ :=
  if above then 2*b*q*y + 2*a*y + 2*a*q + 2*b*w*y + 2*a*w*y + 2*b*p + 2*a*p*y + 2*b else 2*a*x +
    2*a*x*y + 2*b*x*y + 2*b*x

structure ColorChange where
  base : Bool
  other : Bool
  deriving DecidableEq

def ColorChange.flips (p : ColorChange) : Bool := xor p.base p.other

def ColorChange.flipNat (p : ColorChange) : ℕ := p.flips.toNat

def ColorChange.baseNat (p : ColorChange) : ℕ := p.base.toNat

def ColorChange.rises (p : ColorChange) : Bool := (!p.base) && p.other

def pairExponent (f:OpKind)(p q:ColorChange)(w:Bit): Nat:= match f with
 | .cup => p.rises.toNat*2
 | .cap => 0
 | .cross e=> crossExponent p.flipNat q.flipNat p.baseNat q.baseNat e.toNat w.toNat

def spectatorExponent (f:OpKind)(p q:ColorChange)(w:Bit) (above:Bit)(v:Bit)(S:ColorChange) : Nat:= match f with
| .cross _ => S.flipNat * crossSpectatorExponent p.flipNat q.flipNat p.baseNat q.baseNat w.toNat v.toNat S.baseNat above
| _=> S.rises.toNat*p.rises.toNat*above.toNat*2

section computation

def colorAt (a : ColorList) (n : ℕ) : Bit := a[n]?.getD false

def changeAt (a b : ColorList) (i : ℕ) : ColorChange := ⟨colorAt a i, colorAt b i⟩

def wideEnd (x : OpKind) (a b : ColorList) : ColorList := if x=.cup then b else a

def pairTerm (r s : ColorList) (p : ColorList) (o : Op) :=
  pairExponent o.kind (changeAt r s o.position) (changeAt r s (o.position+1)) (colorAt p o.position)

def externalTerm (r s : ColorList) (p : ColorList) (o : Op) (h : Bit) (c : Bit) (u : ColorChange) :=
  spectatorExponent o.kind (changeAt r s o.position) (changeAt r s (o.position+1))
    (colorAt p o.position) h c u

def internalTerm (r s p : ColorList) (o : Op) (n : ℕ) :=
  if n = o.position ∨ n = o.position+1 then 0 else externalTerm r s p o (decide (n < o.position))
    (colorAt p n) (changeAt r s n)

def opExponent (r s p : ColorList) (o : Op) :=
  pairTerm r s p o + ((List.range r.length).map (internalTerm r s p o)).sum

def programExponent : Program→ List ColorList→ ColorPath→ ColorPath→ℕ
| o::w,e::f,⟨a,(_,A)::l⟩,⟨b,(_,B)::r⟩ => opExponent (wideEnd o.kind a A) (wideEnd o.kind b B) e o + programExponent w f ⟨A,l⟩ ⟨B,r⟩
| _,_,_,_=>0

def externalExponent (u : ColorChange) (v : Bit) :
    Program→List ColorList→ ResolutionBits→ ColorPath→ColorPath→ℕ
| o::w,e::f,c::m,⟨a,(_,A)::l⟩,⟨b,(_,B)::r⟩ => externalTerm (wideEnd o.kind a A) (wideEnd o.kind b B) e o c v u + externalExponent u v w f m ⟨A,l⟩ ⟨B,r⟩
| _,_,_,_,_=>0
end computation

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.Complexes.Matching (StateMatrix CompatiblePair SameEnds boundaryFactor)
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {A B : OrientedBoundary}
namespace RelativePhase

def spectatorTerm {k} (f : OpKind) (i : Position k) (S : Fin (k+2) → ColorChange) (x : Fin (k+2)) :=
  if x = i.top ∨ x = i.bot then 0 else
  spectatorExponent f (S i.top) (S i.bot) (checkerboard i.top) (decide (x < i.top)) (checkerboard x)
    (S x)

def localExponent {k} (f : OpKind) (i : Position k) (S : Fin (k+2)→ColorChange) :=
  pairExponent f (S i.top) (S i.bot) (checkerboard i.top)+ ∑x, spectatorTerm f i S x

def stepExponent :
    {A B : OrientedBoundary} → (V : Step A B)→ (d : BasedTangle.State V.basedComplex.complex)→(j :
        BasedTangle.State V.basedComplex.complex) → Nat
| _,_, .cup i ..,d,j=> localExponent .cup i (fun x=>⟨Diagram.targetColors d.snd x,Diagram.targetColors j.snd x⟩)
| _,_, .cap i ..,d,j=> localExponent .cap i (fun x=>⟨Diagram.sourceColors d.snd x,Diagram.sourceColors j.snd x⟩)
| _,_, .cross i e x y _h,d,j=>localExponent (.cross e) i (fun x=>⟨Diagram.sourceColors d.snd x,Diagram.sourceColors j.snd x⟩)

def wordExponent {A B} (V: Word A B) (a b:BasedTangle.State V.basedComplex.complex):Nat:= match V with
| .cons t V=> stepExponent t (firstState a) (firstState b)+ wordExponent V (secondState a) (secondState b)
| .nil _=>0

def phase (V : Word A B) (k : V.basedComplex.IsolatedState) : ℂ :=
  I^wordExponent V V.basedComplex.baseState.val k.val

lemma phase_ne_zero (V : Word A B) (k) : phase V k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

lemma stepExponent_self (P : Step A B) (x : BasedTangle.State P.basedComplex.complex) :
    stepExponent P x x = 0 := by
 cases P with
 | cup i X Y=> rw [stepExponent]; simp [localExponent,spectatorTerm,spectatorExponent,pairExponent,ColorChange.rises]
 | cap => rw [stepExponent]; simp [localExponent,spectatorTerm,spectatorExponent,pairExponent,ColorChange.rises]
 | cross => rw [stepExponent]; simp [localExponent,spectatorTerm,spectatorExponent,pairExponent,ColorChange.flipNat,ColorChange.flips,crossExponent]

lemma wordExponent_self (V:Word A B)(i:BasedTangle.State V.basedComplex.complex) : wordExponent V i i=0:=by induction V with
 | cons t V IH=> rw [wordExponent,stepExponent_self,IH,Nat.add_zero]
 | nil=> rfl

@[simp] lemma phase_base (V : Word A B) : phase V V.basedComplex.baseState = 1 := by
  unfold phase;rw [wordExponent_self, pow_zero]

end RelativePhase
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.Complexes.Matching (StateMatrix CompatiblePair SameEnds boundaryFactor)
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y}

lemma map_range_eq_ofFn {V : Type} (f : ℕ→V) :
    (List.range m).map f = ofFn (f ∘ (Fin.val (n := m))) := by
 apply List.ext_getElem
 · simp
 intro i h k; simp

namespace RestrictedStep

private lemma colorAt_restrictCore (p : StrandEmbedding m n Y) (s : Fin n→Bit) (v : Fin m) :
    colorAt (p.restrictCore s) v.val = s (p.core v) := by
  unfold colorAt; rw [p.getElem?_restrictCore]; rfl

private lemma changeAt_restrictCore (p : StrandEmbedding m n Y) (x y : Fin n→Bit) (v : Fin m) :
    changeAt (p.restrictCore x) (p.restrictCore y) v.val = ⟨x (p.core v), y (p.core v)⟩ := by
  simp only [changeAt, colorAt_restrictCore]

def spectatorBefore {Y m n A B p q V o} (i:@RestrictedStep Y m n A B p q V o) (x : Y) : Bit := by
 refine i.rec (motive := fun {_ _ _ _} _ _ _ _ _ => Bit) ?_ ?_ ?_
 · intros m n i v p q X Y h t; exact decide (q.spectator x < top v)
 · intros m n i v p q X Y h t; exact decide (q.spectator x < top v)
 intros m n i v p X Y h e t; exact decide (p.spectator x < top v)

variable {g : Position m} {j : Position n}
variable [Fintype Y]

private lemma split_exponent {p : StrandEmbedding (m+2) (n+2) Y} (a : MarksPair g j p) (w : Op)
    (v : w.position = (g.val)) (x y : Fin (n+2)→Bit) :
 RelativePhase.localExponent w.kind j (fun i => ⟨x i, y i⟩) = opExponent (p.restrictCore x)
   (p.restrictCore y) (RestrictedWord.marks p) w +
   ∑ i : Y, externalTerm (p.restrictCore x) (p.restrictCore y) (RestrictedWord.marks p) w
     (decide (p.spectator i < top j)) (checkerboard (p.spectator i)) ⟨x (p.spectator i),
       y (p.spectator i)⟩ := by
 let Q (i : Fin (n+2)) := RelativePhase.spectatorTerm w.kind j (fun i => ⟨x i, y i⟩) i
 have T:changeAt (p.restrictCore x) (p.restrictCore y) w.position=⟨x (top j),y (top j)⟩:= by erw [v,changeAt_restrictCore (v:=top g),a.mapFirst]
 have U:changeAt (p.restrictCore x) (p.restrictCore y) (w.position+1)=⟨x (bot j),y (bot j)⟩:= by erw [v,changeAt_restrictCore (v:=bot g),a.mapSecond]
 have S:colorAt (RestrictedWord.marks p) w.position=checkerboard (top j):=by rw [v]; exact (colorAt_restrictCore p checkerboard (top g)).trans (congrArg checkerboard a.mapFirst)
 have K(k :Y) : Q (p.spectator k) = externalTerm (p.restrictCore x) (p.restrictCore y) (RestrictedWord.marks p) w (decide (p.spectator k < top j)) (checkerboard (p.spectator k)) ⟨x (p.spectator k),y (p.spectator k)⟩ :=by rw [externalTerm,T,U,S]; unfold Q RelativePhase.spectatorTerm; rw [ite_eq_right (fun e=> e.elim (a.spectator_avoids_pair k).1 (a.spectator_avoids_pair k).2)]
 have R(k) :
     Q (p.core k) = internalTerm (p.restrictCore x) (p.restrictCore y)
       (RestrictedWord.marks p) w k.val := by
    have eq : p.core k = top j ∨ p.core k = bot j ↔ k.val = w.position ∨ k.val = w.position+1 := by
        rw [← a.mapFirst, ← a.mapSecond, v, (show p.core k = p.core (top g) ↔ k =
              top g from p.strictMono.injective.eq_iff), (show p.core k = p.core (bot g) ↔ k =
              bot g from p.strictMono.injective.eq_iff)]
        simp only [top, bot, Fin.ext_iff]
    unfold internalTerm Q RelativePhase.spectatorTerm; by_cases e : p.core k = top j ∨ p.core k = bot j
    · rw [ite_eq_left e, ite_eq_left (eq.mp e)]
    rw [ite_eq_right e, ite_eq_right (mt eq.mpr e), externalTerm, T, U, S, RestrictedWord.marks,
        colorAt_restrictCore, changeAt_restrictCore]
    congr 1
    have d : (k.val < w.position) = (p.core k < top j) := propext (show _ from (by rw [v, ←a.mapFirst]; change k < top g ↔ _; exact p.strictMono.lt_iff_lt.symm))
    simp only [d]
 unfold opExponent RelativePhase.localExponent
 rw [show (∑ i : Fin (n+2), Q i) = _ from (p.equiv.sum_comp Q).symm, Fintype.sum_sum_type]
 change _+ (∑ i, Q (p.core i) + ∑ i : Y, Q (p.spectator i)) = _
 simp_rw [K, R]
 rw [p.length_restrictCore, map_range_eq_ofFn _, List.sum_ofFn, pairTerm, T, S, U, Nat.add_assoc]
 rfl

variable {Op0 : Op} {t : Step A B} (a : RestrictedStep p q t Op0)

omit [Fintype Y] in
def coreMask (_ : RestrictedStep p q t Op0) : ColorList :=
  wideEnd Op0.kind (RestrictedWord.marks p) (RestrictedWord.marks q)

lemma exponent_eq_sum (d k : BasedTangle.State t.basedComplex.complex) :
 let x := wideEnd Op0.kind (p.restrictCore (LeePhase.leftColors _ d)) (q.restrictCore (LeePhase.rightColors _ d));
 let y := wideEnd Op0.kind (p.restrictCore (LeePhase.leftColors _ k)) (q.restrictCore (LeePhase.rightColors _ k));
 RelativePhase.stepExponent t d k = opExponent x y (a.coreMask) Op0 + ∑ i : Y,
   externalTerm x y (a.coreMask) Op0 (a.spectatorBefore i) (checkerboard (p.spectator i))
   ⟨(p.restrictSpectators (LeePhase.leftColors t.basedComplex d)) i,
     (p.restrictSpectators (LeePhase.leftColors t.basedComplex k)) i ⟩ := by
 intro x y
 cases a with
 | cross D =>
   rename_i h e
   rw [RelativePhase.stepExponent]
   exact split_exponent D (crossOp _ e) rfl (Diagram.sourceColors d.snd)
     (Diagram.sourceColors k.snd)
 | @cup m n k' l p q X Y0 h t =>
   have T :=
     split_exponent (p := q) (g := k') (j := l) ⟨t.mapFirst, t.mapSecond⟩ (cupOp k'.val) rfl
       (Diagram.targetColors d.snd) (Diagram.targetColors k.snd)
   rw [RelativePhase.stepExponent]
   refine T.trans (congrArg₂ (·+·) rfl (Finset.sum_congr rfl (fun i _ => ?_)))
   have V := t.restrictSpectators_skip (Diagram.targetColors d.snd)
   let W : RestrictedStep _ _ _ _ := RestrictedStep.cup (x := X) (y := Y0) (h := h) t
   have b := W.transition d; have c := W.transition k
   rw [b.2, c.2, show checkerboard (p.spectator i) = checkerboard (q.spectator i) from (by rw [t.mapSpectator, checkerboard_skipPair])];rfl
 | cap D=>
   rw [RelativePhase.stepExponent]
   exact split_exponent ⟨D.mapFirst, D.mapSecond⟩ (capOp _) rfl (Diagram.sourceColors d.snd)
     (Diagram.sourceColors k.snd)

omit [Fintype Y] in
include a in
lemma spectator_parity (x:Y) : checkerboard (p.spectator x)=checkerboard (q.spectator x):= by cases a with
 | cup g=> rw [g.mapSpectator,checkerboard_skipPair]
 | cap g=> rw [g.mapSpectator,checkerboard_skipPair]
 | cross=> rfl

end RestrictedStep
namespace RestrictedWord
variable {v : Word A B} {w : Program}

def coreMasks {Y m n A B p q v w} (u:@RestrictedWord Y m n A B p q v w): List ColorList:= match u with
| .nil _=>[]
| .cons a b=>a.coreMask::coreMasks b

def spectatorPositions {Y m n A B p q v w} (u:@RestrictedWord Y m n A B p q v w) (x:Y) : ResolutionBits:= match u with
| .nil _=>[]
| .cons a b=>a.spectatorBefore x::spectatorPositions b x

variable (u : RestrictedWord p q v w)

theorem split_exponent [Fintype Y] (i j : BasedTangle.State v.basedComplex.complex) :
    RelativePhase.wordExponent v i j =
 programExponent w (u.coreMasks) (u.path i) (u.path j) + ∑ k : Y, externalExponent
   ⟨u.leftSpectators i k, u.leftSpectators j k⟩ (checkerboard (p.spectator k)) w (u.coreMasks)
   (u.spectatorPositions k) (u.path i) (u.path j) := by
 classical
 induction u with
 | nil=> simp [programExponent,externalExponent,RelativePhase.wordExponent]
 | @cons m n k A B C p q r t V O W a b ih=>
   rw [RelativePhase.wordExponent, a.exponent_eq_sum (firstState i) (firstState j), path_cons a b i,
       path_cons a b j, ih, coreMasks, programExponent]

   have H(x) :
       (b.path (secondState x)).input = q.restrictCore (LeePhase.rightColors t.basedComplex
           (firstState x)) :=
     congrArg (fun k => q.restrictCore (strandColors k)) (BasedTangle.middle_eq x).symm
   let d(x : BasedTangle.State (Word.cons t V).basedComplex.complex) :=
     wideEnd O.kind (p.restrictCore (LeePhase.leftColors t.basedComplex (firstState x)))
       (q.restrictCore (LeePhase.rightColors t.basedComplex (firstState x)))
   let x := path b (secondState i); let y := path b (secondState j)
   have L(j) :
       leftSpectators (.cons a b) j = p.restrictSpectators (LeePhase.leftColors t.basedComplex
           (firstState j)) :=
     congrArg (fun k => p.restrictSpectators (strandColors k)) (BasedTangle.colors_comp j).1
   have S(j) : leftSpectators (.cons a b) j = b.leftSpectators (secondState j) :=
     (L j).trans ((a.transition _).2.trans (congrArg (fun k => q.restrictSpectators
             (strandColors k)) (BasedTangle.middle_eq j)))
   change opExponent (d i) (d j) a.coreMask O + _ + (_+_) =
     (opExponent (wideEnd O.kind _ _) (wideEnd O.kind _ _) a.coreMask O+programExponent W _ x y) + _

   nth_rw 1 [H i, H j]
   rw [add_add_add_comm, ← Finset.sum_add_distrib]
   congr 1
   refine Finset.sum_congr rfl fun u t' => ?_
   rw [spectatorPositions, externalExponent]
   change _ = externalTerm (wideEnd O.kind (p.restrictCore _) (b.path _).input)
     (wideEnd _ (p.restrictCore _) (b.path _).input) a.coreMask O _ _ ⟨_, _⟩+ externalExponent _ _ W
     _ _ x y
   erw [H, H, a.spectator_parity u]
   congr 1
   rw [S, S]

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

def harmonicPaths (w : Program) (a : List ColorPath) : List ColorPath :=
  a.filter fun x => a.all fun y => decide (differentialEntry w x y = 0 ∧ differentialEntry w y x =
      0)

def harmonicPairs (w s : Program) (a b : List ColorPath) : List (ColorPath×ColorPath) :=
 let M := harmonicPaths w a; let N := harmonicPaths s b
 M.flatMap (fun x => (N.filter (sameBoundary x ·)).map fun y => (x, y))

def signedCoeff (p q : ResolutionBits) (w s : Program) (a b : ColorPath) (P : List DottedEntry)
    (e f : ColorList) :
    GaussianCoeff :=
 GaussianCoeff.iPow (koszulExponent w p (resolutionBits a) + koszulExponent s q
     (resolutionBits b)) * tableCoeff P e f a b

def RespectsPhase (l : List DottedEntry) (w s : Program) (e f : ColorList) (D : ℤ)
    (a b : List ColorPath) (E F : List ColorList) (y : List (ResolutionBits ×ResolutionBits)) :
    Prop :=
 let X := harmonicPairs w s a b
 ∀j ∈ X,
   ((resolutionBits j.1).map Bool.toNat).sum - (((resolutionBits j.2).map Bool.toNat).sum : ℤ) = D ∧
   (signedCoeff (resolutionBits j.1) (resolutionBits j.2) w s j.1 j.2 l e f ≠ 0) ∧ ∀k ∈ X,
     signedCoeff (resolutionBits j.1) (resolutionBits j.2) w s k.1 k.2 l e f *
       GaussianCoeff.iPow (programExponent s F j.2 k.2) = signedCoeff (resolutionBits j.1)
       (resolutionBits j.2) w s j.1 j.2 l e f * GaussianCoeff.iPow (programExponent w E j.1 k.1) ∧
       ∀v ∈ y, ∀ u c h : Bool,
       externalExponent ⟨c, h⟩ u w E v.1 j.1 k.1%4 = externalExponent ⟨c, h⟩ u s F v.2 j.2 k.2%4

instance (l : List DottedEntry) (w s : Program) (e f : ColorList) (D : ℤ) (a b : List ColorPath)
    (E F : List ColorList) (y : List (ResolutionBits ×ResolutionBits)) :
    Decidable (RespectsPhase l w s e f D a b E F y) := by
  unfold RespectsPhase; infer_instance

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.Complexes.Matching (StateMatrix CompatiblePair SameEnds boundaryFactor)
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport
open scoped Matrix Classical
noncomputable section
lemma eq_zero_of_toComplex_eq_zero (p : GaussianCoeff) (h : p.toComplex = 0) : p = 0 := by
 obtain ⟨a, b⟩ := p; unfold GaussianCoeff.toComplex at h
 have i := congrArg Complex.re h; have j := congrArg Complex.im h
 dsimp only at i j
 simp at i j; subst a b;rfl

variable {m n : ℕ} {A B : OrientedBoundary} {Y : Type} {p : StrandEmbedding m A.n Y}
  {q : StrandEmbedding n B.n Y} {v x : Word A B} {w s : Program}
open RelativePhase
namespace RestrictedWord
variable (u : RestrictedWord p q v w) (b : RestrictedWord p q x s)

private lemma bit_base (V : Step A B) :
    pointBit V V.basedComplex.baseState.val = BaseResolution.bit V := by
 cases V with
 | cup => rfl
 | cap=> rfl
 | cross i e x y h =>
   let v := Step.cross i e x y h
   let H := CrossingStates.isolated_directions i e _ v.basedComplex.baseState
   exact H.2.trans (congrArg (CrossingStates.isolatedResolution i e)
       ((colour _).eq_symm_apply.mp v.basedComplex.left))

lemma baseBits_eq : baseBits v = resolutionBits (path u v.basedComplex.baseState.val) := by
 rw [bits_path u]; induction u with
 | nil=> rfl
 | @cons m n k A B C p q r t V O W a b ih=>
    rw [baseBits, vertexBits]; exact congrArg₂ List.cons (bit_base t).symm ih

lemma harmonic_mem (k : v.basedComplex.IsolatedState) :
    path u k.val ∈ harmonicPaths w (colorPaths w m) := by
 have nz(x) : u.koszulSign x ≠ 0 := left_ne_zero_of_mul ((koszulSign_sq u x).symm ▸ one_ne_zero)
 refine mem_filter.mpr ⟨path_mem .., List.all_eq_true.mpr (fun x h => decide_eq_true ?_)⟩
 obtain ⟨z, rfl, g⟩ := exists_point u x (leftSpectators u k.val) h
 have p := k.prop; obtain ⟨r, s⟩ := p; specialize r z; specialize s z
 rw [u.differential_apply k.val z, ite_eq_left g.symm] at r; rw [u.differential_apply z k.val, ite_eq_left g] at s
 have Y:sqrtTwo≠0:=by unfold sqrtTwo;simp
 refine ⟨eq_zero_of_toComplex_eq_zero _ ?_, eq_zero_of_toComplex_eq_zero _ ?_⟩
 exacts [(mul_eq_zero.mp r).resolve_left (mul_ne_zero (mul_ne_zero (nz _) (nz _)) Y), (mul_eq_zero.mp s).resolve_left (mul_ne_zero (mul_ne_zero (nz _) (nz _)) Y)]

lemma fits_mem_harmonicPairs {i : v.basedComplex.IsolatedState} {j : x.basedComplex.IsolatedState}
    (Q : v.basedComplex.Compatible x.basedComplex i j) :
    (path u i.val, path b j.val) ∈ harmonicPairs w s (colorPaths w m) (colorPaths s m) := by
 let d := (u.aligned_iff b _ _).mp ((Tangle.sameEnds_iff ..).mpr Q)
 unfold harmonicPairs; apply List.mem_flatMap.mpr; refine ⟨_, u.harmonic_mem i, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨b.harmonic_mem j, decide_eq_true ⟨d.1, d.2.1⟩⟩, rfl⟩⟩

lemma fit_spectators {i : v.basedComplex.IsolatedState} {j : x.basedComplex.IsolatedState}
    (Q : v.basedComplex.Compatible x.basedComplex i j) :
    u.leftSpectators i.val = b.leftSpectators j.val :=
  ((u.aligned_iff b _ _).mp ((Tangle.sameEnds_iff ..).mpr Q)).2.2

variable (l : List DottedEntry) (D : ℤ) (X : List (ResolutionBits × ResolutionBits))
  (o : RespectsPhase l w s (marks p) (marks q) D (colorPaths w m) (colorPaths s m) u.coreMasks
    b.coreMasks X)
variable [Fintype Y]

include o in
omit [Fintype Y] in
lemma base_degree : (weight (baseBits v) : ℤ)-(weight (baseBits x) : ℤ) = D := by
 rw [baseBits_eq u, baseBits_eq b]
 exact (o _ (fits_mem_harmonicPairs u b (i := v.basedComplex.baseState)
       (j := x.basedComplex.baseState) (v.basedComplex.basePair x.basedComplex).prop)).1

lemma tableMap_eq_signedCoeff (i : v.basedComplex.IsolatedState) (j : x.basedComplex.IsolatedState)
    (e : v.basedComplex.Compatible x.basedComplex i j) :
    tableMap u b l j.val i.val =
 GaussianCoeff.toComplex (signedCoeff (resolutionBits (path u v.basedComplex.baseState.val))
     (resolutionBits (path b x.basedComplex.baseState.val)) w s (u.path i.val) (b.path j.val) l
     (marks p) (marks q)) := by
 rw [tableMap_apply, ite_eq_left (fit_spectators u b e), signedCoeff, GaussianCoeff.toComplex_mul,
     GaussianCoeff.toComplex_iPow, pow_add, u.koszulSign_eq, b.koszulSign_eq, baseBits_eq u,
     baseBits_eq b]

include o in
lemma tableMap_base_ne_zero :
    tableMap u b l x.basedComplex.baseState.val v.basedComplex.baseState.val ≠ 0 := by
  rw [tableMap_eq_signedCoeff u b l v.basedComplex.baseState x.basedComplex.baseState (v.basedComplex.basePair x.basedComplex).prop]; exact fun h => (o _ (fits_mem_harmonicPairs u b (v.basedComplex.basePair x.basedComplex).prop)).2.1 (eq_zero_of_toComplex_eq_zero _ h)

variable (ambient : ∀y : Y, (u.spectatorPositions y, b.spectatorPositions y) ∈ X)
include o ambient
lemma tableMap_phase (i : v.basedComplex.IsolatedState) (j : x.basedComplex.IsolatedState)
    (p0 : v.basedComplex.Compatible x.basedComplex i j) :
 let α := v.basedComplex.baseState; let β := x.basedComplex.baseState
 tableMap u b l j.val i.val * phase x j = tableMap u b l β.val α.val * phase v i := by
 intro α β
 have p' :
     v.basedComplex.Compatible x.basedComplex v.basedComplex.baseState x.basedComplex.baseState :=
   (v.basedComplex.basePair x.basedComplex).prop
 obtain ⟨H, M⟩ := (o _ (fits_mem_harmonicPairs u b p')).2.2 _ (fits_mem_harmonicPairs u b p0)
 have R :
     tableMap u b l j.val i.val * (I^programExponent s b.coreMasks
         (path b x.basedComplex.baseState.val) (path b j.val)) = tableMap u b l β.val α.val *
       (I^programExponent w u.coreMasks (path u v.basedComplex.baseState.val) (path u i.val)) := by
   let m' := congrArg GaussianCoeff.toComplex H
   rw [GaussianCoeff.toComplex_mul, GaussianCoeff.toComplex_mul, GaussianCoeff.toComplex_iPow,
       GaussianCoeff.toComplex_iPow] at m'
   rw [tableMap_eq_signedCoeff u b _ i j p0, show β = x.basedComplex.baseState from rfl,
       show α = v.basedComplex.baseState from rfl, tableMap_eq_signedCoeff u b _
       v.basedComplex.baseState x.basedComplex.baseState p']
   exact m'
 unfold phase
 rw [split_exponent b, split_exponent u, pow_add, pow_add, ← mul_assoc, ← mul_assoc, R]
 congr 1
 rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
 refine Finset.prod_congr rfl (fun c h => ?_)
 let X0 : ColorChange := ⟨u.leftSpectators v.basedComplex.baseState.val c, u.leftSpectators i.val c⟩
 let Y0 : ColorChange := ⟨b.leftSpectators x.basedComplex.baseState.val c, b.leftSpectators j.val c⟩
 have T : X0 = Y0 :=
   congrArg₂ ColorChange.mk (congrFun (fit_spectators u b p') c)
     (congrFun (fit_spectators u b p0) c)
 change I^externalExponent Y0 _ _ _ _ _ _ = I^externalExponent X0 _ _ _ _ _ _
 rw [← T]
 have C := M _ (ambient c) (checkerboard (p.spectator c)) X0.base X0.other
 rw [GaussianCoeff.I_pow_mod_four, GaussianCoeff.I_pow_mod_four (externalExponent X0 _ w _ _ _ _),
     show externalExponent X0 _ w _ _ _ _%4 = _ from C]

section
omit o ambient
omit [Fintype Y] in
lemma coeff_eq_base_mul_gauge (p : BasedEquiv v.basedComplex x.basedComplex)
    (R : DiagonalEntry.EqualEntries x.basedComplex) (r : BasedEquiv.Thin x.basedComplex)
    {f : v.basedComplex.complex.Matrices x.basedComplex.complex}
    (h : f ∈ Hom v.basedComplex.complex x.basedComplex.complex 0 0)
    (i : v.basedComplex.IsolatedState) :
 f (p.equiv i).val i.val = f x.basedComplex.baseState.val v.basedComplex.baseState.val *
   normalizedScalar p i := by
 classical
 let F := f*p.symm.homotopyEquiv.forward
 have L : F ∈ Hom x.basedComplex.complex x.basedComplex.complex 0 0 :=
   zero_add (0 : ℤ) ▸ ChainComplex.mul_mem_hom h p.symm.homotopyEquiv.forward_mem
 have H (v : x.basedComplex.IsolatedState) (j : x.basedComplex.IsolatedState)(d : F v.val j.val ≠
       0) :
     j = v := by
    exact r _ _ (BasedComplex.same_fill L d)
 have D(b : v.basedComplex.IsolatedState) :
     F (p.equiv b).val (p.equiv b).val = f (p.equiv b).val b.val * equivScalar p.symm
       (p.equiv b) := by
   unfold equivScalar F; rw [p.symm.mul_right_entry h];
   rw [show p.symm.equiv (p.equiv b) = b from p.equiv.symm_apply_apply b]
 have K(b : v.basedComplex.IsolatedState): equivScalar p.symm (p.equiv b)=(equivScalar p b)⁻¹:= Eq.symm <| inv_eq_of_mul_eq_one_left (show _ = 1 from calc
    equivScalar p.symm (p.equiv b) * equivScalar p b = p.homotopyEquiv.inverse b.val (p.equiv b).val * p.homotopyEquiv.forward (p.equiv b).val b.val:= by unfold equivScalar;rw [show p.symm.equiv (p.equiv b)=b from p.equiv.symm_apply_apply b];rfl
    _ = 1 := (p.inverse_entry b b).trans (ite_eq_left rfl))
 have p' := R F L (p.equiv i) (p.equiv v.basedComplex.baseState) (H _) (H _)
 rw [D, D, K, K, p.map_baseState] at p'
 unfold normalizedScalar
 field_simp [equivScalar_ne_zero] at p' ⊢
 linear_combination p'

end

lemma gauge_mul_phase (C : IsGradedChainMap l w s (marks p) (marks q) D (colorPaths w m)
      (colorPaths s m)) (p : BasedEquiv v.basedComplex x.basedComplex)
    (L : DiagonalEntry.EqualEntries x.basedComplex) (r : BasedEquiv.Thin x.basedComplex)
    (i : v.basedComplex.IsolatedState) :
  normalizedScalar p i * phase x (p.equiv i) = phase v i := by
 classical
 let v := u.tableMap_chainMap b l (u.base_degree b l D X o) C
 have z := u.tableMap_base_ne_zero b l D X o
 have e := u.tableMap_phase b l D X o ambient i (p.equiv i) (p.compatible_image i)
 rw [coeff_eq_base_mul_gauge p L r v i] at e
 exact mul_left_cancel₀ z (e ▸ mul_assoc .. |>.symm)

end RestrictedWord
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

structure LocalMove where
  before : Program
  after  : Program
  input  : ColorList
  output   : ColorList
  beforeMasks : List ColorList
  afterMasks : List ColorList
  spectatorPositions : List (ResolutionBits×ResolutionBits)

def ValidTable (M : LocalMove) (x : List DottedEntry) (d : ℤ) : Prop :=
  IsGradedChainMap x M.before M.after M.input M.output d (colorPaths M.before M.input.length)
    (colorPaths M.after M.input.length) ∧ RespectsPhase x M.before M.after M.input M.output d
    (colorPaths M.before M.input.length) (colorPaths M.after M.input.length) M.beforeMasks
    M.afterMasks M.spectatorPositions

instance(M : LocalMove) (x : List DottedEntry) (d : ℤ) : Decidable (ValidTable M x d) := by
  unfold ValidTable; infer_instance

def outerPositions (m n : ℕ) : List (ResolutionBits × ResolutionBits) :=
  [(List.replicate m true, List.replicate n true), (List.replicate m false, List.replicate n false)]

def inverseCrossings (p e : Bit) : LocalMove :=
  ⟨[crossOp 0 e, crossOp 0 (!e)],[],[p, !p],[p, !p],[[p, !p],[p, !p]],[], outerPositions 2 0⟩

def cupKink (p : Bit) : LocalMove :=
  ⟨[cupOp 0, crossOp 0 false],[cupOp 0],[],[p, !p],[[p, !p],[p, !p]],[[p, !p]], outerPositions 2 1⟩

def capKink (p : Bit) : LocalMove :=
  ⟨[crossOp 0 false, capOp 0],[capOp 0],[p, !p],[],[[p, !p],[p, !p]],[[p, !p]], outerPositions 2 1⟩

def braidRelation (p : Bit) : LocalMove :=
  ⟨[crossOp 0 false, crossOp 1 false, crossOp 0 false],[crossOp 1 false, crossOp 0 false,
        crossOp 1 false], [p, !p, p],[p, !p, p],[[p, !p, p],[p, !p, p],[p, !p, p]],[[p, !p, p],[p,
          !p, p],[p, !p, p]], outerPositions 3 3⟩

def slideCup (p : Bit) (i : Bit) : LocalMove :=
  ⟨[cupOp i.toNat, crossOp (!i).toNat false, crossOp i.toNat false],[cupOp (!i).toNat],[p],[p, !p,
        p], List.replicate 3 [p, !p, p],[[p, !p, p]], outerPositions 3 1⟩

def slideCap (p : Bit) (i : Bit) : LocalMove :=
 ⟨[capOp i.toNat],[crossOp (!i).toNat false, crossOp i.toNat false, capOp (!i).toNat],[p, !p,
       p],[p],[[p, !p, p]], List.replicate 3 [p, !p, p], outerPositions 1 3⟩

def commuteCrossings (p q : Bit) : LocalMove :=
 ⟨[crossOp 0 false, crossOp 2 false],[crossOp 2 false, crossOp 0 false],[p, !p, q, !q],[p, !p, q,
       !q], List.replicate 2 [p, !p, q, !q], List.replicate 2 [p, !p, q, !q],
     ([false, true],[true, false])::outerPositions 2 2⟩

def commuteCup (p q i : Bit) : LocalMove :=
 let v := [p, !p, q, !q]; let s := if i then [p, !p] else [q, !q]

 ⟨[cupOp (2*i.toNat), crossOp (2*(!i).toNat) false],[crossOp 0 false, cupOp (2*i.toNat)], s, v,[v, v],[s, v], ([i, !i],[!i, i])::outerPositions 2 2⟩

def commuteCap (p q i : Bit) : LocalMove :=
 let v := [p, !p, q, !q]; let s := if i then [p, !p] else [q, !q]
 ⟨[crossOp (2*(!i).toNat) false, capOp (2*i.toNat)], [capOp (2*i.toNat), crossOp 0 false], v,
     s,[v, v],[v, s], ([!i, i],[i, !i])::outerPositions 2 2⟩

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport
open scoped Matrix Classical
noncomputable section
variable {A B C : OrientedBoundary} {v x w : Word A B}
namespace RelativePhase

protected def PreservesPhase (r : BasedEquiv v.basedComplex x.basedComplex) : Prop :=
  ∀ i : v.basedComplex.IsolatedState, normalizedScalar r i * phase x (r.equiv i) = phase v i

private lemma pack_coeff {I0} {J} {t w : BasedComplex I0 J} (u : StateEquiv t w) (v) :
    equivScalar u.basedEquiv v = 1 := by
 unfold equivScalar; rw [u.forward_permutation.entry_eq]; exact ite_eq_left (u.map_isolated _).symm

lemma pack_gauge {I0} {J} {t w : BasedComplex I0 J} (u : StateEquiv t w) (v) :
    normalizedScalar u.basedEquiv v = 1 := by
  unfold normalizedScalar; rw [pack_coeff, pack_coeff, div_one]

lemma PreservesPhase.refl (v : Word A B) :
    RelativePhase.PreservesPhase (v := v) (x := v) (BasedEquiv.refl v.basedComplex) :=
  fun i => by erw [show normalizedScalar _ _ = 1 from pack_gauge (StateEquiv.refl v.basedComplex) i]; rw [one_mul]; rfl

lemma PreservesPhase.trans {r : BasedEquiv v.basedComplex x.basedComplex}
    {s : BasedEquiv x.basedComplex w.basedComplex} (d : RelativePhase.PreservesPhase r)
    (i : RelativePhase.PreservesPhase s) :
    RelativePhase.PreservesPhase (r.trans s) := by
 intro j; rw [normalizedScalar_trans, _root_.mul_assoc, show (r.trans s).equiv j = s.equiv (r.equiv j) from rfl, i, d]

lemma PreservesPhase.symm {r : BasedEquiv v.basedComplex x.basedComplex}
    (d : RelativePhase.PreservesPhase r) :
    RelativePhase.PreservesPhase r.symm := by
 intro i; obtain ⟨i, rfl⟩ := r.equiv.surjective i
 change normalizedScalar _ _ * phase v (r.equiv.symm _) = _
 rw [r.equiv.symm_apply_apply, ← d i, ←mul_assoc, mul_comm (normalizedScalar _ _),
     DiagonalEntry.normalizedScalar_symm _ _ _ rfl, one_mul]

private lemma exponent_append (W : Word A B) (V : Word B C)
    (u v : BasedTangle.State (W.basedComplex⋆V.basedComplex).complex) :
 wordExponent (W.cat V) ((W.concatEquiv V).equiv u) ((W.concatEquiv V).equiv v) =
   wordExponent W (firstState u) (firstState v)+wordExponent V (secondState u) (secondState v) := by
 induction W with
 | nil _ => exact (zero_add _).symm
 | @cons A B C t w ih=>
   let T := StateEquiv.assoc t.basedComplex w.basedComplex V.basedComplex; let K := ((StateEquiv.refl t.basedComplex).pair (w.concatEquiv V)).equiv
   have h (x) :
       firstState (T.equiv x) = firstState (firstState x) ∧ firstState (secondState (T.equiv x)) =
         secondState (firstState x) ∧ secondState (secondState (T.equiv x)) = secondState x := by
     have e :=
       gradedAssoc_apply (M := t.basedComplex.complex) (N := w.basedComplex.complex)
         (K := V.basedComplex.complex) x
     exact ⟨congrArg Prod.fst e, congrArg (fun z => z.2.1) e, congrArg (fun z => z.2.2) e⟩
   have Q (x) :
       firstState (K x) = firstState x ∧ secondState (K x) = (w.concatEquiv V).equiv
         (secondState x) :=
     ⟨first_glueStates .., second_glueStates ..⟩
   change wordExponent (.cons t (w.cat V)) (K (T.equiv u)) (K (T.equiv v)) = _
   erw [wordExponent, (Q _).1, (Q _).1, (Q _).2, (Q _).2, ih, (h u).1, (h v).1, (h u).2.1, (h v).2.1, (h u).2.2, (h v).2.2, wordExponent, add_assoc]; rfl

lemma phase_append (x : Word A B) (p : Word B C)
    (i : (x.basedComplex⋆p.basedComplex).IsolatedState) :
 phase (x.cat p) ((x.concatEquiv p).basedEquiv.equiv i) = phase x
   (x.basedComplex.fst p.basedComplex i)*phase p (x.basedComplex.snd p.basedComplex i) := by
 unfold phase
 rw [← (x.concatEquiv p).basedEquiv.map_baseState, (x.concatEquiv p).map_isolated,
     (x.concatEquiv p).map_isolated, exponent_append, pow_add, show firstState
     ((x.basedComplex⋆p.basedComplex).baseState.val) =
     x.basedComplex.baseState.val from first_glueStates .., show secondState
     ((x.basedComplex⋆p.basedComplex).baseState.val) =
     p.basedComplex.baseState.val from second_glueStates ..]

private lemma coeff_hcomp {i0} {j0} {k0} {i j : BasedComplex i0 j0} {m n : BasedComplex j0 k0}
    (p : BasedEquiv i j) (q : BasedEquiv m n) (x : (i⋆m).IsolatedState) :
    equivScalar (p.horizontalComp q) x = equivScalar p (i.fst m x)*equivScalar q (i.snd m x) := by
 unfold equivScalar
 let r := p.horizontalComp q
 have t : j.fst n (r.equiv x) = p.equiv (i.fst m x) := BasedComplex.fst_glue ..
 have k : j.snd n (r.equiv x) = q.equiv (i.snd m x) := BasedComplex.snd_glue ..
 change tensorMap 0 p.homotopyEquiv.forward q.homotopyEquiv.forward (r.equiv x).val x.val = _
 erw [tensorMap_at]; erw [zero_mul, χ_zero, one_mul]
 exact congrArg₂ (·*·) (congrArg (fun z => p.homotopyEquiv.forward (z : j.IsolatedState).val
       (i.fst m x).val) t) (congrArg (fun z => q.homotopyEquiv.forward (z : n.IsolatedState).val
       (i.snd m x).val) k)

private lemma gauge_hcomp {i0} {j0} {k0} {i j : BasedComplex i0 j0} {m n : BasedComplex j0 k0}
    (p : BasedEquiv i j) (q : BasedEquiv m n) (x : (i⋆m).IsolatedState) :
    normalizedScalar (p.horizontalComp q) x = normalizedScalar p (i.fst m x)*normalizedScalar q
      (i.snd m x) := by
 unfold normalizedScalar
 rw [coeff_hcomp, coeff_hcomp, div_mul_div_comm, show i.fst m (i⋆m).baseState =
     i.baseState from BasedComplex.fst_glue .., show i.snd m (i⋆m).baseState =
     m.baseState from BasedComplex.snd_glue ..]

lemma PreservesPhase.hcomp {a : BasedEquiv x.basedComplex v.basedComplex} {s t : Word B C}
    {b : BasedEquiv s.basedComplex t.basedComplex} (p : RelativePhase.PreservesPhase a)
    (q : RelativePhase.PreservesPhase b) :
    RelativePhase.PreservesPhase (((x.concatEquiv s).basedEquiv.symm.trans
          (a.horizontalComp b)).trans ((v.concatEquiv t).basedEquiv)) := by
 intro i; obtain ⟨i, rfl⟩ := (x.concatEquiv s).basedEquiv.equiv.surjective i
 rw [normalizedScalar_trans, normalizedScalar_trans]
 let U := (a.horizontalComp b)
 have c : (x.concatEquiv s).basedEquiv.symm.equiv ((x.concatEquiv s).basedEquiv.equiv i) = i :=
   _root_.Equiv.symm_apply_apply ..
 change (_* normalizedScalar (a.horizontalComp b) ((x.concatEquiv s).basedEquiv.symm.equiv _) *
     normalizedScalar (v.concatEquiv t).basedEquiv
     (U.equiv ((x.concatEquiv s).basedEquiv.symm.equiv _)))* phase _
   ((v.concatEquiv t).basedEquiv.equiv (U.equiv ((x.concatEquiv s).basedEquiv.symm.equiv _))) = _
 rw [c, pack_gauge (v.concatEquiv t), show normalizedScalar ((x.concatEquiv s).basedEquiv.symm) _ =
     1 from pack_gauge (x.concatEquiv s).symm _, one_mul, mul_one, phase_append, phase_append,
     gauge_hcomp, mul_mul_mul_comm]
 change normalizedScalar _ _ * phase v (v.basedComplex.fst _ _) *
   (_ * phase t (v.basedComplex.snd _ _)) = _
 rw [show v.basedComplex.fst t.basedComplex (U.equiv i) = a.equiv
     (x.basedComplex.fst s.basedComplex i) from BasedComplex.fst_glue (M := _) _ _ _ _,
     show v.basedComplex.snd t.basedComplex (U.equiv i) = b.equiv
     (x.basedComplex.snd s.basedComplex i) from BasedComplex.snd_glue .., p, q]

def PhaseEquiv (p q : Word A B) :=
  ∃r : BasedEquiv p.basedComplex q.basedComplex, RelativePhase.PreservesPhase r

lemma PhaseEquiv.refl (x : Word A B) : PhaseEquiv x x := ⟨_, PreservesPhase.refl _⟩

lemma PhaseEquiv.trans (d : PhaseEquiv v w) (h : PhaseEquiv w x) : PhaseEquiv v x := by
  obtain ⟨r, p⟩ := d;obtain ⟨s, l⟩ := h;exact ⟨r.trans s, PreservesPhase.trans p l⟩

lemma PhaseEquiv.symm (d : PhaseEquiv v w) : PhaseEquiv w v := by
  obtain ⟨r, d⟩ := d;exact ⟨_, PreservesPhase.symm d⟩

lemma PhaseEquiv.append {s t : Word B C} (d : PhaseEquiv v w) (i : PhaseEquiv s t) :
    PhaseEquiv (v.cat s) (w.cat t) := by
  obtain ⟨r, d⟩ := d;obtain ⟨u, i⟩ := i;exact ⟨_, PreservesPhase.hcomp d i⟩

private lemma graded_comm {I0} {J} {M N : BasedComplex I0 J} {h q : ℤ}
    {f : M.complex.Matrices N.complex} (u : f ∈ Hom M.complex N.complex h q) :
    N.complex.d*f = χ h •(f*M.complex.d) := by
  rw [← sub_eq_zero, ← ChainComplex.homDifferential_apply]; exact ((mem_hom_iff ..).mp u).2

lemma phaseEquiv_of_class_eq (P Q : Word A B) (h : BasedEquiv.Thin P.basedComplex)
    (r : BasedEquiv.Thin Q.basedComplex) (e : DiagramClass.ofComplex P.basedComplex.complex =
      DiagramClass.ofComplex Q.basedComplex.complex)
    (d : ∀g : BasedEquiv P.basedComplex Q.basedComplex, RelativePhase.PreservesPhase g) :
    PhaseEquiv P Q := by
 classical
 obtain ⟨n, ⟨g⟩⟩ := DiagramClass.eq_iff.mp e
 have K := g.left_inv.eq_on_isolated Q.basedComplex.baseState.prop Q.basedComplex.baseState.prop
 simp only [Matrix.one_apply_eq] at K

 let C : Matrix Q.basedComplex.complex.gradedSum.State Q.basedComplex.complex.gradedSum.State ℂ :=
   χ n • Q.basedComplex.complex.d
 have U: P.basedComplex.complex.d *g.forward = g.forward * C:= by rw [graded_comm g.forward_mem,Matrix.mul_smul]
 have V:C*g.inverse = g.inverse*P.basedComplex.complex.d:=by unfold C; rw [Matrix.smul_mul,graded_comm g.inverse_mem,χ_neg,smul_smul,χ_flat,one_smul]
 have s : Contraction.Isolated C Q.basedComplex.baseState.val :=
   ⟨fun
       i => by simp [C, Q.basedComplex.baseState.prop.1], fun i => by simp [C, Q.basedComplex.baseState.prop.2]⟩
 rw [Contraction.compose_on_isolated P.basedComplex.hasMatching.complete V U s s] at K
 obtain ⟨u, t, L⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one K)
 let T :=
   BasedComplex.same_fill (x := Q.basedComplex.baseState) (y := ⟨u, (Finset.mem_filter.mp t).2⟩)
     (M := Q.basedComplex) (X := P.basedComplex) g.forward_mem (right_ne_zero_of_mul L)
 let j : u = P.basedComplex.baseState.val :=
   congrArg Subtype.val (h _ _ ((BasedEquiv.same_cross T
           (Q.basedComplex.basePair P.basedComplex).prop)))
 rw [j] at L
 have a := (hom_support g.forward_mem (right_ne_zero_of_mul L)).height
 change Diagram.homologicalDegree _ P.basedComplex.baseState.val =
   n+Diagram.homologicalDegree _ Q.basedComplex.baseState.val at a
 rw [Word.baseDegreeZero,Word.baseDegreeZero] at a; replace a:n=0:=by omega
 subst n; let v := (BasedEquiv.ofThin (unshiftEquiv g rfl (mul_zero _)) r h).symm
 exact ⟨v, d v⟩

lemma paired_of_rank (P : Word A B) (a : Permutation A.n) (b : Permutation B.n)
    (h : P.CompatiblePermutations a b) :
    DiagonalEntry.EqualEntries P.basedComplex :=
  DiagonalEntry.equal_of_conjugate _ _ (BraidConjugation.InversePair.braid A a).invertible_inverse
    (BraidConjugation.InversePair.braid B b).invertible_forward
    (BraidConjugation.conjugated_word_reduces P h)

lemma phaseEquiv_of_validTable {E : LocalMove} {A B : OrientedBoundary} (v x : Word A B)
    {Y : Type}[Fintype Y]
  {m n : ℕ}{p : StrandEmbedding m A.n Y}{q : StrandEmbedding n B.n Y}
    (u : RestrictedWord p q v E.before) (a : RestrictedWord p q x E.after)
  {l : List DottedEntry}{D : ℤ} (H : ValidTable E l D)
  (p0 : E.input = RestrictedWord.marks p)(q0 : E.output = RestrictedWord.marks q)
  (L : u.coreMasks = E.beforeMasks)(R : a.coreMasks = E.afterMasks)
  (O : ∀z : Y, (u.spectatorPositions z, a.spectatorPositions z) ∈ E.spectatorPositions)
    (h : BasedEquiv.Thin v.basedComplex)(r : BasedEquiv.Thin x.basedComplex)(c :
      DiagonalEntry.EqualEntries x.basedComplex)
  (e : DiagramClass.ofComplex v.basedComplex.complex = DiagramClass.ofComplex
      x.basedComplex.complex) : PhaseEquiv v x := by
  apply phaseEquiv_of_class_eq _ _ h r e
  intro g i
  obtain ⟨T, K⟩ := H; rw [←L, ←R] at K; rw [p0, q0, p.length_restrictCore] at K T
  exact u.gauge_mul_phase a l D E.spectatorPositions K O T g c r i

end RelativePhase
end

end OAI.Geometry.Skein.LeePhase
