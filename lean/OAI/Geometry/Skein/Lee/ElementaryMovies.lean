import OAI.Geometry.Skein.Lee.Bigon
import OAI.Geometry.Skein.Lee.TangleComposition

/-!
Elementary cobordisms act by normalized maps of filtered complexes. Composing these maps evaluates a
sequence of movie moves.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section

open ChainComplex GradedSum Contraction
open scoped Matrix Classical

namespace ChainComplex
variable {A B : Type} [Fintype A][Finite B]

/-- d-compatible signed permutation (more generally monomial). -/
def CommutesWithDifferential {M N : ChainComplex A B} {h q}
    (r : GradedEquiv M.gradedSum N.gradedSum h q) :=
  ∀ i j, N.d (r.stateEquiv i) (r.stateEquiv j) * r.scale j.fst = χ h * (r.scale i.fst*M.d i j)

def realizeGradedEquiv {M N : ChainComplex A B} {h q} (r : GradedEquiv M.gradedSum N.gradedSum h q)
    (e : CommutesWithDifferential (M := M) (N := N) r) : M.HomotopyEquiv N h q :=
      r.homotopyEquiv (r.forward_mem_hom e)

def TriangularSplitting.Visible {M N T : ChainComplex A B} (u : TriangularSplitting M N T) :=
  ∃ i j, Isolated M.d i ∧ Isolated N.d j ∧ u.bridge j i ≠ 0

lemma TriangularSplitting.Visible.nonNullHomotopic_bridge {M N T : ChainComplex A B}
    {u : TriangularSplitting M N T}
    (v : u.Visible) : M.NonNullHomotopic N 1 0 u.bridge :=
  let ⟨_, _, i, j, x⟩ := v
  NonNullHomotopic.pivot x i j

inductive CertificateKind
| rev
| simplicity

end ChainComplex

namespace ChainComplex
open CertificateKind Vertex Tangle Tangle.Boundary Matching

inductive Certifies : {A B : Type} → [_h : Fintype A] → [Finite B] →
    ChainComplex A B → ChainComplex A B → ℤ → ℤ → CertificateKind → Prop
  | self {A B : Type} [Fintype A][Finite B] (M : ChainComplex A B) :
      Certifies M M 0 0 rev
  | mon {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {h q}
      (r : GradedEquiv M.gradedSum N.gradedSum h q) (u : CommutesWithDifferential (M := M) (N := N) r) :
      Certifies M N h q rev
  | trans {A B : Type} [Fintype A][Finite B] {M N T : ChainComplex A B} {a b h q}
      (f : Certifies M N h q rev) (g : Certifies N T a b rev) :
      Certifies M T (h+a) (q+b) rev
  | reverse {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {h q}
      (f : Certifies M N h q rev) : Certifies N M (-h) (-q) rev
  | place {A B C D : Type} [Fintype A][Finite B][Fintype C][Finite D]
      {M N : ChainComplex A B} {h q} (v : MatchingOperation A B C D)
      (f : Certifies M N h q rev) :
      Certifies (v.mapComplex M) (v.mapComplex N) h q rev
  | join {A B C D E F : Type} [Fintype A][Finite B][Fintype C][Finite D]
      [Fintype E][Finite F]
      {M N : ChainComplex A B} {U V : ChainComplex C D} {h q a b} (v : TensorOperation A B C D E F)
      (f : Certifies M N h q rev) (g : Certifies U V a b rev) :
      Certifies (v.tensorComplex M U) (v.tensorComplex N V) (h+a) (q+b) rev
  | positive {A B : Type} [Fintype A][Finite B] {M : ChainComplex A B} {π : A≃B} {i j : Index M}
      (r : ∀ k, k = i ∨ k = j)
      (v : ThroughMatching (shape i) π) (w : Components (shape j) π Unit)
      (a : h i = h j - 1) (b : q i = q j + 1)
      (e : HasSingletonColumn i j) :
      Certifies M (Vertex.lower π j) 0 0 rev
  | negative {A B : Type} [Fintype A][Finite B] {M : ChainComplex A B} {π : A≃B} {i j : Index M}
      (r : ∀ k, k = i ∨ k = j)
      (w : Components (shape i) π Unit) (v : ThroughMatching (shape j) π)
      (a : h j = h i+1) (b : q j = q i-1)
      (e : HasSingletonRow i j) :
      Certifies M (Vertex.higher π i) 0 0 rev
  | second {A B : Type} [Fintype A][Finite B] {M : ChainComplex A B} {π : A≃B} {i j k l : Index M}
      (u : k ≠ l)
      (r : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l)
      (v : ThroughMatching (shape i) π) (w : Components (shape k) π Unit) (t : ThroughMatching (shape j) π)
      (a : h i = h k - 1) (b : q i = q k+1)
      (c : h j = h k+1) (d : q j = q k-1)
      (f : h l = h k)
      (e : HasSingletonColumn i k) (e' : HasSingletonRow k j) :
      Certifies M (term l) 0 0 rev
  | third {A B : Type} [Fintype A][Finite B] {U V M N K L : ChainComplex A B}
      (x : TriangularSplitting M N U) (y : TriangularSplitting K L V)
      (u : x.Visible) (v : y.Visible)
      (s : Certifies M N 1 0 simplicity) (f : Certifies M K 0 0 rev)
      (g : Certifies N L 0 0 rev) : Certifies U V 0 0 rev

  | bare {A B : Type} [Fintype A][Finite B] {x y : Matching A B}
      {a b r t h q} {M N : ChainComplex A B} (w : SingleTerm M x a b) (p : SingleTerm N y r t)
      (l : r = h+a) (k : CircleCoordinates x y (q+b-t)) : Certifies M N h q simplicity
  | after {A B : Type} [Fintype A][Finite B] {M N T : ChainComplex A B} {h q a b}
      (f : Certifies N T a b rev) (g : Certifies M T (a+h) (b+q) simplicity) :
      Certifies M N h q simplicity
  | before {A B : Type} [Fintype A][Finite B] {M N T : ChainComplex A B} {h q a b}
      (f : Certifies T M a b rev) (g : Certifies T N (h+a) (q+b) simplicity) :
      Certifies M N h q simplicity
  | orient {A B C D : Type} [Fintype A][Finite B][Fintype C][Finite D]
      {M N : ChainComplex A B} {h q} (a : A≃C) (b : B≃D)
      (f : Certifies ((MatchingOperation.rename a b).mapComplex M) ((MatchingOperation.rename a b).mapComplex N) h q simplicity) :
      Certifies M N h q simplicity
  | simplify {A B C : Boundary} {M N : TangleComplex A B} {U : TangleComplex B C}
      {V : TangleComplex C B}
      (f : Certifies (U◇V) (identityComplex B) 0 0 rev)
      {h q} (g : Certifies (M◇U) (N◇U) h q simplicity) :
      Certifies M N h q simplicity

variable {A B : Type} [Fintype A][Finite B]
variable {M N : ChainComplex A B}
variable {h q : ℤ}

abbrev EquivalenceCertificate (M N : ChainComplex A B) (h q : ℤ) := Certifies M N h q .rev

abbrev SimplicityCertificate (M N : ChainComplex A B) (h q : ℤ) := Certifies M N h q .simplicity

private def certificateProperty (M N : ChainComplex A B) (h q : ℤ) : CertificateKind → Prop
  | rev => Nonempty (M.HomotopyEquiv N h q)
  | simplicity => M.UniqueUpToScalar N h q

private theorem sound {k} (c : Certifies M N h q k) : certificateProperty M N h q k := by
  induction c with
  | self m => exact ⟨HomotopyEquiv.refl m⟩
  | mon r u => exact ⟨realizeGradedEquiv r u⟩
  | reverse _ i => exact i.elim (fun f => ⟨HomotopyEquiv.symm f⟩)
  | trans _ _ i j =>
    obtain ⟨f⟩ := i
    obtain ⟨g⟩ := j
    exact ⟨f.trans g⟩
  | place v _ i =>
    obtain ⟨f⟩ := i
    exact ⟨v.mapEquiv f⟩
  | join v _ _ i j =>
    obtain ⟨f⟩ := i
    obtain ⟨g⟩ := j
    exact ⟨v.pairHomotopyEquiv f g⟩
  | positive r v w a b e => exact positive_curl r v w a b e
  | negative r w v a b e => exact negative_curl r v w a b e
  | second u r v w t a b c d f e e' => exact bigon u r v w t a b c d f e e'
  | third x y u v _ _ _ s i j =>
    obtain ⟨f⟩ := i
    obtain ⟨g⟩ := j
    exact let ⟨e, _⟩ := Extension.exists_upper_equiv x.extension y.extension u.nonNullHomotopic_bridge v.nonNullHomotopic_bridge s f g
          ⟨e⟩
  | bare w p l k => exact UniqueUpToScalar.singleTerm w p l k
  | after _ _ i j =>
    obtain ⟨f⟩ := i
    exact UniqueUpToScalar.post f j
  | before _ _ i j =>
    obtain ⟨f⟩ := i
    exact UniqueUpToScalar.pre f j
  | orient a b _ s => exact MatchingOperation.reflectsSimple a b s
  | simplify _ _ i s =>
    obtain ⟨f⟩ := i
    exact Tangle.reflectsSimple f s

theorem EquivalenceCertificate.sound (c : M.EquivalenceCertificate N h q) :
    Nonempty (M.HomotopyEquiv N h q) :=
  ChainComplex.sound c

theorem SimplicityCertificate.sound (c : M.SimplicityCertificate N h q) :
    M.UniqueUpToScalar N h q :=
  ChainComplex.sound c

structure Triangle (M N : ChainComplex A B) where
  src0 : ChainComplex A B
  src1 : ChainComplex A B
  tgt0 : ChainComplex A B
  tgt1 : ChainComplex A B
  source : TriangularSplitting src0 src1 M
  target : TriangularSplitting tgt0 tgt1 N
  first : source.Visible
  second : target.Visible
  easy : src0.SimplicityCertificate src1 1 0
  low : src0.EquivalenceCertificate tgt0 0 0
  high : src1.EquivalenceCertificate tgt1 0 0

namespace Triangle
variable (t : Triangle M N)

/-- Require these entries to vanish. -/
def above (v : M.Matrices N) :=
  ∀ x y, v (t.target.L.stateEmbedding x) (t.source.R.stateEmbedding y) = 0

lemma triangular : ∃ f : HomotopyEquiv M N 0 0, t.above f.forward := by
  obtain ⟨z,h⟩ := Extension.exists_upper_equiv t.source.extension t.target.extension t.first.nonNullHomotopic_bridge
    t.second.nonNullHomotopic_bridge (SimplicityCertificate.sound t.easy)
    (Classical.choice (EquivalenceCertificate.sound t.low)) (Classical.choice (EquivalenceCertificate.sound t.high))
  exact ⟨z, fun x y => (Summand.block_apply ..).symm.trans (congrFun (congrFun h x) y)⟩

end Triangle
end ChainComplex

end

end OAI.Geometry.Skein.Lee.Complexes

/-! ## Signed elementary events -/

namespace OAI.Geometry.Skein.Lee

noncomputable section

namespace Complexes.ChainComplex

open scoped Matrix Classical

variable {A B : Type} [Fintype A][Finite B] {M N K : ChainComplex A B} {q r : ℤ}

def Invertible (M N : ChainComplex A B) (q : ℤ) (f : Matrices M N) : Prop :=
  ∃ g : HomotopyEquiv M N 0 q, f = g.forward

end Complexes.ChainComplex

namespace Movie
open Complexes Complexes.ChainComplex Complexes.Matching Complexes.GradedSum

variable {A B : Type} [Fintype A][Finite B]

inductive Event (M N : ChainComplex A B) : ℤ → Type 1 where
| morse {q a b r t} {x y : Matching A B}
    (u : SingleTerm M x a b) (v : SingleTerm N y r t) (e : r = a) (k : CircleCoordinates x y (q+b-t))
    (i : x.State) (j : y.State) (p : SameEnds i j) :
    Event M N q
| iso {q} (s : SimplicityCertificate M N 0 q) (u : EquivalenceCertificate M N 0 q)
    (i : M.States) (j : N.States) (p : LocalPivot M N i j) :
    Event M N q
| triangle (s : SimplicityCertificate M N 0 0) (u : Triangle M N)
    (i : M.States) (j : N.States) (p : LocalPivot M N i j) :
    Event M N 0

variable {M N : ChainComplex A B} {q : ℤ}

namespace Event

def sourceState : Event M N q → M.States
  | .morse u _ _ _ i _ _ => u.stateEquiv i
  | .iso _ _ i _ _ => i
  | .triangle _ _ i _ _ => i

def targetState : Event M N q → N.States
  | .morse _ v _ _ _ j _ => v.stateEquiv j
  | .iso _ _ _ j _ => j
  | .triangle _ _ _ j _ => j

def Triangular : Event M N q → Matrices M N → Prop
| .triangle _ t _ _ _ => t.above
| _ => fun _ => True

def isMotion : Event M N q → Bool
| .morse _ _ _ _ _ _ _ => false
| _ => true

variable (a : Event M N q)

structure Normalized (f : Matrices M N) : Prop where
  support : Preserves 0 f
  value : f a.targetState a.sourceState = 1
  triangular : a.Triangular f

structure Admissible (f : Matrices M N) : Prop extends a.Normalized f where
  chainMap : f ∈ Hom M N 0 q
  reversible : a.isMotion → Invertible M N q f

private lemma isoWitness
    (g : HomotopyEquiv M N 0 q)
    (p : LocalPivot M N a.sourceState a.targetState) (u : ∀ k : ℂ, a.Triangular (k • g.forward)) :
    ∃ f, a.Admissible f := by
  let k := (g.forward a.targetState a.sourceState)⁻¹
  have k' := LocalPivot.entry_ne_zero g p
  let g := g.rescale k (inv_ne_zero k')
  refine ⟨g.forward, ⟨⟨hom_support g.forward_mem, ?_, u k⟩, g.forward_mem, fun _ => ⟨g, rfl⟩⟩⟩
  simpa [g, HomotopyEquiv.rescale, k] using inv_mul_cancel₀ k'

lemma witness : ∃ f, a.Admissible f := by
  cases a with
  | iso s u i j p =>
    obtain ⟨g⟩ := EquivalenceCertificate.sound u
    exact isoWitness _ g p (fun _ => trivial)
  | triangle s t i j p =>
    obtain ⟨g, h⟩ := t.triangular
    exact isoWitness _ g p fun _ _ _ => by
      rw [Matrix.smul_apply, h, smul_zero]
  | morse u v e r i j p =>
    let f := minimalMap r.coordinates
    let z := u.extendMatrix v f
    have u1 : z ∈ M.Hom N 0 q := by
      rw [u.mem_hom_iff v (e.trans (zero_add _).symm) rfl z]
      unfold z
      rw [u.restrict_extend, r.degree_eq]
      exact minimalMap_filtered r.coordinates
    have u2 : z (v.stateEquiv j) (u.stateEquiv i) ≠ 0 := by
      unfold z
      rw [u.extendMatrix_apply]
      exact minimalMap_entry_ne_zero r.coordinates ⟨i, j, p.1, p.2⟩
    have k := Submodule.smul_mem _ ((z (v.stateEquiv j) (u.stateEquiv i))⁻¹) u1
    refine ⟨_, ⟨⟨hom_support k, ?_, trivial⟩, k, by simp [isMotion]⟩⟩
    simpa [sourceState, targetState] using inv_mul_cancel₀ u2

end Event

def EventMaps := ∀ {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {q},
  Event M N q → Matrices M N

namespace EventMaps

def Admissible (E : EventMaps) := ∀ {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {q}
    (a : Event M N q), a.Admissible (E a)

def standard : EventMaps := fun a => Classical.choose a.witness

theorem correct : standard.Admissible := fun a => Classical.choose_spec a.witness

end EventMaps
end Movie

end

end OAI.Geometry.Skein.Lee

/-! ## Evaluation of formal movies -/

namespace OAI.Geometry.Skein.Lee.Movie

noncomputable section

open Complexes Complexes.ChainComplex Complexes.GradedSum
open scoped Matrix Classical

inductive Sequence :
    {A B : Type} → [_f : Fintype A] → [Finite B] →
    ChainComplex A B → ChainComplex A B → ℤ → Type 1 where
  | unit {A B : Type} [Fintype A][Finite B] (M : ChainComplex A B) :
      Sequence M M 0
  | monomial {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {q}
      (r : GradedEquiv M.gradedSum N.gradedSum 0 q) (u : CommutesWithDifferential (M := M) (N := N) r) :
      Sequence M N q
  | localEvent {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {q}
      (a : Event M N q) : Sequence M N q
  | comp {A B : Type} [Fintype A][Finite B] {M N K : ChainComplex A B} {q b}
      (f : Sequence M N q) (g : Sequence N K b) : Sequence M K (q+b)
  | unary {A B C D : Type} [Fintype A][Finite B][Fintype C][Finite D]
      {M N : ChainComplex A B} {q} (f : Sequence M N q) (w : MatchingOperation A B C D) :
      Sequence (w.mapComplex M) (w.mapComplex N) q
  | join {A B C D E F : Type} [Fintype A][Finite B][Fintype C][Finite D]
      [Fintype E][Finite F] {M N : ChainComplex A B} {U V : ChainComplex C D} {q r}
      (f : Sequence M N q) (g : Sequence U V r)
      (w : TensorOperation A B C D E F) :
      Sequence (w.tensorComplex M U) (w.tensorComplex N V) (q+r)
  | regrade {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B} {q r : ℤ}
      (f : Sequence M N q) (h : q = r) : Sequence M N r

namespace Sequence
variable {A B : Type} [Fintype A][Finite B]
variable {M N K : ChainComplex A B} {q b : ℤ}

variable (E : EventMaps)

def eval :
  ∀ {A B : Type} [Fintype A][Finite B] {M N : ChainComplex A B}{q : ℤ}, Sequence M N q →
    Matrices M N
  | _,_,_,_,_,_,_, @unit _ _ _ _ _ => 1
  | _,_,_,_,_,_,_, @Sequence.monomial _ _ _ _ _ _ _ r _ => r.forwardMap
  | _,_,_,_,_,_,_, @localEvent _ _ _ _ _ _ _ a => E a
  | _,_,_,_,_,_,_, @comp _ _ _ _ _ _ _ _ _ f g => eval g * eval f
  | _,_,_,_,_,_,_, @unary _ _ _ _ _ _ _ _ _ _ _ f w => w.mapMatrix _ _ (eval f)
  | _,_,_,_,_,_,_, @join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g w => w.gradedTensorMap 0 (eval f) (eval g)
  | _,_,_,_,_,_,_, @regrade _ _ _ _ _ _ _ _ f _ => eval f

theorem hom (u : E.Admissible) (x : Sequence M N q) :
    x.eval E ∈ Hom M N 0 q := by
  induction x with
  | unit => exact one_mem_hom
  | monomial r e => exact (realizeGradedEquiv r e).forward_mem
  | localEvent a => exact (u a).chainMap
  | unary _ w f => exact w.map_mem_hom f
  | join _ _ w f g => exact w.tensor_mem_hom f g
  | comp _ _ f g =>
    rename_i q r X Y
    erw [eval]
    exact (add_comm r q) ▸ ChainComplex.mul_mem_hom g f
  | regrade _ h f =>
    erw [eval, ← h]
    assumption

end Sequence

end

end OAI.Geometry.Skein.Lee.Movie
