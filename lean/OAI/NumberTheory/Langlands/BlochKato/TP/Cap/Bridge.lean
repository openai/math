module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Graded evaluation relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

variable {W Z : Type} [AddCommMonoid W] [AddCommMonoid Z]
  {X Y R : Type} [CommRing R] [Algebra K0 R]

/-- Functional graded evaluation, possibly partial. -/
structure Bridge (W X R : Type) [AddCommMonoid W] [CommRing R] [Algebra K0 R] where
  atGrade : W → (X → K0) → R → Prop
  zero (w) : atGrade w 0 0
  const (c) : atGrade 0 (fun _ => c) (algebraMap K0 R c)
  add {w f g a b} : atGrade w f a → atGrade w g b → atGrade w (f+g) (a+b)
  mul {u v f g a b} : atGrade u f a → atGrade v g b → atGrade (u+v) (f*g) (a*b)
  detects {w a} : atGrade w 0 a → a = 0

instance : CoeFun (Bridge W X R) (fun _ => W → (X → K0) → R → Prop) := ⟨Bridge.atGrade⟩

namespace Bridge

variable (G : Bridge W X R) (H : Bridge Z Y R) {w u : W} {f g : X → K0} {a b : R}

lemma one : G 0 1 1 := by simpa using! G.const 1

lemma smul (c : K0) (h : G w f a) : G w (c • f) (c • a) := by
  rw [Algebra.smul_def c a]
  simpa using! G.mul (G.const c) h

lemma neg (h : G w f a) : G w (-f) (-a) := by simpa using G.smul (-1) h

lemma eq (ha : G w f a) (hb : G w g b) (e : ∀ x, f x = g x) : a = b :=
  eq_of_sub_eq_zero (G.detects (w := w) (by simpa [funext e,sub_eq_add_neg] using G.add ha (G.neg hb)))

lemma sum {ι : Type*} {s : Finset ι} {f : ι → X → K0} {a : ι → R}
    (h : ∀ i ∈ s, G w (f i) (a i)) :
    G w (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact G.zero w
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact G.add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma polynomial {σ : Type} {v : X → σ → K0} {a : σ → R}
    (h : ∀ i, G 0 (fun x => v x i) (a i)) (p : MvPolynomial σ K0) :
    G 0 (fun x => MvPolynomial.aeval (v x) p) (MvPolynomial.aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using G.const c
  | add p q hp hq => simp only [map_add]; exact G.add hp hq
  | mul_X p i hp => simpa using! G.mul hp (h i)

inductive Pair (G : Bridge W X R) (H : Bridge Z Y R) (w : W × Z) :
    (X × Y → K0) → R → Prop where
  | tensor {f : _} {g : _} {a b : R} (hv : G w.1 f a) (hw : H w.2 g b) :
    Pair G H w (fun x => f x.1 * g x.2) (a*b)
  | add {f g : _} {a b : R} : Pair G H w f a → Pair G H w g b → Pair G H w (f+g) (a+b)

lemma Pair.detects {w F c} (h : Pair G H w F c) (hz : F = 0) : c = 0 := by
  classical
  let B := Module.Free.chooseBasis K0 R
  obtain ⟨a,ha,b,hb,s,hs⟩ : ∃ a : Y → R, (∀ y, G w.1 (fun x => F (x,y)) (a y)) ∧
      ∃ b : _ → R, (∀ i, H w.2 (fun y => B.repr (a y) i) (b i)) ∧
      ∃ s : Finset _, ∀ t : Finset _, s ⊆ t → (∑ i ∈ t, B i * b i) = c := by
    clear hz
    induction h with
    | @tensor f g a b hv hw =>
      refine ⟨fun y => g y • a,?_,fun i => B.repr a i • b,?_, (B.repr a).support,?_⟩
      · intro y
        simp_rw [mul_comm _ (g y)]
        exact G.smul _ hv
      · intro i
        simp only [map_smul,Finsupp.smul_apply, smul_eq_mul]
        simp_rw [mul_comm _ (B.repr a i)]
        exact H.smul _ hw
      · intro t ht
        simp_rw [mul_smul_comm, ← smul_mul_assoc]
        rw [← Finset.sum_mul, ← Finset.sum_subset ht]
        · rw [show ∑ i ∈ (B.repr a).support, B.repr a i • B i = a from B.linearCombination_repr _]
        · intro i _ hi
          rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
    | add _ _ ha ih =>
      obtain ⟨a,ha,b,hb,s,hs⟩ := ha
      obtain ⟨a',ha',b',hb',s',hs'⟩ := ih
      refine ⟨a+a',fun y => G.add (ha y) (ha' y),b+b',?_,s ∪ s',?_⟩
      · intro i
        simp only [Pi.add_apply,map_add,Finsupp.add_apply]
        exact H.add (hb _) (hb' _)
      · intro t ht
        rw [Finset.union_subset_iff] at ht
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hs t ht.1, hs' t ht.2]
  have e y : a y = 0 := G.detects (by simpa [hz] using! ha y)
  have e' i : b i = 0 := H.detects (by simpa [e] using! hb i)
  rw [← hs s le_rfl]
  simp [e']

def pair : Bridge (W × Z) (X × Y) R where
  atGrade := Pair G H
  zero w := by simpa using! Pair.tensor (w := w) (G.zero _) (H.zero _)
  const c := by simpa using! Pair.tensor (w := (0,0)) (G.const c) H.one
  add := Pair.add
  mul := by
    intro u v f g a b ha hb
    induction ha with
    | @tensor f g a b hv hw =>
      induction hb with
      | tensor hv' hw' =>
        convert Pair.tensor (w := u+v) (G.mul hv hv') (H.mul hw hw') using 1
        · funext x; exact mul_mul_mul_comm ..
        · exact mul_mul_mul_comm ..
      | add _ _ ha hb => rw [mul_add,mul_add]; exact .add ha hb
    | add _ _ ha hb => rw [add_mul,add_mul]; exact .add ha hb
  detects h := Pair.detects G H h rfl

lemma fst (h : G w f a) : G.pair H (w,0) (f ∘ Prod.fst) a := by
  simpa using! Pair.tensor (w := (w,0)) h H.one

lemma snd {z g} (h : H z g b) : G.pair H (0,z) (g ∘ Prod.snd) b := by
  simpa using! Pair.tensor (w := (0,z)) G.one h

variable {σ : Type} (v : X → σ → K0) (vR : σ → R)
  (h : ∀ p : MvPolynomial σ K0, (∀ x, MvPolynomial.aeval (v x) p = 0) → MvPolynomial.aeval vR p = 0)

def presented (ok : ∀ p : MvPolynomial σ K0, (∀ x, MvPolynomial.aeval (v x) p = 0) → MvPolynomial.aeval vR p = 0) :
    Bridge Unit X R where
  atGrade _ f b := ∃ p : MvPolynomial σ K0, f = (fun x => MvPolynomial.aeval (v x) p) ∧ b = MvPolynomial.aeval vR p
  zero _ := ⟨0,by simp; rfl,by simp⟩
  const c := ⟨MvPolynomial.C c,by simp,by simp⟩
  add := by
    rintro _ _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p+q,funext (fun _ => (map_add ..).symm),(map_add ..).symm⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p*q,funext (fun _ => (map_mul ..).symm),(map_mul ..).symm⟩
  detects := by rintro _ _ ⟨p,e,rfl⟩; exact ok _ (congrFun e.symm)

lemma presented_var (i) : presented v vR h 0 (fun x => v x i) (vR i) :=
  ⟨MvPolynomial.X i, by simp, by simp⟩

def free : Bridge Unit (σ → K0) R :=
  presented id vR (fun p hp => by
    rw [show p = 0 from MvPolynomial.funext (fun x => by simpa using hp x), map_zero])

lemma free_var (i) : free vR 0 (fun x => x i) (vR i) :=
  presented_var id vR _ i

end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
