module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BandAlg

/-!
# Listening to symbols; closed tests

A `Listener` is a contractive evaluation homomorphism. A `ClosedTest` is
an arbitrary intersection of conditions of the form: hearing a word through
the symbol gives valuation ≥ b. The predicates live just on listeners, not contexts:
they can also be tested off-model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

variable {K D E : Type} [NontriviallyNormedField K]

structure Listener (D : Type) (A : BandAlg K) extends (D → K) →ₐ[K] A where
  deep' {b : ℝ} {f : D → K} : (∀ d, Deep b (f d)) → Deep b (toFun f)

variable {A B : BandAlg K}

namespace Listener

instance : FunLike (Listener D A) (D → K) A where
  coe l := l.toFun
  coe_injective := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    congr
    exact DFunLike.coe_injective h

instance : AlgHomClass (Listener D A) K (D → K) A where
  map_mul f := f.toAlgHom.map_mul
  map_add f := f.toAlgHom.map_add
  map_zero f := f.toAlgHom.map_zero
  map_one f := f.toAlgHom.map_one
  commutes f := f.toAlgHom.commutes

@[ext] lemma ext {l r : Listener D A} (h : ∀ f, l f = r f) : l = r :=
  DFunLike.ext _ _ h

@[simp] lemma toAlgHom_apply (l : Listener D A) (f) : l.toAlgHom f = l f := rfl
@[simp] lemma toRingHom_apply (l : Listener D A) (f) : l.toRingHom f = l f := rfl

lemma deep (l : Listener D A) {b f} (h : ∀ d, Deep b (f d)) :
    Deep b (l f) := l.deep' h

def ofFinite [Finite D] (e : (D → K) →ₐ[K] A) : Listener D A :=
  ⟨e, A.deep_listen _⟩

@[simp] lemma ofFinite_apply [Finite D] (e : (D → K) →ₐ[K] A) (f) :
    ofFinite e f = e f := rfl

def comp (l : Listener D A) (s : D → E) : Listener E A where
  toFun f := l (f ∘ s)
  map_mul' _ _ := map_mul l _ _
  map_one' := map_one l
  map_add' _ _ := map_add l _ _
  map_zero' := map_zero l
  commutes' c := l.commutes c
  deep' h := l.deep (fun _ ↦ h _)

variable (l : Listener D A)

@[simp] lemma comp_apply (s : D → E) (f) : l.comp s f = l (fun d ↦ f (s d)) := rfl
@[simp] lemma comp_id : l.comp id = l := rfl
@[simp] lemma comp_comp {E' : Type} (s : D → E) (t : E → E') :
    (l.comp s).comp t = l.comp (fun d ↦ t (s d)) := rfl

def hear (w : TestWord K D) : A := w.eval A l

@[simp] lemma hear_const (c : K) : l.hear (.const c) = algebraMap K A c := rfl
@[simp] lemma hear_atom (f) : l.hear (.atom f) = l f := rfl
@[simp] lemma hear_add (u v) : l.hear (.add u v) = l.hear u + l.hear v := rfl
@[simp] lemma hear_mul (u v) : l.hear (.mul u v) = l.hear u * l.hear v := rfl
@[simp] lemma hear_proj (P U u) : l.hear (.proj P U u) = A.pr.proj P U (l.hear u) := rfl

@[simp] lemma hear_smul (c u) : l.hear (.smul c u) = c • l.hear u := Word.eval_smul ..
@[simp] lemma hear_neg (u) : l.hear (.neg u) = -l.hear u := Word.eval_neg ..
@[simp] lemma hear_sub (u v) : l.hear (.sub u v) = l.hear u - l.hear v := Word.eval_sub ..
@[simp] lemma hear_pow (u n) : l.hear (.pow u n) = l.hear u ^ n := Word.eval_pow ..
@[simp] lemma hear_sum {ι : Type*} (s : Finset ι) (u) :
    l.hear (.sum s u) = ∑ i ∈ s, l.hear (u i) := Word.eval_sum ..

lemma exists_lower [Finite D] (w : TestWord K D) :
    ∃ b : ℝ, ∀ {A : BandAlg K} (l : Listener D A), Deep b (l.hear w) :=
  let ⟨b,h⟩ := exists_lower_testWord id w
  ⟨b,fun l ↦ h _ l.toAlgHom⟩

end Listener

def TestWord.comp (w : TestWord K E) (s : D → E) : TestWord K D :=
  w.bind fun f ↦ .atom (f ∘ s)

@[simp] lemma Listener.hear_comp (l : Listener D A) (w : TestWord K E) (s : D → E) :
    l.hear (w.comp s) = (l.comp s).hear w :=
  w.eval_bind ..

/-- Predicate on listeners, polymorphic over band algebras. -/
abbrev MicTest (K D : Type) [NontriviallyNormedField K] :=
  ∀ {A : BandAlg K}, Listener D A → Prop

/-- A condition entailed by all atomic deep-tests it implies.
Equivalently: conjunction of a family of such tests. -/
def ClosedTest (T : MicTest K D) : Prop :=
  ∀ ⦃A : BandAlg K⦄ (l : Listener D A),
    (∀ (w : TestWord K D) (b : ℝ),
      (∀ {B : BandAlg K} (m : Listener D B), T m → Deep b (m.hear w)) →
      Deep b (l.hear w)) → T l

namespace ClosedTest

variable {T U : MicTest K D}

lemma congr (h : ClosedTest T)
    (e : ∀ {A : BandAlg K} (l : Listener D A), T l ↔ U l) :
    ClosedTest U :=
  fun _ l k ↦ (e l).mp <| h l fun w b p ↦ k w b fun m t ↦ p m ((e m).mpr t)

lemma of_iff (h : ClosedTest T)
    (e : ∀ {A : BandAlg K} (l : Listener D A), U l ↔ T l) :
    ClosedTest U :=
  h.congr fun m ↦ (e m).symm

lemma hear (w : TestWord K D) (b : ℝ) :
    ClosedTest (fun l ↦ Deep b (l.hear w)) :=
  fun _ _ k ↦ k w b fun _ h ↦ h

lemma and (h : ClosedTest T) (g : ClosedTest U) :
    ClosedTest (fun l ↦ T l ∧ U l) :=
  fun _ l k ↦ ⟨h l fun w b p ↦ k w b fun m t ↦ p m t.1,
    g l fun w b p ↦ k w b fun m t ↦ p m t.2⟩

lemma all {ι : Sort*} {T : ι → MicTest K D} (h : ∀ i, ClosedTest (T i)) :
    ClosedTest (fun l ↦ ∀ i, T i l) :=
  fun _ l k i ↦ h i l (fun w b p ↦ k w b fun m t ↦ p m (t i))

lemma eq (u v : TestWord K D) :
    ClosedTest (fun l ↦ l.hear u = l.hear v) := by
  apply (all (hear (.sub u v))).congr
  intro A l
  simp only [Listener.hear_sub]
  exact ⟨Deep.eq, fun h b ↦ by rw [h, sub_self]; exact .zero _⟩

lemma comp (h : ClosedTest T) (s : E → D) :
    ClosedTest (fun l ↦ T (l.comp s)) :=
  fun _ l k ↦ h _ fun w b p ↦ by
    rw [← Listener.hear_comp]
    exact k _ b fun m t ↦ by simpa using p _ t

end ClosedTest

namespace Listener

/-- All closed tests that hold for l hold for m. -/
def Refines (m : Listener D B) (l : Listener D A) : Prop :=
  ∀ w b, Deep b (l.hear w) → Deep b (m.hear w)

variable {l : Listener D A} {m : Listener D B}

lemma Refines.refl (l : Listener D A) : l.Refines l := fun _ _ ↦ id

lemma Refines.trans (h : m.Refines l)
    {C : BandAlg K} {o : Listener D C} (g : l.Refines o) : m.Refines o :=
  fun w b hw ↦ h w b (g w b hw)

lemma Refines.test (h : m.Refines l) {T : MicTest K D}
    (c : ClosedTest T) (t : T l) : T m :=
  c m fun w b p ↦ h w b (p _ t)

lemma Refines.comp (h : m.Refines l) (s : D → E) :
    (m.comp s).Refines (l.comp s) := by
  intro w b
  simpa using h (w.comp s) b

lemma Refines.proj (h : m.Refines l) (P U) (w) (b) :
    Deep b (A.pr.proj P U (l.hear w)) → Deep b (B.pr.proj P U (m.hear w)) :=
  h (.proj P U w) b

end Listener

namespace BandAlg

/-- Local lower bound on the valuation at a frequency, tested by projecting
to small cells. -/
def DeepAt (A : BandAlg K) (P : Page) (q : Plane) (b : ℝ) (x : A) : Prop :=
  ∀ a < b, ∃ U : Cell, q ∈ U ∧ Deep a (A.pr.proj P U x)

variable {P : Page} {q : Plane} {b : ℝ} {x y : A} {U V : Cell}

lemma deep_mono (h : Deep b (A.pr.proj P U x)) (le : V ≤ U) :
    Deep b (A.pr.proj P V x) := by
  simpa [A.pr.proj_proj,inf_eq_left.mpr le] using A.deep_proj P V h

lemma DeepAt.mono (h : A.DeepAt P q b x) {a : ℝ} (le : a ≤ b) :
    A.DeepAt P q a x :=
  fun _ lt ↦ h _ (lt.trans_le le)

lemma DeepAt.of (mem : q ∈ U) (h : Deep b (A.pr.proj P U x)) :
    A.DeepAt P q b x :=
  fun _ lt ↦ ⟨_,mem,h.mono lt.le⟩

lemma DeepAt.of_deep (h : Deep b x) : A.DeepAt P q b x :=
  .of (Cell.mem_top _) (by simpa)

lemma DeepAt.of_lt (h : ∀ a < b, A.DeepAt P q a x) :
    A.DeepAt P q b x := by
  intro _ lt
  obtain ⟨_,u,v⟩ := exists_between lt
  exact h _ v _ u

lemma DeepAt.proj (h : A.DeepAt P q b x) (U) :
    A.DeepAt P q b (A.pr.proj P U x) := by
  intro _ lt
  obtain ⟨V,m,d⟩ := h _ lt
  exact ⟨V,m,by rw [A.pr.proj_proj]; exact deep_mono d inf_le_left⟩

lemma deepAt_proj_iff (mem : q ∈ U) :
    A.DeepAt P q b (A.pr.proj P U x) ↔ A.DeepAt P q b x := by
  refine ⟨fun h _ lt ↦ ?_, fun h ↦ h.proj U⟩
  obtain ⟨V,m,d⟩ := h _ lt
  rw [A.pr.proj_proj] at d
  exact ⟨V ⊓ U,Cell.mem_inf.mpr ⟨m,mem⟩,d⟩

lemma DeepAt.add (h : A.DeepAt P q b x) (h' : A.DeepAt P q b y) :
    A.DeepAt P q b (x+y) := by
  intro _ lt
  obtain ⟨U,m,d⟩ := h _ lt
  obtain ⟨V,n,e⟩ := h' _ lt
  exact ⟨U ⊓ V,Cell.mem_inf.mpr ⟨m,n⟩, by
    rw [map_add]
    exact (deep_mono d inf_le_left).add (deep_mono e inf_le_right)⟩

lemma DeepAt.near (h : A.DeepAt P q b x) {a : ℝ} (lt : a < b) :
    ∀ᶠ r in 𝓝 q, A.DeepAt P r a x :=
  let ⟨U,m,d⟩ := h _ lt
  (U.isOpen.eventually_mem m).mono fun _ m' ↦ .of m' d

end BandAlg

lemma Listener.Refines.deepAt {l : Listener D A} {m : Listener D B}
    (h : m.Refines l) {w : TestWord K D} {P q b}
    (g : A.DeepAt P q b (l.hear w)) :
    B.DeepAt P q b (m.hear w) :=
  fun _ lt ↦
    let ⟨U,r,d⟩ := g _ lt
    ⟨U,r,h.proj _ _ _ _ d⟩

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
