module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Basic
public import OAI.NumberTheory.BSD.Cat.Joint
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C05.Grid.Rep.Hom

/-!
# Inducing padding data

Naturality and coherence inherited via a jointly monic comparison with
already padded families; also the dual. The calculation repeatedly uses:
given commutative squares whose common left arrow is invertible and whose
right arrows are invertible, if the top arrows are jointly monic, then
so are the bottom arrows.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage Obj

variable {Λ : PadShape} {C : Stage} [C.Tensor] {Q : FamShape Λ} {Y : Padding Λ C}
variable {ι : Type*}

omit [C.Tensor] in
private lemma joint_sq {A B : C.Obj} {X Z : ι → C.Obj}
    {f : ∀ i, A ⟶ₒ X i} (hf : JointMono f)
    (u : A ≅ₒ B) (v : ∀ i, X i ≅ₒ Z i)
    {g : ∀ i, B ⟶ₒ Z i}
    (h : ∀ i, Sq u.hom (v i).hom (f i) (g i)) : JointMono g := by
  apply JointMono.of_ext
  intro _ _ _ e
  apply (Hom.cancel_left u.symm.injective).mp
  apply hf.ext
  intro i
  rw [← (h i).vinv.w_assoc, ← (h i).vinv.w_assoc, e]

private lemma joint_tensIso {A B B' : C.Obj} {X : ι → C.Obj}
    {f : ∀ i, A ⟶ₒ X i}
    (u : B ≅ₒ B') (hf : JointMono (fun i => f i ⊗ₕ B.id)) :
    JointMono (fun i => f i ⊗ₕ B'.id) :=
  joint_sq hf ((Iso.refl A).tens u) (fun i => (Iso.refl (X i)).tens u)
    fun i => (Sq.vid (f i)).tens (Sq.hid u.hom)

namespace Pads

variable {d : ∀ t, Rep (Q.shape t) C}

variable
  (split : ∀ (e : Edge) {x y z}, Q.VSplit e x y z →
    (d e.dst).obj z ≅ₒ ((d e.src).obj x ⊗ₒ (Y.layer e.layer).obj y))

/-- Inherit padding identities via a pointwise jointly monic family,
given the splitting isomorphisms. -/
def ofJointMono (D : ι → Family Q Y) (f : ∀ i t, d t ⟶ᵣ (D i).tier t)
    (hf : ∀ t x, JointMono (fun i => (f i t).app x))
    (comm : ∀ i (e : Edge) {x y z} (s : Q.VSplit e x y z),
      ((D i).pads.split e s).hom ∘ₒ (f i e.dst).app z =
        (f i e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id ∘ₒ (split e s).hom) :
    Pads Q Y d where
  split := split
  naturality e {_ _ _ x y z _ _ _} s s' h ha hb hc := by
    have hmono : JointMono (fun i => (f i e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id) :=
      joint_sq (hf _ z) (split e s') (fun i => (D i).pads.split e s')
        fun i => ⟨comm i e s'⟩
    apply hmono.ext
    intro i
    rw [← Hom.assoc, ← comm i e s', Hom.assoc, (f i _).naturality,
        ← Hom.assoc, (D i).pads.naturality e s s' h ha hb hc, Hom.assoc, comm i e s,
        Hom.tens_comp_tens_assoc, Hom.tens_comp_tens_assoc, (f i _).naturality]
    rfl
  assoc {x y z _ yz xyz} s₁ s₂ s₃ s₄ := by
    have hm : JointMono (fun i => (f i .lo).app x ⊗ₕ ((Y.layer .double).obj yz).id) :=
      joint_sq (hf .hi xyz) (split _ s₃) (fun i => (D i).pads.split _ s₃)
        fun i => ⟨comm i _ s₃⟩
    apply (joint_tensIso (Y.split s₄) hm).ext
    intro i
    have sq (e : Edge) {x y z} (s : Q.VSplit e x y z) :
        Sq (split e s).hom ((D i).pads.split e s).hom ((f i e.dst).app z)
           ((f i e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id) := ⟨comm i e s⟩
    have left := ((sq _ s₂).vert ((sq _ s₁).tens (Sq.hid ((Y.layer .single).obj z).id))).vert
      (assoc_sq ((f i .lo).app x) ((Y.layer .single).obj y).id ((Y.layer .single).obj z).id)
    have right := (sq _ s₃).vert
      ((Sq.vid ((f i .lo).app x)).tens (Sq.hid (Y.split s₄).hom))
    rw [id_tens_id] at left
    rw [(D i).pads.assoc s₁ s₂ s₃ s₄] at left
    exact left.w.symm.trans right.w

/-- Inherit padding identities via a pointwise jointly epic family. -/
def ofJointEpi (D : ι → Family Q Y) (f : ∀ i t, (D i).tier t ⟶ᵣ d t)
    (hf : ∀ t x, JointEpi (fun i => (f i t).app x))
    (comm : ∀ i (e : Edge) {x y z} (s : Q.VSplit e x y z),
      (split e s).hom ∘ₒ (f i e.dst).app z =
        (f i e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id ∘ₒ ((D i).pads.split e s).hom) :
    Pads Q Y d where
  split := split
  naturality e {_ _ z _ _ _ _ _ _} s s' h ha hb hc := by
    apply (hf e.dst z).ext
    intro i
    rw [Hom.assoc, Hom.assoc, ← (f i _).naturality,
      ← Hom.assoc, comm i e s', comm i e s, Hom.assoc,
      (D i).pads.naturality e s s' h ha hb hc,
      Hom.tens_comp_tens_assoc, Hom.tens_comp_tens_assoc, (f i _).naturality]
    rfl
  assoc {x y z _ yz xyz} s₁ s₂ s₃ s₄ := by
    apply (hf .hi xyz).ext
    intro i
    have sq (e : Edge) {x y z} (s : Q.VSplit e x y z) :
        Sq ((D i).pads.split e s).hom (split e s).hom ((f i e.dst).app z)
           ((f i e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id) := ⟨comm i e s⟩
    have left := ((sq _ s₂).vert ((sq _ s₁).tens (Sq.hid ((Y.layer .single).obj z).id))).vert
      (assoc_sq ((f i .lo).app x) ((Y.layer .single).obj y).id ((Y.layer .single).obj z).id)
    have right := (sq _ s₃).vert
      ((Sq.vid ((f i .lo).app x)).tens (Sq.hid (Y.split s₄).hom))
    rw [id_tens_id] at left
    rw [(D i).pads.assoc s₁ s₂ s₃ s₄] at left
    exact left.w.trans right.w.symm

end Pads

namespace Family.Hom

variable {D E : Family Q Y} {A : ι → Family Q Y}

/-- Verify compatibility of a map of diagrams with padding, by
postcomposing with a jointly monic family. -/
def ofJointMono (f : ∀ t, D.tier t ⟶ᵣ E.tier t)
    (g : ∀ i, E.Hom (A i))
    (hg : ∀ t x, JointMono (fun i => ((g i).tier t).app x))
    (h : ∀ i, ∃ u : D.Hom (A i), ∀ t, ((g i).tier t).comp (f t) = u.tier t) :
    D.Hom E where
  tier := f
  comm e {x y z} s := by
    have hm : JointMono (fun i => ((g i).tier e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id) :=
      joint_sq (hg _ z) (E.pads.split e s) (fun i => (A i).pads.split e s)
        fun i => ⟨(g i).comm e s⟩
    apply hm.ext
    intro i
    obtain ⟨u, hu⟩ := h i
    have hx := congrArg (·.app x) (hu e.src)
    have hz := congrArg (·.app z) (hu e.dst)
    rw [Rep.Hom.comp_app] at hx hz
    rw [← Obj.Hom.assoc, ← (g i).comm e s, Obj.Hom.assoc, hz, u.comm e s,
      Obj.Hom.tens_comp_tens_assoc, hx]
    rfl

/-- Verify compatibility by precomposing with a jointly epic family. -/
def ofJointEpi (f : ∀ t, D.tier t ⟶ᵣ E.tier t)
    (g : ∀ i, (A i).Hom D)
    (hg : ∀ t x, JointEpi (fun i => ((g i).tier t).app x))
    (h : ∀ i, ∃ u : (A i).Hom E, ∀ t, (f t).comp ((g i).tier t) = u.tier t) :
    D.Hom E where
  tier := f
  comm e {x y z} s := by
    apply (hg e.dst z).ext
    intro i
    obtain ⟨u, hu⟩ := h i
    have hx := congrArg (·.app x) (hu e.src)
    have hz := congrArg (·.app z) (hu e.dst)
    rw [Rep.Hom.comp_app] at hx hz
    rw [Obj.Hom.assoc, Obj.Hom.assoc, hz, u.comm e s,
      (g i).comm e s, Obj.Hom.tens_comp_tens_assoc, hx]
    rfl

end Family.Hom
end OAI.NumberTheory.BSD.C05
