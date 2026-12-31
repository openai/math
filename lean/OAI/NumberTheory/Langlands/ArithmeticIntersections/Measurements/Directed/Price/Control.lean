module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Price-free controlled isomorphisms

Auxiliary task of structural isomorphisms, costing ≤0 both ways. Each
label of the main task locally selects a corresponding auxiliary label.
These gadgets permute/change wires, possibly controlled by a tag.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

namespace Price

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
variable {A B : Ports C} {L K : Type}
  {F : Format (H × ℝ) L} {s : L → ℝ}
  {f : L → Mor A.obj B.obj}
variable {X Y : Ports C}

omit [Zero H] in
/-- Controlled by label in `F`. -/
def Free (p : Price C H) (good : C → Prop) (F : Format (H × ℝ) L)
    (A B : Ports C) (e : L → IsoA A.obj B.obj) : Prop :=
  ∃ (I : Type) (_ : Finite I) (G : Format (H × ℝ) I)
    (d : I → IsoA A.obj B.obj) (a : L → I),
    Allowed good A B G 0 (fun i => (d i).hom) ∧
    Allowed good B A G 0 (fun i => (d i).inv) ∧
    p.val A B G 0 (fun i => (d i).hom) ≤ 0 ∧
    p.val B A G 0 (fun i => (d i).inv) ≤ 0 ∧
    (∀ x i j, F.eqAt x i j → G.eqAt x (a i) (a j)) ∧
    ∀ i, d (a i) = e i

omit [Zero H] in
lemma Free.symm {e} (u : p.Free good F A B e) :
    p.Free good F B A (fun i => (e i).symm) := by
  obtain ⟨I, hI, G, d, a, hu, hv, h₁, h₂, loc, hd⟩ := u
  exact ⟨I, hI, G, fun i => (d i).symm, a, hv, hu, h₂, h₁, loc,
    fun i => congrArg _ (hd i)⟩

namespace BaseRules

variable (hp : p.BaseRules good)
include hp

lemma free_tensor {e e'}
    (u : p.Free good F A B e) (v : p.Free good F X Y e') :
    p.Free good F (A ⊗ₚ X) (B ⊗ₚ Y) (fun i => e i ⊗ᵢₐ e' i) := by
  obtain ⟨I, hI, G, d, a, hu, hv, h₁, h₂, loc, hd⟩ := u
  obtain ⟨J, hJ, G', d', a', hu', hv', h₁', h₂', loc', hd'⟩ := v
  have aux : (fun _ : I × J => (0:ℝ) + 0) = 0 := funext fun _ => zero_add _
  refine ⟨I × J, inferInstance, G.prod G', fun i => d i.1 ⊗ᵢₐ d' i.2,
    fun i => (a i, a' i), (hu.tensor hu').forget, (hv.tensor hv').forget, ?_, ?_,
    fun x i j h => ⟨loc x i j h, loc' x i j h⟩,
    fun i => congrArg₂ _ (hd i) (hd' i)⟩
  · rw [← aux]
    exact (hp.tensor hu hu').trans_le (add_nonpos h₁ h₁')
  · rw [← aux]
    exact (hp.tensor hv hv').trans_le (add_nonpos h₂ h₂')

lemma free_pre {e c} (u : p.Free good F A B e) (r : Rewire X A c) :
    p.Free good F X B (fun i => c.trans (e i)) := by
  obtain ⟨I, hI, G, d, a, hu, hv, h₁, h₂, loc, hd⟩ := u
  refine ⟨I, hI, G, fun i => c.trans (d i), a, ?_, ?_, ?_, ?_, loc,
    fun i => congrArg _ (hd i)⟩
  · simpa using hu.rewire r (.refl _)
  · simpa using hv.rewire (.refl _) r.symm
  · simpa using (hp.rewire hu r (.refl _)).trans_le h₁
  · simpa using (hp.rewire hv (.refl _) r.symm).trans_le h₂

lemma free_control {t c} [Finite K]
    (a : A.Good good) (b : B.Good good) (ha : A.At t c) (hb : B.At t c)
    (tag : L → K) (read : ∀ i j, F.eqAt (0,t) i j → tag i = tag j)
    (d : K → IsoA A.obj B.obj) (hd : ∀ k, StructuralIso (d k)) :
    p.Free good F A B (fun i => d (tag i)) := by
  refine ⟨K, inferInstance, .single (0,t), d, tag,
    ⟨a, b, .const _, fun _ => .instant ha hb _⟩,
    ⟨b, a, .const _, fun _ => .instant hb ha _⟩,
    hp.structural _ a b ha hb hd,
    hp.structural (fun i => (d i).symm) b a hb ha (fun i => (hd i).symm), ?_, fun _ => rfl⟩
  simp only [Format.single_eqAt]
  rintro _ i j h rfl
  exact read i j h

lemma free {e} (u : Fuses A B e)
    (a : A.Good good) (b : B.Good good) :
    p.Free good F A B (fun _ => e) := by
  induction u with
  | instant ha hb he =>
    exact hp.free_control a b ha hb (fun _ => ()) (fun _ _ _ => rfl) _ (fun _ => he)
  | symm _ ih => exact (ih b a).symm
  | tensor _ _ ih jh => exact hp.free_tensor (ih a.left b.left) (jh a.right b.right)
  | pre _ r ih => exact hp.free_pre (ih ((r.good_iff _).mp a) b) r

lemma transport_le [Finite L] (a : Allowed good A B F s f)
    {e e'} (u : p.Free good F X A e) (v : p.Free good F B Y e') :
    Allowed good X Y F s (fun i => (e i).hom ≫ₐ f i ≫ₐ (e' i).hom) ∧
    p.val X Y F s (fun i => (e i).hom ≫ₐ f i ≫ₐ (e' i).hom) ≤ p.val A B F s f := by
  obtain ⟨I, hI, G, d, k, hu, _, h₁, _, loc, hd⟩ := u
  obtain ⟨J, hJ, G', d', k', hu', _, h₁', _, loc', hd'⟩ := v
  have h := hu.seq (a.seq hu')
  let join i := (k i, i, k' i)
  simp only [← hd, ← hd']
  refine ⟨⟨h.source, h.target, a.scores, fun i => h.runs (join i)⟩,
    (hp.select h a.scores join ?_ ?_ (fun _ _ _ hij => hij.2.1) ?_).trans ?_⟩
  · exact fun _ _ he => congrArg (fun x => x.2.1) he
  · rintro ⟨m,i,n⟩ _ hn
    by_contra! hc
    refine hn ⟨i, Prod.ext (G.sep fun x => ?_) (Prod.ext rfl (G'.sep fun x => ?_))⟩
    · obtain ⟨j, hm, hij, _⟩ := hc x
      exact G.eqAt_trans (loc _ _ _ hij) (G.eqAt_symm hm)
    · obtain ⟨j, _, hij, hn⟩ := hc x
      exact G'.eqAt_trans (loc' _ _ _ hij) (G'.eqAt_symm hn)
  · intro i
    simp [join]
  · refine (hp.seq hu (a.seq hu')).trans ?_
    simpa using add_le_add h₁ ((hp.seq a hu').trans (add_le_add le_rfl h₁'))

theorem transport [Finite L] (a : Allowed good A B F s f)
    {e e'} (u : p.Free good F X A e) (v : p.Free good F B Y e') :
    p.val X Y F s (fun i => (e i).hom ≫ₐ f i ≫ₐ (e' i).hom) = p.val A B F s f := by
  obtain ⟨h, le⟩ := hp.transport_le a u v
  apply le.antisymm
  simpa using (hp.transport_le h u.symm v.symm).2

theorem via [Finite L] (a : Allowed good A B F s f)
    (x : X.Good good) (y : Y.Good good)
    {e e'} (u : Fuses X A e) (v : Fuses B Y e') :
    p.val X Y F s (fun i => e.hom ≫ₐ f i ≫ₐ e'.hom) = p.val A B F s f :=
  hp.transport a (hp.free u x a.source) (hp.free v a.target y)

end BaseRules
end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
