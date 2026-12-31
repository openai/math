module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.Chime.AddTone
public import OAI.NumberTheory.Langlands.ALab.Flag
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Pulling along additive projections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Lab EN

variable {A B : ALab finiteKit} {G : Geo finiteKit}

/-- Additive bundling helper, no zero preservation needed. -/
@[instance_reducible] def combine {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    (f : α → β) (h : ∀ a b, f (a+b)=f a+f b) : α →+ β where
  toFun := f
  map_zero' := by simpa using (h 0 0).symm
  map_add' := h

theorem exists_quotient_flag (f : A →+ B) (hf : Function.Surjective f) :
    ∃ (K : ALab finiteKit) (p : ALab.Flag K A B), f = p.p.addHom := by
  choose s hs using hf
  exact ⟨.ofFinite f.ker, {
    i := ⟨_, trivial⟩
    p := ⟨f, trivial⟩
    σ := ⟨s, trivial⟩
    injective := show Function.Injective f.ker.subtype from Subtype.val_injective
    exact' x := ⟨fun h => ⟨⟨x,h⟩, rfl⟩, by rintro ⟨a,rfl⟩; exact a.2⟩
    sec := hs
  }, rfl⟩

theorem exists_kernel_flag (f : A →+ B) (hf : Function.Injective f) :
    ∃ (Q : ALab finiteKit) (p : ALab.Flag A B Q), f = p.i.addHom := by
  let := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective f.range)
  exact ⟨.ofFinite (B ⧸ f.range), {
    i := ⟨f,trivial⟩
    p := ⟨QuotientAddGroup.mk' f.range, trivial⟩
    σ := ⟨Quotient.out, trivial⟩
    injective := hf
    exact' x := QuotientAddGroup.eq_zero_iff x
    sec := Quotient.out_eq
  }, rfl⟩

section
variable {Y Z W : Lab finiteKit} {t : Tone Y}

/-- Norm-preserving passive extension. -/
theorem product_measure (G : Geo finiteKit) (ht : t.Good) (Z : Lab finiteKit) :
    (t.product (0 : Tone Z)).Good ∧
    dist ((t.product (0 : Tone Z)).state G) 0 = dist (t.state G) 0 := by
  refine ⟨ht.product Tone.good_zero, ?_⟩
  rw [Tone.state_product _ ht Tone.good_zero, Tone.state_zero]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_tens_zero_sq, dist_self]
  ring

theorem cross_measure (G : Geo finiteKit) (ht : t.Good) (e : Gate W (Y.prod Z)) :
    (Tone.pull e (t.product 0)).Good ∧
    dist ((Tone.pull e (t.product 0)).state G) 0 = dist (t.state G) 0 := by
  have h := product_measure G ht Z
  exact ⟨h.1.pull _, by rw [Tone.state_pull _ _ h.1,dist_push_zero,h.2]⟩

theorem product_eq_proj (ht : t.Good) (hn : 0 ≤ t) :
    t.product (0 : Tone Z) = Tone.pull (A := Y.prod Z) (fun x => x.1) t := by
  funext x y
  by_cases h : x.1 = y.1
  · simp [Tone.product, Tone.pull, h, ht.self]
  · simp [Tone.product, Tone.pull, h, show 0 ≤ t _ _ from hn x.1 y.1]
end

theorem pull_measure (G : Geo finiteKit) (f : A →+ B) (hf : Function.Surjective f)
    {t : Tone B.lab} (ht : t.Good) (hn : 0 ≤ t) :
    (Tone.pull (A := A.lab) f t).Good ∧
    dist ((Tone.pull (A := A.lab) f t).state G) 0 = dist (t.state G) 0 := by
  obtain ⟨K,p,rfl⟩ := exists_quotient_flag f hf
  have : Tone.pull (A := A.lab) p.p.addHom t = Tone.pull p.coord (t.product 0) := by
    rw [product_eq_proj ht hn]
    funext x y
    simp only [Tone.pull, ALab.Flag.coord_fst]
    rfl
  rw [this]
  exact cross_measure _ ht _

/-- Strength and positivity predicate. -/
structure Piping (G : Geo finiteKit) (A : ALab finiteKit) (t : Tone A.lab) (M : ℝ) :
    Prop extends Tone.Chime A t where
  norm : dist (t.state G) 0 ^ 2 = M

theorem Piping.single (G : Geo finiteKit) {s : ℝ} (hs : 0 ≤ s) (f : A →+ B)
    (hf : Function.Surjective f) :
    Piping G A (Tone.single f s) (s^2 * G.rate B.lab) where
  toChime := .single f hs
  norm := by
    have h := Tone.Chime.full (Y := B) hs
    change dist ((Tone.pull (A := A.lab) f (Tone.full B.lab s)).state G) _ ^ _ = _
    rw [(pull_measure G f hf h.good h.nonneg).2, Tone.state_full, dist_anchor_zero_sq]

end OAI.NumberTheory.Langlands.BlochKato.SR
