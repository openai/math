module

public import OAI.NumberTheory.Langlands.PNT.IdealTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Query
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-!
# On a digit, independent of complement choice
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open Langlands
open Langlands.EN Langlands.Lab SensorSample _root_.NumberField

variable {G : Geo finiteKit} {A B : Letter}

lemma On.all [Control G] {x : State G A} {α : Type} {r : A → α}
    (h : On x r) (p : Piece A B) (hp : ∀ a b, p a = p b ↔ r a = r b) :
    ∃ y, LowAll y 0 ∧ push p.coord x = y ⊗ₑ 0 := by
  obtain ⟨C,q,u,hq,l,e⟩ := h
  choose g gi using q.surjective
  have key (a b : A) : p a = p b ↔ q a = q b := (hp ..).trans (hq ..).symm
  have good (a : A) := (key (g (q a)) a).mpr (gi _)
  have bij : Function.Bijective (p ∘ g) :=
    ⟨fun a b h => by simpa [gi] using (key _ _).mp h,
     fun b => by obtain ⟨a,rfl⟩ := p.surjective b; exact ⟨q a,good a⟩⟩
  let f : Gate C B := ⟨.ofBijective _ bij,trivial⟩
  refine ⟨push f u,l.push f,?_⟩
  apply push_injective (f.symm.prod (.refl _))
  rw [push_prod, push_symm_push, push_refl, ← push_trans,
    ← push_symm_push q.coord x, e, ← push_trans, ← anchor_zero, ← anchor_zero G p.rest]
  apply l.control
  intro z
  change f.symm (p (q.coord.symm z)) = _
  rw [← good (q.coord.symm z), q.apply_symm]
  exact f.toEquiv.left_inv _

variable {F : GField} {y : A → 𝓞 F} {I : Band} {w : FinPlace F} {b : ℕ}

lemma Query.Laws.early_each {W : WorldF F} [Standard W] {Q : Query W}
    (h : Q.Laws) (d : Witness w y I b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ Set.Ioc 0 δ,
      ∀ {C : Letter} (p : Piece A C),
        (∀ i j, p i = p j ↔ residue w b y i = residue w b y j) →
        ∃ z, LowAll z 0 ∧ push p.coord (W.sun w (dilate T (Q.q y I))) = z ⊗ₑ 0 := by
  obtain ⟨δ,a,e⟩ := h.early d
  exact ⟨δ,a,fun T t _ => (e T t).all⟩

open _root_.Filter

/-- Every observable is witnessed for a band of length zero. -/
lemma lit_zero [PNT.IdealTheorem] (y : A → 𝓞 F) (e : I.len = 0) : Lit y I := by
  have := PNT.IdealTheorem.neBot F
  obtain ⟨v,p,r⟩ := (eventually_degreeOne.and (FinPlace.eventually_absRamIdx F).degreeOne).exists
  refine ⟨v, 0, FinPlace.split_iff.mpr ⟨p,r⟩, e.ge, by simp [e], ?_⟩
  apply Equip.of_card_preimage
  intro z z'
  have h : z = z' := by
    have hs : Subsingleton (𝓞 F ⧸ (v.asIdeal ^ 0)) := by simp
    exact Subsingleton.elim ..
  rw [h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
