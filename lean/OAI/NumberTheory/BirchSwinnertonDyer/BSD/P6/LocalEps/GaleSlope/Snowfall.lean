module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinMove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Words of twists of Artin representations

And a lemma on extending functionals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


/-- Artin representation word. -/
structure Snowfall (p : Nat.Primes) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  V : ι → CRep ℚ_[p] (Gp p)
  [fd (i : ι) : Module.Finite ℚ_[p] (V i)]
  [mt (i : ι) : IsModuleTopology ℚ_[p] (V i)]
  near (i : ι) : ∀ᶠ g in 𝓝 1, (V i).ρ g = 1

namespace Snowfall
attribute [instance] fin dec fd mt

variable (A B : Snowfall p)

def word : Word (base p) where
  ι := A.ι
  V i := (A.V i).tateTwist p 1
  b i :=
    { ι := Fin (finrank ℚ_[p] (A.V i))
      b := finBasis ℚ_[p] (A.V i) }
  c _ := 1

def char (g : Gp p) : ℚ_[p] :=
  ∑ i, LinearMap.trace _ _ ((A.V i).ρ g)


private def rho : Representation ℚ_[p] (Gp p) A.word.Carrier :=
  show Representation _ _ (∀ i, A.V i) from .pi (fun i => (A.V i).ρ)

private lemma rho_char (g : Gp p) :
    LinearMap.trace _ _ (A.rho g) = A.char g :=
  Representation.character_pi (fun i => (A.V i).ρ) g

private lemma rho_near : ∀ᶠ g in 𝓝 1, A.rho g = 1 := by
  filter_upwards [eventually_all.mpr A.near] with g hg
  apply LinearMap.ext
  intro x
  funext i
  change (A.V i).ρ g (x i) = x i
  rw [hg]; rfl

private lemma action_word (g : Gp p) (x : A.word.Carrier) :
    A.word.action g x = tateChar ℚ_[p] p ℚ_[p] 1 g • A.rho g x := rfl

lemma join_of_char
    (hc : ∀ k : ℕ, ∀ t : localInertia ℚ_[p],
      A.char (localFrob ℚ_[p]^k * t) = B.char (localFrob ℚ_[p]^k * t)) :
    Nonempty (JoinMat A.word B.word) := by
  let H := A.rho.ker ⊓ B.rho.ker
  have : H.Normal := by unfold H; infer_instance
  have ho : IsOpen (H : Set (Gp p)) :=
    H.isOpen_of_mem_nhds (A.rho_near.and B.rho_near)
  let α : Representation ℚ_[p] (Gp p ⧸ H) A.word.Carrier :=
    QuotientGroup.lift H A.rho inf_le_left
  let β : Representation ℚ_[p] (Gp p ⧸ H) B.word.Carrier :=
    QuotientGroup.lift H B.rho inf_le_right
  have := H.quotient_finite_of_isOpen ho
  have he : β.character = α.character := by
    funext q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H q
    have hn : ∀ᶠ h in 𝓝 g, g⁻¹*h ∈ H :=
      (ho.preimage (continuous_const.mul continuous_id')).mem_nhds
        (show g⁻¹*g ∈ H by rw [inv_mul_cancel]; exact H.one_mem)
    obtain ⟨⟨k,t⟩,hh⟩ := (dense_localFrob_inertia ℚ_[p]).mem_nhds hn
    have e : QuotientGroup.mk' H g = QuotientGroup.mk' H (localFrob ℚ_[p]^k * t) := by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr hh
    rw [e]
    exact ((A.rho_char _).trans ((hc k t).trans (B.rho_char _).symm)).symm
  obtain ⟨e⟩ := Representation.equiv_of_character_eq he
  refine Word.join_equiv _ _ e.toLinearEquiv (fun g x => ?_) (fun _ _ h => (h rfl).elim)
  rw [action_word, action_word, map_smul]
  exact congrArg (_ • ·) (e.comm (QuotientGroup.mk' H g) x)


end Snowfall

lemma finite_range_of_near {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {M : Type*} [Monoid M] (ρ : G →* M)
    (h : ∀ᶠ g in 𝓝 1, ρ g = 1) : (Set.range ρ).Finite := by
  have := ρ.ker.quotient_finite_of_isOpen (ρ.ker.isOpen_of_mem_nhds h)
  exact (Set.finite_range (QuotientGroup.lift _ ρ le_rfl)).subset
    (by rintro _ ⟨g,rfl⟩; exact ⟨g,rfl⟩)

section extend
variable {A E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend a rule on an indexed family respecting finite sums, to a
rational linear functional on the ambient group. -/
lemma extend (f : A → E) (r : A → ℝ)
    (h : ∀ {I J : Type} [Fintype I] [Fintype J] (x : I → A) (y : J → A),
      ∑ i, f (x i) = ∑ j, f (y j) → ∑ i, r (x i) = ∑ j, r (y j)) :
    ∃ L : E →ₗ[ℚ] ℝ, ∀ a, L (f a) = r a := by
  let pair a := (f a, r a)
  let P (u : E × ℝ) := ∃ (I : Type) (_ : Fintype I) (x : I → A), u = ∑ i, pair (x i)
  have h0 : P 0 := ⟨Empty, inferInstance, Empty.elim, by simp⟩
  have hadd {u v} : P u → P v → P (u+v) := by
    rintro ⟨I,_,x,rfl⟩ ⟨J,_,y,rfl⟩
    exact ⟨I ⊕ J, inferInstance, Sum.elim x y, by simp⟩
  let T : AddSubgroup (E × ℝ) :=
    { carrier := {w | ∃ u v, P u ∧ P v ∧ w = u - v}
      zero_mem' := ⟨0,0,h0,h0,(sub_self _).symm⟩
      neg_mem' := by rintro _ ⟨u,v,hu,hv,rfl⟩; exact ⟨v,u,hv,hu,neg_sub ..⟩
      add_mem' := by
        rintro _ _ ⟨u,v,hu,hv,rfl⟩ ⟨s,t,hs,ht,rfl⟩
        exact ⟨_,_,hadd hu hs,hadd hv ht, by abel⟩ }
  let F := (AddMonoidHom.fst E ℝ).comp T.subtype
  let G := (AddMonoidHom.snd E ℝ).comp T.subtype
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rcases w with ⟨_, u,v, ⟨I,_,x,rfl⟩, ⟨J,_,y,rfl⟩, rfl⟩
    apply Subtype.ext
    apply Prod.ext hw
    change (∑ i, pair (x i) - ∑ j, pair (y j)).1 = 0 at hw
    change (∑ i, pair (x i) - ∑ j, pair (y j)).2 = 0
    simp [pair, sub_eq_zero, Prod.fst_sum, Prod.snd_sum] at hw ⊢
    exact h _ _ hw
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom F hi G
  refine ⟨L.toRatLinearMap, fun a => ?_⟩
  have hp : P (pair a) := ⟨Unit, inferInstance, fun _ => a, by simp⟩
  exact DFunLike.congr_fun hL ⟨pair a, pair a, 0, hp, h0, (sub_zero _).symm⟩

end extend

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
