module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Account
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Axes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Often
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Compare

/-!
# Assembly over all twists
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law

variable (J : AV ℚ)
variable {F : Type} [Field F] [NumberField F]
variable (T : Twists J.spec F)

private lemma together : Together J.spec F T := by
  rintro q ⟨i⟩ χ
  exact ⟨GS.specIso (GS.mapIsoOver (model J (T χ)).φ i)⟩

private lemma both (χ : Chars F ℚ) (p q : Nat.Primes) (h : q ∈ arena J.spec F p) :
    q ∈ eligible (T χ).B p := by
  obtain ⟨⟨⟨X,m,s,r,av,η,hη⟩,d⟩,⟨i⟩,-⟩ := h
  let e := (GS.mapIsoOver (model J (T χ)).φ i).symm
  exact ⟨⟨X,m,s,r,av,η ≫ e.hom.spec,fun f => (GS.isoPt e f).bijective.comp (hη f)⟩,d⟩

private lemma dim (χ : Chars F ℚ) : (model J (T χ)).B.dim = J.dim := by
  rw [← J.dim_bc (algebraMap ℚ F), ← (model J (T χ)).B.dim_bc (algebraMap ℚ F)]
  exact GS.dim_iso (model J (T χ)).φ

private lemma multiplier {ι : Type} [Finite ι] [Nonempty ι] (A : ι → AV ℚ) (p : Nat.Primes)
    (h : ∀ j, ∃ P : Biext (A j).toGS (A j).toGS, Ground P p) :
    ∃ m : ℤ, 0 < m ∧ Even m ∧ (m : ZMod p.val) = 1 ∧ ∀ j, (A j).spec.KillsComponents m := by
  let := Fintype.ofFinite ι
  choose u hu using show ∀ j, ∃ m : ℤ,
      Even m ∧ (A j).spec.KillsComponents m ∧ (m : ZMod p.val) = 1 from
    fun j => (h j).choose_spec.multiplier
  let a := ∏ j, u j
  have ha : (a : ZMod p.val) = 1 := by
    simp [a,fun j => (hu j).2.2]
  have d (j) : u j ∣ a^2 := dvd_pow (Finset.dvd_prod_of_mem u (Finset.mem_univ j)) two_ne_zero
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨a^2,sq_pos_of_ne_zero (?_), even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp (hu j).1).trans (d j)),by simp [ha],fun k => ?_⟩
  · intro e; simp [e] at ha
  · rw [AV.spec_killsComponents_iff]
    exact (((A k).spec_killsComponents_iff _).mp (hu k).2.1).of_dvd (d k)

lemma assemble {e P} (h : Results J.spec e P) (ex : Exact J.spec)
    (lay : InTower F)
    (rich : ∀ᶠ p in cofinite, Nonempty (Rich J (GalAbs.lift ℚ F) p)) :
    Together J.spec F T ∧ ∀ᶠ p in cofinite, ∃ I, Pattern J.spec F p T I := by
  refine ⟨together J T,?_⟩
  have := (h.story.galois lay).1
  let A (j) := (model J (T j)).B
  choose s ws using show ∀ j, ∃ s : GramPol (A j), Stripe s.P.spec by
    intro j
    obtain ⟨W,w,-⟩ := (h.layer lay).stripe (T j)
    obtain ⟨s,rfl⟩ := gram (A := A j) w
    exact ⟨s,w⟩
  choose y gen using fun j => (ws j).generator
  have cut : ∀ᶠ p in cofinite, ∀ j,
      Holds (A j) p ∧ (Scalar (A j) p → Site (A j) p) := by
    refine eventually_all.mpr fun j => ?_
    have t (v) : (A j).tamagawa v = 1 :=
      ((A j).spec_tamagawa v).symm.trans ((ws j).tamagawa _)
    filter_upwards [holds _ t,often_odd,(A j).eventually_componentUnit,
      often_clean (A j)] with p tam odd unit clean
    exact ⟨tam,fun c => ⟨odd,c,unit,clean⟩⟩
  have gt : ∀ᶠ p : Nat.Primes in cofinite, Nat.card Gal(F/ℚ) < p.val :=
    mem_of_superset ((Set.finite_Iic (Nat.card Gal(F/ℚ))).preimage
      Subtype.val_injective.injOn).compl_mem_cofinite
      (fun (p : Nat.Primes) hp => (lt_of_not_ge hp : Nat.card Gal(F/ℚ) < p.val))
  filter_upwards [gt,cut,often_odd,rich] with p lt c odd hR
  obtain ⟨r⟩ := hR
  obtain ⟨b,hb⟩ := axes J T y gen (h.layer lay).toRegular (h.points lay).1 p lt
  have run := stage J A y (fun j => (model J (T j)).φ) odd r b hb
  have big (j) : Nonempty (Big (A j) p) :=
    r.twist (model J (T j)).φ (s j).dual (gram_symm (s j))
  have hp (j) := (c j).2 ((big j).some.scalar odd)
  have d (j) : (A j).dim = 2 := (dim J T j).trans ((lieBasis_iff ..).mp h.dim)
  let I j := income (A j).spec p
  have exact_t (j) : Exact (T j).B := by
    rw [BSDSpec.P8.VII.Exact,(h.layer lay).twist_period (T j)]
    exact ((h.layer lay).transfer ex T).2 j
  have data (q) (hq : q ∈ arena J.spec F p) (j) :=
    receives (A j) (s j) (ws j) (d j) (hp j) (c j).1 (both J T j p q hq)
      J.spec j (exact_t j) ((h.layer lay).twist_period (T j))
  have test (q) (hq : q ∈ arena J.spec F p) (j) :=
    And.intro (both J T j p q hq) (data q hq j).1
  refine ⟨I, fun j => (fullImage_spec (A j) _).mpr (big j),
    fun j q hq => (data q hq j).2, multiplier A p (fun j => ?_),
    fun j => (hp j).readout J.spec F (I j) (fun q hq => test q hq j), ?_⟩
  · obtain ⟨P,-,g⟩ := (hp j).negative (s j)
    exact ⟨P,g⟩
  · exact run (fun j => ((hp j).contest (s j) (by rw [d]; decide) (ws j).rank
      (gen j)).some) _ test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
