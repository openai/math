module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree

/-!
# Harvesting tests

Yearwise bank match and finite ports recover the harvest as an
intersection, hence passage. Also supple and rich.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

variable {c : County g K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

lemma assay_check (v : Visit g K) (X) (d : Index g K) (e : v.d = d.1)
    {y} {T : Terrain (t.scope d) y} (h : g.BankMatches _ v X T) :
    t.assay v X = t.check d T := by
  have e₁ : t.check d T = t.check d (g.bankVisit _ v X) := by
    unfold Config.BankMatches at h
    have eq := congrArg (fun j : Sigma (Terrain (t.scope d)) => t.check d j.2) h
    exact eq
  rw [e₁]
  rcases d with ⟨d,hd⟩
  change v.d = d at e
  subst d
  funext w n m
  exact propext ⟨fun h => h hd, fun h _ => h⟩

/-- The persistent terrains at the ports recover the banks yearwise. -/
structure Matches (U : UFrame I) (c : County g K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) : Prop where
  good (w : c.Port) : w.d.p ∉ g.S₀
  same (w : c.Port) : ∀ᶠ i in U.f,
    g.BankMatches (t.scope ⟨w.d,good w⟩) (w.stop i) (x.colors i) (w.terrains _ x i)

variable {t}

lemma Matches.assay (h : t.Matches U c x) (w) :
    (fun i => t.assay (w.stop i) (x.colors i)) =ᶠ[U.f] t.port x w (h.good w) :=
  (h.same w).mono fun _ => t.assay_check _ _ _ (w.d_stop _)

lemma Matches.purse (h : t.Matches U c x) : ∀ᶠ i in U.f, ∀ a n m,
    t.purse c x i a n m ↔ ∀ w, t.port x w (h.good w) i a n m := by
  have e : ∀ᶠ i in U.f, ∀ w, t.assay (w.stop i) (x.colors i) = t.port x w (h.good w) i :=
    eventually_all.mpr h.assay
  filter_upwards [e] with i hi a n m
  simp only [← hi]
  constructor
  · exact fun k w => k _ (w.mem_stop i)
  · intro k v hv
    obtain ⟨w,rfl⟩ := County.Port.exists_stop hv
    exact k w

lemma Matches.pass (h : t.Matches U c x) {A z m} :
    Pass (t.purse c x) U A z m ↔ ∀ w, Pass (t.port x w (h.good w)) U A z m := by
  constructor
  · intro p w n
    filter_upwards [p n, h.purse] with i pi hi using (hi ..).mp pi w
  · intro p n
    refine (h.purse.and ?_).mono fun i hi => (hi.1 ..).mpr hi.2
    exact eventually_all.mpr fun w => p w n

theorem Matches.pass_iff_wins (h : t.Matches U c x) {A z m} :
    Pass (t.purse c x) U A z m ↔ t.Wins U c x A z m :=
  h.pass.trans ⟨fun p w _ => p w, fun p w => p w _⟩

theorem Matches.ripe_ports (h : t.Matches U c x) (hf : t.Fertile U c x)
    (hs : ∀ w, Supple (t.port x w (h.good w)) U x.shape) :
    Ripe (t.purse c x) U x.shape where
  rich A z r := (hf A z r).imp fun _ => h.pass_iff_wins.mpr
  supple := Supple.of_forall hs (fun _ _ _ _ => h.pass)

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
