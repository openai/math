module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Seller
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mild

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
Ordinary saturation across any pair of donors via county clearance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree

open LatticeModifications LatticeModifications.Filigree Supply KH Orchard _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {t : Tree g K B W}

/-- Station terrain (matches `Consulate.shop` on the swatch). -/
abbrev canopy {p} (l : g.setup.Scope p) (a : g.setup.QuakeShape) (X : Col → g.clock.Color) :
    Terrain l (fun _ => a) :=
  ⟨X, fun _ => false, ⟨fun _ _ => FieldSetup.Coil.beta p⟩⟩

section
omit [GenericKit] [VelocityKit] [Serre.Available]

lemma Iris.range {p} {x} (h : Iris (g := g) p x) :
    g.d.Range g.clock (Real.log p.val) x :=
  ⟨h.regular, fun i => by
    apply (h.shutter i).trans_lt
    unfold FieldSetup.shutter Digit.logP
    linarith⟩

lemma canopy_legal {p} {l : g.setup.Scope p} {a} (fit : a = g.slot l)
    {X} (h : ∀ c, Iris (g := g) p (X c)) (f) :
    Terrain.Legal f (canopy l a X) := by
  subst a
  refine ⟨?_,?_,?_⟩
  · exact fun _ _ => g.slot_legal ..
  · intro _ _ _
    refine ⟨_,?_,rfl⟩
    rw [Tilt.norm_pFlat]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  · intro c _
    exact ⟨(h c).regular.strict, (h c).range.spread⟩

lemma canopy_fits
    {p} {l : g.setup.Scope p} {a} (fit : a = g.slot l)
    {X} (h : ∀ c, Iris (g := g) p (X c)) (f) :
    Terrain.Fits f (canopy l a X) := by
  subst a
  exact ⟨canopy_legal rfl h f, fun _ _ => Or.inl (g.slot_ordinary l),
    fun _ _ => Or.inl (g.slot_ordinary l)⟩

lemma lag_canopy {p} (l : g.setup.Scope p) (X : Col → g.clock.Color) :
    g.plainLag l 0 X = canopy l (g.slot l) X := by
  unfold Config.plainLag
  rw [tags_zero]
  rfl


abbrev landing (i : Index g K) : Visit g K := .high i.val 0

private lemma twoVisits {i j : Index g K} (apart : i.val.p = j.val.p → i = j) :
    ∃ l : List (Index g K), (∀ k, k ∈ l ↔ k = i ∨ k = j) ∧ l.length ≤ 2 ∧
      l.Pairwise (fun a b => a.val.p ≠ b.val.p) := by
  by_cases h : i.val.p = j.val.p
  · have := apart h; subst j
    exact ⟨[i], by simp⟩
  · exact ⟨[i,j], by simp [h]⟩

lemma clearing [HasDonors g K] {i j : Index g K} (apart : i.val.p = j.val.p → i = j) :
    ∃ p : AbsPlan g K, landing i ∈ p.visits ∧ landing j ∈ p.visits ∧ p.OK ∧
      ∀ x, Iris (g := g) i.val.p x → Iris (g := g) j.val.p x → p.Fits x := by
  classical
  obtain ⟨l,mem,h2,pair⟩ := twoVisits apart
  let ps := (l.map fun i => i.val.p).toFinset
  obtain ⟨d,good,large,split⟩ := HasDonors.exists g K 1 (g.S₀ ∪ ps) i.val.P
  simp only [Finset.mem_union,not_or] at good
  let p : AbsPlan g K := ⟨⟨0,d⟩,l.map landing⟩
  refine ⟨p, ?_, ?_, ⟨⟨good.1,split⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((mem i).mpr (.inl rfl)))
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((mem j).mpr (.inr rfl)))
  · intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    have alc : g.d.Alcove (g.d.highFold 0) :=
      Lists.alcove_highFold (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    exact ⟨k.property,alc,alc,.inl rfl⟩
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr pair⟩
    intro v hv he
    apply good.2
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    change d.p = k.val.p at he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,he.symm⟩)
  · simpa [p] using h2
  · intro v hv ne
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact (ne rfl).elim
  · intro x hi hj
    refine ⟨⟨hi.range.mono large.le,hi.rat⟩, ?_⟩
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    left
    have hkx : Iris (g := g) k.val.p x := by
      rcases (mem _).mp hk with rfl|rfl
      · exact hi
      · exact hj
    exact hkx.range.chamber le_rfl

end

omit [Serre.Available]

variable {I : Type} {U : UFrame I} {f : Face} {X : Col → g.clock.Color}
    {A : Badges} {z : I → Badge → ℕ}

abbrev stance (t : Tree g K B W) (i : Index g K) (a) (X : Col → g.clock.Color) :
    Mission.Run (fun _ : I => W) (t.o i) (t.scope i) (fun _ => a) :=
  fun _ => Mission.stationary (t.turn i) (canopy (t.scope i) a X)


abbrev receives (t : Tree g K B W) (i : Index g K) (a) (X) (U : UFrame I) (z A) :=
  (stance t i a X).Wins U (canopy (t.scope i) a X) z A

lemma disembark {i : Index g K} {p : AbsPlan g K} (mem : landing i ∈ p.visits)
    {a} (fit : a = g.slot (t.scope i))
    (iris : ∀ c, Iris (g := g) (t.o i).p (X c))
    (on : Terrain.On U f A z)
    {m} (wins : t.Wins U (.absolute p) ⟨f,fun _ => X⟩ A z m) :
    receives t i a X U z A m := by
  let r : Mission.Run (fun _ : I => W) (t.o i) _ _ := stance t i a X
  let u := canopy (t.scope i) a X
  have works : r.Works U := .of_forall fun _ => Mission.valid_stationary ..
  have legal := canopy_legal fit iris f
  have live := works.live (legal.climate (.of_forall fun _ => rfl)) on
  refine (live.pass_iff _).mp fun n => (wins (.absolute _ mem) i.property n).mono ?_
  intro k hk
  refine (Mission.tender_stationary (t.turn i) u _ _ _).mpr ?_
  change Terrain.tender (t.o i)
    (g.bankVisit (t.scope i) (.high i.val 0) X) (A.withZoom (z k)) n (t.turn i (m k)) at hk
  rw [bank_eq_plainLag,lag_canopy] at hk
  subst a
  exact hk


def Gushing (t : Tree g K B W) : Prop :=
  ∀ {I : Type} {U : UFrame I} {c : County g K I} {x}, c.Mild U x → t.Fertile U c x

lemma iridescent [HasDonors g K] (loc : t.Located) (gus : Gushing t)
    {i j : Index g K} (apart : i.val.p = j.val.p → i = j)
    {a} (fi : a = g.slot (t.scope i)) (fj : a = g.slot (t.scope j))
    (hi : ∀ c, Iris (g := g) (t.o i).p (X c))
    (hj : ∀ c, Iris (g := g) (t.o j).p (X c))
    (ne : f.Nonempty) (rate : Tender.Rate U f A z) :
    ∃ x, receives t i a X U z A x ∧ receives t j a X U z A x := by
  obtain ⟨p,mi,mj,ok,fits⟩ := clearing apart
  have mild : County.Mild (.absolute p) U ⟨f,fun _ => X⟩ := by
    refine ⟨⟨ne,?_⟩,ok⟩
    intro c _
    refine ⟨X c, fits _ ?_ ?_, .of_forall fun _ => rfl⟩
    · rw [← loc.prime]; exact hi c
    · rw [← loc.prime]; exact hj c
  obtain ⟨x,hx⟩ := gus mild _ _ rate
  exact ⟨x, disembark mi fi hi rate.toOn hx,
    disembark mj fj hj rate.toOn hx⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree
