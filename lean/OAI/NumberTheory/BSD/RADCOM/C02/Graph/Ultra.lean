module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.UltraPlots
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Laws
public import OAI.NumberTheory.BSD.RADCOM.C02.SepStable

/-!
# Transporting integral matrix graphs through stage ultralimits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL G.Ultra
open scoped Topology

variable [ResetAPI] {P : Type} {ν : P → ℝ} {K : Type} [Field K]
  {v : P → K → ℝ} {ι : Type 1} (u : Ultrafilter ι) [Free u]
  {S : ι → Stage ν} {r : ℝ}
  {active : ι → P → Prop} {final : P → Prop}

namespace General

theorem witness_ultra {A : ∀ i, Powers (S i).F}
    (w : ∀ i, Witness K v (active i) (S i) r (A i))
    (hf : ∀ p, final p → ∀ᶠ i in (u : Filter ι), active i p) :
    Nonempty (Witness K v final (stage u S) r (ultraPowers u A)) := by
  have ex (I n) (c : Code K I n) :
      ∃ y : (stage u S).X (reg (ultraPowers u A) I n),
        Lim (fun i => (w i).g c) y.val := by
    obtain ⟨y, cap, lim⟩ := Sep.cap_lim (u := u)
      (A := reg (ultraPowers u A) I n)
      (x := fun i => (w i).g c) (a := -1) (b := 0) (.of_forall fun i =>
        ⟨((w i).laws.range c).1, by simpa using ((w i).laws.range c).2⟩)
    exact ⟨⟨y, cap.capped.tight⟩, lim⟩
  let g : Plots K (stage u S).X (ultraPowers u A) := fun c => (ex _ _ c).choose
  have lim {I n} (c : Code K I n) : Lim (fun i => (w i).g c) (g c).val :=
    (ex _ _ c).choose_spec
  refine ⟨{
    U := u.bind (fun i => (w i).U)
    fine := fun s hs =>
      show ∀ᶠ i in (u : Filter ι), s ∈ ((w i).U : Filter ℕ) from
      .of_forall fun i => (w i).fine hs
    g := g
    bound c := stage_le (lim c) (.of_forall fun i => (w i).bound c)
    laws := laws_sub (s := fun A => tightSet (Aux.X u (fun i => (S i).toBare) A))
      (laws_ultra tendsto_const_nhds _ _ (fun i => (w i).laws) lim)
    rank := ?_
    spec := ?_
  }⟩
  · intro I n c c' s hs
    exact (((lim c).sup (lim c')).len.neg.eventually (eventually_eventually_nhds.mpr hs)).mono
      (fun i hi => (w i).rank c c' hi)
  · intro p I n c c' d t hp h ht hr
    exact (lim_R_dil (lim c) p t).unique
      ((lim_R_dil (lim c') p t).congr ((hf p hp).mono fun i hi =>
        ((w i).spec p c c' d t hi h ht hr).symm))

end General

theorem has_ultra
    (h : ∀ i, Has K v (active i) (S i))
    (hf : ∀ p, final p → ∀ᶠ i in (u : Filter ι), active i p) :
    Has K v final (stage u S) := by
  intro r hr
  let w (i) := (h i r hr).some
  have e := General.witness_ultra u (fun i => (w i).general) hf
  rw [ultraPowers_usual] at e
  exact ⟨e.some.witness⟩

end OAI.NumberTheory.BSD.RADCOM.Graph
