module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.ResinGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.Opening
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Tandem.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-! # Sap law at a listed perch -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap

open _root_.CategoryTheory LatticeModifications Supply PIT Shuttle Emission DG Cache Pane Stand
open Cuisine Stereo Filter
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {F G : Face} {m : L.Records} {h : Perch x U F G m}
    {M : Type}
variable [GeneralizedBooleanAlgebra M] {c : Trolley h M}
    {op : Nick M h.X h.X} {q : Tint c}

private theorem empty : h.hedgeX.Grown 1 where
  usage := .empty
  width := by
    change Approaches U F (fun _ => (∅ : Tokens).width) 0
    rw [Tokens.width_empty]
    exact .const (fun _ _ => rfl)
  bound := ⟨1, .of_forall fun _ => (Bench.rank_unit _).le⟩

private theorem bound (e : Match q op) :
    ∃ t : ℝ, ∀ᶠ i in U.f, ((x.machine m).bench i).rank (cargo q i) ≤ t := by
  obtain ⟨t,g⟩ := (e.lease ⟨1,empty⟩).here.bound
  refine ⟨t,g.mono ?_⟩
  intro i hi
  simpa using (show ((x.machine m).bench i).rank (tUnit _ ⊗ₒ cargo q i) ≤ t from hi)

private theorem tandem [TicketLaw] {p : h.ex.Buttons} {s : ℕ → ℕ}
    (age : h.ex.Grown U p s F m)
    (e : Match q op) : Nonempty (Tandem q op) ∧ Nonempty (Read h) := by
  obtain ⟨_,a⟩ := age
  obtain ⟨r⟩ := read (J := J h) (g := posGen h.ex U F m) a.gift.read
  have hinge : Hinged h.hedgeX (x.viewer m) := a.gift.hinged
  obtain ⟨g⟩ := Graft.exists_graft (show h.hedgeX.Open from hinge.openGuard)
    (a.roomy.region.mono (fun _ v => v.mono (compl_le_compl le_sup_left))) (bound e)
  exact ⟨⟨⟨e, hinge, g⟩⟩,⟨r⟩⟩

end

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {t : Twin} {m : L.Records} {h : Perch x U t.fx t.fy m}
    {M : Type}
    {c : Trolley h M} {σ : Tide.Strait t} {p : x.Buttons} {s : ℕ → ℕ}

private theorem sketch (k : Market p s σ c) (u) (W : Qty → Prop)
    (hot : ∀ v : h.seed, W v.grain.width → c.HotX v u) : Sketch h u W where
  live {v} hv := by
    change t.fx.White (0 + v.grain.width + u.val.tag.width)
    simpa using (k.left (hot v hv)).1.1
  fits {v} hv := k.staffX.fits (k.staffX.stack_wave k.staffX.canon
    v.2 u.ok.toParcel (k.left (hot v hv)).1.1)

end

public theorem sapLaw [TicketLaw] [PlusLaw] [ResinLaw] : SapLaw where
  yields := by
    intro K _ _ I L x U t m h M _ c c' op op'
    rintro ⟨_,_,_,_,Ω,_,_,_,rfl,k,l,hq,⟨v⟩,⟨i⟩⟩ ⟨_,_,_,_,_,_,_,_,rfl,k',l',hq',⟨v'⟩,⟨i'⟩⟩
    obtain ⟨e⟩ := matching ⟨_,hq⟩ v i
    obtain ⟨e'⟩ := matching ⟨_,hq'⟩ v' i'
    obtain ⟨⟨z⟩,⟨r⟩⟩ := tandem k.valid.gx e
    obtain ⟨⟨z'⟩,_⟩ := tandem k'.valid.gx e'
    have opened := PlusLaw.opens k l Ω
    exact z.yields r z' (ResinLaw.holds k l) (ResinLaw.holds k' l')
      (fun D good => (opened.wrap.day.light D good).drawX)
      (sketch opened.market)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
