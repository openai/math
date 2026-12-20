module
public import OAI.NumberTheory.BSD.C02.Boreal.ClimateTools
public import OAI.NumberTheory.HeckeWeil.G.UStage

/-!
# Ultralimits of temperatures

Passage to limits for the temperature rules, including the estimate on
the ultraproduct with any spectator. The generic web of the ultralimit
stage is restricted to its tight part; we ask for representatives of
temperatures there.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G Ent Filter Topology
open Transcendence.Schanuel.CAT UL
open Ultra

variable {s : Ent.Scale} {ι : Type 1} {U : Ultrafilter ι}
variable {F : ι → Frame} {W : ∀ i, Web (F i)} {r : ∀ i, Recode (Ent.frame s) (F i)}

lemma shot_ultra {A B : Reg s} (g : Gate (A ×ₑ B) (A ×ₑ B)) {Q : Ultra.frame U F}
    {x : ∀ i, W i (Q i ▣ r i A)} {y : ∀ i, W i (r i B)}
    {a : web U W (Q ▣ into U r A)} {b : web U W (into U r B)}
    (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => shot (r i) g (x i) (y i)) U (𝓝 (shot (into U r) g a b)) := by
  simp only [shot, into, assoc_total, id_total, par_total, seq_total]
  exact ((hx.gten hy).gact _).dist (((hx.gten hy).gact _).gact _)

lemma IsTemps.ultra {L : ∀ i, Temps (r i) (W i)} (h : ∀ i, IsTemps (L i) Set.univ)
    {K : Temps (into U r) (web U W)}
    (lim : ∀ A t, Lim (fun i => L i A t) (K A t)) : IsTemps K Set.univ where
  zero A := (lim A 0).eq lim_zero fun i => (h i).zero A
  center A t ht := (lim A t).center (.of_forall fun i => (h i).center A ht)
  speed A t u ht hu :=
    tendsto_nhds_unique_of_eventuallyEq ((lim A t).dist (lim A u)) tendsto_const_nhds
      (.of_forall fun i => (h i).speed A ht hu)
  act g t ht := ((lim _ t).gact (fun i => (r i).map g.up)).eq (lim _ t) fun i => (h i).act g ht
  ten A B t ht := (((lim A t).gten (lim B t)).gact (fun i => (r i).zip A B)).eq (lim _ t)
    fun i => (h i).ten A B ht
  control := by
    intro A B f t u ht hu le
    let g : Gate (A ×ₑ B) (A ×ₑ B) := Gate.ctrl f
    have hp := ((lim A t).gten (lim B u)).gact (fun i => (r i).zip A B)
    exact (hp.gact (fun i => (r i).map g.up)).eq hp fun i => (h i).control f ht hu le
  ea x f p t ht := le_of_tendsto_of_tendsto' (shot_ultra _ x.lim_rep (lim _ t))
    ((shot_ultra _ x.lim_rep (lim _ t)).const_mul 16) fun i => (h i).ea _ f p ht

variable {P : Type} {ν : P → ℝ} {S : ι → Stage ν}

/-- If the temperatures have tight limits, they give a climate on
the ultralimit stage. -/
abbrev Climate.ultra [ResetAPI] (U : Ultrafilter ι) [Free U]
    (c : ∀ i, Climate s (S i) Set.univ)
    (L : Temps (into U (fun i => (c i).r)) (stage U S).X)
    (hL : ∀ A t, Lim (fun i => (c i).line A t) (L A t).val) :
    Climate s (stage U S) Set.univ where
  r := into U (fun i => (c i).r)
  line := L
  isTemps := by
    let W := web U (fun i => (S i).X)
    let e : Emb (stage U S).X W := .sub _ (fun A => AR.tightSet (W A))
    have h := IsTemps.ultra (fun i => (c i).isTemps) (K := fun A t => e (L A t)) hL
    exact h.pull e (Set.mem_univ _) (le_refl _) (fun _ _ _ => rfl)
  loc_isTemps v := IsTemps.ultra (fun i => (c i).loc_isTemps v) (fun A t => (hL A t).gR v)
  free A t ht := le_antisymm (stage_le (hL A t) (.of_forall fun i => ((c i).free A ht).le))
    ((stage U S).h_nonneg _)

end OAI.NumberTheory.BSD.C02
