module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchConfiguration
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary
import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SaturatedCompactness
import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Computability
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Partial recursiveness, termination and soundness of search

If no answer were certifiable for a promised input, compactness would give a
saturated model in which every candidate in the directed family fails.
Soundness follows by realizing the standard models using the dictionary.
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Filter Encodable

universe u

variable {I O : Type} [Primcodable I] [Primcodable O]

namespace Config
variable (cfg : Config)

public theorem solve_partrec : Partrec (cfg.solve : I →. O) := by
  apply Partrec.rfindOpt
  apply Computable.bind_decode_iff.mpr
  exact (Computable.cond
    ((computable_check ..).comp
      (.pair (.comp .encode .fst) (.comp .encode (.comp .fst .snd)))
      (.comp .snd .snd))
    (.comp .option_some (.comp .fst .snd))
    (.const none)).to₂

def Certified (i : I) (o : O) : Prop :=
  Valid cfg.clock cfg.theory cfg.query (encode i, encode o)

theorem halts_of_certified (i : I) (o : O) (h : cfg.Certified i o) :
    (cfg.solve (O := O) i).Dom := by
  obtain ⟨n, hn⟩ := (exists_check ..).mpr h
  refine Nat.rfindOpt_dom.mpr ⟨encode (o, n), o, ?_⟩
  simp [step, encodek, hn]

theorem certified_of_mem (i : I) (o : O) (h : o ∈ cfg.solve i) :
    cfg.Certified i o := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  obtain ⟨⟨o', m⟩, _, hm⟩ := Option.mem_bind_iff.mp hn
  cases he : check cfg.clock cfg.theory cfg.query (encode i, encode o') m with
  | false => simp [he] at hm
  | true =>
    simp [he] at hm
    subst o'
    exact (exists_check ..).mp ⟨m, he⟩

end Config

namespace Request

variable {C : Type u} [Nonempty I] [Nonempty O] [Named I] [Named O]
  {P : I → Prop} {Bad : C → I → O → Prop}
  (r : Request P Bad)

theorem bad_iff (w : World) (i : I) (o : O) :
    (reduct C w).test Bad i o ↔
      ¬r.cfg.query.eval w [r.cfg.clock.num w (encode i), r.cfg.clock.num w (encode o)] :=
  not_not.symm.trans (not_congr (Configure.query_spec (worldwardRefl C w) rfl rfl i o))

theorem some_certified (i : I) (hi : P i) : ∃ o : O, r.cfg.Certified i o := by
  classical
  obtain ⟨E, hc, hd⟩ := r.ready i hi
  refine not_forall_not.mp fun hn => ?_
  let S := {w // (reduct C w).Saturated ∧ r.cfg.theory.eval w []}
  let bad (o : O) : Set S := {w | (reduct C w.val).test Bad i o}

  -- Each test has a countermodel. We can make it saturated.
  have hb (o : O) : (bad o).Nonempty := by
    obtain ⟨w, hw⟩ := not_forall.mp (hn o)
    obtain ⟨hw, ht⟩ := Classical.not_imp.mp hw
    obtain ⟨v, hs, h, hq⟩ := compact C fun _ => w
    refine ⟨⟨v, hs, h _ (.of_forall fun _ => hw)⟩, ?_⟩
    exact (r.bad_iff v i o).mpr (hq _ _ _ _ (.of_forall fun _ => ht))

  -- A proper countably generated filter requiring all the candidate tests bad.
  have : Nonempty S := ⟨(hb (Classical.arbitrary O)).choose⟩
  have hu (w : S) : r.U (reduct C w.val) := r.evt.good _ w.property.1 w.property.2
  let F := ⨅ a : E, principal (bad a.val)
  have : F.NeBot := by
    refine iInf_neBot_of_directed ?_ fun _ => principal_neBot_iff.mpr (hb _)
    intro a b
    obtain ⟨t, ht, h⟩ := hd a a.property b b.property
    exact ⟨⟨t, ht⟩,
      principal_mono.mpr (fun w hw => (h _ (hu w) hw).1),
      principal_mono.mpr (fun w hw => (h _ (hu w) hw).2)⟩

  -- Converging sequence; pass to the "limit model".
  obtain ⟨s, hs⟩ := exists_seq_tendsto F
  obtain ⟨v, hsat, h, hq⟩ := compact C fun n => (s n).val
  have hφ := h _ (.of_forall fun n => (s n).property.2)
  apply hc _ (r.evt.good v hsat hφ)
  intro o ho
  have freq : ∀ᶠ w in F, w ∈ bad o :=
    le_principal_iff.mp (show F ≤ principal (bad o) from iInf_le _ (⟨o, ho⟩ : E))
  exact (r.bad_iff v i o).mpr (hq _ _ _ _ ((hs.eventually freq).mono
    (fun n => (r.bad_iff (s n).val i o).mp)))

public theorem halts (i : I) (hi : P i) : (r.cfg.solve (O := O) i).Dom := by
  obtain ⟨o, ho⟩ := r.some_certified i hi
  exact r.cfg.halts_of_certified i o ho

public theorem sound (check : Traceable r.trail) (i : I) (o : O)
    (h : o ∈ r.cfg.solve i) (c : C) : ¬Bad c i o := by
  obtain ⟨dict, hd⟩ := check
  obtain ⟨he, hd⟩ := Trace.pair.inj hd
  obtain ⟨hc, hq⟩ := Trace.pair.inj hd
  obtain ⟨w, ⟨g⟩⟩ := worldward_std dict c
  have cert := r.cfg.certified_of_mem i o h
  have t := (Configure.query_spec g hc hq i o).mpr
    (cert w (r.evt.valid _ he c w g))
  rw [test, quote_std, quote_std] at t
  exact t

end Request
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
