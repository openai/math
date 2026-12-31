module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Resolve
public import OAI.NumberTheory.Langlands.Probe.Addenda
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Listening
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Broadcast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Trailer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Seller

/-!
# Resolution law
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open LatticeModifications Replay Shuttle

public theorem resolveLaw [Probe.ApertureAPI] [Probe.FundingAPI] [TicketLaw] :
    ResolveLaw where
  read h paid sched pos bridge := by
    obtain ⟨v,pay⟩ := paid
    refine readable_paid h h.driven.listening ?_ pay (bridge pos v)
    intro t
    refine ⟨AddSubgroup.subset_closure ?_, fun j => AddSubgroup.subset_closure ?_⟩
    · refine ⟨_,?_,sched.full⟩
      exact fun x hx => Or.inl (Finpartition.le _ hx)
    · obtain ⟨w,on,e⟩ := sched.tag t j
      exact ⟨w,on,e⟩
  resolve h load read := by
    refine of_readable h.exact_lens h.exact_s (fun σ => (h.colors σ).exact)
      h.film_local read ?_
    exact canCover_of_stocked load.stocked
      ⟨h.exact_s,fun V v => (read V v).heart.1, wash_of_mapBounded h.exact_s h.bounded_s⟩
      ⟨h.exact_lens,fun V v => (read V v).cooled.1 (by norm_num),
        wash_of_mapBounded h.exact_lens h.bounded_lens⟩
