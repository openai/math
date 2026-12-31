module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Span
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
import Mathlib.Topology.Algebra.Group.Quotient
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActDesc

/-!
# Tensorial projection to levels

Acting group K, subsystem fixed by a closed normal subgroup.
Push the pose to the quotient, including a regular label.
Thus we also have the tensor projection law for projection
to this subsystem (the `twice` conclusions below), under
the corresponding richness hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Descent

open NumberTheory.Langlands

open _root_.MeasureTheory Set WireSys

variable {W : Ac.{0}} [Tensor W] {C H L : WireSys W} {X : W}
variable {K : Type} [Group K] {Ω : Type} [TopologicalSpace Ω]
variable {G : Type} [MeasurableSpace G]

private theorem label (q : H.Label X G) (U : H.Sub) (h : ∀ s, U.mem (q.cell s)) :
    ∃ r : U.sys.Label X G, ∀ s, U.incl (r.cell s) = q.cell s :=
  ⟨{ cell s := ⟨_, h s⟩
     measure := q.measure
     cell_empty := U.incl.injective q.cell_empty
     cell_univ := U.incl.injective q.cell_univ
     cell_inter hs ht := U.incl.injective (q.cell_inter hs ht)
     cell_union hs ht := U.incl.injective (q.cell_union hs ht)
     cell_not_meas hs := U.incl.injective (q.cell_not_meas hs)
     measure_apply hs := q.measure_apply hs },
   fun _ => rfl⟩

variable [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

variable {J : Joint H L Ω} {a : H.SubRightAct K}
  {c : C.Emb a.sub.sys} {j : a.sub.sys.Emb L} {g : Ω → K}

private theorem factor
    (p : Pose J c a.sub.incl j a.action g) (f : K →* G)
    (hf : Continuous f) (surj : Function.Surjective f) :
    let U := a.fix f.ker
    let i := WireSys.Sub.inclusion (a.fix_le f.ker)
    ∃ (b : U.sys.RightAct G) (d : C.Emb U.sys),
      i.comp d = c ∧ Pose J d U.incl (j.comp i) b (f ∘ g) := by
  intro U i
  obtain ⟨b, hb⟩ := a.exists_action f surj
  have fixed (k : K) {X : W} (x : C.pred X) :
      a.eval k (a.sub.incl (c x)) = a.sub.incl (c x) := by
    rw [a.eval_incl, p.fixed]
  let d := U.lift (a.sub.incl.comp c) (fun x =>
    a.mem_fix.mpr ⟨a.sub.incl_mem _, fun k _ => fixed k x⟩)
  refine ⟨b, d, WireSys.Emb.ext fun _ => a.sub.incl.injective rfl, ?_, ?_, hf.comp p.continuous, ?_⟩
  · obtain ⟨X, q, hq⟩ := p.gauge
    let r := a.sub.incl.label (q.map f hf.measurable)
    have move (k : K) {s : Set G} (hs : MeasurableSet s) :
        a.eval k (r.cell s) = r.cell ((· * (f k)⁻¹) ⁻¹' s) := by
      have ht : MeasurableSet ((· * (f k)⁻¹) ⁻¹' s) :=
        (continuous_id'.mul continuous_const).measurable hs
      change a.eval _ (a.sub.incl ((q.map _ _).cell s)) =
        a.sub.incl ((q.map _ _).cell _)
      rw [a.eval_incl, Meter.cell_map _ hs, Meter.cell_map _ ht, hq.cell k (hf.measurable hs)]
      congr 2
      ext; simp
    have mem (s) : U.mem (r.cell s) := by
      by_cases hs : MeasurableSet s
      · refine a.mem_fix.mpr ⟨a.sub.incl_mem _, fun k hk => ?_⟩
        rw [move k hs]
        simp [show f k = 1 from hk]
      rw [r.cell_not_meas hs]
      exact U.bot
    obtain ⟨r', eq⟩ := label r U mem
    refine ⟨X, r', hq.pos, ?_⟩
    intro t s hs
    obtain ⟨k, rfl⟩ := surj t
    apply U.incl.injective
    exact (hb k _).trans (by rw [eq, eq, move k hs])
  · intro t X x
    obtain ⟨k, rfl⟩ := surj t
    exact U.incl.injective ((hb k _).trans (fixed k x))
  · intro ω X x
    calc
      _ = _ := p.shift ω (i x)
      _ = _ := by rw [← a.eval_incl]; exact congrArg _ (hb (g ω) x).symm

variable [TierKit] [H.Complete] [L.Complete] [H.Independent] [L.Independent]
  [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]

private theorem twice_ker [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    (p : Pose J c a.sub.incl j a.action g)
    (hm : J.Test (a.sub.incl.comp c) m) (hm' : J.swap.Test (j.comp c) m)
    (si : Sums (a.sub.incl.comp c)) (sj : Sums (j.comp c))
    (f : K →* G) (hf : Continuous f) (surj : Function.Surjective f)
    [(a.fix f.ker).sys.Attained] [(a.fix f.ker).sys.HasTransverse] :
    Twice (a.fix f.ker).incl ∧ Twice (j.comp (WireSys.Sub.inclusion (a.fix_le f.ker))) := by
  obtain ⟨b, d, rfl, hb⟩ := factor p f hf surj
  exact ⟨hb.twice hm si, hb.swap.twice hm' sj⟩

theorem twice [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    (p : Pose J c a.sub.incl j a.action g)
    (hm : J.Test (a.sub.incl.comp c) m) (hm' : J.swap.Test (j.comp c) m)
    (si : Sums (a.sub.incl.comp c)) (sj : Sums (j.comp c))
    (N : Subgroup K) [N.Normal] (hN : IsClosed (N : Set K)) :
    ∀ [(a.fix N).sys.Attained] [(a.fix N).sys.HasTransverse],
      Twice (a.fix N).incl ∧ Twice (j.comp (WireSys.Sub.inclusion (a.fix_le N))) := by
  rw [← QuotientGroup.ker_mk' N]
  intro _ _
  borelize (K ⧸ N)
  exact twice_ker p hm hm' si sj (QuotientGroup.mk' N)
    (QuotientGroup.continuous_mk) (QuotientGroup.mk'_surjective _)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Descent
