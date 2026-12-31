module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsTicket
public import OAI.NumberTheory.Langlands.FundamentalCurve.River

/-! More properties of rail systems. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Carriage

open MeasureTheory.Langlands Langlands

open Langlands.ArithmeticIntersections Arith _root_.MeasureTheory Tower Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {W : WireClass B.R}
    {U : B.R.wires.Sub} (D : Carriage T W U)

theorem ready_available (r : D.Ready) (z : T.Z)
    (hz : ∀ g ∈ D.H, z.2 * g * z.2⁻¹ ∈ D.H) :
    W.Available T U z := by
  intro X p hp
  have e : (T.D.fiber.fix D.H).mem (T.D.eval z p) := by
    refine T.D.fiber.mem_fix.mpr ⟨T.D.eval_mem _ _, ?_⟩
    intro g hg
    change T.D.eval (1,g) _ = _
    rw [← T.D.eval_mul, show z * (1,g) = (1, z.2*g*z.2⁻¹)*z from Prod.ext (by simp) (by simp),
      T.D.eval_mul, D.fixed (hz g hg) p hp]
  rw [r.fixed] at e
  exact e

theorem isOpen_q [HavePointCore] : IsOpenMap D.q := by
  intro s hs
  refine ((D.cont.isClosedMap.isQuotientMap D.cont D.surj).isOpen_preimage).mp ?_
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y,hy,e⟩
  obtain ⟨g,hg,rfl⟩ := (D.fiber ..).mp e.symm
  refine ⟨_,?_,hs.preimage (continuous_const.actPoint T.D continuous_id),hy⟩
  exact fun a ha => ⟨_,ha,((D.fiber ..).mpr ⟨g,hg,rfl⟩).symm⟩

variable [B.Valid] [T.Valid]
local notation "L" => full (T := T)

include D in
theorem distinct [HaveCompact] {x v w}
    (hv : x ∈ W.locus U v) (hw : x ∈ W.locus U w) : v = w := by
  obtain ⟨x,rfl⟩ := D.surj x
  erw [D.locus_q,locus_iff] at hv hw
  obtain ⟨y,rfl,rfl⟩ := hv
  obtain ⟨z,rfl,e⟩ := hw
  rw [CompactPt.point_injective e]

section Prob
variable [MeasurableSpace (W.spec U)] [BorelSpace (W.spec U)]

theorem orbitMeasure_eq [HaveCompact] (v) :
    W.orbitMeasure U v = ((L).compactLaw v).map (fun x => D.q x.point) := by
  have hq : Measurable (fun x : (L).CompactPt => D.q x.point) :=
    (D.cont.comp CompactPt.continuous_point).measurable
  have hc : Measurable ((L).compactPt v) := ((L).continuous_compactPt v).measurable
  rw [compactLaw_eq_map, Measure.map_map hq hc, ← mapOrZero_eq_map (hq.comp hc).aemeasurable,
    show (fun x : (L).CompactPt => D.q x.point) ∘ (L).compactPt v = W.entry U v from
      funext (D.q_compactPt v)]
  rfl

theorem inv [HaveCompact] (l : D.Laws) (v) {z} (hz : W.Available T U z) :
    (W.orbitMeasure U v).map (D.act z) = W.orbitMeasure U v := by
  let f (x : (L).CompactPt) := D.q x.point
  have cf : Measurable f := (D.cont.comp CompactPt.continuous_point).measurable
  let z' : (L).Z := z
  have e : D.act z ∘ f = f ∘ (z' • ·) := funext fun _ => l.act_q hz _
  rw [D.orbitMeasure_eq,Measure.map_map (l.cont_act hz).measurable cf,e,
    ← Measure.map_map cf (by fun_prop),map_compactLaw_smul]

end Prob

variable [ResolutionAPI false] [BasedLiftAPI false] [BasedUniqueAPI]
    [HaveResidual] [HaveSpectrum]

include D in
theorem vanish {x} (hx : W.Wandering U x) (X : (W.journal U).R.C) [h : IsTorsion X]
    (r : (W.journal U).R.deg X = ∑' v, W.localLength U v X) : x X = 0 := by
  obtain ⟨x,rfl⟩ := D.surj x
  let y : (L).Pt := ⟨x,(D.generic_q x).not.mp hx.1⟩
  have hy : ¬ IsCompact (MulAction.orbit (L).Z y) := by
    intro c
    let z : (L).CompactPt := ⟨y,c⟩
    exact hx.2 _ ((D.locus_q ..).mpr ((locus_iff ..).mpr ⟨z,rfl,rfl⟩))
  obtain ⟨j,k⟩ := W.within_all.inclusion D.sub
  have : IsTorsion (j.c X) := ⟨(j.g.map_isZero h.zero).of_iso (j.fiber.app X)⟩
  rw [D.q_restrict k]
  refine @HaveResidual.vanish _ _ _ _ _ _ (L) (j.c X) this ?_ y hy
  refine (j.deg_eq X).trans (r.trans (tsum_congr fun v => ?_))
  exact iSup_congr (fun t => B.R.deg_iso
    (((B.compact v).reduce (-t) 0).iso (k.commutes.some.c.app X).symm))

theorem punch (r : D.Ready) (l : D.Laws) (tr : D.Trials) : D.Ticket :=
  ⟨l,tr,D.isOpen_q,D.ready_available r,D.distinct,D.vanish,
    fun v => by
      rw [l.orbitMeasure_eq_map v]
      exact (Measure.isProbabilityMeasure_map_iff (l.cont_entry v).measurable.aemeasurable).mpr inferInstance,
    fun v _ => D.inv l v⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
