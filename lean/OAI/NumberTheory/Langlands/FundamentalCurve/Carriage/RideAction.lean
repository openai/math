module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveEscape.EscapeAPI

/-! Spans, wandering and time orbits of the carriages. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Carriage

open ArithmeticIntersections Tower Level Set Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {W : WireClass B.R} {U : B.R.wires.Sub} (D : Carriage T W U)

theorem span_q (x y) : D.q y ∈ D.span (D.q x) ↔ ∃ z, T.D.actPoint z x = y := by
  constructor
  · rintro ⟨a,ha,z,hz⟩
    obtain ⟨g,-,rfl⟩ := (D.fiber ..).mp ha.symm
    obtain ⟨k,-,rfl⟩ := (D.fiber ..).mp hz
    exact ⟨(1,k) * (z * (1,g)), by rw [T.D.actPoint_mul, T.D.actPoint_mul]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl,z,rfl⟩

theorem span_range (x) : D.span (D.q x) = range (fun z => D.q (T.D.actPoint z x)) := by
  ext y
  refine ⟨?_,fun ⟨z,h⟩ => ⟨x,rfl,z,h⟩⟩
  obtain ⟨y,rfl⟩ := D.surj y
  intro h
  obtain ⟨z,rfl⟩ := (D.span_q ..).mp h
  exact ⟨z,rfl⟩

variable {D}

namespace Ticket

open Langlands

variable (l : D.Ticket)
include l

theorem avail (h : D.H.Normal) (z) : W.Available T U z :=
  l.available z fun _ hg => h.conj_mem _ hg _

theorem time (t) : W.Available T U (t,1) := l.available _ (by simp)

theorem flow_q (t x) : D.flow t (D.q x) = D.q (T.D.actPoint (Multiplicative.ofAdd t,1) x) :=
  l.act_q (l.time _) _

theorem act_one (x) : D.act 1 x = x := by
  obtain ⟨x,rfl⟩ := D.surj x
  rw [l.act_q (z := 1) (l.time 1), T.D.actPoint_one]

theorem flow_zero (x) : D.flow 0 x = x := l.act_one x

theorem act_mul (h : D.H.Normal) (z w x) :
    D.act (z*w) x = D.act z (D.act w x) := by
  obtain ⟨x,rfl⟩ := D.surj x
  rw [l.act_q (l.avail h _), T.D.actPoint_mul,
    l.act_q (l.avail h _), l.act_q (l.avail h _)]

theorem flow_add (t s x) : D.flow (t+s) x = D.flow t (D.flow s x) := by
  obtain ⟨x,rfl⟩ := D.surj x
  rw [l.flow_q, l.flow_q, l.flow_q, ← T.D.actPoint_mul, Prod.mk_mul_mk, one_mul]
  rfl

theorem act_cont' {X : Type} [TopologicalSpace X] {f : X → T.Z} (hf : Continuous f)
    (h : ∀ x, W.Available T U (f x)) :
    Continuous (fun p : X × W.spec U => D.act (f p.1) p.2) := by
  have s : IsQuotientMap (Prod.map (id : X → X) D.q) :=
    (IsOpenMap.id.prodMap l.open_q).isQuotientMap
      (continuous_id.prodMap D.cont) (Function.surjective_id.prodMap D.surj)
  rw [s.continuous_iff]
  exact (D.cont.comp ((hf.comp continuous_fst).actPoint T.D continuous_snd)).congr
    (fun p => (l.act_q (h p.1) p.2).symm)

theorem span_eq (h : D.H.Normal) (x) : D.span x = range (D.act · x) := by
  obtain ⟨x,rfl⟩ := D.surj x
  rw [D.span_range]
  exact congrArg range (funext fun _ => (l.act_q (l.avail h _) x).symm)

theorem stab_avail {z} (hz : W.Available T U z) (x) :
    D.act z (D.q x) = D.q x ↔ ∃ g ∈ D.H, T.D.actPoint ((1,g)*z) x = x := by
  simp_rw [T.D.actPoint_mul]
  rw [l.act_q hz, D.fiber]

open Multiplicative

/-- One can slide g out of any projected translate. -/
theorem flow_g (t x) {g} (hg : g ∈ D.H) :
    D.flow t (D.q x) = D.q (T.D.actPoint (ofAdd t,g) x) := by
  rw [l.flow_q, D.fiber]
  exact ⟨g,hg, by rw [← T.D.actPoint_mul, Prod.mk_mul_mk, one_mul, mul_one]⟩

variable [B.Valid] [T.Valid]
local notation "L" => full (T := T)

section Open
variable [HaveSpectrum]

theorem open_step {x} (hx : ¬ (D.q x).IsGeneric) :
    IsOpenMap fun z => D.q (T.D.actPoint z x) := by
  let y : (L).Pt := ⟨x, (l.generic_q x).not.mp hx⟩
  exact l.open_q.comp (WireSys.SubRightAct.Pt.embedding.isOpenMap.comp ((L).structured.orbit y))

theorem span_open {x : W.spec U} (hx : ¬ x.IsGeneric) : IsOpen (D.span x) := by
  obtain ⟨x,rfl⟩ := D.surj x
  rw [D.span_range]
  exact (l.open_step hx).isOpen_range

theorem act_open (h : D.H.Normal) {x : W.spec U} (hx : ¬ x.IsGeneric) :
    IsOpenMap (D.act · x) := by
  obtain ⟨x,rfl⟩ := D.surj x
  rw [funext fun z => l.act_q (l.avail h z) x]
  exact l.open_step hx

theorem flow_open (h : IsOpen (D.H : Set T.K)) {x : W.spec U} (hx : ¬ x.IsGeneric) :
    IsOpenMap (D.flow · x) := by
  obtain ⟨x,rfl⟩ := D.surj x
  intro s hs
  let V : Set T.Z := (toAdd ⁻¹' s) ×ˢ (D.H : Set T.K)
  have hV : IsOpen V := (hs.preimage (by fun_prop)).prod h
  have e : (D.flow · (D.q x)) '' s = (fun z => D.q (T.D.actPoint z x)) '' V := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(ofAdd t,1),⟨ht,D.H.one_mem⟩,(l.flow_q t x).symm⟩
    · rintro ⟨⟨t,g⟩,⟨ht,hg⟩,rfl⟩
      exact ⟨toAdd t,ht,l.flow_g _ _ hg⟩
  rw [e]
  exact l.open_step hx V hV

end Open

variable [HaveCompact]

theorem projects (x : (L).CompactPt) :
    D.q x.point ∈ W.locus U x.label := by
  rw [l.locus_q]
  refine ⟨x.eval, ?_⟩
  change (L).tangent x.eval = x.point
  rw [← (L).point_compactPt, x.compactPt_eval]

theorem compact_lift {v} (x : T.D.Spec) (hx : D.q x ∈ W.locus U v) :
    ∃ p : (L).CompactPt, p.point = x ∧ p.label = v := by
  obtain ⟨e,rfl⟩ := (l.locus_q x v).mp hx
  exact ⟨_, (L).point_compactPt v e, (L).label_compactPt v e⟩

theorem span_locus {v x} (hx : x ∈ W.locus U v) : D.span x = W.locus U v := by
  obtain ⟨x,rfl⟩ := D.surj x
  obtain ⟨p,rfl,rfl⟩ := l.compact_lift x hx
  ext y
  obtain ⟨y,rfl⟩ := D.surj y
  rw [D.span_q]
  constructor
  · rintro ⟨z,rfl⟩
    rw [(p.label_eq _).mpr ⟨z, rfl⟩]
    exact l.projects _
  · intro hy
    obtain ⟨q,rfl,e⟩ := l.compact_lift y hy
    obtain ⟨z,rfl⟩ := (p.label_eq q).mp e.symm
    exact ⟨z,rfl⟩

theorem wandering_q (x : (L).Pt) :
    W.Wandering U (D.q x) ↔ ¬ IsCompact (MulAction.orbit (L).Z x) := by
  constructor
  · intro hx c
    exact hx.2 _ (l.projects ⟨x,c⟩)
  · intro h
    refine ⟨(l.generic_q _).not.mpr x.ng, ?_⟩
    intro v hv
    obtain ⟨y,e,-⟩ := l.compact_lift x hv
    obtain rfl : y.pt = x := WireSys.SubRightAct.Pt.injective e
    exact h y.compact

theorem wandering_lift {x} (hx : W.Wandering U x) :
    ∃ p : (L).Pt, D.q p = x ∧ ¬ IsCompact (MulAction.orbit (L).Z p) := by
  obtain ⟨x,rfl⟩ := D.surj x
  exact ⟨⟨x,(l.generic_q x).not.mp hx.1⟩,rfl,(l.wandering_q _).mp hx⟩

open Langlands.WireSys.SubRightAct in
theorem span_wandering [HavePointCore] {x} (hx : W.Wandering U x) :
    ¬ IsCompact (D.span x) := by
  obtain ⟨p,rfl,h⟩ := l.wandering_lift hx
  have pre : D.q ⁻¹' D.span (D.q p) = Pt.toPoint '' (MulAction.orbit (L).Z p) := by
    ext y
    rw [mem_preimage, D.span_q]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_, ⟨z,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
  intro c
  apply h
  rw [Pt.embedding.isEmbedding.isCompact_iff, ← pre]
  exact (c.isClosed.preimage D.cont).isCompact

theorem stab_wandering {x} (hx : W.Wandering U x) {z} (hz : W.Available T U z) :
    D.act z x = x ↔ z.1 = 1 ∧ z.2 ∈ D.H := by
  obtain ⟨p,rfl,h⟩ := l.wandering_lift hx
  constructor
  · intro e
    obtain ⟨g,hg,e⟩ := (l.stab_avail hz _).mp e
    have ez : ((1,g)*z) = (1 : T.Z) :=
      (L).wandering h _ (WireSys.SubRightAct.Pt.injective e)
    have zz : z = (1,g⁻¹) :=
      (eq_inv_of_mul_eq_one_right ez).trans (Prod.ext inv_one rfl)
    exact zz.symm ▸ And.intro (show ((1,g⁻¹) : T.Z).1 = 1 from rfl) (D.H.inv_mem hg)
  · rcases z with ⟨t,g⟩
    rintro ⟨(rfl : t = 1), hg⟩
    rw [l.act_q hz]
    exact ((D.fiber ..).mpr ⟨g,hg,rfl⟩).symm

theorem escape [HaveEscape] : ∃ x, W.Wandering U x :=
  let ⟨x,hx⟩ := HaveEscape.escape (L)
  ⟨_, (l.wandering_q x).mpr hx⟩

variable [HaveSpectrum] [HaveEscape]

theorem schedule (sc : Rides T W B.D.sub ⊤) : D.Schedule where
  toTicket := l
  scalar := sc
  escape := l.escape
  span_locus := l.span_locus
  compact_locus v := isCompact_range (l.cont_entry v)
  span_open := l.span_open
  span_wandering := l.span_wandering
  span_q := D.span_q
  act_avail := l.avail
  span_eq := l.span_eq
  act_one := l.act_one
  act_mul := l.act_mul
  act_cont h := l.act_cont' continuous_id (l.avail h)
  act_open := l.act_open
  stab h z := l.stab_avail (l.avail h z)
  stab_wandering h _ hx z := l.stab_wandering hx (l.avail h z)
  time_avail := l.time
  flow_add := l.flow_add
  flow_cont := l.act_cont' (f := fun t => (ofAdd t,1)) (by fun_prop) (fun _ => l.time _)
  flow_open := l.flow_open
  flow_wandering hx t := by
    simpa only [flow, ofAdd_eq_one, D.H.one_mem, and_true] using
      l.stab_wandering hx (l.time (ofAdd t))

end Ticket
end OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
