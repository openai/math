module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Variation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Abundance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# High support and extraction by the secant theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots
variable {ι : Type} {S : Space} (A : Slots G ι S)

variable [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]

/-- Geometric and auxiliary inputs for the rank inequalities. -/
structure GainReady [A.DivisorAlgebra] : Prop extends A.Scene, A.Corners, A.ProbeLaws where
  chart (t : ℝ) : ∃ P : Chart G ι, P.width = t
  size_val (D : A.Divisor) (P) :
    (A.obj P).size (D P) = min D.deg (max P.width 0)
  ev_disjoint (D : A.Divisor) (f : Profile G) :
    ∀ᶠ i in cocountable, Disjoint D (A.slotDivisor (.single i f))
  invariant_inf {e W K} (hw : A.Invariant e W) (hk : A.Invariant e K) :
    A.Invariant e (W ⊓ K)
  carrier_hi {e W} (hw : A.Invariant e W) {Q : Chart G ι}
      (hq : 0 < Q.width) (he : Q.width < e) :
    A.Carrier e W Q (A.obj Q).hi
  carrier_mono {e W K Q Y} (hc : A.Carrier e K Q Y)
      (hle : ∀ P : Chart G ι, P.width = e → W P ≤ K P) :
    A.Carrier e W Q Y
  sample_trace {d W} (hw : A.Invariant d W) (f) {P : Chart G ι} (hp : P.width = d) :
    A.Sample f P (W P) (A.traceFn f d W)
  corner_trace {d W} (hw : A.Invariant d W) {e K} (hk : A.Invariant e K) (f)
      {Q : Chart G ι} (hq : Q.width = e) :
    A.corner f d e W K = A.traceFn f d W Q (K Q)
  micro : A.Micro
  shrink {v l e W} (hv : A.Probe v) (hw : A.Invariant e W)
      (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
      {Q : Chart G ι} (hq : 0 < Q.width) (he : Q.width < e)
      {K} (hk : A.Invariant Q.width K)
      (hc : A.Carrier e W Q (K Q)) {l'} (hl : l' < l) :
    A.Carrier e W Q (A.seed v l' Q (K Q))

open scoped Abundance

namespace GainReady

open Langlands

variable {A} [A.DivisorAlgebra] (h : A.GainReady)
  {v : Chart G ι → Cut S → ℝ}
  {f : Profile G} {d : ℝ} {T : MP G ι} {l e t : ℝ} {W : Chart G ι → Cut S}

include h

lemma size_big (D : A.Divisor) {P : Chart G ι} (hp : D.deg ≤ P.width) :
    (A.obj P).size (D P) = D.deg := by
  rw [h.size_val, min_eq_left (hp.trans (le_max_left ..))]

/-- Hull stay(s.viable improving).high_seed by its kernel as carrier. -/
lemma high_hull (hv : A.Probe v)
    (hw : A.Invariant e W) (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
    {D : A.Divisor} (hs : A.Hull e W t D) (he : t < e)
    (Q : Chart G ι) (hq : Q.width = t) :
    A.High v l Q (D Q) := by
  subst t
  have hq := D.nonneg.trans_lt hs.lt
  refine ⟨D.has Q, fun {Z} hz hle => ?_⟩
  have hlim : Tendsto id (𝓝[<] l) (𝓝 l) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine le_of_tendsto (hlim.mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with l' hl
  have hc := h.shrink hv hw hh hq he (D.invariant _) (hs.carrier rfl) (show l' < l from hl)
  obtain ⟨p,s⟩ := h.toProbeLaws.var hv
  have high := (s.viable Q).high_seed l' (D.has Q)
  rw [le_antisymm seed_le (hs.least rfl hc)] at high
  exact high.bound hz hle

variable [A.DivisorLaws]

/-- Given a proper Y at width t, generically no nonzero subdivisor of
the single-epoch slot fits in Y. -/
lemma ev_no_divisor {Q : Chart G ι} {Y} (hy : (A.obj Q).Has Y)
    (hy' : (A.obj Q).size Y < Q.width) (g : Profile G) :
    ∀ᶠ i in cocountable, ∀ D : A.Divisor, D ≤ A.slotDivisor (.single i g) →
      D Q ≤ Y → D.deg = 0 := by
  by_contra hne
  have hbad : ∃ᶠ i in cocountable, ∃ x > 0, ∃ D : A.Divisor, D Q ≤ Y ∧ D.deg = x ∧
      D ≤ A.slotDivisor (.single i g) := by
    refine (not_eventually.mp hne).mono ?_
    intro i hi
    push Not at hi
    obtain ⟨D,hD,hQ,hD'⟩ := hi
    exact ⟨_,D.nonneg.lt_of_ne hD'.symm,D,hQ,rfl,hD⟩
  let q (x : ℝ) := ∃ D : A.Divisor, D Q ≤ Y ∧ D.deg = x
  have h0 : ∃ x, q x := ⟨_, 0, by rw [Divisor.zero_apply]; exact hy.1, rfl⟩
  suffices ∃ y, q y ∧ Q.width < y by
    obtain ⟨_,⟨D,hD,rfl⟩,hd⟩ := this
    have := lt_of_le_of_lt ((A.obj Q).size_mono hD) hy'
    rw [h.size_val, min_lt_iff] at this
    exact this.elim (not_lt_of_ge hd.le) (not_lt_of_ge (le_max_left ..))
  apply Abundance.clear hbad h0
  rintro y ⟨E,hE,rfl⟩ _
  filter_upwards [h.ev_disjoint E g] with i hi
  rintro x _ ⟨D,hD,rfl,hd⟩
  refine ⟨_,le_rfl,E ⊔ D,?_,?_⟩
  · rw [E.sup_apply D h.toScene]
    exact sup_le hE hD
  · have hi' : E ⊓ D = 0 := (hi.mono_right hd).eq_bot
    rw [← Divisor.deg_add, ← Divisor.sup_add_inf, hi', add_zero]

omit [A.DivisorLaws] in
lemma universal_carrier (hv : A.Probe v) (hw : A.Invariant e W)
    (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
    {l'} (hl : l' < l)
    {Q : Chart G ι} (hq : 0 < Q.width) (he : Q.width < e) :
    A.Carrier e W Q (A.seed v l' Q (A.whole Q)) :=
  h.shrink hv hw hh hq he (h.inv_whole _) (h.carrier_hi hw hq he) hl

variable [A.SecantLaws]

lemma avoidance (hv : A.Probe v) (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
    {l'} (hl : l' < l)
    {Q : Chart G ι} (he : 2*Q.width < e)
    (hy : (A.obj Q).size (A.seed v l' Q (A.whole Q)) < Q.width)
    (g : Profile G) (hg : g.mass < Q.width) :
    ∀ᶠ i in cocountable, A.Avoids e W Q.width (.single i g) := by
  -- Enlarge W's images to the large seed, which admits a carrier inside Y.
  let R := A.seedlings v l A.whole
  obtain ⟨p,s⟩ := h.toProbeLaws.var hv
  have ht := g.mass_nonneg.trans_lt hg
  let Y := A.seed v l' Q (A.whole Q)
  have hy' : (A.obj Q).Has Y :=
    ((s.viable Q).high_seed l' ((h.inv_whole _).has rfl)).has
  filter_upwards [h.ev_no_divisor hy' hy g] with i hi
  let F : MP G ι := Finsupp.single i g
  let D := A.slotDivisor F
  have hd : D.deg = F.mass := A.deg_slotDivisor F
  let e' := e - Q.width + F.mass
  have hr : D.deg < e'-Q.width := by dsimp [e']; linarith
  have he' := sub_pos.mp (D.nonneg.trans_lt hr)
  have hR : A.Invariant e' R := s.seed_invariant (h.inv_whole _) _
  have hc : A.Carrier e' R Q Y := h.universal_carrier hv hR
    (fun P _ => (s.viable P).high_seed l ((h.inv_whole _).has rfl)) hl ht he'
  let K := fun P => R P ⊓ D P
  have hk : A.Invariant e' K := h.invariant_inf hR (D.invariant _)
  obtain ⟨B,hB,hk'⟩ := h.toScene.secant_under hk (fun _ _ => inf_le_right)
    (show D.deg < Q.width by rw [hd, MP.mass_single]; exact hg) hr
  have hb := hi B hB (hk'.least rfl (h.carrier_mono hc (fun _ _ => inf_le_left)))
  have hb0 : B = 0 := le_antisymm (DivisorAlgebra.least B hb _) bot_le

  intro P P' hp hp' a ha
  have hh' := (hh P hp).image s ha.horizontal
  have hr' : a.image (W P) ≤ R P' :=
    hh'.le_seed hh'.has.2
  rw [← A.slotDivisor_apply]
  calc
    _ ≤ K P' := inf_le_inf_right _ hr'
    _ ≤ B P' := hk'.contains hp'
    _ = _ := by rw [hb0, Divisor.zero_apply]

lemma hull_free [Uncountable ι] (hv : A.Probe v) (hw : A.Invariant e W)
    (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
    {l'} (hl : l' < l)
    {Q : Chart G ι} (he : 2*Q.width < e)
    (hy : (A.obj Q).size (A.seed v l' Q (A.whole Q)) < Q.width) :
    ∃ D, A.Hull e W Q.width D ∧ D.deg ≤ (A.obj Q).size (A.seed v l' Q (A.whole Q)) := by
  let Y := A.seed v l' Q (A.whole Q)
  obtain ⟨p,s⟩ := h.toProbeLaws.var hv
  have ht := ((s.viable Q).high_seed l'
    ((h.inv_whole _).has rfl)).has.size_nonneg.trans_lt hy
  have he' : Q.width < e := by linarith
  have hc := h.universal_carrier hv hw hh hl ht he'
  let S := {z | ∃ R : Chart G ι, R.width = Q.width ∧ ∃ Z,
    A.Carrier e W R Z ∧ (A.obj R).size Z = z}
  have hz : (A.obj Q).size Y ∈ S := ⟨Q,rfl,Y,hc,rfl⟩
  have hp : 0 ∈ lowerBounds S := by
    rintro _ ⟨_,_,_,hc,rfl⟩
    exact hc.has.size_nonneg
  have hz₁ : 0 ≤ A.carryInf e W Q.width := le_csInf ⟨_,hz⟩ hp
  have hz₂ : A.carryInf e W Q.width ≤ _ := csInf_le ⟨_,hp⟩ hz
  suffices ∃ D, A.Hull e W Q.width D by
    obtain ⟨D,hD⟩ := this
    exact ⟨D,hD,by rw [hD.deg]; exact hz₂⟩
  have hz' := hz₂.trans_lt hy
  refine h.toScene.secant hw ht he' hz' ?_
  intro a ha
  obtain ⟨z,hz,hzt⟩ := exists_between (max_lt ha (sub_pos.mpr hz'))
  rw [max_lt_iff] at hz
  obtain ⟨g,-,hg⟩ := exists_jordan_mass (G := G) hz.2.le
  obtain ⟨i,hi⟩ := (h.avoidance hv hh hl he hy g (by linarith)).exists
  refine ⟨_,?_,?_,hi⟩
  · rw [MP.mass_single, hg]; exact hz.1
  · rw [MP.mass_single, hg]; exact hzt

omit [A.SecantLaws] in
/-- Every subdivisor of the high hull is high in the residual width range. -/
lemma descend_high (hv : A.Probe v) (hw : A.Invariant e W)
    (hh : ∀ P : Chart G ι, P.width = e → A.High v l P (W P))
    {D : A.Divisor} (hs : A.Hull e W t D) (he : t < e)
    {B : A.Divisor} (hb : B ≤ D) {Q : Chart G ι} (hb' : B.deg < Q.width)
    (hr : Q.width-B.deg ≤ t-D.deg) :
    A.High v l Q (B Q) := by
  obtain ⟨P,rfl⟩ := h.chart t
  obtain ⟨_,s⟩ := h.toProbeLaws.var hv
  obtain ⟨a,ha,hb''⟩ := h.toScene.descend hb hb' hr
  rw [← hb'']
  exact (h.high_hull hv hw hh hs he P rfl).image s ha.horizontal

section
omit [A.SecantLaws] [A.DivisorLaws]

lemma probe_gain (f d T) : A.Probe (A.gain f d T) := by
  obtain ⟨P,rfl⟩ := h.chart d
  exact (h.sample_trace (h.inv_cell _ T) f rfl).probe

lemma corner_lower {K} (hk : A.Invariant e K) {Q : Chart G ι} (hq : Q.width = e)
    (hh : A.High (A.gain f d T) l Q (K Q)) :
    l * (A.obj Q).size (K Q) ≤ A.corner f d e (A.cell T) K := by
  rw [h.corner_trace (h.inv_cell _ _) hk f hq]
  obtain ⟨_,s⟩ := h.toProbeLaws.var (h.probe_gain f d T)
  exact (s.viable Q).high_lower hh

end

omit [A.SecantLaws] in
/-- Lower bound descends to every subdivisor of the high hull. -/
lemma lower_descend (hw : A.Invariant e W)
    (hh : ∀ P : Chart G ι, P.width = e → A.High (A.gain f d T) l P (W P))
    {D : A.Divisor} (hs : A.Hull e W t D) (he : t < e)
    {B : A.Divisor} (hb : B ≤ D) {v : ℝ} (hb' : B.deg < v) (hv : v-B.deg ≤ t-D.deg) :
    l*B.deg ≤ A.corner f d v (A.cell T) B := by
  obtain ⟨Q,rfl⟩ := h.chart v
  rw [← h.size_big B hb'.le]
  exact h.corner_lower (B.invariant _) rfl (h.descend_high (h.probe_gain ..) hw hh hs he hb hb' hv)

lemma under {R : A.Divisor} (ht : R.deg < t) (hr : R.deg < e - t)
    {Q : Chart G ι} (hq : Q.width = e) (f d T l) :
    ∃ D : A.Divisor, D ≤ R ∧
      (A.obj Q).size (A.seed (A.gain f d T) l Q (R Q)) ≤ D.deg ∧
      ∀ B : A.Divisor, B ≤ D → ∀ v : ℝ, B.deg < v → v-B.deg ≤ t-R.deg →
        l*B.deg ≤ A.corner f d v (A.cell T) B := by
  subst e
  obtain ⟨p,s⟩ := h.toProbeLaws.var (h.probe_gain f d T)
  have he := sub_pos.mp (R.nonneg.trans_lt hr)
  have hw := s.seed_invariant (R.invariant Q.width) l
  obtain ⟨D,hD,hs⟩ := h.toScene.secant_under hw (fun _ _ => seed_le) ht hr
  refine ⟨D,hD,?_,?_⟩
  · rw [← h.size_big D (hs.lt.trans he).le]
    exact (A.obj Q).size_mono (hs.contains rfl)
  intro B hb v hv hv'
  exact h.lower_descend hw (fun P _ => (s.viable P).high_seed l (R.has P)) hs he hb hv
    (hv'.trans (by gcongr; exact Divisor.deg_mono hD))

lemma free [Uncountable ι] {P Q : Chart G ι} (hq : Q.width = t) (he : 2*t < P.width)
    {l'} (hl : l' < l)
    (hy : (A.obj Q).size (A.seed (A.gain f d T) l' Q (A.whole Q)) < t) :
    ∃ D : A.Divisor,
      (A.obj P).size (A.seed (A.gain f d T) l P (A.whole P)) ≤ D.deg ∧
      D.deg ≤ (A.obj Q).size (A.seed (A.gain f d T) l' Q (A.whole Q)) ∧
      l*D.deg ≤ A.corner f d t (A.cell T) D := by
  subst t
  obtain ⟨p,s⟩ := h.toProbeLaws.var (h.probe_gain f d T)
  have hw := s.seed_invariant (h.inv_whole P.width) l
  have hh (R : Chart G ι) (_ : R.width = P.width) :=
    (s.viable R).high_seed l ((h.inv_whole _).has rfl)
  obtain ⟨D,hs,hd⟩ := h.hull_free (h.probe_gain ..) hw hh hl he hy
  have he' : Q.width < P.width := by linarith [D.nonneg.trans_lt hs.lt]
  refine ⟨D,?_,hd,h.lower_descend hw hh hs he' le_rfl hs.lt le_rfl⟩
  rw [← h.size_big D (hs.lt.trans he').le]
  exact (A.obj P).size_mono (hs.contains rfl)

end GainReady
end Slots

class GainTheory [Zoom] [ZoomGeometry] : Prop where
  gainReady {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Uncountable ι]
    {S : Space} {A : Slots G ι S} [A.DivisorAlgebra] (h : A.Scene) :
    A.GainReady

namespace Slots.Scene
export GainTheory (gainReady)
end Slots.Scene

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
