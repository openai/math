module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Beams
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Decode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Halo descent

A Halo is the full prime beam in the tangent system at a good
prime, exhibiting contact. If solids descend, we deduce descent
of all Frobenius masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet _root_.MeasureTheory Set

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T : Space} {p : Nat.Primes} {A : Slots G ι S} {C : Slots G ι T}

/-- Triangle cost on a clipped layer. -/
def Lit (A : Slots G ι S) : Prop :=
  ∃ N : Profile G → ℝ → ℝ → ℝ, Market N ∧
    ∀ (P Q : Pack), P.wire ≠ Q.wire → Q.size = 1 →
    ∀ (D : A.Divisor), D.deg < P.size → ∀ f,
      (A.tri P.chart Q.chart f ⊓ D P.chart : Cut S).rk ≤
        N f P.size 1 - N f (P.size-D.deg) 1

lemma pack_lo (h : A.Scene) (P : Pack) : (A.obj P.chart).lo = ⊥ := by
  symm
  apply Cut.eq_of_le_of_rk_ge bot_le
  simp [A.obj_lo, h.mds.rk_atPack, P.size_pos.le]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma pack_one (Q : Pack) (hq : Q.size = 1) :
    (A.obj Q.chart).hi = Cut.unit := by
  have hk : Q.keys = {0} := by
    symm
    apply Finset.eq_of_subset_of_card_le (by simp)
    unfold Pack.size at hq
    simp
    exact_mod_cast hq.le
  simp [A.obj_hi,hk,Cut.axis_singleton_zero]

lemma rk_parent (h : A.Scene) (D : A.Divisor) (P : Pack) (hp : D.deg ≤ P.size) :
    (D P.chart).rk = D.deg := by
  simpa [Ivl.size, pack_lo h] using D.size_eq_deg h.mds (P := P.chart) (by simpa)

lemma bare_div (D : A.Divisor) (P) : (D P).Bare :=
  (A.bare_obj P).has (D.has P)

lemma apart_div (D E : A.Divisor) {P Q : Pack} (h : P.wire ≠ Q.wire) :
    Apart (D P.chart) (E Q.chart) :=
  ⟨_, _, .singleton _, .singleton _, D.supports _, E.supports _, by
    simpa using (show (P.chart : Chart G ι).wire ≠ (Q.chart : Chart G ι).wire from h)⟩

structure Halo (p : Nat.Primes) (φ : G) (A : Slots G ι S)
    extends Beam p inferInstance A where
  touch {P Q : Chart G ι} : P.wire ≠ Q.wire → ∀ {f s t} (hs : MeasurableSet s)
    (ht : MeasurableSet t) {a b}, 0 < a → 0 < b → ContactZone φ f s t a b →
    (A.obj P).rect (A.obj Q) (val (Mask.patch ht b) P)
      (val (Mask.patch hs a) Q) ≤ A.tri P Q f

lemma Beam.sup_nn [A.DivisorAlgebra] {m} (b : Beam p m A)
    {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b.val (x ⊔ y) = b.val x ⊔ b.val y := by
  apply add_right_cancel (b := b.val x ⊓ b.val y)
  rw [Slots.Divisor.sup_add_inf, ← b.inf, ← b.add hx hy, ← b.add
      (hx.trans le_sup_left) (le_inf hx hy), add_comm (x ⊔ y), inf_add_sup]

namespace Halo

variable {φ : G} (H : Halo p φ A)

open Classical in
def patch (c : ℝ) (t : Set (Phase G p)) : A.Divisor :=
  if ht : MeasurableSet t then H.val (Mask.patch ht c) else H.val 0

lemma patch_univ (c) : H.patch c univ = H.val (Mask.const c) := by
  rw [patch,dite_eq_left MeasurableSet.univ]
  congr 1; ext; simp

lemma patch_deg {c} (hc : 0 ≤ c) {t} (ht : MeasurableSet t) :
    (H.patch c t).deg = c * (phaseMeasure G p).real t := by
  rw [patch,dite_eq_left ht,H.deg ((Mask.patch ht).nonneg hc)]
  simp [integral_indicator ht, mul_comm]

lemma deg_all {c} (hc : 0 ≤ c) :
    (H.patch c univ).deg = c * logPrime p := by
  simpa using H.patch_deg hc .univ

def raw (P Q : Pack) (b : ℝ) (s t : Set (Phase G p)) : Cut S :=
  Cut.tensor (H.patch b t P.chart) (H.patch (logPrime p)⁻¹ s Q.chart)

open Classical in
def box (P Q : Pack) (b : ℝ) (s t : Set (Phase G p)) : Cut S :=
  if MeasurableSet s ∧ MeasurableSet t then H.raw P Q b s t else ⊥

lemma image (P : Pack) {Q : Pack} (hq : Q.size = 1) (b) {t} (ht : MeasurableSet t) :
    H.box P Q b univ t = H.patch b t P.chart := by
  rw [box, ite_eq_left ⟨.univ,ht⟩, raw, (H.patch _ univ).full, pack_one Q hq, Cut.tensor_unit]
  simp [H.deg_all (inv_pos.mpr (logPrime_pos p)).le, (logPrime_pos p).ne', hq]

variable [A.DivisorAlgebra]

lemma union {b} (hb : 0 ≤ b) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    H.patch b (s ∪ t) = H.patch b s ⊔ H.patch b t := by
  simp only [patch,dite_eq_left (hs.union ht),dite_eq_left hs,dite_eq_left ht,
    ← H.toBeam.sup_nn ((Mask.patch hs).nonneg hb) ((Mask.patch ht).nonneg hb)]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [indicator,hx,hy,hb]

lemma le_all {b} (hb : 0 ≤ b) {t} (ht : MeasurableSet t) :
    H.patch b t ≤ H.patch b univ := by
  simpa [← H.union hb ht .univ] using
    (le_sup_left : H.patch b t ≤ _ ⊔ H.patch b univ)

lemma rk (h : A.Scene) {b} (hb : 0 ≤ b) {P : Pack} (hp : b * logPrime p ≤ P.size)
    {t} (ht : MeasurableSet t) :
    (H.patch b t P.chart).rk = b * (phaseMeasure G p).real t := by
  rw [rk_parent h, H.patch_deg hb ht]
  apply (Slots.Divisor.deg_mono (H.le_all hb ht)).trans
  simpa [H.deg_all hb]

variable [A.DivisorLaws]

def screen (h : A.Scene) {b} (hb : 0 < b) {P Q : Pack} (hp : b * logPrime p ≤ P.size)
    (hq : Q.size = 1) (d : P.wire ≠ Q.wire) :
    Screen S p φ b where
  box := H.box P Q b
  tri f := A.tri P.chart Q.chart f ⊓ H.patch b univ P.chart
  base := {
    rk := fun ht => by rw [H.image P hq b ht,H.rk h hb.le hp ht]
    union := fun hs ht => by
      rw [H.image P hq b (hs.union ht), H.image P hq b hs, H.image P hq b ht,
        H.union hb.le hs ht, Slots.Divisor.sup_apply _ _ h] }
  left t ht := by
    have ha := (inv_pos.mpr (logPrime_pos p)).le
    refine ⟨(H.patch b t P.chart).rk * (logPrime p)⁻¹,fun hs => ?_,fun hs hu => ?_⟩
    · rw [box, ite_eq_left ⟨hs, ht⟩, raw, Cut.rk_tensor (bare_div ..) (apart_div _ _ d.symm),
        H.rk h ha (by rw [hq,inv_mul_cancel₀ (logPrime_pos p).ne']) hs, mul_assoc]
    · simp only [box, ite_eq_left (And.intro hs ht), ite_eq_left (And.intro hu ht),
        ite_eq_left (And.intro (hs.union hu) ht), raw]
      rw [H.union ha hs hu, Slots.Divisor.sup_apply _ _ h]
      exact Cut.tensor_sup (bare_div ..) (bare_div ..) (apart_div _ _ d) (apart_div _ _ d)
  right s hs := by
    refine ⟨(H.patch (logPrime p)⁻¹ s Q.chart).rk * b,fun ht => ?_,fun ht hu => ?_⟩
    · rw [box, ite_eq_left ⟨hs, ht⟩, raw, Cut.rk_tensor (bare_div ..) (apart_div _ _ d.symm),
        H.rk h hb.le hp ht, mul_comm, mul_assoc]
    · simp only [box, ite_eq_left (And.intro hs ht), ite_eq_left (And.intro hs hu),
        ite_eq_left (And.intro hs (ht.union hu)), raw]
      rw [H.union hb.le ht hu, Slots.Divisor.sup_apply _ _ h]
      exact Cut.sup_tensor (bare_div ..) (apart_div _ _ d.symm) (apart_div _ _ d.symm)
  contact hz := by
    rw [box]
    split
    next hw =>
      obtain ⟨hs,ht⟩ := hw
      refine le_inf ?_ ?_
      · simp only [raw, patch, dite_eq_left ht, dite_eq_left hs]
        apply le_trans _ (H.touch _ hs ht (inv_pos.mpr (logPrime_pos p)) hb hz)
        · exact le_sup_left
        · exact d
      · rw [← Cut.tensor_unit (H.patch b univ P.chart)]
        exact Cut.tensor_mono ((H.le_all hb.le ht).2 _)
          (((H.patch _ _).has _).2.trans_eq (pack_one Q hq))
    next => exact bot_le

end Halo

lemma wide_pair (W : ℝ) : ∃ P Q : Pack, W < P.size ∧ Q.size = 1 ∧ P.wire ≠ Q.wire := by
  obtain ⟨n,hn⟩ := exists_nat_gt W
  refine ⟨⟨n+1,default⟩, ⟨0,default⟩, ?_, Nat.cast_one, ?_⟩
  · exact hn.trans (Nat.cast_lt.mpr n.lt_succ_self)
  · intro h
    cases Pack.wire_injective h

namespace Reflects

open _root_.Filter

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι] [Zoom] [ZoomGeometry]
  [DivisorTheory] [FaceTheory]
  [A.DivisorAlgebra]
variable {s : Cut S → Cut T} (h : Reflects A C s)

lemma descend_parent (E : C.Divisor)
    (w : ∀ ε W : ℝ, 0 < ε → ∃ P : Pack, W < P.size ∧
      ∃ X, dist (E P.chart) (s X) < ε) :
    E ∈ range h.map := by
  apply h.descends_of_approx E
  · intro P d _ hd
    obtain ⟨F,hF,eq⟩ := E.exists_cut h.target (sub_nonneg.mpr hd.le)
    exact ⟨F, by rw [Chart.width_cut,hF,sub_sub_cancel], eq P⟩
  · intro ε W he
    obtain ⟨P,hP,m⟩ := w ε W he
    exact ⟨P.chart, by simpa, m⟩

lemma recover (cost : Lit A) (bot : s ⊥ = ⊥) (meet : ∀ x y, s (x ⊓ y) = s x ⊓ s y)
    (tri : ∀ P Q f, s (A.tri P Q f) = C.tri P Q f)
    {φ : G} (H : Halo p φ C) {b : ℝ} (hb : 0 < b)
    (sol : H.val (Mask.const b) ∈ range h.map)
    {r : Set G} (hr : MeasurableSet r) :
    H.patch b (phaseFrob φ ⁻¹' r) ∈ range h.map := by
  have := h.target.divisorAlgebra
  rw [← H.patch_univ] at sol
  obtain ⟨D,hD⟩ := sol
  obtain ⟨N,m,cost⟩ := cost
  have deg : D.deg = b * logPrime p := by
    simpa [H.deg_all hb.le] using congrArg Slots.Divisor.deg hD
  choose P Q w q d using fun i => wide_pair (max i (b * logPrime p))
  have sz (i) : b * logPrime p < (P i).size := (le_max_right ..).trans_lt (w i)
  let E := fun i => H.screen h.target hb (sz i).le (q i) (d i)
  have val (i f) : (E i).tri f = s (A.tri (P i).chart (Q i).chart f ⊓ D (P i).chart) := by
    rw [meet, tri, ← h.eval,hD]; rfl
  apply h.descend_parent
  intro ε W he
  have hit := Screen.recover (l := atTop) E hb ?_ (P := fun x => x ∈ range s) ⟨⊥, bot⟩
    ?_ ?_ (fun i f => ⟨_,(val i f).symm⟩) hr he
  · obtain ⟨i,hi,_,⟨X,rfl⟩,hx⟩ := ((eventually_ge_atTop W).and hit).exists
    refine ⟨P i, (hi.trans (le_max_left ..)).trans_lt (w i), X, ?_⟩
    rw [← H.image (P i) (q i) b ((continuous_phaseFrob φ).measurable hr)]
    exact hx
  · intro f hf δ hδ
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (last_layer m hf (mul_pos hb (logPrime_pos p)) hδ)
    filter_upwards [eventually_ge_atTop k] with i hi
    rw [val,h.rank]
    apply (cost _ _ (d i) (q i) D (deg.trans_lt (sz i)) f).trans
    rw [deg]
    exact hk _ ((hi.trans (le_max_left ..)).trans (w i).le)
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,h.sup x y⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,meet x y⟩

end Reflects

end OAI.NumberTheory.Langlands.BlochKato.Spines
