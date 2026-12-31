module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit.Deep

/-!
# Reading rectangular certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model} {p : Nat.Primes}

namespace Permit

open Section.Fam
variable {k : PhasePair G p → F} {b : Basin F p} {P : SimpleFunc (PhasePair G p) (Curve b.m)}
variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

theorem expense (jet : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (hk : Allowed R M k) :
    (∀ᵐ z ∂legMeasure G p, R.j p z M.val (k z) ≠ ⊤) ∧
    Integrable (fun z => (R.j p z M.val (k z)).toReal) (legMeasure G p) := by
  obtain ⟨d,dd,v⟩ := hk.rectangle
  let c := ENNReal.ofReal (1 * (d+1*d)^2 / (2*1))
  have h : ∀ᵐ z ∂legMeasure G p, R.j p z M.val (k z) ≤ c := by
    filter_upwards [v] with z hz
    exact ((R.j p z).anti_right ((F.triangle_le_rect p 1 zero_le_one le_rfl _).trans hz.1)).trans_eq
      ((jet.film_model hp z hm).triangle zero_lt_one (show 0 ≤ d+1*d by positivity))
  have fin : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨h.mono fun _ u => ne_top_of_le_ne_top fin u,
    Integrable.of_bound ((Soft.const M.val).gap hk.soft jet hp).ennreal_toReal.aestronglyMeasurable
      c.toReal ?_⟩
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono fin hz

theorem excess_int (jet : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (hk : Allowed R M k) :
    Integrable (excess R M b P k) (legMeasure G p) :=
  ((expense jet hp hm hk).2.const_mul _).sub
    (by
      refine ((P.map fun a => ‖a‖^2).integrable_of_isFiniteMeasure (μ := legMeasure G p)).congr ?_
      exact .of_forall fun z => by rw [SimpleFunc.map_apply])

theorem pass (jet : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (h : Centered R M b) (hk : Allowed R M k) (r : Read R b P k) :
    ∀ᵐ z ∂legMeasure G p, b.Pass R M z (P z) (excess R M b P k z) := by
  obtain ⟨c,bd⟩ := h.bounded
  filter_upwards [full jet hp hm h hk r, h.floats,bd,(expense jet hp hm hk).1,hk.le]
    with z hz v w fin kl
  let a (s : b.m.Index) := (P z).eval s.val
  let Z (s : b.m.Index) := plus p s.val (b.Y z s) (a s) (k z)
  refine ⟨Z, fun s => rolls_plus (v s).rolls _ _, fun s => ⟨?_, ?_⟩, k z, fun s => ?_, fin, ?_⟩
  · exact Trail.zero.transfer (.of_forall fun t =>
      (R.j p z).zero (inf_le_right.trans le_sup_left))
  · refine (((hz s).shift (-(a s))).cast rfl (show _ = 0 by ring)).transfer
      (.of_forall fun t => ?_)
    change R.j p z (M.val ⊓ Z s t) (b.Y z s t) = _
    have le : Z s t ≤ M.val := (housed_plus (w s) kl (a s)).le _
    rw [inf_of_le_right le]
    unfold Z plus a
    dsimp only
    rw [sup_comm, Gap.sup, neg_add_cancel_right, sub_eq_add_neg]
  · refine (R.j p z).zero ?_
    unfold Z plus a
    rw [sub_self, Fam.triangle_zero]
    exact le_sup_right
  · unfold excess
    rw [inner_zero_right]
    exact le_of_eq (by ring)

theorem laws (jet : R.JetLaws) (hm : M.Admissible) : Laws R M where
  integrable {p} hp {k} hk := expense jet hp hm hk
  level h := h.level jet
  pays {S} {t} h {A cost} hc := by
    refine hc.mono fun n hn => ?_
    obtain ⟨d,dest,q⟩ := hn
    choose k ok rd est using q
    let Q (p : S) := (A p).shape.map (n • ·)
    refine ⟨fun p => excess R M (t p) (Q p) (k p),
      fun p => excess_int jet (h.good p) hm (ok p),
      (Finset.sum_le_sum (fun p _ => est p)).trans dest,
      fun p => pass (P := Q p) jet (h.good p) hm (h.center p) (ok p) (rd p)⟩

end Permit

end OAI.NumberTheory.Langlands.BlochKato.Sheets
