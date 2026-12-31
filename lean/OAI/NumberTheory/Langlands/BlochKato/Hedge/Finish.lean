module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Price

/-!
# Transferring certificates

Adjoining a fitting tube to a recovered trajectory gives no asymptotic gain:
indeed the resulting path still fits in the original tilt and so has
nonnegative tariff pointwise almost everywhere. So we even get Permit.Full.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {c cost : ℝ}

private lemma full_trail [L.NeBot] (deep : L ≤ atTop) (hc : 0 ≤ c)
    {X Y : Strip F p} {s} (f : Here R M p s)
    (x : Level R M L c s X) (y : Box R M c s Y)
    (floats : ∀ᵐ z ∂legMeasure G p, (shadow R M p z).Floats s (Y z) 0)
    (fit : Fits R L s Y X)
    {a} {k : PhasePair G p → F} (ha : 0 ≤ a)
    (hk : Permit.Allowed R M k) (r : Read R M L c s X a k) :
    ∀ᵐ z ∂legMeasure G p, Trail s (fun t =>
      R.j p z (F.triangle p s t (k z)) (Y z (t+a))) 0 0 := by
  let Z := tube M c s a k ⊔ Y
  have v := path_tube f hc hk a
  have path : Path R M c s Y :=
    ⟨y,floats.mono fun _ fl => fl.rolls⟩
  have w : Path R M (max c a) s Z :=
    v.sup (path.mono (le_max_left ..))
  have fit' : Fits R L s Z X :=
    Fits.sup f deep v.toBox.under y.under x.toBox
      (tube_fits f deep hc hk x.toBox ha r) fit
  filter_upwards [floats,w.trail f,w.under.le,w.tariff_nonneg f deep x fit']
    with z fl tr le nn
  let g := R.j p z
  have o : Trail s (fun t => g M.val (Y z t)) 1 0 := fl.total.cast rfl neg_zero
  have diff := o.drop (h := fun t => g (Z z t) (Y z t)) tr
    (Eventually.of_forall fun t => by rw [add_comm, g.add (le t) le_sup_right])
  rw [sub_self] at diff
  have d := diff.nonneg f.pos
  have sh : Trail s (fun t => g (Z z (t+a)) (Y z (t+a))) 0 0 :=
    (diff.shift a).cast rfl (by linarith)
  refine Trail.squeeze f.pos .zero sh (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun t => g.mono_left ?_)
  show F.triangle p s t (k z) ≤ tube M c s a k z (t+a) ⊔ Y z (t+a)
  unfold tube cone
  rw [add_sub_cancel_right]
  exact le_sup_right.trans le_sup_left

variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

private lemma read_const {p : Nat.Primes} {b : Basin F p} (P : Curve b.m)
    (jet : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (h : Centered R M b)
    {k : PhasePair G p → F} (hk : Permit.Allowed R M k)
    (full : ∀ s : b.m.Index, ∀ᵐ z ∂legMeasure G p,
      Trail s.val (fun t => R.j p z (F.triangle p s.val t (k z))
        (b.Y z s (t+P.eval s.val))) 0 0) :
    Permit.Read R b (fun _ => P) k :=
  Permit.read (P := SimpleFunc.const _ P) jet hp hm h hk (ae_all_iff.mpr full)

theorem recovery_of_jet [L.NeBot] (jet : R.JetLaws) (hm : M.Admissible)
    (deep : L ≤ atTop) (hc : 0 ≤ c) : Recovery R M L c := by
  intro S m X x h
  obtain ⟨_,_,cert⟩ := h
  obtain ⟨Y,y⟩ := recovered deep hc jet hm x cert
  refine ⟨Y,y,fun A d h => ?_⟩
  unfold Certificate at h
  refine (h.and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro n ⟨⟨k,v⟩,hn⟩
  let P := n • A.A
  refine ⟨fun p => ∫ z, bill R M (P p) (k p) z ∂legMeasure G p, v.limit,
    fun p => ⟨k p,v.allowed p,?_,le_rfl⟩⟩
  have hp := x.good p
  have f : Prime R M p := ⟨jet,hp,fun z => jet.film_model hp z hm⟩
  have cy := y.centers.center p
  refine read_const (b := trial Y p) (P p) jet hp hm cy (v.allowed p) (fun s => ?_)
  exact full_trail (a := (P p).eval s.val) deep hc (f.here s) (x.level p s) (y.box p s)
    (cy.floats.mono fun _ fl => fl s) (y.agrees p s).2
    (eval_nonneg (shape_pos A hn p) s) (v.allowed p) (v.read p s)

end OAI.NumberTheory.Langlands.BlochKato.Hedge
