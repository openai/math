module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Price

/-!
# Into slabs from trajectory certificates

The position in the slab obtained by translating Y(t) deeper by a
fits into Y(t+a); they agree in slab units by comparison using a
rectangle. Thus the full-asymptotic read on trajectories gives
the slab read.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {c : ℝ}

variable {Y : Strip F p} {s a : ℝ}

lemma residue (f : Here R M p s) (hc : 0 ≤ c) (ha : 0 ≤ a) (z)
    (h : (shadow R M p z).Floats s (Y z) 0)
    (b : Housed M p s c (Y z)) :
    (∀ t, shift M c s Y a z t ≤ Y z (t+a)) ∧
    Trail s (fun t => R.j p z (Y z (t+a)) (shift M c s Y a z t)) 0 0 := by
  have le t : shift M c s Y a z t ≤ Y z (t+a) := by
    refine sup_le ?_ ?_
    · simpa using h.rolls.step t ha (le_refl (0:ℝ))
    · rw [add_right_comm]; exact (b _).1
  refine ⟨le,?_⟩
  let g := R.j p z
  have lo := h.total.shift a
  have hi := ((Trail.line f.pos ha).shift (c+a)).add h.total
  have v : Trail s (fun t => g M.val (shift M c s Y a z t)) 1 (-0 + 1*a) := by
    refine Trail.squeeze f.pos lo (hi.cast (by ring) (by ring))
      (Eventually.of_forall fun t => g.anti_right (le t)) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hs := f.pos
    have he : 0 ≤ (t+(c+a))/s := by positivity
    refine (g.triangle _ (F.rect p a ((t+(c+a))/s) M.val) _).trans (add_le_add ?_ ?_)
    · rw [(f.film z).rect ha he, one_mul, mul_comm a]
    · rw [← (f.film z).cut a 0 M.val (Y z t)]
      unfold Fam.rect
      rw [g.trim_sup]
      · exact g.anti_right le_sup_left
      · refine le_trans (F.monoCut_le_triangle p s le_rfl he ?_ M.val) le_sup_right
        rw [zero_add,mul_comm s,div_mul_cancel₀ _ hs.ne',add_assoc]
  exact (v.drop lo (Eventually.of_forall fun t =>
    (g.add (b.le (t+a)) (le t)).symm.trans (add_comm _ _))).cast (sub_self _) (sub_self _)

lemma read_back (f : Here R M p s) (deep : L ≤ atTop)
    (hc : 0 ≤ c) (ha : 0 ≤ a)
    (cent : ∀ᵐ z ∂legMeasure G p, (shadow R M p z).Floats s (Y z) 0)
    (b : Box R M c s Y)
    {k : PhasePair G p → F} (hk : Permit.Allowed R M k)
    (full : ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (F.triangle p s t (k z)) (Y z (t+a))) 0 0) :
    Read R M L c s Y a k := by
  intro l
  let Z : Strip F p := fun z t => Permit.span p (l t) (k z)
  have head : ∀ᵐ z ∂legMeasure G p, ∀ t, Z z t ≤ F.triangle p s t M.val :=
    hk.le.mono fun z h t => (Permit.span_le f.pos (l t)).trans (F.triangle_mono p s t h)
  have soft : Under R M Z :=
    ⟨fun t => hk.soft.span (SimpleFunc.const _ (l t)) f.jet f.good,
      head.mono fun _ h t => (h t).trans (F.triangle_le ..)⟩
  have d := shift_box f hc b ha
  have hs := f.pos
  unfold Fits
  rw [show (0:ℝ) = ∫ _z, (0:ℝ) ∂legMeasure G p by simp]
  refine Tendsto.mono_left (tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2*(c+a)) (Eventually.of_forall fun t =>
      (gap_int f soft d t).aestronglyMeasurable)
    ?_ (integrable_const _) ?_) deep
  · filter_upwards [eventually_gt_atTop (c+a)] with t ht
    have ht0 := lt_of_le_of_lt (by positivity) ht
    filter_upwards [head,d.housed] with z hz h
    rw [Real.norm_of_nonneg (gap_nonneg hs ht0 _)]
    have r := lip f (c := 0) (F.rolls_triangle p s M.val) (fun _ => F.triangle_le ..)
      (fun _ => by rw [add_zero]) (add_nonneg hc ha) t z
    rw [add_zero,max_eq_left (by positivity)] at r
    have g := ((R.j p z).mono (hz t) (h t).1).trans r
    refine (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (by positivity) g) (div_nonneg hs.le ht0.le)).trans ?_
    calc
      _ ≤ s/t * ((c+a) * ((2*t)/s)) := by gcongr; linarith
      _ = _ := by field_simp
  · filter_upwards [full,cent,b.housed] with z wz hz h
    have tr : Trail s (fun t => R.j p z (Z z t) (shift M c s Y a z t)) 0 0 :=
      Trail.squeeze hs .zero
        ((wz.add (residue f hc ha z hz h).2).cast (add_zero _) (add_zero _))
        (Eventually.of_forall fun _ => zero_le)
        (Eventually.of_forall fun t =>
          ((R.j p z).triangle ..).trans (add_le_add
            ((R.j p z).mono_left (Permit.span_le hs (l t))) le_rfl))
    simpa [gap] using tr.limit

variable {S : Finset Nat.Primes} {m : S → Mesh} {X : Strips F m}

lemma common_box (h : Centers R M (trial X)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p s, Box R M c s.val (X p s) := by
  choose c hc using fun p => (h.center p).bounded
  obtain ⟨d,hd⟩ := Set.finite_range c |>.bddAbove
  refine ⟨max d 0,le_max_right ..,fun p s => ⟨(h.center p).soft s,?_⟩⟩
  exact (hc p).mono fun z hz => (hz s).mono ((hd (Set.mem_range_self p)).trans (le_max_left ..))

variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

private lemma full_const {b : Basin F p} (jet : R.JetLaws) (hp : p ∈ B.good)
    (hm : M.Admissible) (h : Centered R M b) (P : Curve b.m)
    {k : PhasePair G p → F} (hk : Permit.Allowed R M k)
    (r : Permit.Read R b (fun _ => P) k) :
    Permit.Full R b (fun _ => P) k :=
  Permit.full (P := SimpleFunc.const _ P) jet hp hm h hk r

lemma back (jet : R.JetLaws) (hm : M.Admissible) (deep : L ≤ atTop)
    (h : Centers R M (trial X)) (hc : 0 ≤ c) (b : ∀ p s, Box R M c s.val (X p s)) :
    Tilt R M L c X ∧
      ∀ A d, Permit.Certificate R M (trial X) (panels X A) d →
        Certificate R M L c X A d := by
  have f (p : S) : Prime R M p := ⟨jet,h.good p,fun z => jet.film_model (h.good p) z hm⟩
  refine ⟨⟨h.good,fun p s => ⟨b p s,?_⟩⟩,?_⟩
  · have path : Path R M c s.val (X p s) :=
      ⟨b p s,(h.center p).floats.mono fun z hz => (hz s).rolls⟩
    have m := (f p).here s
    intro u _
    have ht : tariff R M s.val (X p s) =ᵐ[legMeasure G p.val] 0 := by
      filter_upwards [path.trail m, (h.center p).floats] with z hz hg
      exact (hz.unique (hg s).total).trans neg_zero
    have := path.integral_lim m deep u
    rw [integral_congr_ae (ae_restrict_of_ae ht)] at this
    simpa using this
  intro A d cert
  unfold Permit.Certificate at cert
  refine (cert.and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro n ⟨⟨w,hw,hq⟩,hn⟩
  have one (p : S) : ∃ k, Permit.Allowed R M k ∧
      (∀ s, Read R M L c s.val (X p s) (((n • A.A) p).eval s.val) k) ∧
      (∫ z, bill R M ((n • A.A) p) k z ∂legMeasure G p.val) ≤ w p := by
    obtain ⟨k,hk,r,v⟩ := hq p
    have full := full_const jet (h.good p) hm (h.center p) ((n • A.A) p) hk r
    refine ⟨k,hk,fun s => ?_,v⟩
    exact read_back ((f p).here s) deep hc (eval_nonneg (shape_pos A hn p) s)
      ((h.center p).floats.mono fun _ z => z s) (b p s) hk (full.mono fun _ z => z s)
  choose k hk r v using one
  exact ⟨k,hk,r,le_trans (Finset.sum_le_sum fun p _ => v p) hw⟩

end OAI.NumberTheory.Langlands.BlochKato.Hedge
