module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Force
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Weigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory Filter

variable {ι I K D L : Type}

/-- A record is the product of the records of its coordinates. -/
lemma Reel.record_tuple [CommMonoidWithZero K] {E : I → Type} [Fintype I]
    (c : ι → Point) (f : D → (i : I) → E i) :
    Reel.record (K := K) c f = ∏ i, Reel.record c (fun x => f x i) := by
  funext k
  simp only [Finset.prod_apply, Reel.record_apply]
  let A : Factor Point K D := Factor.record (c k) f
  let B (i : I) : Factor Point K D := Factor.record (c k) (fun x => f x i)
  have ab (i : I) : A * B i = A := by
    have h : A.Holds (c k) f := Factor.holds_record ..
    exact Factor.Holds.mul_record (fun _ _ e => congrFun (h e) i)
  have prod (s : Finset I) : A * ∏ i ∈ s, B i = A := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih => rw [Finset.prod_insert h, ← mul_assoc, ab, ih]
  have holds (i : I) : (∏ i, B i).Holds (c k) (fun x => f x i) :=
    (Factor.holds_record ..).dvd (Finset.dvd_prod_of_mem B (Finset.mem_univ i))
  have ba : (∏ i, B i).Holds (c k) f :=
    fun _ _ e => funext fun i => holds i e
  exact (prod Finset.univ).symm.trans ((mul_comm ..).trans ba.mul_record)

variable {p : Nat.Primes} {P : Page} {s : Shell p}

lemma detector_cast (p : Nat.Primes) (k : ℕ) (P : Page) (s : Shell p) (d : Base) :
    Detector ((Tests.single (DRow.cast p k) (pitch d)).gaze P s)
      (Reel.record (locs fun _ => d) id) where
  persistent := Tests.persistent ..
  enforce {_ _} _ _ {Z F c r} live h dvd := by
    rw [Zoom.play_record] at dvd
    have h' : Z.Holds F (locs (jog c d)) r := (Zoom.holds_record ..).of_dvd dvd
    have m := live.moves (d := -d) h' h (.of_forall fun i => by simp [jog])
    rw [Tests.gaze_single]
    apply Eventually.of_forall
    intro q
    rw [show pitch d q = 0 - pitch (-d) q by simp]
    exact m.gDepth .zero_bound
  safe good h := by
    rw [Zoom.play_record]
    have g := good.record_safe (v := 0) (by rw [jog_zero]; exact h) d
    exact ⟨g.1, sub_nonneg.mp g.2⟩
  free {_ _} _ _ {l F c r} good h g := by
    let x := fun i => ((r i).val : ℤ)
    have eq : (fun i => (x i : ZMod (p.val^k))) = r := by funext i; simp [x]
    rw [Zoom.play_record]
    rw [Tests.gaze_single] at g
    have h' := h
    rw [← eq] at h'
    have dep : ∀ᵐ q ∂s.μ,
        (l.alg F c).GDepth P q k (pitch d q) ((l.eval F c).readZ x) := by
      simpa [Zoom.mic_font, Listener.readZ_eq, x] using g
    have t := (Copy.free s good h' dep).hi
    rw [eq, show (fun i => c i + d) = (fun _ => d) + c from funext fun i => add_comm ..] at t
    exact sub_nonpos.mp t

namespace Detector

variable [AddCommGroup D]

lemma comp {E : Type} [AddCommGroup E]
    {e : Etch p E} {X : Reel Temp (CPlus p) E}
    (det : Detector (e.gaze P s) X)
    (f : D →+ E) :
    Detector ((e.comp f).gaze P s) (Reel.pull f X) := by
  rw [Tests.gaze_comp]; exact det.pull f

lemma concat {e e' : Etch p D} {X Y : Reel Temp (CPlus p) D}
    (det : Detector (e.gaze P s) X) (det' : Detector (e'.gaze P s) Y) :
    Detector ((e.concat e').gaze P s) (X*Y) := by
  rw [Tests.gaze_concat]; exact det.mul det'

lemma many [Fintype I] {e : I → Etch p D} {X : I → Reel Temp (CPlus p) D}
    (det : ∀ i, Detector ((e i).gaze P s) (X i)) :
    Detector ((Tests.many e).gaze P s) (∏ i, X i) := by
  rw [Tests.gaze_many]; exact Detector.prod_univ det

lemma rows (e : Etch p D) [Fintype e.ι] {X : e.ι → Reel Temp (CPlus p) D}
    (det : ∀ i, Detector ((Tests.single (e.row i) (e.threshold i)).gaze P s) (X i)) :
    Detector (e.gaze P s) (∏ i, X i) := by
  refine (Detector.prod_univ det).congr ?_
  simp [Tests.gaze_iff]

lemma cast_record (k : ℕ) (P : Page) (s : Shell p) (d : Base)
    (f : D →+ ZMod (p.val^k)) :
    Detector ((Tests.single ((DRow.cast p k).comp f) (pitch d)).gaze P s)
      (Reel.record (locs fun _ => d) f) := by
  have h := (detector_cast p k P s d).comp f
  rw [Reel.pull_record] at h
  exact h

lemma basis (f : Bits.Format p D) (P : Page) (s : Shell p) (d : Base) :
    Detector ((Tests.basis f (pitch d)).gaze P s) (Reel.record (locs fun _ => d) id) := by
  let : Fintype f.ι := Fintype.ofFinite _
  rw [Reel.record_congr _ (fun _ _ => f.e.injective.eq_iff.symm), Reel.record_tuple]
  let : Fintype (Tests.basis f (pitch d)).ι := inferInstanceAs (Fintype f.ι)
  exact Detector.rows _ (fun i => cast_record _ P s d (f.coord i))

variable [Finite D]

lemma full (hD : Dies p D) (P : Page) (s : Shell p) (d : Base) :
    Detector ((Tests.full p D (pitch d)).gaze P s) (Reel.record (locs fun _ => d) id) := by
  rw [Tests.full_of_dies hD]
  exact .basis ..

/-- Moving a detector while including a record at the new center. -/
lemma shift_record {e : Etch p D} {X : Reel Temp (CPlus p) D}
    (det : Detector (e.gaze P s) X) (hD : Dies p D) (d : Base) :
    Detector ((e.shift (pitch d)).gaze P s)
      (Reel.record (locs fun _ => d) id * Reel.shift (fun _ => d) X) where
  persistent := Tests.persistent ..
  enforce {_ _} _ _ {Z F c t} live h dvd := by
    rw [map_mul,Zoom.play_shift] at dvd
    have rd := dvd.mono fun _ e => dvd_of_mul_right_dvd e
    have g := (full hD P s d).enforce live h rd
    rw [Zoom.play_record] at rd
    have h' : Z.Holds F (locs (jog c d)) t :=
      (Zoom.holds_record ..).of_dvd rd
    have f := det.enforce live h' (dvd.mono fun _ e => dvd_of_mul_left_dvd e)
    rw [Tests.shift, Tests.gaze_concat]
    exact ⟨Tests.move_back _ (live.moves h' h
      (.of_forall fun i => by simp [jog])) f,g⟩
  safe good h := by
    rw [map_mul,Zoom.play_shift,← mul_assoc, Zoom.play_record]
    have r := (full hD P s d).safe good h
    rw [Zoom.play_record] at r
    have v := det.safe r.1 ((Zoom.holds_record ..).mul_left _)
    exact ⟨v.1,r.2.trans v.2⟩
  free {_ _} _ _ {l F c t} good h g := by
    rw [Tests.shift, Tests.gaze_concat] at g
    have r := full hD P s d
    have r1 := r.good good h
    rw [map_mul,Zoom.play_shift,← mul_assoc]
    refine le_trans ?_ (r.free good h g.2)
    rw [Zoom.play_record] at r1 ⊢
    have h' : l.Holds (F * Reel.record (locs (jog c d)) t) (locs (jog c d)) t :=
      (Zoom.holds_record ..).mul_left _
    have b := ((e.boost (pitch d)).persistent P s).extend good.live r1.live h
      (.of_forall fun _ => dvd_mul_right ..) g.1
    have m := r1.live.moves (d := d) (h.mul _) h' (.of_forall fun _ => add_comm ..)
    exact det.free r1 h' (Tests.move e m b)

lemma shift {e : Etch p D} {X : Reel Temp (CPlus p) D}
    (det : Detector (e.gaze P s) X) (hD : Dies p D) (d : Base) :
    Detector ((e.shift (pitch d)).gaze P s)
      (Reel.shift (fun _ => d) (Reel.record 0 id * X)) := by
  rw [map_mul, Reel.shift_record_zero]; exact det.shift_record hD d

end Detector

namespace Detector

/-! ### Standing alone (with a record of the symbol at the center). -/

variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Finite D] [Nonempty D]
variable (l : Lens ι K) (c : ι → Base)
    {X Y : Reel Temp K D} {g h : Gaze K D}

omit [Finite D] [Nonempty D] [IsUltrametricDist K] [CompleteSpace K] in
lemma holds_alone (X : Reel Temp K D) :
    l.Holds (l.play c id (Reel.record 0 id * X)) (locs c) id := by
  rw [map_mul, Zoom.play_record_zero]
  exact (l.holds_record ..).mul _

lemma good_alone (det : Detector g X) :
    l.Good (l.play c id (Reel.record 0 id * X)) := by
  rw [map_mul, Zoom.play_record_zero]
  exact det.good (l.record_id _).1 (l.holds_record ..)

lemma enforces_alone (det : Detector g X) :
    g _ (l.mic (l.play c id (Reel.record 0 id * X)) c id) :=
  det.enforce (det.good_alone l c).live (holds_alone ..)
    (.of_forall fun i => by rw [map_mul,Pi.mul_apply]; exact dvd_mul_left ..)

lemma press_alone_le (det : Detector g X) (det' : Detector h Y) (le : h ≤ g) :
    l.press (l.play c id (Reel.record 0 id * X)) ≤
      l.press (l.play c id (Reel.record 0 id * Y)) := by
  rw [map_mul,map_mul,Zoom.play_record_zero]
  exact det.press_le det' le (l.record_id _).1 (l.holds_record ..)

lemma press_alone_eq (det : Detector g X) (det' : Detector g Y) :
    l.press (l.play c id (Reel.record 0 id * X)) =
      l.press (l.play c id (Reel.record 0 id * Y)) :=
  (det.press_alone_le l c det' le_rfl).antisymm (det'.press_alone_le l c det le_rfl)

end Detector


/-! ## Exact prices -/

variable [AddCommGroup D] {e e' : Etch p D}
variable {X Y : Reel Temp (CPlus p) D}

namespace Tests.Nice

lemma tame (h : e.Nice s) : e.Tame s.μ := tame_of_integrable h.int

lemma weight (h : e.Nice s) :
    Integrable e.weight s.μ :=
  h.tame.integrable

lemma len (h : e.Nice s) (h' : e'.Nice s) :
    Integrable (fun q => Ink.len (e.kernel q) (e'.kernel q)) s.μ := h.tame.integrable_len h'.tame

end Tests.Nice

namespace Detector

section
variable {l : Lens ι (CPlus p)} [Finite L] [Nonempty L]
  {F : Reel ι (CPlus p) L} {z : L → D} {c : ι → Base}

lemma fee_given (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) (old : e'.Nice s) (good : l.Good F)
    (held : l.Holds F (locs c) z)
    (ok : e'.gaze P s _ (l.mic F c z)) :
    l.inc F (l.play c z X) ≤ ∫ q, Ink.len (e'.kernel q) (e.kernel q) ∂s.μ := by
  refine fee (f := id) det nice.lower good held (old.len nice) ?_
  filter_upwards [ok] with q pass
  exact ⟨_,pass,le_rfl⟩

lemma fee_weight (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) (good : l.Good F)
    (held : l.Holds F (locs c) z) :
    l.inc F (l.play c z X) ≤ ∫ q, e.weight q ∂s.μ := by
  simpa [Tests.weight] using det.fee_given nice .empty good held (by simp)

end

variable [Finite D] (l : Lens ι (CPlus p)) (c : ι → Base)

lemma press_upper (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) :
    l.press (l.play c id (Reel.record 0 id * X)) ≤ ∫ q, e.weight q ∂s.μ := by
  rw [map_mul, Zoom.play_record_zero]
  have h := det.fee_weight nice (l.record_id _).1 (l.holds_record (locs c) id)
  rwa [Lens.inc, (l.record_id _).2, sub_zero] at h

private lemma lower_from (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) (det' : Detector (e'.gaze P s) Y) (nice' : e'.Nice s)
    (lb : (∫ q, e'.weight q ∂s.μ) ≤ l.press (l.play c id (Reel.record 0 id * Y))) :
    (∫ q, e.weight q ∂s.μ) ≤ l.press (l.play c id (Reel.record 0 id * X))
      + ∫ q, Ink.len (e'.kernel q) (e.kernel q) ∂s.μ := by
  have ext := det'.fee_given nice' nice (det.good_alone l c)
    (holds_alone ..) (det.enforces_alone ..)
  have mono := (det.safe (det'.good_alone l c) (holds_alone ..)).2
  have eq : (∫ q, e.weight q ∂s.μ) + ∫ q, Ink.len (e.kernel q) (e'.kernel q) ∂s.μ =
      (∫ q, e'.weight q ∂s.μ) + ∫ q, Ink.len (e'.kernel q) (e.kernel q) ∂s.μ := by
    rw [← integral_add nice.weight (nice.len nice'),
      ← integral_add nice'.weight (nice'.len nice)]
    exact integral_congr_ae (.of_forall fun q => Ink.len_swap
      (e.thin _) (e'.thin _))
  rw [Lens.inc, ← map_mul, mul_right_comm, map_mul] at ext
  linarith

private def opp (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D]
    (d : Base) : Etch p D :=
  (Tests.full p D (pitch d)).concat (Tests.full p D (pitch (-d)))

private lemma opp_nice (d : Base) : (opp p D d).Nice s :=
  .concat (.full_pitch d) (.full_pitch (-d))

private lemma opp_kernel (hD : Dies p D) (d : Base) (q : Plane) :
    (opp p D d).kernel q = Ink.slide (max (pitch d q) (pitch (-d) q)) ⊤ := by
  simp only [opp,Tests.kernel_concat, Tests.kernel_full hD]
  rcases le_total (pitch d q) (pitch (-d) q) with le|le
  · rw [max_eq_right le, inf_eq_right.mpr (Ink.slide_anti le _)]
  · rw [max_eq_left le, inf_eq_left.mpr (Ink.slide_anti le _)]

private lemma opp_price (hD : Dies p D) (d : Base) :
    (∫ q, (opp p D d).weight q ∂s.μ) = dist d (-d) * Real.log (Nat.card D) := by
  have eq q : (opp p D d).weight q = Real.log (Nat.card D) / Real.log p *
      max (pitch d q) (pitch (-d) q) := by
    have nn : 0 ≤ max (pitch d q) (pitch (-d) q) := by
      rw [pitch_neg, ← abs_eq_max_neg]
      exact abs_nonneg _
    rw [Tests.weight, opp_kernel hD, Bits.len_slide_top hD,
      posPart_of_nonneg nn]
  simp_rw [eq]
  rw [integral_const_mul, s.integral_max_pitch, ← mul_assoc,
    div_mul_cancel₀ _ (Ink.logp_pos p).ne', mul_comm]

private lemma lower (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) (hD : Dies p D) (d : Base) :
    (∫ q, e.weight q ∂s.μ) ≤ l.press (l.play c id (Reel.record 0 id * X))
      + ∫ q, Ink.len ((opp p D d).kernel q) (e.kernel q) ∂s.μ := by
  have det' := (full hD P s d).concat (full hD P s (-d))
  refine det.lower_from l c nice det' (opp_nice d) ?_
  have pair := l.record_pair (L := D) (x := locs (jog c d)) (y := locs (jog c (-d)))
    (d := dist d (-d)) (by simp only [dist_jog]; exact tendsto_const_nhds)
  have g := det'.good_alone l c
  rw [map_mul, map_mul, Zoom.play_record_zero, mul_comm (Reel.record (locs c) _),
    Zoom.play_record, Zoom.play_record] at g ⊢
  exact (opp_price hD d).le.trans (pair.2.ge.trans (sub_nonneg.mp (pair.1.record_nonneg g)))

/-- Exact price of a detector standing alone with a record. -/
lemma press_alone (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) (hD : Dies p D) :
    l.press (l.play c id (Reel.record 0 id * X)) = ∫ q, e.weight q ∂s.μ := by
  refine (det.press_upper l c nice).antisymm ?_
  obtain ⟨d,hd⟩ := s.exists_opposites
  have t : Tendsto (fun n => ∫ q,
      Ink.len ((opp p D (d n)).kernel q) (e.kernel q) ∂s.μ) atTop (nhds 0) := by
    rw [← integral_zero (G := ℝ) (μ := s.μ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((opp_nice _).len nice).aestronglyMeasurable) nice.weight ?_ ?_
    · intro n
      filter_upwards with q
      rw [Real.norm_of_nonneg (Ink.len_nonneg ..)]
      exact Ink.len_le_top _ (e.thin _)
    filter_upwards [s.ae_region] with q qm
    obtain ⟨b,hb⟩ := (Set.finite_range (fun i => e.threshold i q)).bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hd q qm).eventually_ge_atTop b] with n hn
    rw [opp_kernel hD, Ink.len_zero (e.slide_le_kernel fun i =>
      (hb (Set.mem_range_self i)).trans hn)]
  rw [← add_zero (l.press _)]
  exact ge_of_tendsto (t.const_add _) (.of_forall fun n => det.lower l c nice hD _)


/-- Pair exact formula, i.e. the price used for a contraction test.
For the pointwise horizontal simplifications see `Tests.forward` and
`Tests.backward`. -/
lemma pair (det : Detector (e.gaze P s) X)
    (nice : e.Nice s) (det' : Detector (e'.gaze P s) Y) (nice' : e'.Nice s)
    (hD : Dies p D) (d : Base) :
    let Z := l.play c id (Reel.record 0 id * X *
      Reel.shift (fun _ => d) (Reel.record 0 id * Y))
    l.Good Z ∧ l.press Z = ∫ q, (e.concat (e'.shift (pitch d))).weight q ∂s.μ := by
  rw [mul_assoc]
  have h := det.concat (det'.shift hD d)
  exact ⟨h.good_alone .., h.press_alone l c (nice.concat (nice'.shift_pitch _)) hD⟩

end Detector

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
