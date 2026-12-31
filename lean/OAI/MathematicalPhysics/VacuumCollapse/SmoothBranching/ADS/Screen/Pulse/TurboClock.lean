module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Coupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.TurboMute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Song

/-!
# Keeping time

We check the preservation of temporal bands through some operations
on sections: extracting overlap data and solving the stationary problem.
Here the point is to pass linear relations (coupons) through the
operators, with their spaces, prices and liftability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Coupon

open ZoomCalc

variable [Zoom]

variable {d : Terms}

section Coord

variable {A X R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [Reps X S] {U : Set X}

theorem MeetsOn.at_point {f : K → X → A} (h : MeetsOn d U f) {x} (hx : x ∈ U) :
    Lifts (fun t => f t x) :=
  h.lifts.comp (.pair .id (.const x)) fun _ ht => ⟨ht, hx⟩

omit [Prices A] [Arcs A] [Cart A] in
theorem HonorsOn.eqOn {f : Index → X → A} (h : HonorsOn d U f) {a i b j c k}
    (law : Law d a i b j c k) : Set.EqOn (a • f i + b • f j) (c • f k) U :=
  fun x hx => h.honors x hx law

end Coord

section Mute
open Neck

variable [IntegrationTheory] [GenericTheory] [ExpansionTheory] [NeckTheory] [FamilyTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Preservation of band by the overlap extraction. -/
theorem MeetsOn.mute {U : Set K} {e : K} {f : K → K → A} (h : MeetsOn d U f)
    (hg : IsGasket gasket) (he : 0 < e) (hu : belt e ⊆ U)
    (hf : ∀ t, Both e (f t)) {p} (hp : ∀ t, ∀ x ∈ belt e, Price p (f t x))
    {x} (hx : 0 < x) (hv : High 0 (e/x) → x ∈ U) :
    Meets d (fun t => Neck.mute e (f t) x) := by
  have hc := h.honors hg
  have hb (i) : Both e (coupons f i) :=
    both_integralZ (μ := (unitZ : MeasureZ K))
      (f := fun u y => i.pay u • f (i.atTime u) y)
      (hf 0).gap (fun u _ => (hf _).const_smul _)
      ((lifts_integrand hg h.lifts i _).mono (Set.prod_mono_right hu))
      ⟨_, fun u _ y hy => (price_pay hg i u).smul (hp _ y hy)⟩
  have ho : Honors d (fun i => Neck.mute e (coupons f i) x) := by
    intro a i b j c k law
    dsimp only
    have hi := (hb i).const_smul a
    have hj := (hb j).const_smul b
    rw [← (hb i).mute_smul he hx, ← (hb j).mute_smul he hx, ← (hb k).mute_smul he hx,
      ← hi.mute_add hj he hx]
    exact (hi.add hj).mute_congr (fun _ hy => hc.honors _ (hu hy) law) he hx
      (fun hy => hc.honors _ (hv hy) law)
  have hl : Lifts (fun i => Neck.mute e (coupons f i) x) :=
    lifts_mute (f := coupons f) (.const _) (fun i _ => hb i)
      (hc.lifts.mono fun _ h' => ⟨trivial, hu h'.2⟩) (fun _ _ => he)
      ⟨p, fun i _ y hy => price_coupon hg (h.at_point (hu hy)) (fun t => hp t y hy) i⟩
      (.const _) (fun _ _ => hx)
      (hc.lifts.comp (f := fun i => (i, x)) (.pair .id (.const x))
        (fun _ h' => ⟨trivial, hv h'.2⟩))
  simpa only [coupons_now hg] using ho.meets hl

end Mute
open AxK Tip
open scoped Matrix

section Symmetry

theorem coupons_symm {f : K → SS.Ten} {x} (h : ∀ t, (f t x).IsSymm) (i) :
    (coupons f i x).IsSymm := by
  let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
  change L (coupon (fun t => f t x) i) = coupon _ i
  rw [← coupon_map, show (fun t => L (f t x)) = _ from funext h]

theorem coupons_even {f : K → SS.Ten} {x} (h : ∀ t, EvenAt (f t) x) (i) :
    EvenAt (coupons f i) x := by
  let L := LinearMap.mulLeftRight K (parityM, parityM)
  change coupon (fun t => f t (parity x)) i = L (coupon (fun t => f t x) i)
  rw [← coupon_map, show (fun t => f t (parity x)) = (fun t => L (f t x)) from funext h]

end Symmetry

section SectionPrices
variable [IntegrationTheory] [GenericTheory] [EarTheory]
variable {p w q : ℝ} {T : K} {k : ℤ} {f : K → SS.Ten}

omit [IntegrationTheory] [GenericTheory] [EarTheory] in
private theorem weighted_pay (hg : IsGasket gasket)
    {a : K} {b : KMat 4 4} (h : Price q (a • b)) (i : Index) (u) :
    Price q (a • (i.pay u • b)) := by
  rw [smul_comm]
  simpa using (price_pay hg i u).smul h

theorem MeetsOn.pipe (h : MeetsOn d (extAF w) f)
    (hg : IsGasket gasket) (ht : Tuned w p T)
    (hf : ∀ t, Pipe w p T k (f t))
    (hq : ∀ t, BoundAF w 0 (- (k : ℝ)) q (f t)) (i) :
    Pipe w p T k (coupons f i) ∧ BoundAF w 0 (-(k : ℝ)) q (coupons f i) := by
  have wt := ht.nonneg'
  simp only [boundAF_iff wt] at hq ⊢
  refine ⟨⟨?_, fun x hx => coupons_symm (fun t => (hf t).symm x hx) i,
    fun x hx => coupons_even (fun t => (hf t).even x hx) i⟩,
    fun x hx => price_smul_coupon hg (h.at_point hx) (fun t => hq t x hx) i⟩
  exact Ear.integral ht (μ := (unitZ : MeasureZ K))
    (fun u _ => (hf _).toEar.const_smul _) (lifts_integrand hg h.lifts i _)
    (fun u _ => (boundAF_iff wt).mpr fun x hx => weighted_pay hg (hq _ x hx) i u)

theorem MeetsOn.pipe_neg_two (h : MeetsOn d (extAF w) f)
    (hg : IsGasket gasket) (ht : Tuned w p T)
    (hf : ∀ t, Pipe w p T (-2) (f t))
    (hq : ∀ t, BoundAF w 0 2 q (f t)) (i) :
    Pipe w p T (-2) (coupons f i) ∧ BoundAF w 0 2 q (coupons f i) := by
  simpa using h.pipe hg ht hf (q := q) (by simpa using hq) i

theorem MeetsOn.chord (h : MeetsOn d punctured f)
    (hg : IsGasket gasket) (hp : 0 ≤ p)
    (hf : ∀ t, Chord p k (f t))
    (hq : ∀ t, InTune k q (f t)) (i) :
    Chord p k (coupons f i) ∧ InTune k q (coupons f i) := by
  refine ⟨⟨?_, fun x hx => coupons_symm (fun t => (hf t).symm x hx) i,
    fun x hx => coupons_even (fun t => (hf t).even x hx) i⟩,
    fun x hx => price_smul_coupon hg (h.at_point hx) (fun t => hq t x hx) i⟩
  exact Note.integral hp (μ := (unitZ : MeasureZ K))
    (fun u _ => (hf _).toNote.const_smul _) (lifts_integrand hg h.lifts i _)
    (fun u _ x hx => weighted_pay hg (hq _ x hx) i u)

end SectionPrices

section Song

variable [IntegrationTheory] [GenericTheory] [EarTheory] [FixTheory] [SongTheory]
variable {p w q : ℝ} {T : K} {f : K → SS.Ten}

/-- The stationary indicial solver preserves the band. -/
theorem MeetsOn.song (h : MeetsOn d (extAF w) f)
    (hg : IsGasket gasket) (ht : Tuned w p T)
    (hf : ∀ t, Pipe w p T (-2) (f t))
    (hq : ∀ t, BoundAF w 0 2 q (f t)) :
    MeetsOn d punctured (fun t => Tip.song T (f t)) := by
  have hc := h.honors hg
  have price := h.pipe_neg_two hg ht hf hq
  have hp (i) := (price i).1
  have honors : Honors d (fun i => Tip.song T (coupons f i)) := by
    intro a i b j c k law
    dsimp only
    have hi := (hp i).smul a
    have hj := (hp j).smul b
    rw [← (hp i).song_smul ht, ← (hp j).song_smul ht, ← (hp k).song_smul ht,
      ← hi.song_add hj ht]
    exact (hi.add hj).song_congr ht (hc.eqOn law)
  have h' : HonorsOn d punctured (fun i => Tip.song T (coupons f i)) :=
    ⟨lifts_song ht (fun i _ => hp i) (fun i _ => (price i).2) hc.lifts,
      fun x _ _ _ _ _ _ _ law => congrFun (honors law) x⟩
  simpa only [coupons_now hg] using h'.meets

end Song

section Dial

private def playKnob (j : K → Knob) (i : Index) : Knob :=
  (coupons (fun t => (j t).1) i, coupon (fun t => (j t).2) i)

private theorem playKnob_point (j : K → Knob) :
    (fun i n => (playKnob j i).point n) = coupons (fun t n => (j t).point n) := by
  funext i n
  exact Prod.ext (coupon_map (LinearMap.fst K K (K × K)) (fun t => (j t).point n) i)
    (coupon_map (LinearMap.snd K K (K × K)) (fun t => (j t).point n) i)

variable [IntegrationTheory] [GenericTheory]
variable {w q : ℝ} {j : K → Knob}

omit [GenericTheory] in
private theorem playKnob_now (hg : IsGasket gasket) (j : K → Knob) (t) :
    playKnob j (Index.now t) = j t :=
  Prod.ext (coupons_now hg (fun u => (j u).1) t) (coupon_now hg (fun u => (j u).2) t)

private theorem honors_playKnob
    (h : MeetsOn d Set.univ (fun t n => (j t).point n)) (hg : IsGasket gasket) :
    HonorsOn d Set.univ (fun i n => (playKnob j i).point n) :=
  playKnob_point j ▸ h.honors hg

private theorem playKnob_ok
    (h : MeetsOn d Set.univ (fun t n => (j t).point n)) (hg : IsGasket gasket)
    (hj : ∀ t, SS.KnobOK w (j t))
    (hq : ∀ t n, Price q ((j t).point n)) (i : Index) :
    SS.KnobOK w (playKnob j i) ∧ ∀ n, Price q ((playKnob j i).point n) := by
  have ha : LiftsOn (Function.uncurry (fun t => (j t).1)) (Set.univ ×ˢ Set.univ) :=
    h.lifts.fst
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (lifts_coupons hg ha).comp (f := fun n => (i, n)) (.pair (.const _) .id)
      (fun _ _ => ⟨trivial, trivial⟩)
  · intro n hn φ hφ hs
    exact arc_integralZ_finite (μ := (unitZ : MeasureZ K))
      (f := fun v u => i.pay u • (j (i.atTime u)).1 (φ v))
      (fun u _ => .smul (.const _) ((hj _).reg.hol n hn hφ hs))
      (fun v _ => (lifts_integrand hg ha i _).comp (f := fun u => (u, φ v))
        (.pair .id (.const _)) (fun _ hu => ⟨hu, trivial⟩))
  · intro n
    exact congrArg (fun f => coupon f i) (funext fun t => (hj t).even n)
  · intro n
    rw [show (playKnob j i).point n = coupon (fun t => (j t).point n) i from
      congrFun (congrFun (playKnob_point j) i) n]
    exact price_coupon hg (h.at_point trivial) (fun t => hq t n) i

end Dial

section Plays

variable {P : Pilot} {p w s q : ℝ} {T : K}
variable {S : SS.Ten → Knob → SS.Ten → Answer}

private theorem playable_smul [EarTheory] {f j g} (h : Playable w p T f j g) (a : K) :
    Playable w p T (a • f) (a • j) (a • g) :=
  ⟨h.bulk.smul a,
    ⟨⟨.smul (.const a) h.screen.reg.lifts,
       fun n hn => .smul (.const a) (h.screen.reg.hol n hn)⟩,
      fun n => congrArg (a • ·) (h.screen.even n)⟩,
    h.corner.smul a⟩

private theorem knob_ext {a b : Knob} (h : ∀ n, a.point n = b.point n) : a = b :=
  Prod.ext (funext fun n => congrArg Prod.fst (h n))
    (congrArg (fun v : K × K × K => v.2) (h (KSph.toSph 0)))

variable [EarTheory]

private theorem honors_play (hs : Plays P w p T s S)
    {f g : Index → SS.Ten} {j : Index → Knob}
    (hf : HonorsOn d (extAF w) f)
    (hj : HonorsOn d Set.univ (fun i n => (j i).point n))
    (hg : HonorsOn d punctured g)
    (hp : ∀ i, Playable w p T (f i) (j i) (g i)) :
    Honors d (fun i => S (f i) (j i) (g i)) := by
  intro a k b l c m law
  dsimp only
  have he : a • j k + b • j l = c • j m :=
    knob_ext fun n => hj.honors n trivial law
  rw [← hs.smul (hp k), ← hs.smul (hp l), ← hs.smul (hp m),
    ← hs.add (playable_smul (hp k) _) (playable_smul (hp l) _), he]
  exact (hs.congr (playable_smul (hp m) _) (hf.eqOn law).symm (hg.eqOn law).symm).symm

/-- Output band, with joint lifts as well. -/
structure PlaysBand (d : Terms) (w : ℝ) (u : K → Answer) : Prop where
  metric : MeetsOn d (extAF w) (fun t => (u t).1)
  knob : MeetsOn d Set.univ (fun t n => (u t).2.1.point n)
  tilt : Meets d (fun t => (u t).2.2)
  lifts_tilt : Lifts (fun t => (u t).2.2)

variable [GenericTheory] [IntegrationTheory]

omit [EarTheory] in
private theorem playsBand_now {u : Index → Answer} (ho : Honors d u)
    (hl : AnswerLifts w Set.univ u) :
    PlaysBand d w (fun t => u (Index.now t)) := by
  have h₁ : HonorsOn d (extAF w) (fun i => (u i).1) :=
    ⟨hl.metric, fun x _ _ _ _ _ _ _ law => congrArg (fun v : Answer => v.1 x) (ho law)⟩
  have h₂ : HonorsOn d Set.univ (fun i n => (u i).2.1.point n) :=
    ⟨hl.knob, fun n _ _ _ _ _ _ _ law => congrArg (fun v : Answer => v.2.1.point n) (ho law)⟩
  have h₃ : Honors d (fun i => (u i).2.2) :=
    fun _ _ _ _ _ _ law => congrArg (fun v : Answer => v.2.2) (ho law)
  exact ⟨h₁.meets, h₂.meets, h₃.meets hl.tilt, hl.tilt.comp lifts_now (Set.mapsTo_univ _ _)⟩

/-- Preservation of band by the full stationary problem. -/
theorem meets_play (hok : IsGasket gasket) (hs : Plays P w p T s S) (ht : Tuned w p T)
    {f g : K → SS.Ten} {j : K → Knob}
    (hf : MeetsOn d (extAF w) f)
    (hj : MeetsOn d Set.univ (fun t n => (j t).point n))
    (hg : MeetsOn d punctured g)
    (hp : ∀ t, Playable w p T (f t) (j t) (g t))
    (hq : ∀ t, PlayPrice w q (f t) (j t) (g t)) :
    PlaysBand d w (fun t => S (f t) (j t) (g t)) := by
  have hf' := hf.honors hok
  have hj' := honors_playKnob hj hok
  have hg' := hg.honors hok
  have pf := hf.pipe_neg_two hok ht (fun t => (hp t).bulk) (fun t => (hq t).bulk)
  have pj := playKnob_ok hj hok (fun t => (hp t).screen) (fun t => (hq t).screen)
  have pg := hg.chord hok ht.nonneg (fun t => (hp t).corner) (fun t => (hq t).corner)
  have hp' (i) : Playable w p T (coupons f i) (playKnob j i) (coupons g i) :=
    ⟨(pf i).1, (pj i).1, (pg i).1⟩
  have ho := honors_play hs hf' hj' hg' hp'
  have hl := hs.lifts (U := Set.univ) (fun i _ => hp' i)
    (fun i _ => ⟨(pf i).2, (pj i).2, (pg i).2⟩) hf'.lifts hj'.lifts hg'.lifts
  simpa only [coupons_now hok, playKnob_now hok] using playsBand_now ho hl

end Plays

end Coupon
end

open ZoomCalc

variable [Zoom]

/-! ## Closed-band test -/

open Polynomial in
private theorem scalar_closed [ArcTheory] {f : K → K} {h : ℝ}
    (hf : ∀ q, h < q → TimeHol q f) : TimeHol h f := by
  intro t
  have ha (q) (hq : h < q) : Arc (fun u => f (t + mon q * u)) :=
    hf q hq t (.add (.const _) (.mul (.const _) .id)) (by
      intro u hu
      change High q (t + mon q * u - t)
      simpa using (Price.mon q).mul_high (show High 0 u from hu))
  have hb : Arc (fun u => f (t + mon h * u)) := by
    intro r hr p
    obtain ⟨P, hP⟩ := ha (h + r/2) (lt_add_of_pos_right _ (half_pos hr)) _ (half_pos hr) p
    refine ⟨P.comp (C (mon (-(r/2))) * X), fun u hu => ?_⟩
    have he := (Price.mon (-(r/2))).mul hu
    rw [show -(r/2) + r = r/2 by ring] at he
    simpa only [eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc,
      ← mon_add, add_neg_cancel_right] using hP _ he
  exact (hb.hol.comp (f := fun u => mon (-h) * (u - t))
    (.mul (.const _) (.sub .id (.const _))) (fun u hu => by
      change High 0 _
      simpa using (Price.mon (-h)).mul_high (show High h (u - t) from hu))).congr fun u _ => by
        dsimp only
        rw [← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul, add_sub_cancel]

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {h : ℝ}

theorem timeHol_closed (hf : ∀ q, h < q → TimeHol q f) : TimeHol h f :=
  TimeHol.coord_iff.mpr fun i => scalar_closed fun q hq => TimeHol.coord_iff.mp (hf q hq) i

variable [TimeTheory] {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem timeHol_iff_LP (lf : Lifts f) :
    TimeHol h f ↔ ∀ q, h < q → LP q f = f :=
  ⟨fun hf _ => hf.LP_id lf, fun hf => timeHol_closed fun q hq =>
    hf q hq ▸ timeHol_LP (q := q) lf⟩

def BandSpec.terms (T : BandSpec) : Coupon.Terms :=
  ⟨T.lower, T.l - T.r, T.h - T.r, {t | Price (-T.β) t}⟩

variable {T : BandSpec}

theorem meets_iff (lf : Lifts f) : Coupon.Meets T.terms f ↔ T.string f :=
  ⟨fun h => ⟨⟨h.gap, (timeHol_iff_LP lf).mpr h.fixed⟩,
      fun t => not_imp_comm.mp (h.off t)⟩,
    fun h => ⟨h.band.gap, (timeHol_iff_LP lf).mp h.band.hol, fun t ht =>
      not_ne_iff.mp fun hn => ht (h.support t hn)⟩⟩

variable {X Y : Type} [Reps X Y] {U : Set X} {g : K → X → A}

theorem Coupon.MeetsOn.string (h : MeetsOn T.terms U g) {x} (hx : x ∈ U) :
    T.string (fun t => g t x) :=
  (meets_iff (h.at_point hx)).mp (h.meets x hx)

theorem meetsOn_terms (hl : LiftsOn (Function.uncurry g) (Set.univ ×ˢ U))
    (hf : ∀ x ∈ U, T.string (fun t => g t x)) : Coupon.MeetsOn T.terms U g :=
  ⟨hl, fun x hx => (meets_iff (hl.comp (f := fun t => (t, x)) (.pair .id (.const x))
      (fun _ ht => ⟨ht, hx⟩))).mpr (hf x hx)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
