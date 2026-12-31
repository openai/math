module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Chorale
public import OAI.NumberTheory.Langlands.BlochKato.SR.Render.Strike
import OAI.NumberTheory.Langlands.BlochKato.SR.Peel
import OAI.Probability.Langlands.CovarianceDiagonalization
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
Attach spot reaction theory to the scores:
single-meter calculus hypotheses and targets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Probability.Langlands

open EN Lab Cal _root_.MeasureTheory _root_.Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


lemma chart_path (run : T.Running) (a : T.R) (P Q : Cov.Point a.ι) :
    Apart T (fun i => T.chart i a P) (fun i => T.chart i a Q)
      (√(speed n)*dist P Q) :=
  run.pat.weighs.metric a.stack P Q

lemma travels (run : T.Running) : Travels T := by
  intro a r u x
  have h : √(speed n)*dist (r.cov 0) (r.cov x.ofLp) = ‖x‖ := by
    refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Cov.Point.dist_nonneg _ _)) (norm_nonneg x)).mp ?_
    rw [mul_pow,Real.sq_sqrt (by unfold speed; positivity)]
    rw [Render.cov,Render.cov,Cov.dist_diag_sq,Fintype.sum_prod_type,Finset.mul_sum,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, sub_zero, sub_sub_cancel_left, even_two.neg_pow,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.norm_eq_abs,sq_abs]
    rw [← mul_assoc,speed_one T,one_mul]
  rw [← h]
  exact (chart_path run ..).congr fun i => (dist_tens_tens_left ..).symm


lemma measured (run : T.Running) : Measured T where
  flat_bound r u x := r.ins_dist run u x
  dial_dist sep M r s := by
    let f := fun x : ℝ => Cov.diag (fun _ : Entries n => x)
    have q := (chart_path run (M.kit n) (f r) (f s)).pow 2
    rw [mul_pow,Real.sq_sqrt (by unfold speed; positivity),Cov.dist_diag_sq,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,speed_one T,one_mul] at q
    apply ((sep.pow 2).add q).sqrt.congr
    intro i
    simp only
    rw [← dist_tens_sq,Real.sqrt_sq dist_nonneg]
    rfl


variable {ι : Type}

/-- Meter port action by translations. -/
def Moves (Y : ALab finiteKit) {R : Type} [AddCommGroup R] (p : Port Y ι R) :=
  ∀ v, ∃ d : Y, ∀ x, p.shift x v = x + d

lemma moves_right (Y : ALab finiteKit) {R : Type} [CommRing R] [Finite R]
    [Finite ι] :
    Moves (Y.prod (ALab.ofFinite (ι → R))) (Port.right (m := ι) (R := R)) :=
  fun v => ⟨(0,v),fun x => Prod.ext (add_zero x.1).symm rfl⟩

lemma Pipe.temper {Y Z : ALab finiteKit} {f : Y → Z} (h : Pipe Y Z f)
    {R : Type} [AddCommGroup R] {p : Port Y ι R} (move : Moves Y p)
    {c d} (hc : 0 ≤ c) (le : c ≤ d) :
    Tempered p d (Tone.single (A := Y.lab) f c) where
  bounds x y := by
    rw [Tone.single]
    split
    · exact ⟨le_rfl,hc.trans le⟩
    · exact ⟨hc,le⟩
  shift x y v := by
    obtain ⟨_,m⟩ := move v
    rw [m x,m y]
    rw [Tone.single,Tone.single]
    classical
    apply if_congr _ rfl rfl
    rw [h.add,h.add,add_left_inj]


namespace Bus
variable {A : Venue T} (b : Bus A)

abbrev vigil : Vigil A b.Ω where
  e := b.eye
  μ := b.μ
  mass := b.mass

abbrev lamp := b.vigil.lamp

abbrev song (_w : b.Spot) (t : Paint T a b.Ω)
    (i : Sigma b.Ω) := t i.1 i.2

variable {b}
  {t : Paint T a b.Ω} {c : b.Weight}
  (v : b.vigil.Valid) (tt : Badge t c)
include v tt

lemma song_fit (w : b.Spot) (p : ∀ i, Port (T.plus i.1 a) ι ((lamp b w).Letter i))
    (move : ∀ i, Moves (T.plus _ a) (p i)) :
    Fits w.f (b.lamp w).X p (b.song w t) (b.val w c) where
  good := Eventually.of_forall fun _ => (tt.cool v.venue.toRunning ..).good
  temp := by
    obtain ⟨d,_,h⟩ := (tt.tour v.venue.toRunning).cool
    exact ⟨d, Eventually.of_forall fun _ => (h ..).temp⟩
  bdd := by
    obtain ⟨d,_,h⟩ := (tt.tour v.venue.toRunning).cool
    exact ⟨d, Eventually.of_forall fun _ => (h ..).speed⟩
  tempered d lt := by
    filter_upwards [(tt.light.tame.tendsto w).eventually_le_const lt] with i hi
    obtain ⟨hc,_,h,e⟩ := tt.count i.1 i.2
    rw [song,e]
    exact h.temper (move i) hc hi

lemma sing_one [Hearing] [Compression] (w : b.Spot) (u : T.Rep a)
    (M : Gauge T) (x : ℝ) :
    let f := fun s => b.heard t w (dial u M) (dial u (warmBy M (s*x)))
    ConcaveOn ℝ Set.univ f ∧ HasDerivAt f (b.beat t w u M * x) 0 := by
  let l := b.lamp w
  let U (i : Sigma b.Ω) := u i.1
  have mould := (v.spot w).right (M.kit n).stack U
  have fit := song_fit v tt w (ι := Entries n) (fun _ => Port.right)
    (fun i => moves_right (T.reg _ a))
  have r := readout (mould.response fit) (v.spot w).rate.pos
  let F := l.snap (fun i Q => U i ⊗ₑ l.loom i (M.kit n).stack Q) (b.song w t)
  let z : Entries n → ℝ := fun _ => M.r
  have e (s) : b.heard t w (dial u M) (dial u (warmBy M s)) =
      F (Cov.diag (fun j => z j - s)) * speed n - F (Cov.diag z) * speed n :=
    w.eval_eq (mould.sees fit.toModerate _ _)
  have d : HasDerivAt (fun s => b.heard t w (dial u M) (dial u (warmBy M s)))
      (tally (speed n) F z id) 0 := by
    simp only [e]
    exact (r.all z).sub_const _
  have d' : HasDerivAt (fun s => b.heard t w (dial u M) (dial u (warmBy M s)))
      (b.beat t w u M) (0*x) := by
    rw [zero_mul,beat,d.deriv]
    exact d
  constructor
  · simp only [e]
    exact (r.concave z (fun _ => x)).sub (convexOn_const _ convex_univ)
  · simpa using! d'.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const x)

omit tt in
lemma regular [Hearing] [Compression] (h : b.Good) : b.Regular where
  toGood := h
  metric := measured h.venue.toRunning
  peel r d t tt i y x z := by
    obtain ⟨_,_,g⟩ := tt.cool
    exact (r.peel i y x d).J ⟨h.cone i,⟨_,_,h.law i⟩,h.prism i⟩
      (g i z).good (g i z).nonneg z
  play tt := sing_one v tt
end Bus

lemma warmup [Hearing] [Compression] {A : Arena T} (q : A.Stable) : Warmup A where
  toStable := q
  front o side := Bus.regular (q.sideVigil o side) (arm_good q.toGood ..)
  leg o R := Bus.regular (q.legVigil o R) (tape_good q.toGood ..)
  rayBus o _ _ hs f := Bus.regular (q.rayVigil o hs f) (face_good q.toGood o hs f)

lemma entree [Hearing] [Compression] {Y : Sky T} (h : Y.Ready) : Entree Y where
  toReady := h
  intro p := warmup (h.arena p)

/-- Target response lives on the face bus. -/
abbrev wing (r : Render a) (s : ℝ) (R : Ribbon T.music) := face r.A r.o s R

variable {r : Render a} {s : ℝ} {R : Ribbon T.music}

abbrev Flies (r : Render a) (s : ℝ) (R : Ribbon T.music) :=
  r.Flew (wing r s R).vigil

lemma Trio.flies {d c j} (h : Trio r d c j)
    (v : r.A.Good) (hs : 0 < s) (fits : r.A.fits (some R))
    {t : ℝ} (ht : 0 ≤ t) (tour : Tour T (r.triad d c j t)) :
    Flies r s R (r.triad d c j t) t := by
  have temp i z : Tempered (r.meterPort i) t (r.triad d c j t i z) :=
    (h i z).temper (moves_right _) ht le_rfl
  obtain ⟨_,a,g⟩ := tour.cool
  exact { toValid := v.rayVigil _ hs fits
          meas := tour.meas
          good := fun i => ae_of_all _ fun z => (g i z).good
          speed := ⟨_,a,fun i => ae_of_all _ fun z => (g i z).speed⟩
          temp := fun i => ae_of_all _ fun z => (temp i z).bounds
          temper := fun i => ae_of_all _ (temp i) }


abbrev chord (t : r.Ray) (w : (wing r s R).Spot) (u : T.Rep a) : r.V :=
  WithLp.toLp 2 (r.strike (wing r s R).vigil t w u)

namespace Flies

variable [Hearing] [Compression] {t : r.Ray} {d : ℝ}
    (h : Flies r s R t d) (w : (wing r s R).Spot) (u : T.Rep a)
include h

lemma sings : (wing r s R).Sings r t w u (chord t w u) := by
  intro x
  let b := wing r s R
  let F Q := r.targetJ b.vigil t w u Q * speed n
  let δ : r.Tag × Entries n → ℝ := fun i => x i.1
  have e (z : ℝ) :
      (wing r s R).heard t w (stage r u 0) (stage r u (z • x)) =
      F (Cov.diag (r.heights - z • δ)) - F (r.cov 0) :=
    w.eval_eq (h.phase w u 0 (z • x).ofLp)
  simp only [e]
  exact ⟨((h.read w u).concave r.heights δ).sub (convexOn_const _ convex_univ),
    ((h.read w u).squad r.heights x).sub_const _⟩

lemma nonneg i : 0 ≤ chord t w u i :=
  (h.read w u).nonneg ..

lemma cap i : chord t w u i ≤ d :=
  (h.read w u).cap ((mul_comm ..).trans (speed_one T)) ..

end Flies
end OAI.NumberTheory.Langlands.BlochKato.SR.Show
