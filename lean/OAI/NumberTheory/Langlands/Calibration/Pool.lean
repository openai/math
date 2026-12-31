module

public import OAI.NumberTheory.Langlands.Calibration.Color
public import OAI.NumberTheory.Langlands.Calibration.Ultra
import OAI.NumberTheory.Langlands.Hatch
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-!
# Limits of calibrated prices through localizations

A common diagram for ordinary and delayed prices. One price is read through
functors to source prices: after localization of a common domain, it is
a limit in terms of masses and floor readings.

Through this diagram we transfer probes and their Euler charges. The
phase bound ensures finite summation and the slightly widened support
comes from a two-window inequality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open Price _root_.CategoryTheory Limits Filter Topology

variable {A : Ac.{0}} [Tensor A] {I : Type} {C : I → TriCat.{0}} {D : TriCat.{0}}

structure Pool (l : Filter I) (S : ∀ i, ActionA (C i).ac A) (P : ∀ i, Price (C i))
    (T : ActionA D.ac A) (Q : Price D) where
  B : TriCat.{0}
  R : ActionA B.ac A
  f (i) : B ⥤ C i
  e (i) : TriCat.Exact (f i)
  slip (i) : R.Slide (S i) (e i).af
  g : B ⥤ D
  d : TriCat.Exact g
  move : R.Slide T d.af
  frac : ∃ neg, Fractions neg g
  mass (X) : Tendsto (fun i => (P i).mass ((f i).obj X)) l (𝓝 (Q.mass (g.obj X)))
  r (p) (X) : Tendsto (fun i => (P i).r p ((f i).obj X)) l (𝓝 (Q.r p (g.obj X)))
  band (X) : ∃ a b, ∀ᶠ i in l, (P i).Ioc a b ((f i).obj X)


variable [Abel A] [Measured A] [TensorMeasured A] [Law.Calc] {T : ActionA D.ac A}

private def win := Real.sin (Real.pi * (1/16))

omit [Law.Calc] in
private lemma positive : 0 < win :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma two_windows {Q : Price D} {v : D → ℝ} {a b k : ℝ} (hk : 0 ≤ k)
    (w : b - a ≤ 3/2) (h : Probe T v) (s : Supported Q v a b) (bd : Bound Q v k) (X : D) :
    win * v X ≤ k * (Q.r (a-1/8) X + Q.r (b-7/8) X) := by
  induction X using Q.toCuts.induction (show (0:ℝ) < 1/16 by norm_num) with
  | step _ _ _ _ t x y =>
    refine (mul_le_mul_of_nonneg_left (h.triangle t.ext) positive.le).trans ?_
    rw [mul_add]
    refine (add_le_add x y).trans_eq ?_
    rw [Q.r_split _ t,Q.r_split (b-7/8) t]; ring
  | small x y X _ yx band =>
    have nn := Q.r_nonneg (a-1/8) X
    have np := Q.r_nonneg (b-7/8) X
    rcases le_total y a with l|l
    · rw [s.low (Q.low_mono band.2 l), mul_zero]
      positivity
    rcases le_total b x with u|u
    · rw [s.high (Q.high_mono band.1 u), mul_zero]
      positivity
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd X)) positive.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hk
    have le (p : ℝ) (hp : p+1/16 ≤ x) (hu : y ≤ p+1-1/16) : win * Q.mass X ≤ Q.r p X := by
      rw [Q.r_of_icc ⟨Q.high_ge (Q.high_mono band.1 (by linarith)), Q.low_mono band.2
        (by linarith)⟩]
      exact Q.sin_mass_le (by norm_num) (by norm_num)
        ⟨Q.high_ge (Q.high_mono band.1 hp), Q.low_mono band.2 hu⟩
    rcases le_total x (a+3/4) with lt|gt
    · exact (le _ (by linarith) (by linarith)).trans (le_add_of_nonneg_right np)
    · exact (le _ (by linarith) (by linarith)).trans (le_add_of_nonneg_left nn)

variable [Law.EnvelopeAPI]

open Law

lemma Probe.lower {B : TriCat.{0}} {R : ActionA B.ac A} {v : B → ℝ} (h : Probe R v)
    {g : B ⥤ D} {neg} (f : Fractions neg g) (d : TriCat.Exact g) (m : R.Slide T d.af)
    (z : ∀ X, IsZero (g.obj X) → v X = 0) :
    ∃ w, Probe T w ∧ w ∘ g.obj = v := by
  obtain ⟨E, _, _, L, i, r, _, k, len⟩ := h.model
  obtain ⟨G,k',⟨a⟩⟩ := f.cohomDesc d k
    (fun X u => (len_faithful E) _ ((len X).trans (z X u)))
  have gm := ((show R.Slide L i.toAF from ⟨i.movement⟩).iso a.symm).unpre m
    (f.hatch d).toRafter
  let w (Y) := Langlands.len E (G.sample Y)

  have eq (X) : w (g.obj X) = v X := ((Langlands.len E).iso (a.app (B.pack X))).trans (len X)
  refine ⟨w, ⟨?_, L.law.pull G, r.compatible.pull G gm.some,
    (cohom_pull_iff L _).mpr k', fun X => ?_⟩, funext eq⟩
  · intro Y
    obtain ⟨X,⟨i⟩⟩ := f.essSurj.mem_essImage Y
    apply (h.bounded X).subset
    intro n ne zero
    apply ne
    dsimp only at zero
    rw [← eq] at zero
    exact ((Langlands.len E).iso (G.sampleIso ((TriCat.shift_iso i.symm n).some.trans
      (d.shift X n).some.symm))).trans zero
  · rw [TLaw.pull_mass, L.law_mass]

namespace Pool
variable {S : ∀ i, ActionA (C i).ac A} {P : ∀ i, Price (C i)}
  {Q : Price D} {l : Filter I} [l.NeBot] (s : Pool l S P T Q)

include s

lemma lit (h : ∀ i, Lit (S i) (P i)) : Lit T Q := by
  intro p
  refine Probe.descend s.frac.choose_spec s.d s.move ?_ (floor_supported Q p).bounded
    (fun _ _ => Q.r_iso p) (Q.r_low (Q.low_zero _ (isZero_zero _)))
  apply Probe.limit (fun i => (h i p).pull (s.e i) (s.slip i)) _ (s.r p)
  intro X
  apply ((floor_supported Q p).bounded (s.g.obj X)).subset
  intro n hn hz
  exact hn ((Q.r_iso _ (s.d.shift X n).some).trans hz)

variable {v : ∀ i, (C i) → ℝ} {a b k : ℝ}

omit [Law.EnvelopeAPI] [l.NeBot] in
private lemma spin (u : ∀ i, Probe (S i) (v i)) (p : ∀ i, Supported (P i) (v i) a b)
    {w : s.B → ℝ} (U : Ultrafilter I) (hl : ↑U ≤ l)
    (t : ∀ X, Tendsto (fun i => v i ((s.f i).obj X)) U (𝓝 (w X))) (X : s.B) :
    (Function.support (fun n => w (s.B.shift X n))).Finite ∧
    Tendsto (fun i => chi (v i) ((s.f i).obj X)) U (𝓝 (chi w X)) := by
  obtain ⟨c,d,e⟩ := s.band X
  let span := Finset.Icc ⌊a-d⌋ ⌈b-c⌉
  let r (h : s.B → ℝ) := Function.support (fun n => h (s.B.shift X n)) ⊆ span
  have f : ∀ᶠ i in (U : Filter I), r (v i ∘ (s.f i).obj) := by
    apply (e.filter_mono hl).mono
    intro i h n hn
    have nz : v i ((C i).shift ((s.f i).obj X) n) ≠ 0 :=
      fun z => hn (((u i).iso ((s.e i).shift X n).some).trans z)
    refine Finset.mem_Icc.mpr ⟨?_,?_⟩
    · by_contra! z
      have le := (Int.cast_le (R := ℝ)).mpr z.le
      exact nz ((p i).low ((P i).low_mono (((P i).low_shift_int n).mpr h.2)
        (by linarith [Int.floor_le (a-d)])))
    · by_contra! z
      have le := (Int.cast_le (R := ℝ)).mpr z.le
      exact nz ((p i).high ((P i).high_mono (((P i).high_shift_int n).mpr h.1)
        (by linarith [Int.le_ceil (b-c)])))
  have rw' : r w := by
    intro n hn
    by_contra z
    exact hn (tendsto_nhds_unique_of_eventuallyEq (t _) tendsto_const_nhds
      (f.mono fun i h => by_contra fun g => z (h g)))
  refine ⟨span.finite_toSet.subset rw', ?_⟩
  have eq {y} (h : r y) : chi y X = ∑ n ∈ span, (-1)^n * y (s.B.shift X n) :=
    finsum_eq_sum_of_support_subset _ fun _ n => h (mul_ne_zero_iff.mp n).2
  rw [eq rw']
  refine (tendsto_finsetSum span (fun n _ => (t (s.B.shift X n)).const_mul ((-1)^n))).congr'
    (f.mono fun i h => (eq h).symm.trans (congrFun ((u i).chi_pull (s.e i)) X))

omit [l.NeBot] in
lemma stain (u : ∀ i, Probe (S i) (v i)) (p : ∀ i, Supported (P i) (v i) a b)
    (bd : ∀ i, Bound (P i) (v i) k) (hk : 0 ≤ k) (left : 1 ≤ b-a) (wide : b-a ≤ 3/2)
    (U : Ultrafilter I) (hl : ↑U ≤ l) :
    ∃ y, Probe T y ∧ Supported Q y (a-1/8) (b+1/8) ∧ Bound Q y k ∧ ∀ X,
      Tendsto (fun i => chi (v i) ((s.f i).obj X)) U (𝓝 (chi y (s.g.obj X))) := by
  have ex (X) : ∃ z, Tendsto (fun i => v i ((s.f i).obj X)) U (𝓝 z) := by
    have h := (((s.mass X).mono_left hl).const_mul k).eventually_le_const (lt_add_one _)
    have e := h.mono (fun i a => show v i ((s.f i).obj X) ∈ Set.Icc _ _
      from abs_le.mp ((bd i _).trans a))
    obtain ⟨_,_,t⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => v i ((s.f i).obj X)) e
    exact ⟨_,t⟩
  choose w t using ex
  have bnd (X) : |w X| ≤ k * Q.mass (s.g.obj X) :=
    le_of_tendsto_of_tendsto (t X).abs (((s.mass X).mono_left hl).const_mul k)
      (.of_forall fun i => bd i _)
  have spin := s.spin u p U hl t
  have h := Probe.limit (fun i => (u i).pull (s.e i) (s.slip i)) (fun X => (spin X).1) t
  obtain ⟨_,f⟩ := s.frac
  obtain ⟨y,probe,rfl⟩ := h.lower f s.d s.move (fun X z => by
    simpa [Q.mass_of_isZero z] using bnd X)
  have zero (Y) (l : Q.r (a-1/8) Y = 0) (r : Q.r (b-7/8) Y = 0) : y Y = 0 := by
    obtain ⟨X,⟨i⟩⟩ := f.essSurj.mem_essImage Y
    have le := le_of_tendsto_of_tendsto ((t X).const_mul win)
      ((((s.r (a-1/8) X).add (s.r (b-7/8) X)).mono_left hl).const_mul k)
      (.of_forall fun i => two_windows hk wide (u i) (p i) (bd i) _)
    rw [Q.r_iso _ i,Q.r_iso _ i,l,r,add_zero,Function.comp_apply,probe.iso i, mul_zero] at le
    exact le_antisymm (le_of_mul_le_mul_left (le.trans_eq (mul_zero _).symm) positive) (probe.nonneg Y)
  refine ⟨y, probe, ⟨?_,?_⟩, ?_, fun X => ?_⟩
  · intro Y hy
    exact zero _ (Q.r_low hy) (Q.r_low (Q.low_mono hy (by linarith)))
  · intro Y hy
    exact zero _ (Q.r_ge (Q.high_ge (Q.high_mono hy (by linarith))))
      (Q.r_ge (Q.high_ge (Q.high_mono hy (by linarith))))
  · intro Y
    obtain ⟨X,⟨i⟩⟩ := f.essSurj.mem_essImage Y
    rw [← probe.iso i, ← Q.mass_iso i]
    exact bnd _
  · simpa only [probe.chi_pull s.d,Function.comp_apply] using (spin X).2

lemma tint (h : ∀ i, Tint (S i) (P i) (5/8) k (v i)) (hk : 0 ≤ k) :
    ∃ y, Tint T Q (3/4) k y ∧ ∀ X,
      Tendsto (fun i => chi (v i) ((s.f i).obj X)) (Ultrafilter.of l)
        (𝓝 (chi y (s.g.obj X))) := by
  obtain ⟨y,u,p,b,t⟩ := s.stain (fun i => (h i).probe) (fun i => (h i).support)
    (fun i => (h i).bound) hk (by norm_num) (by norm_num) _ (Ultrafilter.of_le l)
  exact ⟨y,⟨u,p.wide (by norm_num) (by norm_num),b⟩,t⟩

lemma color {x : D → ℝ} (h : ∀ i, Color (S i) (P i) (5/8) k (v i)) (hk : 0 ≤ k)
    (iso : ∀ ⦃y z⦄, (y ≅ z) → x y = x z)
    (t : ∀ X, Tendsto (fun i => v i ((s.f i).obj X)) l (𝓝 (x (s.g.obj X)))) :
    Color T Q (3/4) k x := by
  choose a b u v e using h
  obtain ⟨_,u,r⟩ := s.tint u hk
  obtain ⟨_,v,j⟩ := s.tint v hk
  refine ⟨_,_,u,v,funext fun Y => ?_⟩
  obtain ⟨X,⟨i⟩⟩ := s.frac.choose_spec.essSurj.mem_essImage Y
  rw [Pi.sub_apply, ← u.probe.charge.iso i, ← v.probe.charge.iso i, ← iso i]
  exact tendsto_nhds_unique_of_eventuallyEq ((r X).sub (j X))
    ((t X).mono_left (Ultrafilter.of_le l)) (.of_forall fun i => congrFun (e i) _)

end Pool
end OAI.NumberTheory.Langlands.Calibration
