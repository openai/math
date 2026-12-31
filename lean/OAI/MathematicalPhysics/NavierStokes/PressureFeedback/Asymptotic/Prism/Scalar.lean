module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Spectrum
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Gate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Disc families graded by angular palettes

These form an algebra closed under pointwise (sequential) limits.
Geometrically, one thinks of the disc parameter as radial in a plane,
and of these families as analytic functions of Cartesian coordinates.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Asymptotic.Prism

open scoped FastCol
open Finset Filter Topology

lemma mem_diamond {n : ℕ} {m : ℤ} :
    m.natAbs ∈ diamond n ↔ |m| ≤ n ∧ Even (m - n) := by
  rw [diamond, mem_filter, mem_range, Nat.lt_succ_iff, ← Int.natCast_natAbs, Int.ofNat_le]
  refine and_congr_right fun _ => ?_
  rw [Int.even_iff]
  omega

private lemma zero_mem {n : ℕ} : 0 ∈ diamond n ↔ Even n := by
  rw [diamond, mem_filter, mem_range, and_iff_right (Nat.succ_pos _), Nat.even_iff]

@[simp] lemma diamond_zero : diamond 0 = {0} := by decide

lemma diamond_mul {n k : ℕ} (i j : ℤ) (hi : i.natAbs ∈ diamond n)
    (hj : j.natAbs ∈ diamond k) : (i + j).natAbs ∈ diamond (n + k) := by
  rw [mem_diamond] at hi hj ⊢
  rw [Nat.cast_add, add_sub_add_comm]
  exact ⟨(abs_add_le ..).trans (add_le_add hi.1 hj.1), hi.2.add hj.2⟩

variable [Scale]

section
variable {f g : 𝓡 → 𝓡 → 𝓡}

lemma scale (h : Prism f) {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    Prism (fun x => f (a * x)) := by
  refine ⟨fun ξ => (h.disc ξ).scale_any ha, fun n => ?_⟩
  simp_rw [fun ξ => dcoeff_scale_any (fun x => f x ξ) a n]
  exact Spectrum.cmul _ (h.coeff n)

lemma center (hf : Prism f) (x : 𝓡) : f 0 x = f 0 0 :=
  Spectrum.constant.mp (diamond_zero ▸ hf.coeff 0) x

lemma add (hf : Prism f) (hg : Prism g) :
    Prism (fun z x => f z x + g z x) where
  disc x := (hf.disc x).add (hg.disc x)
  coeff n := by
    simp_rw [(hf.disc _).dcoeff_add (hg.disc _)]
    exact (hf.coeff n).add (hg.coeff n)

lemma monomial {n : ℕ} {a : 𝓡 → 𝓡} (ha : Spectrum (diamond n) a) :
    Prism (fun z x => z ^ n * a x) where
  disc _ := (Disc.id.pow n).mul (.const _)
  coeff m := by
    simp_rw [← smul_eq_mul, BDisc.dcoeff_monomial]
    by_cases h : m = n
    · simpa [h]
    · simp only [h, ↓reduceIte]
      exact .zero

lemma const (a : 𝓡) : Prism (fun _ _ => a) := by
  simpa using monomial (n := 0) (a := fun _ => a) (by rw [diamond_zero]; exact .const a)

lemma limit {p : ℕ → 𝓡 → 𝓡 → 𝓡} (hp : ∀ n, Prism (p n))
    (h : ∀ z, ‖z‖ < 1 → ∀ x, Tendsto (fun n => p n z x) atTop (𝓝 (f z x))) : Prism f where
  disc x := Disc.of_tendsto (fun n => (hp n).disc x) (fun z hz => h z hz x)
  coeff i := spectrum_iff.mpr (Interpolates.limit
    (fun n => spectrum_iff.mp ((hp n).coeff i))
    (fun x => Disc.tendsto_dcoeff (fun n => (hp n).disc x) (fun z hz => h z hz x) i))

lemma sum {ι : Type} (s : Finset ι) {p : ι → 𝓡 → 𝓡 → 𝓡} (hp : ∀ i, Prism (p i)) :
    Prism (fun z x => ∑ i ∈ s, p i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s h ih => simpa only [sum_insert h] using (hp i).add ih

/-- Palette grading is multiplicative under addition of Taylor degrees. -/
lemma mul (hf : Prism f) (hg : Prism g) : Prism (fun z x => f z x * g z x) := by
  refine limit (fun N => ?_) (fun z hz x =>
    ((hf.disc x).tendsto_trunc hz).mul ((hg.disc x).tendsto_trunc hz))
  simp_rw [smul_eq_mul, sum_mul, mul_sum]
  refine sum _ (fun i => sum _ (fun j => ?_))
  simpa only [pow_add, mul_mul_mul_comm (_ ^ i) (_ ^ j)] using
    monomial ((hf.coeff i).mul (hg.coeff j) diamond_mul)

lemma neg (hf : Prism f) : Prism (fun z x => -f z x) := by
  simpa using (const (-1)).mul hf

lemma congr (hf : Prism f) (e : ∀ z, ‖z‖ < 1 → ∀ x, f z x = g z x) : Prism g :=
  limit (fun _ => hf) (fun z hz x => (e z hz x) ▸ tendsto_const_nhds)

private lemma const_palette (n : ℕ) (a : 𝓡) :
    Spectrum (diamond n) (fun _ => a) ↔ (Odd n → a = 0) := by
  constructor
  · intro h odd
    exact (Spectrum.const a).zero_of_disjoint h
      (by simpa [zero_mem, Nat.not_even_iff_odd] using odd) 0
  · intro h
    rcases Nat.even_or_odd n with he | ho
    · exact (Spectrum.const a).mono (by simpa [zero_mem] using he)
    · rw [h ho]
      exact .zero

lemma even {a : 𝓡 → 𝓡} :
    Prism (fun z _ => a z) ↔ Disc a ∧ ∀ z, ‖z‖ < 1 → a (-z) = a z := by
  constructor
  · intro h
    have d : Disc a := h.disc 0
    refine ⟨d, fun z hz => ?_⟩
    have term (i : ℕ) : (-z) ^ i • dcoeff a i = z ^ i • dcoeff a i := by
      rcases Nat.even_or_odd i with he | ho
      · rw [he.neg_pow]
      · rw [(const_palette ..).mp (h.coeff i) ho, smul_zero, smul_zero]
    refine tendsto_nhds_unique (d.tendsto_trunc (by simpa)) ?_
    simpa only [term] using d.tendsto_trunc hz
  · rintro ⟨d, e⟩
    refine ⟨fun _ => d, fun n => (const_palette ..).mpr (fun ho => ?_)⟩
    have s := dcoeff_scale_any a (-1) n
    simp only [neg_one_mul, dcoeff_congr e, ho.neg_one_pow, neg_one_smul] at s
    exact neg_eq_self.mp s.symm

/-- Exponential decay of probe harmonics, from a bound on the disc. -/
lemma decay {C : ℝ} {z : 𝓡} (hf : Prism f)
    (b : ∀ w, ‖w‖ < 1 → ∀ x, ‖f w x‖ ≤ C) (hz : ‖z‖ < 1) :
    StdBandR (f z) ∧
    (∀ m : ℤ, ‖pcf 1 (fun x => (f z x : 𝓒)) m‖ ≤ C * ‖z‖ ^ m.natAbs) ∧
    ∀ x y, ‖f z x - f z y‖ ≤ C * ‖z‖ := by
  have h x : BDisc (fun w => f w x) C := ⟨fun hr => hf.disc x _ hr, fun hw => b _ hw x⟩
  let F := fun x => (f z x : 𝓒)
  let P n x : 𝓒 := ((∑ i ∈ range n, z ^ i • dcoeff (fun w => f w x) i : 𝓡) : 𝓒)
  have spec n : Spectral (range n) (P n) := by
    simp only [P, map_sum]
    refine .sum (fun i hi => ((hf.coeff i).cmul _).mono (fun j hj => ?_))
    simp [diamond] at hj
    exact mem_range.mpr (hj.1.trans_lt (mem_range.mp hi))
  have err n x : ‖F x - P n x‖ ≤ ‖z‖ ^ n * C := by
    unfold F P
    rw [← map_sub, norm_algebraMap']
    exact (h x).remainder_le _ hz
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const C
  rw [zero_mul] at lim
  have hb : StdBand F := by
    refine ChordBand.closed (fun n => (spec n).band) (Metric.tendstoUniformly_iff.mpr fun ε he => ?_)
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn x
    rw [dist_eq_norm]
    exact (err n x).trans_lt hn
  refine ⟨hb, fun m => ?_, fun x y => ?_⟩
  · change ‖pcf 1 F m‖ ≤ _
    have hp := spec m.natAbs
    rw [mul_comm, ← sub_zero (pcf ..), ← hp.off m (by simp), ← pcf_sub hb.niOn hp.band.niOn]
    exact norm_pcf_le one_ne_zero (hb.niOn.sub hp.band.niOn) (fun x _ => err _ x) _
  · rw [mul_comm]
    simpa using (h x).norm_sub_le_of_dcoeff_eq (n := 1) (h y)
      (by simp; rw [hf.center x, hf.center y]) hz

end

/-!
## Product gradings

The probe grading on symbols, as well as vectors, states and knobs.
We need two types of preservation:

* equivariant continuous linear maps;
* bounded linear graphs (even if only acting on some restricted domain)
  which send one pure absolute frequency to that same frequency. Here
  we don't need equivariance: compatibility of single-mode solves with
  the grading is just a statement on powers of `z` which cannot occur.
-/

/-- Closed spectral subspaces indexed by finite sets of frequencies.
`orbit` is the action by angular shift; we need only its interpolation
characterization of the subspaces. -/
structure Grading (X : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X] where
  tint : Finset ℕ → X → Prop
  orbit : X → 𝓡 → X
  zero {s} : tint s 0
  add {s x y} : tint s x → tint s y → tint s (x + y)
  smul (a : 𝓡) {s x} : tint s x → tint s (a • x)
  mono {s t x} : tint s x → s ⊆ t → tint t x
  closed (s) : IsClosed {x | tint s x}
  separate {s t x} : tint s x → tint t x → Disjoint s t → x = 0
  iff {s x} : tint s x ↔ Interpolates s (orbit x)

namespace Grading

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable (g : Grading X) (h : Grading Y)

def prod : Grading (X × Y) where
  tint s p := g.tint s p.1 ∧ h.tint s p.2
  orbit p a := (g.orbit p.1 a, h.orbit p.2 a)
  zero := ⟨g.zero, h.zero⟩
  add u v := ⟨g.add u.1 v.1, h.add u.2 v.2⟩
  smul a _ _ u := ⟨g.smul a u.1, h.smul a u.2⟩
  mono u e := ⟨g.mono u.1 e, h.mono u.2 e⟩
  closed s := (g.closed s).prod (h.closed s)
  separate u v e := Prod.ext (g.separate u.1 v.1 e) (h.separate u.2 v.2 e)
  iff := by
    intro s x
    rw [g.iff, h.iff]
    simp only [Interpolates, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd, forall_and]

def pi (ι : Type) [Fintype ι] : Grading (ι → X) where
  tint s p := ∀ i, g.tint s (p i)
  orbit p a i := g.orbit (p i) a
  zero _ := g.zero
  add u v i := g.add (u i) (v i)
  smul a _ _ u i := g.smul a (u i)
  mono u e i := g.mono (u i) e
  closed s := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => (g.closed s).preimage (continuous_apply i))
  separate u v e := funext (fun i => g.separate (u i) (v i) e)
  iff := by
    intro s x
    rw [interpolates_family (fun i => ContinuousLinearMap.proj i) (fun _ _ => funext)]
    exact forall_congr' (fun i => g.iff)

lemma map (L : X →L[𝓡] Y)
    (e : ∀ a x, L (g.orbit x a) = h.orbit (L x) a)
    {s x} (hx : g.tint s x) : h.tint s (L x) := by
  apply h.iff.mpr
  simpa only [e] using (g.iff.mp hx).map L

/-- Analytic disc respecting grading. -/
def marked (f : 𝓡 → X) : Prop :=
  Disc f ∧ ∀ n, g.tint (diamond n) (dcoeff f n)

variable [IsUltrametricDist X] [CompleteSpace X] {f : 𝓡 → X}

lemma coeff {s} (hf : Disc f) (u : ∀ z, ‖z‖ < 1 → g.tint s (f z)) (n : ℕ) :
    g.tint s (dcoeff f n) :=
  hf.dcoeff_mem
    { carrier := {x | g.tint s x}
      add_mem' := g.add
      zero_mem' := g.zero
      smul_mem' := fun a _ => g.smul a }
    (g.closed s) u n

lemma marked_map [IsUltrametricDist Y] (L : X →L[𝓡] Y)
    (e : ∀ a x, L (g.orbit x a) = h.orbit (L x) a)
    (hf : g.marked f) : h.marked (fun z => L (f z)) :=
  ⟨hf.1.map L, fun n => by rw [hf.1.dcoeff_map]; exact g.map h L e (hf.2 n)⟩

lemma marked_pi {ι : Type} [Fintype ι] {p : 𝓡 → ι → X} :
    (g.pi ι).marked p ↔ ∀ i, g.marked (fun z => p z i) := by
  have e (hp : Disc p) i n : dcoeff (fun z => p z i) n = dcoeff p n i :=
    hp.dcoeff_map (ContinuousLinearMap.proj i) n
  constructor
  · exact fun hp i => ⟨hp.1.apply i, fun n => by rw [e hp.1]; exact hp.2 n i⟩
  · intro hp
    have d : Disc p := .pi (fun i => (hp i).1)
    exact ⟨d, fun n i => e d i n ▸ (hp i).2 n⟩

variable [IsUltrametricDist Y] [CompleteSpace Y]

lemma marked_prod {p : 𝓡 → X × Y} :
    (g.prod h).marked p ↔ g.marked (fun z => (p z).1) ∧ h.marked (fun z => (p z).2) := by
  have fst (hp : Disc p) n : dcoeff (fun z => (p z).1) n = (dcoeff p n).1 :=
    hp.dcoeff_map (ContinuousLinearMap.fst ..) n
  have snd (hp : Disc p) n : dcoeff (fun z => (p z).2) n = (dcoeff p n).2 :=
    hp.dcoeff_map (ContinuousLinearMap.snd ..) n
  constructor
  · exact fun hp =>
      ⟨⟨hp.1.fst, fun n => by rw [fst hp.1]; exact (hp.2 n).1⟩,
       ⟨hp.1.snd, fun n => by rw [snd hp.1]; exact (hp.2 n).2⟩⟩
  · rintro ⟨u, v⟩
    have d : Disc p := u.1.prodMk v.1
    exact ⟨d, fun n => ⟨fst d n ▸ u.2 n, snd d n ▸ v.2 n⟩⟩

lemma marked_pure (hf : g.marked f) {k : 𝓡 → Y} (hk : Disc k)
    {C : ℝ} (b : ∀ n, ‖dcoeff k n‖ ≤ C * ‖dcoeff f n‖)
    (m : ℕ) (p : ∀ z, ‖z‖ < 1 → g.tint {m} (f z))
    (q : ∀ z, ‖z‖ < 1 → h.tint {m} (k z)) : h.marked k := by
  refine ⟨hk, fun n => ?_⟩
  by_cases e : m ∈ diamond n
  · exact h.mono (h.coeff hk q n) (by simpa)
  · have a := b n
    rw [g.separate (g.coeff hf.1 p n) (hf.2 n) (by simpa),
      norm_zero, mul_zero, norm_le_zero_iff] at a
    rw [a]
    exact h.zero

end Grading

/-! ## The probe grading on symbols. -/

open PressureFeedback NonlinearStack SymbolAlgebra DifferentialLayer

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : World I} (k : I)

def meter (w : World I) (p : Pt I) : w.Sym →L[𝓡] 𝓡 :=
  ⟨(A.eval (w.here p)).toLinearMap, A.continuous_apply _⟩

def slide (w : World I) (a : I → 𝓡) : w.Sym →L[𝓡] w.Sym :=
  ⟨(w.shift a).toLinearMap, w.continuous_shift _⟩

def move (w : World I) (k : I) (a : 𝓡) : w.Sym →L[𝓡] w.Sym :=
  slide w (Pi.single k a)

lemma line_mk (t x θ) (f : w.Sym) (a : 𝓡) :
    line k (t, x, θ) f a = f (w.here (t, x, θ + Pi.single k a)) := by
  simp [line, ea, ← Pi.single_smul]

@[simp] lemma line_zero (p : Pt I) (f : w.Sym) : line k p f 0 = f (w.here p) := by
  simp [line]

lemma meter_move (hw : w.OK) {p} (hp : p ∈ w.S) (f : w.Sym) (a : 𝓡) :
    meter w p (move w k a f) = line k p f a := by
  rcases p with ⟨t, x, θ⟩
  rw [line_mk]
  exact hw.shift_apply _ _ hp

lemma indep_iff (hw : w.OK) {f : w.Sym} :
    A.Indep k f ↔ ∀ p ∈ w.S, ∀ a, line k p f a = f (w.here p) :=
  hw.indep_iff

lemma tint_iff (hw : w.OK) {s} {f : w.Sym} :
    Tint k s f ↔ Interpolates s (fun a => move w k a f) := by
  rw [interpolates_family (fun p : w.S => meter w p.val)
    (fun _ _ e => hw.ext (fun p hp => e ⟨p, hp⟩)), Subtype.forall]
  exact forall_congr' (fun p => forall_congr' (fun hp => by
    simpa only [meter_move k hw hp] using spectrum_iff (s := s) (g := line k p f)))

lemma tint_closed (hw : w.OK) (s) : IsClosed {f : w.Sym | Tint k s f} := by
  refine isSeqClosed_iff_isClosed.mp (fun {u v} h e => (tint_iff k hw).mpr ?_)
  exact Interpolates.limit (fun i => (tint_iff k hw).mp (h i)) (fun a =>
    ((move w k a).continuous.tendsto v).comp e)

def grade (hw : w.OK) (k : I) : Grading w.Sym where
  tint := Tint k
  orbit f a := move w k a f
  zero _ _ := .zero
  add u v p hp := (u p hp).add (v p hp)
  smul a _ _ u p hp := (u p hp).cmul _
  mono u e p hp := (u p hp).mono e
  closed := tint_closed k hw
  separate u v e := hw.ext fun p hp => by
    simpa using (u p hp).zero_of_disjoint (v p hp) e 0
  iff := tint_iff k hw

lemma indep_tint (hw : w.OK) {f : w.Sym} : A.Indep k f ↔ Tint k {0} f := by
  simp only [Tint, Spectrum.constant, line_zero, indep_iff k hw]

lemma tint_mul {s t u} {f g : w.Sym} (hf : Tint k s f) (hg : Tint k t g)
    (h : ∀ m n : ℤ, m.natAbs ∈ s → n.natAbs ∈ t → (m + n).natAbs ∈ u) :
    Tint k u (f * g) :=
  fun p hp => (hf p hp).mul (hg p hp) h

lemma ok_iff {f : 𝓡 → w.Sym} :
    (w.prism k).ok f ↔ Disc f ∧ ∀ p ∈ w.S, Prism (fun z => line k p (f z)) := by
  have along (t x θ) :
      (fun z => line k (t, x, θ) (f z)) = fun z a =>
        f z (w.here (t, x, θ + Pi.single k a)) :=
    funext (fun _ => funext (fun _ => line_mk ..))
  constructor
  · rintro ⟨d, h⟩
    refine ⟨d, ?_⟩
    rintro ⟨t, x, θ⟩ hp
    rw [along]
    exact h t hp.1 x hp.2.1 θ
  · rintro ⟨d, h⟩
    refine ⟨d, fun t ht x hx θ => ?_⟩
    rw [← along]
    exact h _ ⟨ht, hx, trivial⟩

lemma ok_grade (hw : w.OK) {f : 𝓡 → w.Sym} :
    (w.prism k).ok f ↔ (grade hw k).marked f := by
  rw [ok_iff]
  have e (d : Disc f) p n :
      (fun a => dcoeff (fun z => line k p (f z) a) n) = line k p (dcoeff f n) :=
    funext (fun _ => d.dcoeff_map (meter w _) n)
  constructor
  · rintro ⟨d, h⟩
    exact ⟨d, fun n p hp => e d p n ▸ (h p hp).coeff n⟩
  · rintro ⟨d, h⟩
    refine ⟨d, fun p hp => ⟨fun _ => d.map (meter w _), fun n => ?_⟩⟩
    rw [e d]
    exact h n p hp

def stateGrade (hw : w.OK) (k : I) : Grading (State w.Sym) :=
  ((grade hw k).pi _).prod (grade hw k)

def knobGrade (hw : w.OK) (k : I) : Grading (LayerSplice.Knob w.Sym) :=
  ((grade hw k).pi _).prod (stateGrade hw k)

lemma ok_state (hw : w.OK) {f} : (w.prism k).state.ok f ↔ (stateGrade hw k).marked f := by
  rw [stateGrade, Grading.marked_prod, Grading.marked_pi]
  simp only [← ok_grade]
  rfl

lemma ok_knob (hw : w.OK) {f} : (w.prism k).knob.ok f ↔ (knobGrade hw k).marked f := by
  rw [knobGrade, Grading.marked_prod, Grading.marked_pi, ← ok_state]
  simp only [← ok_grade]
  rfl

lemma ok_mul {f g : 𝓡 → w.Sym} (hf : (w.prism k).ok f) (hg : (w.prism k).ok g) :
    (w.prism k).ok (fun z => f z * g z) := by
  rw [ok_iff] at *
  exact ⟨hf.1.mul hg.1, fun p hp => (hf.2 p hp).mul (hg.2 p hp)⟩

lemma ok_const (a : 𝓡) : (w.prism k).ok (fun _ => A.const a) :=
  (ok_iff k).mpr ⟨.const _, fun _ _ => .const _⟩

lemma laws : (w.prism k).Laws where
  zero := ok_const k 0
  add := by
    intro f g hf hg
    rw [ok_iff] at *
    exact ⟨hf.1.add hg.1, fun p hp => (hf.2 p hp).add (hg.2 p hp)⟩
  neg := by
    intro f hf
    rw [ok_iff] at *
    exact ⟨hf.1.neg, fun p hp => (hf.2 p hp).neg⟩
  smul a _ hf := ok_mul k (ok_const k a) hf
  limit := by
    intro f g hf e
    replace hf := fun n => (ok_iff k).mp (hf n)
    rw [ok_iff]
    refine ⟨Disc.of_tendsto (fun n => (hf n).1) e, fun p hp => ?_⟩
    exact limit (fun n => (hf n).2 p hp) (fun z hz _ =>
      ((meter w _).continuous.tendsto _).comp (e z hz))

lemma ok_even (hw : w.OK) {f : 𝓡 → w.Sym}
    (h : ∀ z, ‖z‖ < 1 → A.Indep k (f z)) :
    (w.prism k).ok f ↔ Disc f ∧ ∀ z, ‖z‖ < 1 → f (-z) = f z := by
  rw [ok_iff]
  have e (p) (hp : p ∈ w.S) z hz a := (indep_iff k hw).mp (h z hz) p hp a
  constructor
  · rintro ⟨d, u⟩
    exact ⟨d, fun z hz => hw.ext fun p hp =>
      (even.mp ((u p hp).congr (e p hp))).2 z hz⟩
  · rintro ⟨d, u⟩
    exact ⟨d, fun p hp =>
      (even.mpr ⟨d.map (meter w p), fun z hz => congrArg (meter w p) (u z hz)⟩).congr
        (fun z hz a => (e p hp z hz a).symm)⟩

lemma ok_seed (a : w.Sym) (pal : ∀ t ∈ w.U, ∀ x ∈ w.W, ∀ θ : I → 𝓡,
      Monochrome 1 (fun ξ => a (w.here (t, x, θ + Pi.single k ξ)))) :
    (w.prism k).ok (fun z => z • a) := by
  refine ⟨Disc.id.smul (.const _), fun t ht x hx θ => ?_⟩
  have h := monomial (n := 1) ((Spectrum.single 1).mpr (pal t ht x hx θ))
  simp only [pow_one] at h
  exact h

lemma ok_indep (hw : w.OK) {f : w.Sym} (hf : A.Indep k f) :
    (w.prism k).ok (fun _ => f) :=
  (ok_even k hw (fun _ _ => hf)).mpr ⟨Disc.const _, fun _ _ => rfl⟩

lemma ok_center (hw : w.OK) {f} (hf : (w.prism k).ok f) : A.Indep k (f 0) :=
  (indep_iff k hw).mpr (fun p hp a => by
    simpa using (((ok_iff k).mp hf).2 p hp).center a)

lemma pad {k : I} {f} (hf : (w.prism k).ok f) {t} (ht : t ∈ w.U) (x) (θ : I → 𝓡) :
    Prism (fun z ξ => w.pad (f z) (t, x, θ + Pi.single k ξ)) := by
  by_cases h : x ∈ w.W
  · simp only [World.pad, ite_eq_left h]
    exact hf.along t ht x h θ
  · simp only [World.pad, ite_eq_right h]
    exact const 0

end PressureFeedback.Asymptotic.Prism

end

end OAI.MathematicalPhysics.NavierStokes
