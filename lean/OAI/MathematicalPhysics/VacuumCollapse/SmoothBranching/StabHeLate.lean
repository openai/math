module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignBracket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Late
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Late renewal: the annular dispersion argument

Proof of `LateAPI` (He5.2–He6). Uses the algebraic lemmas. We retain the overall strategy, with some changes to the
estimates:

* Compactness arguments and the calculus of error terms use elementary
  nonstandard analysis.
* Concentration is proved in operator norm; intertwinings are used a
  step at a time, and errors propagated with growth bounds allowing
  extra masks.
* We average translations using resolvents. Also, instead of constructing
  fields with prescribed bracket, we just use the reciprocal of a bracket
  to normalize the commutator on a focused state.

### Guide

Fix one large frequency k. Work with n-step strings. Our k-powers are
with respect to ordinary frequency (not log-frequency). There is a
budget much smaller than every positive power cost; it allows factors
like absolute constants, n, and fixed powers thereof, and governs the
symbol estimates we use with moving masks.

We assume:

* good reference dynamics (`Channel`): outside red, trapped rays land
  on bridges. Gaps between visits to a bridge zone have signed
  endpoints with respect to the wall.
* alignment (`Aligned`, `NearBridge`): actual contraction equations
  near bridges, persistence of the nondegenerate transverse tests, and
  the wall implication with a drift.
* weak growth for subwords, and strong decay in case of impossible
  fixed-length itinerary (`Early`).
* one-step intertwining of observables supported near bridges (`Push`).

We need to show strong decay for the whole n-step word. This uses a
split of each step into out, plus, minus. There must, up to negligible
words, be a long run near the bridges (only plus, minus). The
intertwinings of contracting and expanding variables lead to
concentration at its midpoint, which forces decay by uncertainty.

More precisely:

* `Test`: a fixed-length itinerary with coarse zones forces a Window
  condition on its word. First at thickness zero with the reference
  wall, then persistently.
* `localize`: the contraction coefficients are themselves localized,
  including a cutoff at the output after transport to ensure a global
  size bound. We also record a reciprocal bracket symbol.
* `Game`: all the symbol data, including the moving masks. We use a
  wall clock affine in step and wall coordinate. The forward drift does
  not allow going from plus region to minus region in one central step
  (`pair`).
* `Marks` means a quantization with given principal symbol. `Cost`
  tracks k-power costs in operator estimates. "Cheap" means gain of
  k to −0.9 in norm.
* `Flight.through`: pushing a test through a step is exact up to cheap
  errors. Uses both outer window factors. Also, applying observations
  after a step, if they have symbol zero in the relevant zone, gives
  only cheap errors (`Flight.erase`). These yield cheap errors in the
  concentration identities, and a plus-minus pair has cheap product.
* `Flight.cross`: let F end with a central step, and suppose that F
  and G focus in complementary variables: XF and GY are small.
  Use commutator C = i[X,Y], gaining a derivative, and a reciprocal D,
  losing a derivative but cut off in a slightly wider frequency band so
  bounded by k to power 1.04 (up to budget). Also DC acts like identity
  on F (up to small errors by `erase`). This gives decay on the product
  GF by the abstract uncertainty estimate. There, using notation Y for
  iY (so skew), we study R = (1 − tY)⁻¹. Then

      F* D [X,R] F = t F* D R C R F ≈ t F* R² F.

  This makes F* R² F small in a range of t (using focus when X is
  next to F; other terms controlled by boundedness of R and commutator
  estimates). But R² is the derivative of tR. Thus F* R F itself is
  small at large t in that range; so too is RF by taking the Hermitian
  part. This suffices since GR ≈ G.
* `Scenario.arena`: put everything together in a finite game. Its
  hypotheses hold simultaneously (nonstandardly, for all words and
  indices). In particular a failed Window means we have an impossible
  fixed-length coarse itinerary, so we have the desired word bound then.
  Now the finite game argument applies, and we are done.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace He.Late
open scoped Extensions.Matrix RealArith Ultra.Grow

open Set Filter Ultra
open scoped Topology

open Micro Letter
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

local notation "Z" => PS 3
local notation "Sym" => Z → ℝ

section

/-! ## Classical finite itinerary test -/

variable {P : ℝ} {p : ℝ → Sym}

structure LiveStep (f : Z → Z) : Prop where
  nz {z : Z} : z.2 ≠ 0 → (f z).2 ≠ 0
  descends : Descends (fun z => sky (f z))

lemma LiveStep.nz_iter {f : Z → Z} (hf : LiveStep f) {z : Z} (hz : z.2 ≠ 0) (i : ℕ) :
    (f^[i] z).2 ≠ 0 := by
  induction i with
  | zero => exact hz
  | succ i ih => rw [Function.iterate_succ_apply']; exact hf.nz ih

lemma LiveStep.near {f : Z → Z} (hf : LiveStep f)
    {z : Z} (hz : z.2 ≠ 0) {x : Hy Z} (hx : Near (𝓝 (sky z)) (sky x)) (i : ℕ) :
    Near (𝓝 (sky (f^[i] z))) (sky (f^[i] x)) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact hf.descends.near (hf.nz_iter hz _) ih

structure Steps (P : ℝ) (p : ℝ → Sym) : Prop where
  forward : LiveStep (hop P p)
  back : LiveStep (hopBack P p)
  inv {z : Z} (hz : z.2 ≠ 0) : hopBack P p (hop P p z) = z

lemma Steps.trace (h : Steps P p) {z : Z} (hz : z.2 ≠ 0) {i j : ℕ} (hle : i ≤ j) :
    (hopBack P p)^[i] ((hop P p)^[j] z) = (hop P p)^[j-i] z := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        h.inv (h.forward.nz_iter hz _), ih (by omega), Nat.succ_sub_succ_eq_sub]

variable {O C : Set Sky}

def Short (P : ℝ) (p : ℝ → Sym) (O : Set Sky) (m : ℕ) : Prop :=
  ¬ ∃ z : Z, z.2 ≠ 0 ∧ ∀ i ≤ m, sky ((hop P p)^[i] z) ∈ O

lemma Steps.short (h : Steps P p) (ho : IsClosed O)
    (free : ¬ ∃ z, Trapped P p O z) : ∃ m, Short P p O m := by
  unfold Short
  by_contra! bad
  obtain ⟨m,hm⟩ := exists_near (atTop : Filter ℕ)
  obtain ⟨x,hx⟩ : ∃ x : Hy Z, Ev (x.2 ≠ 0 ∧ ∀ i ≤ m + m, sky ((hop P p)^[i] x) ∈ O) :=
    ev_exists.mp (.of_forall (bad _))
  obtain ⟨z,hz,hlim⟩ := exists_near_sky (hx.mono fun e => h.forward.nz_iter e.1 m)
  refine free ⟨z,hz,fun i => (h.forward.near hz hlim i).closed ho ?_,
    fun i => (h.back.near hz hlim i).closed ho ?_⟩
  · filter_upwards [hx, hm.eventually (eventually_ge_atTop i)] with _ hx hi
    rw [← Function.iterate_add_apply]
    exact hx.2 _ (by omega)
  · filter_upwards [hx, hm.eventually (eventually_ge_atTop i)] with _ hx hi
    rw [h.trace hx.1 hi]
    exact hx.2 _ (by omega)

open Metric (cthickening)

def zone (C : Set Sky) (w : Sym) (ε : ℝ) : Letter → Set Sky
  | .out => (interior C)ᶜ
  | .plus => cthickening ε C ∩ (Live ∩ onSky w ⁻¹' Ici (-ε))
  | .minus => cthickening ε C ∩ (Live ∩ onSky w ⁻¹' Iic ε)

variable {w : Sym}

lemma zone_closed (C : Set Sky) (hw : Descends w) (ε : ℝ) : ∀ e, IsClosed (zone C w ε e)
  | .out => isOpen_interior.isClosed_compl
  | .plus => Metric.isClosed_cthickening.inter
      (hw.continuousOn.preimage_isClosed_of_isClosed compact_live.isClosed isClosed_Ici)
  | .minus => Metric.isClosed_cthickening.inter
      (hw.continuousOn.preimage_isClosed_of_isClosed compact_live.isClosed isClosed_Iic)

def Test (P : ℝ) (p : ℝ → Sym) (V : Set Sky) (m : ℕ) (zones : Letter → Set Sky) : Prop :=
  ∀ v : Word, ∀ z : Z, z.2 ≠ 0 →
    (∀ i < m+2, sky ((hop P p)^[i] z) ∈ zones (v i) ∩ V) → Window m v

lemma test_zero (h : Steps P p) (hc : IsClosed C) (hw : Descends w)
    (gap : Gap P p O C w) {m} (short : Short P p (O \ interior C) m) :
    Test P p O m (zone C w 0) := by
  classical
  intro v z hz path
  let x (i : ℕ) := sky ((hop P p)^[i] z)
  have oo (i) (hi : i < m+2) : x i ∈ O := (path i hi).2
  have out (i) (hi : i < m+2) (he : v i = .out) : x i ∉ interior C := by
    have t := (path i hi).1
    rw [he] at t
    exact t
  have remove : cthickening 0 C ⊆ C := by rw [Metric.cthickening_zero, hc.closure_eq]
  obtain ⟨n,hn,hc⟩ : ∃ n ≤ m, x n ∈ interior C := by
    by_contra! bad
    exact short ⟨_,hz,fun i hi => ⟨oo _ (by omega),bad i hi⟩⟩
  constructor
  · exact ⟨n,by omega,fun he => out n (by omega) he hc⟩
  · intro hp h1
    have hits : ∃ j, 0 < j ∧ j < m+2 ∧ x j ∈ interior C := by
      by_contra! bad
      refine short ⟨_,h.forward.nz hz,fun i hi => ?_⟩
      rw [← Function.iterate_succ_apply]
      exact ⟨oo _ (by omega),bad _ (by omega) (by omega)⟩
    let j := Nat.find hits
    obtain ⟨hj0,hj,hx⟩ := Nat.find_spec hits
    have hj1 : j ≠ 1 := by rintro he; exact out 1 (by omega) h1 (he ▸ hx)
    have a := (path 0 (by omega)).1
    rw [hp] at a
    have neg := (gap z hz j (by omega) (fun i hi => oo i (by omega))
      (remove a.1) (interior_subset hx)
      (fun i hi hij he => Nat.find_min hits hij ⟨hi,by omega,he⟩)).1
    apply neg.not_ge
    rw [← hw.val hz, ← neg_zero (G := ℝ)]
    exact a.2.2
  · intro hm h1
    let j := Nat.findGreatest (fun i => x i ∈ interior C) m
    have hj : j ≤ m := Nat.findGreatest_le _
    have hx : x j ∈ interior C :=
      Nat.findGreatest_spec (P := fun i => x i ∈ interior C) hn hc
    have hj1 : j ≠ m := by rintro he; exact out m (by omega) h1 (he ▸ hx)
    have a := (path (m+1) (by omega)).1
    rw [hm] at a
    have g := gap _ (h.forward.nz_iter hz j) (m+1-j) (by omega)
    simp only [← Function.iterate_add_apply, Nat.sub_add_cancel (show j ≤ m+1 by omega)] at g
    have pos := (g (fun _ hi => oo _ (by omega)) (interior_subset hx) (remove a.1)
      (fun i hi hij he => (show ¬ i+j ≤ j by omega) (Nat.le_findGreatest (by omega) he))).2
    apply pos.not_ge
    rw [← hw.val (h.forward.nz_iter hz _)]
    exact a.2.2

lemma limit_closed {ε : Hy ℝ} (h : Near (𝓝 0) ε)
    {x : Hy Sky} {x₀ : Sky} (hx : Near (𝓝 x₀) x) (hc : Ev (x ∈ cthickening ε C)) :
    x₀ ∈ cthickening 0 C :=
  Metric.mem_cthickening_iff.mpr
    ((hx.map_nhds Metric.continuous_infEDist.continuousAt).le
      (h.map_nhds ENNReal.continuous_ofReal.continuousAt)
      (hc.mono Metric.mem_cthickening_iff.mp))

lemma limit_zone (hw : Descends w) {ε : Hy ℝ} (h : Near (𝓝 0) ε)
    {x : Hy Sky} {x₀ : Sky} (hx : Near (𝓝 x₀) x)
    {e : Letter} (hz : Ev (x ∈ zone C w ε e)) : x₀ ∈ zone C w 0 e := by
  have transfer (hl : Ev (x ∈ Live)) :
      x₀ ∈ Live ∧ Near (𝓝 (onSky w x₀)) (onSky w x) :=
    let hn := hx.closed compact_live.isClosed hl
    ⟨hn,(hw.continuousOn x₀ hn).tendsto.comp (hx.within hl)⟩
  cases e with
  | out => exact hx.closed isOpen_interior.isClosed_compl hz
  | plus =>
    obtain ⟨hl,hy⟩ := transfer (hz.mono fun g => g.2.1)
    exact ⟨limit_closed h hx (hz.mono fun g => g.1),hl,h.neg.le hy (hz.mono fun g => g.2.2)⟩
  | minus =>
    obtain ⟨hl,hy⟩ := transfer (hz.mono fun g => g.2.1)
    exact ⟨limit_closed h hx (hz.mono fun g => g.1),hl,hy.le h (hz.mono fun g => g.2.2)⟩

lemma Test.enlarge (h : Steps P p) (ho : IsClosed O) (hw : Descends w)
    {m} (test : Test P p O m (zone C w 0)) :
    ∃ ε > 0, Test P p (cthickening ε O) m (zone C w ε) := by
  by_contra! bad
  obtain ⟨ε,hε⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hb := hε.mem_of_within.mono fun g => bad ε g
  unfold Test at hb
  push Not at hb
  obtain ⟨v,hb⟩ := ev_exists.mp hb
  obtain ⟨x,hb⟩ := ev_exists.mp hb
  obtain ⟨z,hz,hlim⟩ := exists_near_sky (hb.mono fun g => g.1)
  obtain ⟨v',bad,he⟩ := std_bad v (hb.mono fun g => g.2.2)
  refine bad (test v' z hz fun i hi => ⟨?_,?_⟩)
  · refine limit_zone hw hε.of_within (h.forward.near hz hlim i) ?_
    filter_upwards [hb, he i] with _ g hg
    exact hg ▸ (g.2.1 i hi).1
  · have hmem := limit_closed hε.of_within (h.forward.near hz hlim i)
      (hb.mono fun g => (g.2.1 i hi).2)
    rwa [Metric.cthickening_zero, ho.closure_eq] at hmem

/-! ## Local contraction data -/

abbrev Trained (b : Budget) (f : Hy Sym) := Grade b 20000 0 f

def Inside (U : Set Sky) (f : Hy Sym) : Prop :=
  Ev (∀ z : Z, z.2 ≠ 0 → f z ≠ 0 → sky z ∈ U)

def Soft (f : Hy Sym) : Prop :=
  Ev (∀ z : Z, z.2 ≠ 0 → |f z| ≤ 1)

def Sends (b : Budget) (P : ℝ) (q : Hy (ℝ → Sym)) (U : Set Sky) : Prop :=
  ∀ f : Hy Sym, Trained b f → Inside U f → Trained b (carry P q f)

/-- The two concentrating tests, carried contraction coefficients,
and reciprocal bracket. -/
structure Seed where
  f : Fin 2 → Sym
  g : Fin 2 → Sym
  left : Link → Sym
  right : Link → Sym
  inv : Sym

structure FitsSeed (b : Budget) (U : Set Sky) (s : Hy Seed) : Prop where
  f (i) : Trained b (s.f i)
  g (i) : Trained b (s.g i)
  inside_f (i) : Inside U (s.f i)
  inside_g (i) : Inside U (s.g i)
  left (i) : Trained b (s.left i)
  right (i) : Trained b (s.right i)
  soft_left (i) : Soft (s.left i)
  soft_right (i) : Soft (s.right i)
  inv : Grade b 20000 1 s.inv

structure LawAt (P : ℝ) (q : ℝ → Sym) (δ : ℝ) (s : Seed) (z : Z) : Prop where
  first (i) : s.f i z = δ * ∑ j, s.left (i,j) z * carry P q (s.f j) z
  second (i) : carry P q (s.g i) z = δ * ∑ j, s.g j z * s.right (i,j) z
  inverse : s.inv z * hamApply (s.f 0) (s.g 0) z = 1

/-- Propagation of an almost monotone wall at outputs near bridges. -/
def Drift (P : ℝ) (q : ℝ → Sym) (w : Sym) (D : ℝ) (z : Z) : Prop :=
  let y := hopBack P q z
  w y ≤ 1/10 ∧ w y - 2 * w y ^ 2 - D ^ 2 ≤ w z

structure LocalLaw (P : ℝ) (q : Hy (ℝ → Sym)) (δ : ℝ) (U J : Set Sky)
    (s : Hy Seed) (w : Hy Sym) (D : Hy ℝ) : Prop where
  fits {b} (send : Sends b P q U) : FitsSeed b U s
  laws : Ev (∀ z : Z, z.2 ≠ 0 → sky z ∈ J → LawAt P q δ s z)
  drift : Ev (∀ z : Z, z.2 ≠ 0 → sky z ∈ J → Drift P q w D z)

variable {U : Set Sky}

structure Trim (C U : Set Sky) (χ : Sym) : Prop where
  grade : HClass 20000 0 χ
  bd (z) : χ z ∈ Icc 0 1
  eq_one {z} : sky z ∈ C → χ z = 1
  inside {z} : χ z ≠ 0 → sky z ∈ U

lemma trim (hc : IsClosed C) (hu : IsOpen U) (hsub : C ⊆ U) : ∃ χ, Trim C U χ := by
  have h := exists_smooth_cutoff C Uᶜ
  rw [hc.closure_eq, hu.isClosed_compl.closure_eq] at h
  obtain ⟨f,hb,hf,h1,h0⟩ := h
  refine ⟨fun z => f (sky z), hclass_comp_sky (fun x _ => ?_),fun _ => hb _,
    fun hc => (h1 _ hc (not_not.mpr (hsub hc))).self_of_nhds, ?_⟩
  · exact (hf x fun p => p.2 (hsub p.1)).of_le (WithTop.coe_le_coe.mpr le_top)
  · intro z hn
    by_contra h
    exact hn ((h0 _ h fun g => h (hsub g)).self_of_nhds)

lemma extend_inv {K : Set ℝ} (hc : IsClosed K) (hn : ∀ x ∈ K, x ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, g y * y = 1 := by
  have t := exists_smooth_extension K (fun x => x⁻¹)
  rw [hc.closure_eq] at t
  obtain ⟨g,h⟩ := t
  have r (x) := h x (fun hx => (eventually_ne_nhds (hn x hx)).mono fun _ e => contDiffAt_id.inv e)
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun x => (r x).1,fun x hx => ?_⟩
  filter_upwards [(r x).2 hx, eventually_ne_nhds (hn x hx)] with y hy ne
  rw [hy, inv_mul_cancel₀ ne]

variable {S : Set Z}

lemma persist (hs : S.Finite) {G : Hy (Z → Prop)}
    (h : ∀ z ∈ S, ∀ y : Hy Z, Near (𝓝 (sky z)) (sky y) → Ev (G y)) :
    ∃ J, IsOpen J ∧ sky '' S ⊆ J ∧ Ev (∀ y : Z, sky y ∈ J → G y) := by
  have a (z : S) : ∃ J, IsOpen J ∧ sky z ∈ J ∧ Ev (∀ y : Z, sky y ∈ J → G y) := by
    have g := (eventually_prod_near (l := 𝓝 (sky z))
      (fun x => ∀ y : Z, sky y = x → G y)).mpr (fun v hv =>
        ev_forall.mpr fun y => ev_imp.mpr fun he => h z z.2 y (hv.congr (he.mono Eq.symm)))
    obtain ⟨s,hs,t,ht,sub⟩ := mem_prod_iff.mp g
    refine ⟨interior t,isOpen_interior,mem_interior_iff_mem_nhds.mpr ht,?_⟩
    filter_upwards [hs] with i hi y hy
    exact @sub (i,sky y) ⟨hi,interior_subset hy⟩ y rfl
  choose J ho hm hg using a
  have := hs.fintype
  refine ⟨⋃ z, J z,isOpen_iUnion ho,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hm _⟩
  · filter_upwards [ev_fin.mpr hg] with i hi y hy
    obtain ⟨z,hz⟩ := mem_iUnion.mp hy
    exact hi z y hz

/-- Homogeneous parametrix on a neighborhood of the bridge set. -/
lemma reciprocal [GlyphAPI] (hs : S.Finite) (hn : ∀ z ∈ S, z.2 ≠ 0)
    {f : Hy Sym} {f₀ : Sym} (hf : HTends uf 20000 (-1) @f f₀) (he : ∀ z ∈ S, f₀ z ≠ 0) :
    ∃ J, IsOpen J ∧ sky '' S ⊆ J ∧ ∃ g : Hy Sym, Grade .base 20000 1 g ∧
      Ev (∀ z, sky z ∈ J → g z * f z = 1) := by
  let R : Sym := freqRad 1
  have hr : HTends uf 20000 1 (fun _ => R) R := (HClass.freqRad _).fixed
  have a : HTends uf 20000 0 (fun _ z => R z * f z) (fun z => R z * f₀ z) :=
    (hr.smul hf).order (add_neg_cancel _)
  obtain ⟨u,hu,hm⟩ := extend_inv (hs.image (fun z => R z * f₀ z)).isClosed (by
    rintro _ ⟨z,hz,rfl⟩
    exact mul_ne_zero (Real.rpow_pos_of_pos (rad_pos_iff.mpr (hn z hz)) _).ne' (he z hz))
  have b : HTends uf 20000 0 (fun _ z => u (R z * f z)) (fun z => u (R z * f₀ z)) :=
    a.op a (fun x _ => u x) ((hu.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst)
      (by simp)
  obtain ⟨J,ho,hs,h⟩ := persist hs (G := fun z => u (R z * f z) * (R z * f z) = 1)
    (fun z hz y hy => (a.near_sky (hn z hz) hy).eventually (hm _ ⟨z,hz,rfl⟩))
  refine ⟨J,ho,hs,fun z => u (R z * f z) * R z,
    Grade.of_htends ((b.smul hr).order (zero_add _)),?_⟩
  filter_upwards [h] with _ h z hz
  rw [mul_assoc]
  exact h z hz

def cut (χ f : Sym) : Sym := fun z => χ z * f z

def coeff (P : ℝ) (q : ℝ → Sym) (δ : ℝ) (χ ψ f : Sym) : Sym :=
  fun z => ψ z * carry P q (cut χ f) z * δ⁻¹

def seed (P : ℝ) (q : ℝ → Sym) (δ : ℝ) (χ ψ : Sym) (a : Vanes) (inv : Sym) : Seed where
  f i := cut χ (a.f i)
  g i := cut χ (a.g i)
  left i := coeff P q δ χ ψ (a.left i.1 i.2)
  right i := coeff P q δ χ ψ (a.right i.1 i.2)
  inv := inv

lemma coeff_bd {P : ℝ} {q : ℝ → Sym} {δ : ℝ} (hd : 0 < δ) {χ ψ f : Sym} {z : Z}
    (hψ : ψ z ∈ Icc 0 1) (h : ψ z ≠ 0 →
      let y := hopBack P q z
      χ y = 1 ∧ |f y| ≤ δ) :
    |coeff P q δ χ ψ f z| ≤ 1 := by
  by_cases hn : ψ z = 0
  · simp [coeff, hn]
  obtain ⟨hc,hf⟩ := h hn
  rw [coeff, carry, cut, hc, one_mul, abs_mul, abs_mul, abs_of_nonneg hψ.1,
    abs_inv, abs_of_pos hd, ← div_eq_mul_inv, div_le_one hd]
  exact (mul_le_of_le_one_left (abs_nonneg _) hψ.2).trans hf

lemma law_seed {q : ℝ → Sym} {χ ψ inv : Sym} {a : Vanes} {L D δ : ℝ}
    {z : Z} (he : hop P q (hopBack P q z) = z)
    (step : VaneStep P q a L D (hopBack P q z)) (hd : 0 < δ)
    (hχ : χ =ᶠ[𝓝 z] 1) (hy : χ (hopBack P q z) = 1) (hψ : ψ z = 1)
    (hi : inv z * hamApply (a.f 0) (a.g 0) z = 1) :
    LawAt P q δ (seed P q δ χ ψ a inv) z := by
  have hc : χ z = 1 := hχ.self_of_nhds
  constructor
  · intro i
    have h := step.f i
    rw [he] at h
    simp only [seed, coeff, carry, cut, hy, hψ, hc, one_mul]
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc, mul_left_comm δ, mul_inv_cancel₀ hd.ne', mul_one]
  · intro i
    have h := step.g i
    rw [he] at h
    simp only [seed, coeff, carry, cut, hy, hψ, hc, one_mul]
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_left_comm δ, mul_left_comm δ, mul_inv_cancel₀ hd.ne', mul_one, mul_comm]
  · have e (f) : cut χ f =ᶠ[𝓝 z] f := by
      filter_upwards [hχ] with _ he
      rw [cut, he, Pi.one_apply, one_mul]
    simp only [seed, hamApply, hamVF, (e _).fderiv_eq]
    exact hi

lemma trained_mul {b : Budget} {f g : Hy Sym} (hf : Trained b f) (hg : Trained b g) :
    Trained b (fun z => f z * g z) :=
  (hf.mul hg).order (zero_add _)

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℝ → Z → Matrix I I ℂ}
variable {q : Hy (ℝ → Sym)} {a : Hy Vanes} {c : Vanes} {E R : Set Sky}
variable {L r : ℝ} {D : Hy ℝ}

abbrev Approaches (f : Hy Sym) (f₀ : Sym) := HTends uf 50000 0 @f f₀

lemma trained [GlyphAPI] {f : Hy Sym} {f₀ : Sym} (hf : Approaches f f₀) (b : Budget) :
    Trained b f :=
  .of_htends (hf.of_le (by decide))

lemma wall_approx (hc : Channel P p l E R S c r) (ha : Aligned P p S c L D q a) :
    Approaches a.wall c.wall :=
  ⟨hc.good.wall,ha.good.mono fun h => h.wall,fun hz => (ha.approx hz).wall⟩

lemma localize [GlyphAPI] (hc : Channel P p l E R S c r)
    (ha : Aligned P p S c L D q a) (hb : NearBridge P q S a L D)
    (hu : IsOpen U) (hs : sky '' S ⊆ U) :
    ∃ J, IsOpen J ∧ sky '' S ⊆ J ∧ J ⊆ U ∧
      ∃ s : Hy Seed, LocalLaw P q (factor P L) U J s a.wall D := by
  have hn : ∀ z ∈ S, z.2 ≠ 0 := fun _ hz => (hc.rate hz).nz
  have hd : 0 < factor P L := Real.exp_pos _
  have hcls := (hc.finite.image sky).isClosed
  have hf (i) : Approaches (a.f i) (c.f i) :=
    ⟨hc.good.f i,ha.good.mono fun h => h.f i,fun hz => (ha.approx hz).f i⟩
  have hg (i) : Approaches (a.g i) (c.g i) :=
    ⟨hc.good.g i,ha.good.mono fun h => h.g i,fun hz => (ha.approx hz).g i⟩
  have hleft (i j) : Approaches (a.left i j) (c.left i j) :=
    ⟨hc.good.left i j,ha.good.mono fun h => h.left i j,fun hz => (ha.approx hz).left i j⟩
  have hright (i j) : Approaches (a.right i j) (c.right i j) :=
    ⟨hc.good.right i j,ha.good.mono fun h => h.right i j,fun hz => (ha.approx hz).right i j⟩
  obtain ⟨X,hX,sX,g,hg',ig⟩ := reciprocal hc.finite hn
    (((hf 0).of_le (by decide)).hamApply ((hg 0).of_le (by decide)) |>.order (by rarith))
    (fun _ hz => hc.bracket hz)
  obtain ⟨Y,hY,sY,wall⟩ := persist hc.finite (G := fun z => a.wall z ≤ 1/10) (by
    intro z hz y hy
    exact ((wall_approx hc ha).near_sky (hn z hz) hy).mem
      (ge_mem_nhds (by rarith [hc.wall hz])))
  -- Broad cutoff χ supported in U, plateau on A.
  obtain ⟨A,hA,sA,au⟩ := normal_exists_closure_subset hcls hu hs
  obtain ⟨χ,hχ⟩ := trim isClosed_closure hu au
  obtain ⟨B,hB,sB,step⟩ := hb _ (hA.inter hY) (subset_inter sA sY)
  -- Coefficient cutoff ψ ensures inputs in A ∩ Y. J is the final region of validity.
  obtain ⟨J,hJ,sJ,jsub⟩ := normal_exists_closure_subset hcls (hB.inter (hA.inter hX))
    (subset_inter sB (subset_inter sA sX))
  obtain ⟨ψ,hψ⟩ := trim isClosed_closure hB (jsub.trans inter_subset_left)
  have incl := subset_closure.trans jsub
  have eq {z} (hz : sky z ∈ A) := hχ.eq_one (subset_closure hz)
  refine ⟨J,hJ,sJ,fun _ h => au (subset_closure (incl h).2.1),
    seed P q (factor P L) χ ψ a g, ?_, ?_, ?_⟩
  · intro b hs
    have train {f : Hy Sym} (hf : Trained b f) : Trained b (cut χ f) :=
      trained_mul (Grade.fixed hχ.grade) hf
    have ins (f : Hy Sym) : Inside U (cut χ f) :=
      .of_forall (by intro _ _ _ h; exact hχ.inside (left_ne_zero_of_mul h))
    have co {f : Hy Sym} (hf : Trained b f) : Trained b (coeff P q (factor P L) χ ψ f) :=
      trained_mul (trained_mul (Grade.fixed hψ.grade) (hs _ (train hf) (ins f)))
        (Grade.constant _)
    refine ⟨fun i => train (trained (hf i) b),fun i => train (trained (hg i) b),
      fun _ => ins _,fun _ => ins _, fun i => co (trained (hleft i.1 i.2) b),
      fun i => co (trained (hright i.1 i.2) b), ?_, ?_, hg'.mono (Budget.base_le _)⟩
    · intro i
      filter_upwards [step] with _ h z hz
      refine coeff_bd hd (hψ.bd _) (fun he => ?_)
      obtain ⟨_,_,hy,st⟩ := h z hz (hψ.inside he)
      exact ⟨eq hy.1,st.left _ _⟩
    · intro i
      filter_upwards [step] with _ h z hz
      refine coeff_bd hd (hψ.bd _) (fun he => ?_)
      obtain ⟨_,_,hy,st⟩ := h z hz (hψ.inside he)
      exact ⟨eq hy.1,st.right _ _⟩
  · filter_upwards [step,ig] with _ h hi z hz hj
    obtain ⟨_,he,hy,st⟩ := h z hz (incl hj).1
    refine law_seed he st hd ?_ (eq hy.1) (hψ.eq_one (subset_closure hj)) (hi z (incl hj).2.2)
    filter_upwards [(continuousAt_sky hz).eventually (hA.mem_nhds (incl hj).2.1)]
      with _ hw using eq hw
  · filter_upwards [step,wall] with _ h hw z hz hj
    obtain ⟨_,he,hy,st⟩ := h z hz (incl hj).1
    have t := st.wall
    rw [he] at t
    exact ⟨hw _ hy.2,t⟩

/-! ## Letter masks and their moving wall -/

/-- Increased by ten between steps at fixed wall coordinate, to overcome
possible backward drift. Split by a smooth transition on [0,1]. -/
def clock (n i x : ℝ) := 100 * n^2 * x + 10*i

lemma clock_step {n i x y D : ℝ} (hn : 0 < n) (hi : 0 ≤ i) (hi' : i ≤ n)
    (hd : 0 ≤ D) (hw : n * D ≤ 1/100)
    (hx : x ≤ 1/10) (hy : x - 2*x^2 - D^2 ≤ y) (hc : 0 < clock n i x) :
    1 ≤ clock n (i+1) y := by
  unfold clock at hc ⊢
  have hys := mul_le_mul_of_nonneg_left hy (sq_nonneg n)
  have hds := pow_le_pow_left₀ (mul_nonneg hn.le hd) hw 2
  rcases le_total 0 x with hz|hz
  · have hxx : 0 ≤ x - 2*x^2 := by rarith [hz, mul_le_mul_of_nonneg_right hx hz]
    rarith [hi, hys, hds, mul_nonneg (sq_nonneg n) hxx]
  · have hnx : n * -x ≤ 1/10 := by
      apply le_of_mul_le_mul_left _ hn
      rarith [hc,hi']
    rarith [hc,hys,hds,pow_le_pow_left₀ (mul_nonneg hn.le (neg_nonneg.mpr hz)) hnx 2]

lemma clock_sign {ε n i x y : ℝ} (hn : 1 ≤ n) (hn' : 1 ≤ n*ε)
    (hi : 0 ≤ i) (hi' : i ≤ n) (h : |y-x| ≤ ε/2) :
    (0 < clock n i y → -ε ≤ x) ∧ (clock n i y < 1 → x ≤ ε) := by
  unfold clock
  have hp : 0 < n := zero_lt_one.trans_le hn
  have hd := mul_le_mul_of_nonneg_left hn' hp.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · intro hc
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rarith [hc,hi',hn,hd,mul_le_mul_of_nonneg_left h₂ (sq_nonneg n)]
  · intro hc
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rarith [hc,hi,hn,hd,mul_le_mul_of_nonneg_left h₁ (sq_nonneg n)]

abbrev Masks := ℕ → Letter → Sym

def masks (χ w : Sym) (n : ℕ) : Masks := fun i e z =>
  let σ := Real.smoothTransition (clock n i (w z))
  match e with
  | .out => 1 - χ z
  | .plus => χ z * σ
  | .minus => χ z * (1 - σ)

lemma masks_soft {χ : Sym} (hχ : ∀ z, χ z ∈ Icc 0 1)
    (w : Sym) (n i : ℕ) (e) (z) : |masks χ w n i e z| ≤ 1 := by
  have hx := hχ z
  have hh : ∀ t, Real.smoothTransition t ∈ Icc 0 1 :=
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have a {x : ℝ} (h : x ∈ Icc 0 1) : |x| ≤ 1 := (abs_of_nonneg h.1).trans_le h.2
  have b {x : ℝ} (h : x ∈ Icc 0 1) : |1-x| ≤ 1 :=
    a ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  cases e
  · exact b hx
  · rw [masks,abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (a hx)).trans (a (hh _))
  · rw [masks,abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (a hx)).trans (b (hh _))

section
variable {χ w : Sym} {n i : ℕ} {z : Z}

lemma masks_center {e} (he : e ≠ out) (h : masks χ w n i e z ≠ 0) : χ z ≠ 0 := by
  intro hc
  cases e
  · exact he rfl
  · exact h (by rw [masks, hc, zero_mul])
  · exact h (by rw [masks, hc, zero_mul])

lemma masks_plus (h : masks χ w n i plus z ≠ 0) : 0 < clock n i (w z) :=
  lt_of_not_ge fun g => h (by rw [masks, Real.smoothTransition.zero_of_nonpos g, mul_zero])

lemma masks_minus (h : masks χ w n i minus z ≠ 0) : clock n i (w z) < 1 :=
  lt_of_not_ge fun g => h (by rw [masks, Real.smoothTransition.one_of_one_le g, sub_self, mul_zero])

end

variable {b : Budget} {n : Hy ℕ}

/-- The moving masks stay within the budget even at late times. -/
lemma masks_trained {w : Hy Sym} {χ : Sym}
    (hn : ↑n ≲[b] 1) (hc : Trained b χ) (hw : Trained b w)
    {i : Hy ℕ} (hi : Ev (i < n)) (e) :
    Trained b (masks χ w n i e) := by
  have hc₁ : ‖(100 : ℝ) * (n : ℝ)^2‖ ≲[b] 1 := by ugrow [hn]
  have hi' : Ev (0 ≤ (i:ℝ) ∧ (i:ℝ) ≤ n) :=
    hi.mono fun h => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr h.le⟩
  have hc₂ : ‖(10 : ℝ) * (i : ℝ)‖ ≲[b] 1 := by ugrow [hn,hi']
  have ht : Trained b (fun z => Real.smoothTransition (clock n i (w z))) :=
    ((trained_mul (Grade.const hc₁) hw).add (Grade.const hc₂)).transition
  cases e
  · exact (Grade.constant 1).sub hc
  · exact trained_mul hc ht
  · exact trained_mul hc ((Grade.constant 1).sub ht)

lemma close {w : Hy Sym} {w₀ : Sym} (hw : Approaches w w₀)
    {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ z : Z, z.2 ≠ 0 → |w z - w₀ z| ≤ ε) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hn => ?_
  obtain ⟨x,hx,hy⟩ := exists_near_sky hn
  have h := (hw.near_sky hx hy).dist ((descends_hclass hw.base).near hx hy)
  rw [dist_self] at h
  exact h.mem (ge_mem_nhds hε)

/-- Symbol game. The test uses coarse standard zones; the masks themselves
split along a moving wall. -/
structure Game (b : Budget) (P : ℝ) (p : ℝ → Sym) (V U : Set Sky)
    (q : Hy (ℝ → Sym)) (δ : ℝ) (n : Hy ℕ) (m : ℕ) (zones : Letter → Set Sky)
    (s : Hy Seed) (M : Hy Masks) : Prop extends FitsSeed b U s where
  closed (e) : IsClosed (zones e)
  test : Test P p V m zones
  trained {i : Hy ℕ} (hi : Ev (i < n)) (e) : Trained b (M i e)
  soft (i : Hy ℕ) (e) : Soft (M i e)
  plus (i : Hy ℕ) : Inside U (M i .plus)
  zone {i : Hy ℕ} (hi : Ev (i < n)) (e) : Inside (zones e) (M i e)
  split (i : Hy ℕ) : Ev (∀ z, 1 - M i .plus z - M i .minus z = M i .out z)
  law (i : Hy ℕ) {e} (he : e ≠ out) :
    Ev (∀ z : Z, z.2 ≠ 0 → M i e z ≠ 0 → LawAt P q δ s z)
  pair {i : Hy ℕ} (hi : Ev (i < n)) :
    Ev (∀ z : Z, z.2 ≠ 0 → M (i+1) .minus z ≠ 0 → carry P q (M i .plus) z = 0)

variable {k : Hy ℝ}

lemma make_game [GlyphAPI] {w : Hy Sym} {w₀ : Sym} (hw : Approaches w w₀)
    {ε : ℝ} (hε : 0 < ε) {J V : Set Sky} {s : Hy Seed} {m : ℕ} {δ : ℝ} {χ : Sym}
    (hj : J ⊆ U)
    (law : LocalLaw P q δ U J s w D)
    (hc : Trim C (J ∩ interior (cthickening ε C)) χ)
    (test : Test P p V m (zone C w₀ ε))
    (ht : Timing b P L D k n) (hd : Ev (0 ≤ D)) (send : Sends b P q U) :
    Game b P p V U q δ n m (zone C w₀ ε) s (masks χ w n) := by
  have nn : Ev (0 ≤ (n : ℝ)) := .of_forall (Nat.cast_nonneg _)
  have hn : Ev (1 ≤ (n : ℝ)) := by ugrow [ht.long, nn]
  have he : Ev (1 ≤ n * ε) := by ugrow [ht.long, nn, hε]
  have desc := descends_hclass hw.base
  refine ⟨law.fits send, zone_closed C desc ε, test,
    fun hi => masks_trained ht.short (Grade.fixed hc.grade) (trained hw b) hi,
    fun i e => .of_forall (by intro _ z _; exact masks_soft hc.bd ..), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact .of_forall (by
      intro _ z _ h
      exact hj (hc.inside (masks_center (by decide) h)).1)
  · intro i hi e
    filter_upwards [hn,he,hi,close hw (half_pos hε)] with _ hn he hi hh z hz h
    have d := clock_sign hn he (Nat.cast_nonneg i) (Nat.cast_le.mpr hi.le) (hh z hz)
    cases e
    · intro hj
      exact h (by rw [masks,hc.eq_one (interior_subset hj),sub_self])
    · refine ⟨interior_subset (hc.inside (masks_center (by decide) h)).2, live hz,?_⟩
      show -ε ≤ onSky w₀ (sky z)
      rw [desc.val hz]
      exact d.1 (masks_plus h)
    · refine ⟨interior_subset (hc.inside (masks_center (by decide) h)).2, live hz,?_⟩
      show onSky w₀ (sky z) ≤ ε
      rw [desc.val hz]
      exact d.2 (masks_minus h)
  · intro i
    exact .of_forall (by intro _ _; rw [masks, masks, masks, mul_sub, mul_one]; abel)
  · intro i e he
    filter_upwards [law.laws] with _ g z hz h
    exact g z hz (hc.inside (masks_center he h)).1
  · intro i hi
    filter_upwards [hi, hn, law.drift, hd, ht.wall] with _ hi hn dri hd hw z hz h
    obtain ⟨hx,hy⟩ := dri z hz (hc.inside (masks_center (by decide) h)).1
    unfold carry
    by_contra hp
    have u := masks_minus h
    rw [Nat.cast_add, Nat.cast_one] at u
    exact u.not_ge (clock_step (zero_lt_one.trans_le hn) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hi.le) hd hw hx hy (masks_plus hp))

lemma game_exists [GlyphAPI] (hp : Steps P p) (hc : Channel P p l E R S c r)
    (ha : Aligned P p S c L D q a) (hb : NearBridge P q S a L D)
    (hu : IsOpen U) (hs : sky '' S ⊆ U) :
    ∃ V, IsClosed V ∧ E \ interior R ⊆ interior V ∧
      ∀ {b : Budget} {k : Hy ℝ} {n : Hy ℕ}, Timing b P L D k n → Sends b P q U →
        ∃ m zones, ∃ s : Hy Seed, ∃ M : Hy Masks,
          Game b P p V U q (factor P L) n m zones s M := by
  obtain ⟨J,hJ,sJ,jsub,s,law⟩ := localize hc ha hb hu hs
  obtain ⟨C,hC,csub,sc,gap⟩ := hc.windows J hJ sJ
  have ho : IsClosed (E \ interior R) := hc.compact.isClosed.sdiff isOpen_interior
  obtain ⟨m,short⟩ := hp.short (ho.sdiff (isOpen_interior (s := C))) (by
    rintro ⟨z,hz⟩
    obtain ⟨y,hy,hl⟩ := hc.lands (hz.subset sdiff_subset)
    obtain ⟨i,hi⟩ := (hl.eventually (isOpen_interior.mem_nhds (sc ⟨y,hy,rfl⟩))).exists
    exact (hz.forward i).2 hi)
  have desc := descends_hclass hc.good.wall
  obtain ⟨ε,hε,test⟩ := (test_zero hp hC desc gap short).enlarge hp ho desc
  have thick (X : Set Sky) : X ⊆ interior (cthickening ε X) :=
    (Metric.self_subset_thickening hε X).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  obtain ⟨χ,hχ⟩ := trim hC (hJ.inter isOpen_interior) (subset_inter csub (thick C))
  exact ⟨_,Metric.isClosed_cthickening,thick _,fun ht send =>
    ⟨_,_,_,_,make_game (wall_approx hc ha) hε jsub law hχ test ht ha.nonneg send⟩⟩

end

/-! ## Windowed symbol estimates -/

local notation "Op3 " I:arg => FOp 3 I I
local notation "γ" => (94/100 : ℝ)

variable {I : Type} {s : Scale}

abbrev Cost (s : Scale) (x y : ℝ) (A : Hy (Op3 I)) (r : ℝ) :=
  AtCost s (vsob x) (vsob y) A r

abbrev Cheap (s : Scale) (A : Hy (Op3 I)) :=
  Cost s 0 0 A (-9/10)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.OrdOp.toCost {A : Hy (Op3 I)} {m : ℝ}
    (h : OrdOp s.b m A) (x y : ℝ) (le : y + m ≤ x := by rarith) :
    Cost s x y A 0 :=
  let ⟨_,hc,bd⟩ := h y
  .of_one ⟨_,bd.mono fun g => g.wmono (vsob_mono le) le_rfl,hc⟩

lemma band_cost (s : Scale) {x y r l h : ℝ}
    (lo : l*(y-x) ≤ r) (hi : h*(y-x) ≤ r) :
    Cost s x y (band (I := I) (s.k ^ l) (s.k ^ h)) r := by
  apply AtCost.of_eventually
  filter_upwards [s.pos,s.one] with _ hk he
  refine ⟨by positivity, ?_⟩
  intro f R hf
  have base := (bd_band _ (s.k ^ l) (s.k ^ h)).ap hf
  rw [one_mul] at base
  have supp := band_out (s.k ^ l) (Real.rpow_pos_of_pos hk h) f
  rcases le_total x y with hle|hle
  · refine (belt_up (by positivity) hle supp base).mono ?_
    rw [← Real.rpow_mul hk.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le he hi) hf.nonneg
  · refine (belt_down (by positivity) hle supp base).mono ?_
    rw [← Real.rpow_mul hk.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le he lo) hf.nonneg

lemma win_cost (s : Scale) (x y r : ℝ)
    (lo : 97/100*(y-x) ≤ r := by rarith) (hi : 103/100*(y-x) ≤ r := by rarith) :
    Cost s x y (window (I := I) s.k) r :=
  band_cost s lo hi

/-- The slightly wider band used in bounded positive-order operators. -/
def wide (k : ℝ) : Op3 I :=
  band (k ^ (96/100 : ℝ)) (k ^ (104/100 : ℝ))

def wideSym (k : ℝ) : Sym := fun z =>
  bandSym (k ^ (96/100 : ℝ)) (k ^ (104/100 : ℝ)) z.2

def winSym (k : ℝ) : Sym := fun z =>
  bandSym (k ^ (97/100 : ℝ)) (k ^ (103/100 : ℝ)) z.2

lemma wide_cost (s : Scale) (x y r : ℝ)
    (lo : 96/100*(y-x) ≤ r := by rarith) (hi : 104/100*(y-x) ≤ r := by rarith) :
    Cost s x y (wide (I := I) s.k) r :=
  band_cost s lo hi

lemma wide_winSym (s : Scale) :
    Ev (∀ z, winSym s.k z ≠ 0 → wideSym s.k z = 1) := by
  have a : Ev (2*s.k ^ (96/100 : ℝ) ≤ s.k ^ (97/100 : ℝ)) := by ugrow [s.pos,s.large]
  have b : Ev (s.k ^ (103/100 : ℝ) ≤ s.k ^ (104/100 : ℝ)/2) := by ugrow [s.pos,s.large]
  filter_upwards [a,b,s.pos] with _ a b hk z hn
  obtain ⟨lo,hi⟩ := bandSym_mem (by positivity) hn
  exact bandSym_plateau (by positivity) ⟨a.trans lo.le,hi.le.trans b⟩

lemma wide_window (s : Scale) :
    Ev (wide (I := I) s.k * window s.k = window s.k) := by
  filter_upwards [wide_winSym s] with _ he
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [Module.End.mul_apply, wide, window, band_apply, band_apply]
  specialize he (0,freq i.1)
  unfold winSym wideSym at he
  by_cases h : winSym s.k (0,freq i.1) = 0
  · unfold winSym at h
    simp only [h, Complex.ofReal_zero,zero_mul,mul_zero]
  · rw [he h, Complex.ofReal_one,one_mul]

variable {B : Type} [Fintype B] [Fintype I] [DecidableEq I]

/-- Quantization of real (branchwise) symbols at the budget and fixed
error gain 0.94. -/
def Marks (s : Scale) (τ : B → Bool) (m : ℝ) (a : Hy (B → Sym))
    (A : Hy (Op3 (B × I))) :=
  Ink s.b τ m γ (fun i z => a i z) A

abbrev Mark (s : Scale) (τ : B → Bool) (a : Hy Sym)
    (A : Hy (Op3 (B × I))) :=
  Marks s τ 0 (fun _ => a) A

variable {τ : B → Bool} {m : ℝ}

namespace Marks
variable {a c : Hy (B → Sym)} {A C : Hy (Op3 (B × I))}

lemma ink (h : Marks s τ m a A) : Ink s.b τ m γ (fun i z => a i z) A := h

variable [QuantAPI]

lemma cost (h : Marks s τ m a A) (x y : ℝ) (le : y + m ≤ x := by rarith) :
    Cost s x y A 0 :=
  h.ink.ord.toCost x y le

lemma one : Mark (I := I) s τ (fun _ => 1) 1 := by
  simp only [Mark, Marks, Complex.ofReal_one]
  exact Ink.id

lemma add (ha : Marks s τ m a A) (hc : Marks s τ m c C) :
    Marks s τ m (fun i z => a i z + c i z) (A + C) := by
  simp only [Marks, Complex.ofReal_add]
  exact ha.ink.add hc.ink

lemma sub (ha : Marks s τ m a A) (hc : Marks s τ m c C) :
    Marks s τ m (fun i z => a i z - c i z) (A - C) := by
  simp only [Marks, Complex.ofReal_sub]
  exact ha.ink.sub hc.ink

lemma smul (ha : Marks s τ m a A) (r : ℝ) :
    Marks s τ m (fun i z => r * a i z) (r • A) := by
  simp only [Marks, Complex.ofReal_mul]
  exact (ha.ink.smul_const r).congrOp (.of_forall (by intro; exact Complex.coe_smul r A))

lemma mul_ord {l : ℝ} (ha : Marks s τ m a A) (hc : Marks s τ l c C) (p : ℝ)
    (eqn : m + l = p := by rarith) :
    Marks s τ p (fun i z => a i z * c i z) (A * C) := by
  simp only [← eqn, Marks, Complex.ofReal_mul]
  exact ha.ink.comp hc.ink

lemma mul (ha : Marks s τ 0 a A) (hc : Marks s τ m c C) :
    Marks s τ m (fun i z => a i z * c i z) (A * C) :=
  ha.mul_ord hc m (zero_add m)

lemma comm (ha : Marks s τ m a A) (hc : Marks s τ 0 c C) :
    OrdOp s.b (m - γ) (A*C-C*A) := by
  simpa only [add_zero] using! ha.ink.comm hc.ink

lemma sum2 {a : Hy (Fin 2 → B → Sym)} {A : Hy (Fin 2 → Op3 (B × I))}
    (h : ∀ j : Fin 2, Marks s τ m (a j) (A j)) :
    Marks s τ m (fun i z => ∑ j, a j i z) (∑ j, A j) := by
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

lemma congr_sym (ha : Marks s τ m a A)
    (he : Ev (∀ i z, a i z = c i z)) :
    Marks s τ m c A :=
  ha.ink.congrHigh fun i z _ => he.mono fun g => congrArg _ (g i z)

lemma err (ha : Marks s τ m a A)
    (he : Ev (∀ i (z : Z), z.2 ≠ 0 → a i z = 0)) :
    OrdOp s.b (m - γ) A :=
  ha.ink.error fun i z hz =>
    (he.and (nz_high hz)).mono fun g => Complex.ofReal_eq_zero.mpr (g.1 i z g.2)

end Marks

def draw (τ : B → Bool) (f : Sym) : Op3 (B × I) :=
  stamp τ (fun _ => f)

lemma Mark.glyph {a : Hy Sym} {A : Hy (Op3 (B × I))} (h : Mark s τ a A)
    (hs : Soft a) {U : Set Sky} (hi : Inside U a) :
    Glyph s.b τ U A := by
  refine h.ink.glyph fun _ z hz => ?_
  filter_upwards [hs,hi,nz_high hz] with _ hs hi hn
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact ⟨hs z hn, fun h => hi z hn (Complex.ofReal_ne_zero.mp h)⟩

lemma Mark.glyph_univ {a : Hy Sym} {A : Hy (Op3 (B × I))} (h : Mark s τ a A)
    (hs : Soft a) : Glyph s.b τ univ A :=
  h.glyph hs (.of_forall (by intros; trivial))

variable [QuantAPI] [GlyphAPI]

lemma mark_draw (s : Scale) (τ : B → Bool) {f : Hy Sym} (hf : Trained s.b f) :
    Mark (I := I) s τ f (draw τ f) :=
  (GlyphAPI.ink_stamp τ fun _ => hf).gain _

lemma mark_win (s : Scale) (τ : B → Bool) :
    Mark (I := I) s τ (winSym s.k) (window s.k) :=
  (GlyphAPI.ink_band s.b τ ..).gain _

lemma mark_wide (s : Scale) (τ : B → Bool) :
    Mark (I := I) s τ (wideSym s.k) (wide s.k) :=
  (GlyphAPI.ink_band s.b τ ..).gain _

def shot (k : ℝ) (W A : Op3 I) :=
  window k * A * (W * window k)

structure Flight (s : Scale) (P : ℝ) (q : Hy (ℝ → Sym)) (U : Set Sky)
    (τ : B → Bool) (W : Hy (Op3 (B × I))) : Prop where
  cost (x : ℝ) (hx : -2 ≤ x := by rarith) (hx' : x ≤ 2 := by rarith) : Cost s x x W 0
  push : Push s.b P q U τ W

variable {P : ℝ} {q : Hy (ℝ → Sym)} {U : Set Sky} {W : Hy (Op3 (B × I))}
variable {a : Hy Sym} {A : Hy (Op3 (B × I))}

namespace Flight

variable (h : Flight s P q U τ W)
include h

omit [QuantAPI] [GlyphAPI] in
lemma sends : Sends s.b P q U :=
  fun f hf hi => (h.push f hf hi).1

omit [QuantAPI] [GlyphAPI] in
lemma tail : Cost s 0 (-γ) (W * window s.k) (-9/10) :=
  ((h.cost _).mul (win_cost s 0 (-γ) (-9/10))).mono

lemma erase (ha : Mark s τ a A) {c : Hy (B → Sym)} {C : Hy (Op3 (B × I))}
    (hc : Marks s τ 0 c C)
    (he : Ev (∀ i (z : Z), z.2 ≠ 0 → a z ≠ 0 → winSym s.k z ≠ 0 → c i z = 0)) :
    Cheap s (C * shot s.k W A) := by
  have ord := (hc.mul ((mark_win s τ).mul ha)).err ?_
  · exact ((ord.toCost (-γ) 0).mul h.tail).mono
  · filter_upwards [he] with _ he i z hz
    by_cases e : winSym s.k z * a z = 0
    · rw [e,mul_zero]
    · rw [he i z hz (right_ne_zero_of_mul e) (left_ne_zero_of_mul e), zero_mul]

/-- Push a test through a single letter. Both outer windows matter:
the commutators with one are paid for by smoothing at the other. -/
lemma through (ha : Mark s τ a A) {f : Hy Sym} (hf : Trained s.b f) (hi : Inside U f) :
    Cheap s (shot s.k W A * draw τ f - draw τ (carry P q f) * shot s.k W A) := by
  let X : Hy (Op3 (B × I)) := draw τ f
  let Y : Hy (Op3 (B × I)) := draw τ (carry P q f)
  let T : Hy (Op3 (B × I)) := window s.k
  let C : Hy (Op3 (B × I)) := T * A
  have hw := mark_win (I := I) s τ
  have hc := hw.mul ha
  have push : Cost s (-γ) 0 (W*X - Y*W) 0 := by
    apply AtCost.of_one
    rw [vsob_zero]
    exact (h.push f hf hi).2
  have r₁ : Cheap s (C * (W * (T*X - X*T))) :=
    (((win_cost s γ 0 (-9/10)).mul (ha.cost γ γ)).mul
      ((h.cost γ).mul ((hw.comm (mark_draw s τ hf)).toCost 0 γ))).mono
  have r₂ : Cheap s (C * ((W*X - Y*W) * T)) :=
    ((hc.cost 0 0).mul (push.mul (win_cost s 0 (-γ) (-9/10)))).mono
  have r₃ : Cheap s ((C*Y - Y*C) * (W*T)) :=
    (((hc.comm (mark_draw s τ (h.sends _ hf hi))).toCost (-γ) 0).mul h.tail).mono
  refine ((r₁.add r₂).add r₃).congr (.of_forall ?_)
  intro
  change _ = C * (W*T) * X - Y * (C * (W*T))
  simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]

/-- An adjacent pair excluded by wall drift. -/
lemma pair (ha : Mark s τ a A) {f : Hy Sym} (hf : Trained s.b f) (hi : Inside U f)
    (he : Ev (∀ z : Z, z.2 ≠ 0 → a z ≠ 0 → carry P q f z = 0)) :
    Cheap s (shot s.k W A * shot s.k W (draw τ f)) := by
  let X : Hy (Op3 (B × I)) := draw τ f
  let T : Hy (Op3 (B × I)) := window s.k
  let H : Hy (Op3 (B × I)) := shot s.k W A
  have hw := mark_win (I := I) s τ
  have erase := h.erase ha (mark_draw s τ (h.sends _ hf hi))
    (he.mono fun g _ z hz hn _ => g z hz hn)
  have hx : Cheap s (H * X) := ((h.through ha hf hi).add erase).congr
    (.of_forall (by intro; rw [sub_add_cancel]))
  have hh : Cost s 0 0 H 0 :=
    (((hw.mul ha).cost 0 0).mul ((h.cost 0).mul (hw.cost 0 0))).mono
  have r₁ : Cheap s (H * ((T*X-X*T) * (W*T))) :=
    (hh.mul (((hw.comm (mark_draw s τ hf)).toCost (-γ) 0).mul h.tail)).mono
  have ht := hw.cost 0 0
  have r₂ : Cheap s (H*X * (T * (W*T))) :=
    (hx.mul (ht.mul ((h.cost 0).mul ht))).mono
  refine (r₁.add r₂).congr (.of_forall ?_)
  intro
  change _ = H * (T * X * (W*T))
  simp only [sub_mul, mul_sub, mul_assoc, sub_add_cancel]

variable {d : Hy Seed} {δ : ℝ}

lemma forward (ha : Mark s τ a A)
    (hd : FitsSeed s.b U d)
    (he : Ev (∀ z : Z, z.2 ≠ 0 → a z ≠ 0 → LawAt P q δ d z)) (i) :
    Cheap s (draw τ (d.f i) * shot s.k W A -
      δ • ∑ j, draw τ (d.left (i,j)) * shot s.k W A * draw τ (d.f j)) := by
  let X : Hy (Fin 2 → Op3 (B × I)) := fun j => draw τ (d.f j)
  let Y : Hy (Fin 2 → Op3 (B × I)) := fun j => draw τ (carry P q (d.f j))
  let L : Hy (Fin 2 → Op3 (B × I)) := fun j => draw τ (d.left (i,j))
  let H : Hy (Op3 (B × I)) := shot s.k W A
  have hl j := mark_draw (I := I) s τ (hd.left (i,j))
  have hy j := mark_draw (I := I) s τ (h.sends _ (hd.f j) (hd.inside_f j))
  have hs := Marks.sum2 fun j => (hl j).mul (hy j)
  have r₁ : Cheap s ((X i - δ • ∑ j, L j * Y j) * H) :=
    h.erase ha ((mark_draw s τ (hd.f i)).sub (hs.smul δ))
      (he.mono fun g _ z hz hn _ => sub_eq_zero.mpr ((g z hz hn).first i))
  have r₂ : Cheap s (∑ j, (δ • L j) * (H*X j-Y j*H)) :=
    RBd.sum (fun j _ =>
      ((((hl j).smul δ).cost 0 0).mul (h.through ha (hd.f j) (hd.inside_f j))).mono)
  refine (r₁.sub r₂).congr (.of_forall ?_)
  intro
  change _ = X i * H - δ • ∑ j, L j * H * X j
  simp only [sub_mul, mul_sub, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum,
    Finset.sum_sub_distrib, mul_assoc]
  abel

lemma backward (ha : Mark s τ a A)
    (hd : FitsSeed s.b U d)
    (he : Ev (∀ z : Z, z.2 ≠ 0 → a z ≠ 0 → LawAt P q δ d z)) (i) :
    Cheap s (shot s.k W A * draw τ (d.g i) -
      δ • ∑ j, draw τ (d.g j) * draw τ (d.right (i,j)) * shot s.k W A) := by
  have hs := Marks.sum2 fun j => (mark_draw (I := I) s τ (hd.g j)).mul
    (mark_draw s τ (hd.right (i,j)))
  have r₁ := h.erase ha
    ((mark_draw s τ (h.sends _ (hd.g i) (hd.inside_g i))).sub (hs.smul δ))
    (he.mono fun g _ z hz hn _ => sub_eq_zero.mpr ((g z hz hn).second i))
  refine ((h.through ha (hd.g i) (hd.inside_g i)).add r₁).congr (.of_forall ?_)
  intro
  simp only [sub_mul, smul_mul_assoc, Finset.sum_mul, sub_add_sub_cancel]

end Flight

/-! ## Crossing a focused pair -/

def square (k : ℝ) : Op3 I :=
  wide k * wide k

/-- Commute through a square-cut operator: a band survives on each term. -/
lemma square_comm {a : Hy (B → Sym)} (ha : Marks s τ m a A)
    {x : Hy Sym} {X : Hy (Op3 (B × I))} (hx : Mark s τ x X) (r : ℝ)
    (lo : 96/100 * (m-γ) ≤ r := by rarith)
    (hi : 104/100 * (m-γ) ≤ r := by rarith) :
    Cost s 0 0 (square s.k * A * X - X * (square s.k * A)) r := by
  let H : Hy (Op3 (B × I)) := wide s.k
  have hw := mark_wide (I := I) s τ
  have r₁ : Cost s 0 0 (H * (H*A * X - X * (H*A))) r :=
    ((wide_cost s (γ-m) 0 r (by rarith [lo]) (by rarith [hi])).mul
      (((hw.mul ha).comm hx).toCost 0 (γ-m))).mono
  have r₂ : Cost s 0 0 ((H*X-X*H) * (H*A)) r :=
    (((hw.comm hx).toCost (-γ) 0).mul
      ((wide_cost s (-m) (-γ) r (by rarith [lo]) (by rarith [hi])).mul
        (ha.cost 0 (-m)))).mono
  refine (r₁.add r₂).congr (.of_forall ?_)
  intro
  change _ = H*H*A*X - X*(H*H*A)
  simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]

/-- The order −1 symbol of the commutator (with orientation). -/
def BracketRule : Prop :=
  ∀ {B I : Type} [Fintype B] [Fintype I] [DecidableEq I] (s : Scale) (τ : B → Bool)
    {f g : Hy Sym}, Trained s.b f → Trained s.b g →
    Marks (I := I) s τ (-1) (fun i z => pol (τ i) * hamApply f g z)
      (Complex.I • (draw τ f * draw τ g - draw τ g * draw τ f))

omit [QuantAPI] [GlyphAPI] [Fintype I] [DecidableEq I] in
lemma rotate {F G : Hy (Op3 I)} {r : ℝ} (h : Cost s 0 0 (F*G-G*F) r) :
    Cost s 0 0 (F*(Complex.I • G)-(Complex.I • G)*F) r :=
  (h.smul Complex.I).congr (.of_forall (by intro; simp only [smul_sub, mul_smul_comm, smul_mul_assoc]))

omit [QuantAPI] [GlyphAPI] [Fintype I] [DecidableEq I] in
lemma cutoff {F H : Hy (Op3 I)} (h : Ev (F = window s.k * H)) :
    Ev (square s.k * F = F) := by
  filter_upwards [wide_window (I := I) s, h] with _ he hf
  rw [hf, square, mul_assoc, ← mul_assoc (wide _) (window _), he, ← mul_assoc, he]

lemma Flight.cross (h : Flight s P q U τ W) (br : BracketRule) (ha : Mark s τ a A)
    {d : Hy Seed} (hd : FitsSeed s.b U d) {δ : ℝ}
    (he : Ev (∀ z : Z, z.2 ≠ 0 → a z ≠ 0 → LawAt P q δ d z))
    {F G H : Hy (Op3 (B × I))}
    (hf : Cost s 0 0 F (1/1000)) (hg : Cost s 0 0 G (1/1000)) (hh : Cost s 0 0 H (1/1000))
    (end_step : Ev (F = shot s.k W A * H))
    (xf : Cost s 0 0 (draw τ (d.f 0) * F) (-84/100))
    (gy : Cost s 0 0 (G * draw τ (d.g 0)) (-84/100)) :
    Cost s 0 0 (G * F) (-2/100) := by
  let X : Hy (Op3 (B × I)) := draw τ (d.f 0)
  let Y : Hy (Op3 (B × I)) := draw τ (d.g 0)
  let C : Hy (Op3 (B × I)) := Complex.I • (X * Y - Y * X)
  let r : Hy (B → Sym) := fun i z => pol (τ i) * d.inv z
  let R : Hy (Op3 (B × I)) := stamp τ r
  have hx := mark_draw (I := I) s τ (hd.f 0)
  have hy := mark_draw (I := I) s τ (hd.g 0)
  have hc := br (I := I) s τ (hd.f 0) (hd.g 0)
  have hr : Marks s τ 1 r R :=
    (GlyphAPI.ink_stamp τ fun i => hd.inv.const_smul (pol (τ i))).gain _
  have hrc := hr.mul_ord hc 0
  have hw := mark_wide (I := I) s τ
  let D : Hy (Op3 (B × I)) := square s.k * R
  have erase : Cheap s ((1 - D * C) * shot s.k W A) := by
    refine h.erase ha (Marks.one.sub ((hw.mul hw).mul hrc)) ?_
    filter_upwards [wide_winSym s, he] with _ hw he i z hz hn hb
    simp only [hw z hb, one_mul, r]
    rw [mul_mul_mul_comm, (he z hz hn).inverse, mul_one]
    cases τ i <;> simp [pol]
  refine uncertainty (vsob 0) vsob_zero F G X (Complex.I • Y) C D (square s.k)
    (.of_forall (by intro _ _ _; exact (stamp_Hermitian ..).symm)) ?_ ?_
    (cutoff (H := A * (W * window s.k) * H) end_step)
    hf hg xf ?_ (hx.cost 0 0) ((hy.cost 0 0).smul _)
    ((hw.mul hw).cost 0 0) (hc.cost 0 0) ?_ ?_ ?_
    (square_comm hr hx _) (rotate (square_comm hr hy _)) ?_
    (rotate (square_comm hrc hy _))
  · exact .of_forall (by
      intro _ i j
      simp only [mat_smul, star_mul',Y,draw]
      rw [← stamp_Hermitian]
      simp)
  · exact .of_forall (by intro; simp only [C,mul_smul_comm, smul_mul_assoc, smul_sub])
  · exact (gy.smul Complex.I).congr (.of_forall (by intro; simp only [Y,mul_smul_comm]))
  · exact ((hc.cost (-1) 0).mul
      ((wide_cost s 0 (-1) (-9/10)).mul (hw.cost 0 0))).mono
  · -- Commutation for D = square * 1 (composition with identity).
    exact rotate (square_comm Marks.one hy _)
  · exact ((hw.cost 0 0).mul ((wide_cost s (-1) 0 (104/100)).mul (hr.cost 0 (-1)))).mono
  · refine ((erase.mul hh).congr ?_).mono
    filter_upwards [end_step] with _ he
    rw [mul_assoc, ← he, sub_mul, one_mul]

/-! ## Deployment in the annulus -/

def face (τ : B → Bool) (M : Masks) (i : ℕ) : Letter → Op3 (B × I)
  | out => 1 - draw τ (M i plus) - draw τ (M i minus)
  | plus => draw τ (M i plus)
  | minus => draw τ (M i minus)

def step (τ : B → Bool) (k : ℝ) (W : Op3 (B × I)) (M : Masks) (i : ℕ) (e : Letter) :=
  shot k W (face τ M i e)

omit [QuantAPI] [GlyphAPI] in
/-- Exact reconstruction; the outer letter is defined by the remainder. -/
lemma step_total (τ : B → Bool) (k : ℝ) (W : Op3 (B × I)) (M : Masks) (i : ℕ) :
    total (step τ k W M) i = window k ∘ₗ W ∘ₗ window k := by
  simp only [total, step, shot, ← add_mul, ← mul_add, face]
  rw [add_right_comm, sub_add_cancel, sub_add_cancel, mul_one]
  rfl

structure Scenario (s : Scale) (P : ℝ) (p : ℝ → Sym) (V U : Set Sky)
    (q : Hy (ℝ → Sym)) (δ : ℝ) (n : Hy ℕ) (m : ℕ) (zones : Letter → Set Sky)
    (d : Hy Seed) (M : Hy Masks) (τ : B → Bool) (W : Hy (Op3 (B × I))) : Prop
    extends Game s.b P p V U q δ n m zones d M, Early s.b P p V s.k n τ W, Flight s P q U τ W

variable {p : ℝ → Sym} {V : Set Sky} {δ : ℝ} {n : Hy ℕ} {m : ℕ} {zones : Letter → Set Sky}
variable {d : Hy Seed} {M : Hy Masks}

namespace Scenario

variable (h : Scenario s P p V U q δ n m zones d M τ W)
include h

lemma face_mark {i : Hy ℕ} (hi : Ev (i < n)) (e) :
    Mark (I := I) s τ (M i e) (face τ M i e) := by
  have hd e := mark_draw (I := I) s τ (h.trained hi e)
  cases e
  · exact ((Marks.one.sub (hd _)).sub (hd _)).congr_sym ((h.split i).mono fun g _ => g)
  · exact hd _
  · exact hd _

lemma mask {i : Hy ℕ} (hi : Ev (i < n)) {e : Hy Letter} (e' : Letter) (he : Ev (e = e')) :
    Glyph (I := I) s.b τ (zones e') (window s.k * face τ M i e) := by
  have hw : Glyph (I := I) s.b τ univ (window s.k) := glyph_band ..
  have hf := (h.face_mark hi e').glyph (h.soft i e') (h.zone hi e')
  exact ((hw.comp hf).subset inter_subset_right).congr (he.mono fun g => by rw [g]; rfl)

lemma any_mask {i : Hy ℕ} (hi : Ev (i < n)) (e : Hy Letter) :
    Glyph (I := I) s.b τ univ (window s.k * face τ M i e) :=
  let ⟨_,he⟩ := const_fin e
  (h.mask hi _ he).univ

omit [QuantAPI] [GlyphAPI] in
lemma interval (c : Hy (ℕ → Op3 (B × I)))
    (hc : ∀ i : Hy ℕ, Ev (i < n) → Glyph s.b τ univ (c i))
    (i j : Hy ℕ) (hi : Ev (i ≤ j)) (hj : Ev (j ≤ n)) :
    Ev (Bd (vsob 0) (vsob 0)
      (chain (fun u => c u ∘ₗ W ∘ₗ window s.k) i j) (growth s.k)) := by
  have g := h.weakGrowth (m := j-i) (hj.mono fun _ => by omega) (C := fun u => c (i+u))
    (fun u hu => hc _ ((hu.and hj).mono fun _ => by omega))
  filter_upwards [g,hi,s.one] with _ g hi hk
  let T := fun u => c u ∘ₗ W ∘ₗ window s.k
  change Bd _ _ (chain (fun u => T (i+u)) 0 (j-i)) _ at g
  rw [chain_shift, Nat.add_zero, Nat.add_sub_of_le hi] at g
  rw [vsob_zero]
  exact g.mono (Real.rpow_le_rpow_of_exponent_le hk (by rarith))

lemma plain (v : Hy Word) (i j : Hy ℕ) (hi : Ev (i ≤ j)) (hj : Ev (j ≤ n)) :
    Ev (Bd (vsob 0) (vsob 0) (play (step τ s.k W M) v i j) (growth s.k)) :=
  h.interval _ (fun u hu => h.any_mask hu (v u)) i j hi hj

lemma plus_extra {c : Hy (Link → Sym)} (hc : ∀ j : Link, Trained s.b (c j))
    (hs : ∀ j : Link, Soft (c j)) (v : Hy Word) (a : Hy (ℕ → Link))
    (i j : Hy ℕ) (hi : Ev (i ≤ j)) (hj : Ev (j ≤ n)) :
    Ev (Bd (vsob 0) (vsob 0)
      (extra (step τ s.k W M) (fun u => draw τ (c u)) v a i j) (growth s.k)) := by
  refine h.interval (fun u => draw τ (c (a u)) * (window s.k * face τ M u (v u))) ?_ i j hi hj
  intro u hu
  obtain ⟨x,hx⟩ := const_fin (a u)
  have g := (mark_draw (I := I) s τ (hc x)).glyph_univ (hs x)
  exact (g.comp (h.any_mask hu (v u))).univ.congr (hx.mono fun he => by rw [he]; rfl)

lemma local_drop (v : Hy Word) (i : Hy ℕ) (hi : Ev (i+(m+2) ≤ n))
    (bad : Ev (¬ Window m (fun j => v (i+j)))) :
    Ev (Bd (vsob 0) (vsob 0) (play (step τ s.k W M) v i (i+(m+2))) (Late.forbidden s.k)) := by
  obtain ⟨w,bad,hw⟩ := std_bad _ bad
  have g := h.forbidden (m+2) (C := fun j => window s.k * face τ M (i+j) (v (i+j)))
    (fun j => zones (w j)) (fun _ _ => h.closed _)
    (fun j hj => h.mask (hi.mono fun _ => by omega) _ (hw j))
    (by rintro ⟨z,hz,path⟩; exact bad (h.test w z hz path))
  filter_upwards [g,s.one] with _ g hk
  let T := fun j => step τ s.k W M j (v j)
  change Bd _ _ (chain (fun j => T (i+j)) 0 (m+2)) _ at g
  rw [chain_shift, Nat.add_zero] at g
  rw [vsob_zero]
  exact g.mono (Real.rpow_le_rpow_of_exponent_le hk (by rarith))

lemma arena (br : BracketRule) :
    Ev (Arena (vsob 0) n m s.k δ (step τ s.k W M)
      (fun i => draw τ (d.f i)) (fun i => draw τ (d.g i))
      (fun i => draw τ (d.left i)) (fun i => draw τ (d.right i))) := by
  simp only [arena_iff, ev_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [ev_forall,ev_imp]
    exact h.plain
  · simp only [ev_forall,ev_imp]
    exact h.plus_extra h.left h.soft_left
  · simp only [ev_forall,ev_imp]
    exact h.plus_extra h.right h.soft_right
  · exact ev_fin.mpr fun i => ((mark_draw s τ (h.f i)).cost 0 0).eventually _
  · exact ev_fin.mpr fun i => ((mark_draw s τ (h.g i)).cost 0 0).eventually _
  · exact ev_forall.mpr fun v => ev_forall.mpr fun i =>
      ev_imp.mpr fun hi => ev_imp.mpr (h.local_drop v i hi)
  · refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have hi₀ : Ev (i < n) := hi.mono fun _ => by omega
    have hi₁ : Ev (i+1 < n) := hi.mono fun _ => by omega
    exact (h.toFlight.pair (h.face_mark hi₁ minus) (h.trained hi₀ Letter.plus)
      (h.plus i) (h.pair hi₀)).eventually _
  · exact ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_fin.mpr fun e =>
      ev_imp.mpr fun he => ev_fin.mpr fun j =>
        (h.toFlight.forward (h.face_mark hi e) h.toFitsSeed
          (h.law i he.exists.choose_spec) j).eventually _
  · exact ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_fin.mpr fun e =>
      ev_imp.mpr fun he => ev_fin.mpr fun j =>
        (h.toFlight.backward (h.face_mark hi e) h.toFitsSeed
          (h.law i he.exists.choose_spec) j).eventually _
  · refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_fin.mpr fun e =>
      ev_imp.mpr fun he => ?_
    simp only [ev_forall, ev_imp]
    intro F G H hf hg hh ends hp hq
    exact (h.toFlight.cross br (h.face_mark hi e) h.toFitsSeed
      (h.law i he.exists.choose_spec)
      (.of_eventually hf) (.of_eventually hg) (.of_eventually hh) ends
      (.of_eventually hp) (.of_eventually hq)).eventually _

end Scenario

lemma Scenario.finish {L : ℝ}
    (h : Scenario s P p V U q (factor P L) n m zones d M τ W)
    (dur : Duration s P L n) (br : BracketRule) :
    Ev (Bd 1 1 ((window s.k ∘ₗ W ∘ₗ window s.k)^n) (s.k ^ (-1/200 : ℝ))) := by
  have g := dur.close _ _ _ _ _ _ _ (.of_forall (by intro _ i _; exact step_total ..))
    (h.arena br)
  simpa only [vsob_zero] using g

theorem late (br : BracketRule)
    (steps : ∀ {P : ℝ} {T : Set ℝ} {p : ℝ → Sym},
      1 ≤ P → Icc 0 P ⊆ T → Hamilton T 100000 p → Steps P p) :
    LateAPI := by
  constructor
  intro I _ _ P T p l E R S c r L D q a hP hT hp hc ha hb U hu hs
  obtain ⟨V,hV,sub,game⟩ := game_exists (steps hP hT hp) hc ha hb hu hs
  refine ⟨V,hV,sub,?_⟩
  intro B _ τ b k n W ht he push
  have hk : Ev (1 ≤ k) := by ugrow [ht.pos,ht.high]
  let s : Scale := ⟨b,k,hk,ht.high⟩
  have flight : Flight s P q U τ W :=
    ⟨fun x lo hi => .of_one (he.bd x ⟨lo,hi⟩), push⟩
  obtain ⟨m,zones,d,M,hgame⟩ := game ht flight.sends
  have sc : Scenario s P p V U q (factor P L) n m zones d M τ W := ⟨hgame,he,flight⟩
  refine sc.finish ⟨hP,ha.large,?_,ht.words,ht.squeeze⟩ br
  intro j
  have : Ev ((j:ℝ) ≤ n) := by
    ugrow [ht.long, show Ev (0 ≤ (n:ℝ)) from .of_forall (Nat.cast_nonneg _)]
  exact this.mono fun h => Nat.cast_le.mp h

/-! ## Ray transport and bracket inputs -/

omit [QuantAPI] [GlyphAPI] in
lemma liveStep_ray {T : Set ℝ} {k : ℕ} (hp : Hamilton T k p) {x y : ℝ}
    (hx : x ∈ T) (hy : y ∈ T) : LiveStep (fun z => ray p x z y) := by
  refine ⟨fun h => hp.ray_ne hx h hy, .of_deck_dil ?_ ?_ ?_⟩
  · intro z hz
    have hc : ContinuousAt (fun z => ray p x z y) z :=
      (hp.cd_ray hx hz hy).continuousAt.comp (f := fun z => (x,z,y))
        (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
    exact (continuousAt_sky (hp.ray_ne hx hz hy)).comp (f := fun z => ray p x z y) hc
  · intro z hz i
    rw [hp.ray_deck hx hz hy, sky_deck]
  · intro z hz r hr
    rw [hp.ray_dil hx hz hy hr, sky_dil _ hr]

omit [QuantAPI] [GlyphAPI] in
lemma steps {T : Set ℝ} {k : ℕ} (hP : 1 ≤ P) (hT : Icc 0 P ⊆ T) (hp : Hamilton T k p) :
    Steps P p :=
  have h0 := hT ⟨le_rfl,zero_le_one.trans hP⟩
  have h1 := hT ⟨zero_le_one.trans hP,le_rfl⟩
  ⟨liveStep_ray hp h0 h1,liveStep_ray hp h1 h0,fun h => hp.ray_back h0 h h1⟩

omit [QuantAPI] [GlyphAPI] in
lemma ham_turn (σ : Bool) (f g : Sym) (z : Z) :
    pol σ * hamApply f g (turn σ z) =
      hamApply (fun x => f (turn σ x)) (fun x => g (turn σ x)) z := by
  rw [← hamApply_pol σ f g z]
  rw [show (fun x => pol σ * f (turn σ x)) = pol σ • (fun x => f (turn σ x)) from rfl,
    hamApply_const_smul_left, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  cases σ <;> simp [turn, pol]

lemma quant_draw {b : Budget} {f : Hy Sym} (hf : Trained b f) :
    Quant b 0 (198/100) (sdiag fun i z => f (turn (τ i) z) • 1)
      (draw (I := I) τ f) := by
  have h := (GlyphAPI.ink_stamp (I := I) (a := fun _ => f) τ (fun _ => hf)).quant
  simp only [Complex.coe_smul] at h
  exact h.weaken

omit [QuantAPI] [GlyphAPI] in
lemma high_turn_test {b : Budget} {f : Hy Sym} (hf : Trained b f) (σ : Bool) :
    HighJet b 1 0 0 2 (fun z => f (turn σ z)) :=
  UnitGrade.jet (k := 2) ((hf.turn_comp σ).of_le (by decide))

lemma bracketRule : BracketRule := by
  intro B I _ _ _ s τ f g hf hg
  unfold Marks Ink oriented
  simp only [ham_turn, Complex.coe_smul]
  exact (quant_comm_scalars (quant_draw (τ := τ) hf) (quant_draw (τ := τ) hg)
    (fun _ => high_turn_test hf _) (fun _ => high_turn_test hg _)).weaken

theorem lateAPI : LateAPI := late bracketRule steps

end He.Late
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Late.lateAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
