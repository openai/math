module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.Bounds
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.MotionAcrossHole
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion

/-!
# Collect shell contributions

We prove each semantic preservation separately (mask, ripple, gap spectrum,
thread). Here we give a common reduction `Survey.project` to the single
shell at fixed longitudinal parameter; if its grid size is fixed, further
to the ray at one grid point.
-/

open OAI.Analysis AsymptoticField.Hyperfinite
open AsymptoticField.PlanarIsometry AsymptoticField.SpatialIntegral
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open AsymptoticField Asymptotic.Wind Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀]

namespace Shade

variable (S : Shade I)

/-- Entrywise semantic condition. Below we lift it through sums and
integrals of NI bounded families, under common cut parameters (etc.). -/
def vfit (f : I → AsymptoticVector3) (w : Weight) : Prop := ∀ k, S.fit (fun i => f i k) w

variable {w : Weight} {f g : I → AsymptoticVector3}

lemma vadd (hf : S.vfit f w) (hg : S.vfit g w) : S.vfit (fun i => f i + g i) w :=
  fun k => S.add (hf k) (hg k)

lemma vsmul {a} (ha : S.fit a 0) (hf : S.vfit f w) : S.vfit (fun i => a i • f i) w :=
  fun k => S.mul_le ha (hf k) (by simp)

lemma vcongr (hf : S.vfit f w) (e : ∀ i, f i = g i) : S.vfit g w :=
  funext e ▸ hf

lemma vci {a b} {f : I → 𝓡 → AsymptoticVector3} {A : ℝ}
    (hf : ∀ t ∈ uIcc a b, S.vfit (fun i => f i t) w)
    (ni : NearlyInternalOn (Function.uncurry f) (univ ×ˢ uIcc a b))
    (bd : ∀ i, ∀ t ∈ uIcc a b, ‖f i t‖ ≤ A) :
    S.vfit (fun i => AsymptoticField.intervalIntegral a b (f i)) w := by
  intro k
  refine S.congr (S.ci (fun t ht => hf t ht k) (ni.apply k)
    (fun i t ht => (norm_le_pi_norm ..).trans (bd i t ht))) fun i => ?_
  exact intervalIntegral_map
    (ni.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id) fun _ h => ⟨trivial, h⟩)
    (L := ContinuousLinearMap.proj k) (NearlyInternalOn.eval k)

lemma vsum {s : Hyper (Finset ℕ)} (hs : s.card.Poly) {f : I → Hyper ℕ → AsymptoticVector3} {A : ℝ}
    (hf : ∀ t ∈ s, S.vfit (fun i => f i t) w)
    (ni : NearlyInternalOn (Function.uncurry f) (univ ×ˢ s.carrier))
    (bd : ∀ i, ∀ t ∈ s, ‖f i t‖ ≤ A) :
    S.vfit (fun i => s.sum (f i)) w := by
  intro k
  refine S.congr (S.hsum hs (fun t ht => hf t ht k) (ni.apply k)
    (fun i t ht => (norm_le_pi_norm ..).trans (bd i t ht))) fun i => ?_
  exact Hyper.sum_map hs
    (ni.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id) fun _ h => ⟨trivial, h⟩)
    (NearlyInternalOn.eval k) (fun _ _ => rfl)

lemma vgrid {n : Hyper ℕ} (hn : n.Poly) {f : I → 𝓡 → AsymptoticVector3} {A : ℝ}
    (hf : ∀ k ∈ n.range, S.vfit (fun i => f i (k.colNat / n.colNat)) w)
    (ni : NearlyInternal (Function.uncurry f))
    (bd : ∀ i t, ‖f i t‖ ≤ A) :
    S.vfit (fun i => Lens.grid n (f i)) w :=
  S.vsmul (S.const _) (S.vsum hn.card_range hf
    (ni.after (NearlyInternalOn.id.fst.prod
      ((Lens.ni_gridNodes hn).comp NearlyInternalOn.id.snd (fun _ h => h.2))))
    (fun i _ _ => bd i _))

lemma vspace {d : ℕ} {f : I → AsymptoticVector d → AsymptoticVector3} {A : ℝ}
    (hf : ∀ x, S.vfit (fun i => f i x) w)
    (ni : NearlyInternal (Function.uncurry f)) (bd : ∀ i x, ‖f i x‖ ≤ A)
    (supp : UniformSupportOn (Function.uncurry f) univ) :
    S.vfit (fun i => spaceIntegral (f i)) w := by
  intro k
  obtain ⟨r, hr⟩ := supp
  refine S.congr (S.space (fun x => hf x k) (ni.apply k)
    (fun i x => (norm_le_pi_norm ..).trans (bd i x))
    ⟨r, fun i hi x hx => congrFun (hr i hi x hx) k⟩) fun i => ?_
  exact spaceIntegral_clm
    ⟨ni.after ((NearlyInternalOn.const i).prod NearlyInternalOn.id), r, hr i trivial⟩
      (ContinuousLinearMap.proj k)

lemma vmul {K : I → AsymptoticMatrix3} (k : ∀ a b, S.fit (fun i => K i a b) 0)
    (hf : S.vfit f w) : S.vfit (fun i => K i *ᵥ f i) w :=
  fun a => S.sum (s := Finset.univ) (w := w) (fun b _ => S.mul_le (k a b) (hf b) (by simp))

lemma vsub (hf : S.vfit f w) (hg : S.vfit g w) (b : Bool) :
    S.vfit (fun i => f i - if b then g i else 0) w := by
  have : S.vfit (fun i => if b then g i else 0) w := by
    cases b
    · exact fun _ => S.zero w
    · exact hg
  exact fun k => S.sub (hf k) (this k)

end Shade

namespace Polar
open Memory
open scoped Asymptotic.Hyper

/-- Setup fixed throughout a scene projection claim. -/
structure Scan (M : Memory) (S : Shade I) (μ : I → Mask) (v : I → Visit)
    (p : I → AsymptoticVector3) (f : I → Bool → AsymptoticVector3 → AsymptoticVector3) (obs : Bool)
    (e : EvalParams) (A : ℝ) (w : Weight) : Prop where
  good : M.Good
  fit (i) : M.s.fits (v i).depth
  niMask : NearlyInternal μ
  visit : Visit.Family v univ
  point : NearlyInternal p
  src (i) : Scene.Source e (f i) A
  field (b) : NearlyInternal (fun q : I × AsymptoticVector3 => f q.1 b q.2)
  init : S.vfit (fun i => f i obs (p i)) w

/-- Condition on a lens allowed at this step; restrict cross-room. -/
structure Access (M : Memory) (a : Hyper ℕ) (obs bro src sub0 : Bool)
    (j : Lens) : Prop where
  fits : j.Fits M.P bro a
  ne : j.r ≠ 0
  cross : obs ≠ src → sub0 = false ∧ j.r = 1

def lens (o : Hole I) (b : Hyper ℕ) (r d : 𝓡) (i : I) : Lens :=
  (o.ins i b, r, d)

lemma ni_lens {o : Hole I} (ni : NearlyInternal o.gap) (b r d) : NearlyInternal (lens o b r d) :=
  ((o.ni_ins ni).after (NearlyInternalOn.id.prod (.const b))).prod (.const _)

/-- Setup with a gap and the one-cycle preservation law. We use a dummy
gap when depth is fixed. -/
structure Survey (M : Memory) (S : Shade I) (μ : I → Mask) (v : I → Visit)
    (p : I → AsymptoticVector3) (f : I → Bool → AsymptoticVector3 → AsymptoticVector3) (obs : Bool)
    (e : EvalParams) (A : ℝ) (w : Weight) (o : Hole I) (a : Hyper ℕ) : Prop
    extends Scan M S μ v p f obs e A w where
  depth (i) : (v i).depth = o.ins i a
  fitA : M.s.fits a
  lengthNI : NearlyInternal o.gap
  gap : o.s ≤ a → ∀ (i : I) t, o.s ≤ t → t < o.stop i → (Asymptotic.Hyper.hides (μ i)) t
  mask (b) : S.fit (fun i => showLevel (μ i) (o.ins i b)) 0
  vol {b} : b ≤ a → S.fit (fun i => (M.s.size (o.ins i b))⁻¹) 0
  test {bro src sub0} {b} (le : b ≤ a) {r d}
    (access : ∀ i, Access M (v i).depth obs bro src sub0 (lens o b r d i))
    {τ} (ht : τ ∈ uIcc (-M.P.span bro) (M.P.span bro)) :
    S.vfit (fun i =>
      M.cycle (μ i) (v i) bro obs src sub0 (lens o b r d i) (f i src) (p i) τ) w

variable {M : Memory} {S : Shade I} {μ : I → Mask} {v : I → Visit}
  {p : I → AsymptoticVector3} {f : I → Bool → AsymptoticVector3 → AsymptoticVector3} {obs : Bool}
  {e : EvalParams} {A : ℝ} {w : Weight} {o : Hole I} {a : Hyper ℕ}
  {bro src sub0 : Bool}

namespace Scan
variable (h : Scan M S μ v p f obs e A w)
include h

/-- NI family for a sample seen in an integral/sum. -/
lemma tests (src) {J : Type} {J₀} [Model J J₀] {D : Set (I × J)} :
    M.TestFam D (fun q => μ q.1) (fun q => v q.1) (fun q => f q.1 src) (fun q => p q.1) :=
  have core : M.TestFam univ μ v (fun i => f i src) p :=
    ⟨h.good, fun i _ => h.fit i, h.niMask, h.visit, (h.field src).mono (subset_univ _), h.point⟩
  core.comp NearlyInternalOn.id.fst (mapsTo_univ ..)

lemma single (i src) : M.Test (μ i) (v i) (f i src) (p i) :=
  ⟨h.good, h.fit i, h.visit.angle_at trivial, ((h.src i).band src).ni⟩

lemma shell_bound (i) {j : Lens} (hj : j.Fits M.P bro (v i).depth) :
    ‖M.shell (μ i) (v i) bro obs src sub0 j (f i src) (p i)‖ ≤ A :=
  (h.single i src).shell_bound hj ((h.src i).band src).bound

variable [Nonempty I]

/-- If grid fixed, reduce further to single rays at grid points. -/
lemma fixed_cycle {j : Lens} (hj : ∀ i, j.Fits M.P bro (v i).depth) {τ}
    (test : ∀ k ∈ (M.s.m.ipow j.b).range,
      S.vfit (fun i => M.ray (μ i) (v i) bro obs src sub0 j (f i src) (p i) τ
        (k.colNat / M.s.len j.b)) w) :
    S.vfit (fun i => M.cycle (μ i) (v i) bro obs src sub0 j (f i src) (p i) τ) w :=
  let i := Classical.arbitrary I
  S.vgrid ((hj i).fit (h.fit i)) test
    ((h.tests src).ni_ray (.const _)
      (fun q _ => hj q.1) obs src sub0 (.const _) NearlyInternalOn.id.snd)
    (fun i _ => (h.single i src).ray_bound (hj i) ((h.src i).band src).bound)

end Scan

namespace Survey

variable (h : Survey M S μ v p f obs e A w o a)
include h

lemma shell {b} (le : b ≤ a) {r d} {j : I → Lens}
    (eq : ∀ i, j i = (o.ins i b, r, d))
    (access : ∀ i, Access M (v i).depth obs bro src sub0 (j i)) :
    S.vfit (fun i => M.shell (μ i) (v i) bro obs src sub0 (j i) (f i src) (p i)) w := by
  obtain rfl : j = lens o b r d := funext eq
  refine S.vsmul ?_ (S.vci (fun _ ht => h.test le access ht) ?_
    (fun i _ _ => (h.single i src).cycle_bound (access i).fits ((h.src i).band src).bound))
  · simp only [lens, Lens.factor, div_eq_mul_inv, ← inv_pow]
    exact S.const_mul (d ^ 2) (S.pow0 (h.vol le) 3)
  · have hj := ni_lens h.lengthNI b r d
    exact (h.tests src).ni_cycle
      (hj.after NearlyInternalOn.id.fst)
        (fun q _ => (access q.1).fits) obs src sub0 NearlyInternalOn.id.snd

lemma broad :
    S.vfit (fun i => M.broad (μ i) (v i) (f i) obs (p i)) w := by
  intro k
  simp only [Memory.broad, Finset.sum_apply]
  refine S.sum fun src _ => h.shell (b := a) le_rfl (r := 1) (d := M.P.U⁻¹) ?_ ?_ k
  · intro i; rw [h.depth]; rfl
  · exact fun _ => ⟨Lens.broad_fits .., one_ne_zero, fun _ => ⟨rfl, rfl⟩⟩

lemma near {b n} (hb : M.s.fits b) (hn : M.s.fits n) (sub0) :
    S.vfit (fun i => M.near (μ i) (v i) (f i) obs (p i) sub0 b n) w := by
  refine S.vsum hn.small.poly.card_range (fun k hk => ?_) ?_
    (fun i _ _ => h.shell_bound i (nearLens_fits h.good _ _))
  · refine h.shell (b := 0) zero_le (r := (M.nearLens (b + k)).r) (d := 1) ?_ ?_
    · intro i; rw [o.ins_zero]; rfl
    · exact fun _ => ⟨nearLens_fits h.good _ _,
        (nearLens_pos h.good (hb.add (hn.mono (Hyper.mem_range.mp hk).le))).ne',
        fun e => (e rfl).elim⟩
  · exact (h.tests obs).ni_nearSeq obs sub0 b
      NearlyInternalOn.id.snd

/-- Reindex far sum by actual shell levels, including a zeroth term
to make each interval a range. Surviving terms are in the image
of insertion since the mask vanishes in the gap. -/
lemma far :
    S.vfit (fun i => M.far (μ i) (v i) (f i) obs (p i)) w := by
  let F (i : I) (k : Hyper ℕ) := showLevel (μ i) k •
    M.shell (μ i) (v i) false obs obs false (Lens.far M.P k) (f i obs) (p i)
  have ni : NearlyInternalOn (fun q : I × Hyper ℕ => F q.1 q.2) {q | q.2 ≤ (v q.1).depth} :=
    (ni_showLevel (h.niMask.after NearlyInternalOn.id.fst) NearlyInternalOn.id.snd).smul
      ((h.tests obs).ni_shell
        ((Lens.ni_far _).after NearlyInternalOn.id.snd)
          (fun _ hk => Lens.far_fits _ hk) obs obs false)
  have le i k : o.ins i k ≤ (v i).depth ↔ k ≤ a := by rw [h.depth, Hole.ins_le_ins]
  have spec k (hk : k ≤ a) : S.vfit (fun i => F i (o.ins i k)) w :=
    S.vsmul (h.mask k) (h.shell hk (r := 1) (d := M.P.R⁻¹) (fun _ => rfl)
      (fun i => ⟨Lens.far_fits _ ((le i k).mpr hk), one_ne_zero, fun e => (e rfl).elim⟩))
  have mem {k b : Hyper ℕ} : k ∈ (1 + b).range ↔ k ≤ b := by
    rw [add_comm, Hyper.mem_range, Hyper.lt_hsucc_iff]
  have card := (Hyper.poly_one.add h.fitA.small.poly).card_range
  have sum : S.vfit (fun i => (1 + a).range.sum (fun k => F i (o.ins i k))) w := by
    refine S.vsum card (A := A) (fun k hk => spec k (mem.mp hk)) ?_ ?_
    · exact ni.comp (f := fun q : I × Hyper ℕ => (q.1, o.ins q.1 q.2))
        (NearlyInternalOn.id.fst.prod ((o.ni_ins h.lengthNI).after NearlyInternalOn.id))
        (fun _ h => (le _ _).mpr (mem.mp h.2))
    · intro i k hk
      unfold F
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_showLevel_le ..)).trans
        (h.shell_bound i (Lens.far_fits _ ((le _ _).mpr (mem.mp hk))))
  refine S.vcongr (S.vsub sum (spec 0 zero_le) true) fun i => ?_
  have ni' : NearlyInternalOn (F i) (1 + (v i).depth).range.carrier :=
    ni.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id) (fun _ hk => mem.mp hk)
  have poly := (h.fit i).small.poly
  rw [← o.sum_insert i card (Hyper.poly_one.add poly).card_range
    (fun k => by rw [mem, mem, le]) ni', Hyper.sum_range_add Hyper.poly_one poly ni',
    Hyper.sum_range_one, Hole.ins_zero, ite_eq_left rfl, add_sub_cancel_left]
  · exact congrArg (v i).depth.range.sum (funext fun k => congrArg (F i) (add_comm 1 k))
  · intro k hk hl hr
    have hs := hl.trans (mem.mp hk)
    rw [h.depth] at hs
    unfold F
    rw [showLevel_hide (h.gap (o.s_le_of_le_ins i hs) i k hl hr), zero_smul]

open Filter Topology in
/-- Passing also through the uniform limit. -/
lemma project {stride} (hs : M.Steps stride) :
    S.vfit (fun i => M.project stride (μ i) (v i) (f i) obs (p i)) w := by
  have part (n) : S.vfit (fun i => M.part stride (μ i) (v i) n (f i) obs (p i)) w :=
    S.vadd (S.vadd (S.vadd (S.vadd h.init h.broad) h.far)
      (h.near M.s.fits_zero hs.fits _)) (h.near hs.fits (hs.fits.natMul n) _)
  intro k
  refine S.closed (fun n => part n k) (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_)
  filter_upwards [(hs.rate e A).eventually (gt_mem_nhds hε)] with n hn i
  rw [dist_eq_norm, ← Pi.sub_apply]
  have r : M.Ready stride (μ i) (v i) e (f i) A :=
    ⟨h.good, hs, h.fit i, h.visit.angle_at trivial, h.src i⟩
  exact ((norm_le_pi_norm ..).trans (r.approx n _ _)).trans_lt hn

end Survey

namespace Scan

variable [Nonempty I] (h : Scan M S μ v p f obs e A w)
include h

/-- With depth fixed the single-cycle test itself reduces further,
to the individual rays (grid points), since no grid changes with the
parameter. -/
lemma fixed_project {stride} (hs : M.Steps stride) (depth : ∀ i, (v i).depth = a)
    (mask : ∀ b, S.fit (fun i => showLevel (μ i) b) 0)
    (test : ∀ {bro src sub0} {j}, (∀ i, Access M (v i).depth obs bro src sub0 j) →
      ∀ {τ}, τ ∈ uIcc (-M.P.span bro) (M.P.span bro) →
      ∀ k ∈ (M.s.m.ipow j.b).range,
      S.vfit (fun i => M.ray (μ i) (v i) bro obs src sub0 j (f i src) (p i) τ
        (k.colNat / M.s.len j.b)) w) :
    S.vfit (fun i => M.project stride (μ i) (v i) (f i) obs (p i)) w := by
  let z : Hole I := ⟨1, zero_lt_one, fun _ => 0⟩
  have ins (i b) : z.ins i b = b := by
    rcases lt_or_ge b z.s with l | l
    · exact z.ins_low i l
    · exact (z.ins_high i l).trans (add_zero _)
  apply Survey.project (o := z) (a := a) (e := e) (A := A) _ hs
  let i := Classical.arbitrary I
  refine ⟨h, fun i => (depth i).trans (ins i a).symm, depth i ▸ h.fit i,
    NearlyInternalOn.const _, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ l r => False.elim (not_lt_of_ge l (r.trans_le (add_zero _).le))
  · simpa only [ins]
  · intro b _
    simp only [ins]
    exact S.const _
  · intro bro src sub0 b _ r d access τ ht
    simp only [lens, ins] at access ⊢
    exact h.fixed_cycle (fun i => (access i).fits) (test access ht)

end Scan

/-! ## Scenes without untwisting -/

variable {stride : Hyper ℕ} {base : 𝓡}

lemma horiz_frame (hb : base ≠ 0) {v : Visit} (fit : M.s.fits v.depth) (μ obs p)
    {x : AsymptoticVector3} (hx : x 2 = 0) :
    (M.scene stride base μ v).horiz obs p x =
      M.frame μ (v.atZ M.s (p 2)) obs (hor p) *ᵥ x := by
  have ne : M.h base v.depth ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb (M.s.size_pos fit).ne') (M.s.wid_pos fit).ne'
  simp only [Scene.horiz, Memory.scene]
  rw [M.A_horizontal _ _ _ _ _ _ hx, inv_smul_smul₀ ne]

lemma mul_sample_bound {K : AsymptoticMatrix3} (hk : ‖K‖ ≤ 1) {x y : AsymptoticVector3}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (b : Bool) :
    ‖K *ᵥ (x - if b then y else 0)‖ ≤ A := by
  refine (norm_mulVec_le_of_le hk ?_).trans (one_mul A).le
  split
  · exact um_sub hx hy
  · rwa [sub_zero]

lemma abs_span (good : M.Good) {τ} (ht : τ ∈ uIcc (-M.P.span bro) (M.P.span bro)) :
    |τ| ≤ M.P.span bro := by
  rw [uIcc_of_le (neg_le_self (good.profile.span_pos bro).le)] at ht
  exact abs_le.mpr ht

/-- Direct semantic conditions (no untwisting) for scenes at fixed depth.
Assume semantic conditions for normalized memory quantities,
in particular before horizontal averaging. -/
lemma plain [Nonempty I] (good : M.Good) (hs : M.Steps stride) (hb : base ≠ 0)
    (fit : M.s.fits a) (depth : ∀ i, (v i).depth = a)
    (ni : NearlyInternal μ) (visit : Visit.Family v univ)
    (mask : ∀ b, S.fit (fun i => showLevel (μ i) b) 0)
    (sample : ∀ z, M.Samples S μ (fun i => (v i).atZ M.s z)) :
    Scene.Plain e S (fun i => M.scene stride base (μ i) (v i)) := by
  have fit' (i) : M.s.fits (v i).depth := (depth i).symm ▸ fit
  constructor
  · intro b p j l
    simp only [Memory.scene, Memory.A, Matrix.of_apply, depth]
    exact S.mul_const ((sample _).frame ..) _
  · intro b p j l
    simp only [Memory.scene, Memory.B, Matrix.of_apply, depth]
    exact S.const_mul _ (S.adjugate ((sample (p 2)).frame b (hor p)) j l)
  · simp only [Memory.scene, depth]
    exact S.const _
  · simp only [Memory.scene, depth]
    exact mask _
  · intro b p x d hx hd
    simp only [Scene.baseline, horiz_frame hb (fit' _) _ _ _ hx]
    exact (sample _).den _ _ _ _
  intro f A field band spec obs p
  have scan : Scan M S μ v (fun _ => p) f obs e A 0 :=
    ⟨good, fit', ni, visit, .const _, band, field, spec obs p⟩
  refine scan.fixed_project hs depth mask ?_
  intro bro src sub0 j access τ ht k _
  change S.vfit (fun i => spaceIntegral (M.pixel _ _ _ _ _ _ _ _ _ _ _)) 0
  refine S.vspace (A := A) (fun h => ?_) ?_ ?_ ?_
  · simp only [pixel, Memory.sample, depth]
    refine S.vmul ?_ (S.vsub (spec _ _) (spec _ _) _)
    exact (sample _).kernel bro obs src (fun i => (access i).fits)
      (Lens.ni_gridPhase (.const _) (fun _ _ => fit) (.const _) .id) _ _ (abs_span good ht)
  · exact (scan.tests src).ni_pixel (.const _)
      (fun _ _ => (access _).fits) obs src sub0 (.const _) (.const _) NearlyInternalOn.id.snd
  · exact fun i _ => mul_sample_bound (good.kernel_bound ..)
      (((band i).band src).bound _) (((band i).band src).bound _) _
  · exact ⟨1, fun _ _ _ hh => good.pixel_cut hh⟩

set_option backward.isDefEq.respectTransparency false in
lemma plain_mask [Nonempty I] (good : M.Good) (hs : M.Steps stride)
    (hb : base ≠ 0) (rule : MaskRule S M.s.α μ) {v : Visit}
    (fit : M.s.fits v.depth) (ni : NearlyInternal v.angle) :
    Scene.Plain e S (fun i => M.scene stride base (μ i) v) := by
  refine plain good hs hb fit (fun _ => rfl) rule.ni (.const ni) ?_
    (fun z => good.mask_samples rule fit (Visit.ni_atZ ni fit z))
  intro b
  refine rule.fit (ni_showLevel rule.ni (.const _)) ?_
  refine (rule.quiet b).mono fun k h i => ?_
  simp only [showLevel, Asymptotic.Hyper.hides, h]

lemma plain_ripple {S : Shade 𝓡} (good : M.Good) (hs : M.Steps stride) (hb : base ≠ 0)
    (sp : M.Sparse S) (μ : Mask) {v : Visit}
    (fit : M.s.fits v.depth) (ni : NearlyInternal v.angle) (l) {r} (hr : M.s.fits r) :
    Scene.Plain e S (fun θ => M.scene stride base μ (v.turn (M.s.ripple l r θ))) := by
  refine plain good hs hb fit (fun _ => rfl) (.const _) ?_ (fun _ => S.const _) ?_
  · exact (Visit.Family.const ni).turn
      (M.s.niOn_ripple (.const _) (.const _)
        (fun _ _ => hr) NearlyInternalOn.id.fst NearlyInternalOn.id.snd)
  · intro z
    simp only [Visit.turn_atZ]
    exact sp.samples μ (v := v.atZ M.s z) fit (Visit.ni_atZ ni fit z) l hr

end Polar

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
