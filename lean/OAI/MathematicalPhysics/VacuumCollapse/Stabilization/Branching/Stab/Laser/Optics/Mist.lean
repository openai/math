module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.OpticsReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Extra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Low-amplitude criterion with local splitting

Cf. Ho2. We use jet estimates with power gain at the pulse frequency
scale. The splitting is local in whichever chart is convenient,
then moved to the physical cylinder:

* a slow field (not required to solve any equations), smooth-close to
  the background with power gains;
* plus the mist, also with power gains but at the pulse scale, with one
  extra power of smallness.

This algebra of estimates works smoothly under nonlinear change. The
jet method also gives Ricci estimates on the slow part; splitting off
the mist from actual vacuum metrics and using cutoff, we can arrange
the low-amplitude kernel hypotheses.

The notation for estimates here is at a hyperpoint, typically used on
an entire halo so as to enable germ localization and compactness.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter _root_.Set SmoothBranching.Ultra
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances

open SmoothBranching.Bichar SmoothBranching.Geometry.Kernel

section
local notation "r" => pulse.K⁻¹
local notation "B" => pulse.sub

variable {X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {x : X} {y : Hy X} {f₀ : X → E} {f g : Hy (X → E)}

def Puff (n : ℕ) (t : Hy ℝ) (f : Hy (X → E)) (y : Hy X) : Prop :=
  ∃ a : Hy ℝ, a ≺[B] t ∧ JetAt B n a f y

namespace Puff

variable {t : Hy ℝ}

lemma iff : Puff n t f y ↔ Ev (ContDiffAt ℝ n f y) ∧ jnorm n f y ≺[B] t :=
  ⟨fun ⟨_, ha, hj⟩ => ⟨hj.cd, by ugrow [ha, hj.bound]⟩,
    fun ⟨h1, h2⟩ => ⟨_, h2, h1, .rfl⟩⟩

lemma zero (ht : Ev (0 < t)) : Puff n t (fun _ => (0 : E)) y :=
  ⟨0, by ugrow [ht], .zero⟩

lemma of_le (h : Puff n t f y) {m} (hm : m ≤ n) : Puff m t f y :=
  let ⟨_, ha, hj⟩ := h
  ⟨_, ha, hj.of_le (.of_forall hm)⟩

lemma congr (h : Puff n t f y) (he : Ev (g =ᶠ[𝓝 y] f)) : Puff n t g y :=
  let ⟨_, ha, hj⟩ := h
  ⟨_, ha, hj.congr he⟩

lemma add (h : Puff n t f y) (hg : Puff n t g y) : Puff n t (f+g) y := by
  obtain ⟨a, ha, hf⟩ := h
  obtain ⟨b, hb, hg⟩ := hg
  rcases pulse.sub.total a b with hi|hi
  · exact ⟨_, hb, (hf.mono hi).add hg⟩
  · exact ⟨_, ha, hf.add (hg.mono hi)⟩

lemma prodMk {g : Hy (X → F)} (h : Puff n t f y) (hg : Puff n t g y) :
    Puff n t (fun z => (f z, g z)) y := by
  obtain ⟨a, ha, hf⟩ := h
  obtain ⟨b, hb, hg⟩ := hg
  rcases pulse.sub.total a b with hi|hi
  · exact ⟨_, hb, (hf.mono hi).prodMk hg⟩
  · exact ⟨_, ha, hf.prodMk (hg.mono hi)⟩

lemma jet (h : Puff n t f y) (ht : t ≲[B] 1) : JetAt B n 1 f y :=
  let ⟨_, ha, hj⟩ := h
  hj.mono (by ugrow [ha, ht])

lemma tend (h : Puff n t f y) (ht : t ≲[B] 1) : Near (𝓝 0) (f y) := by
  obtain ⟨_, ha, hj⟩ := h
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  ugrow [hj.val, ha, ht]

lemma tend_add {c : E} (h : Puff n t (f - g) y)
    (ht : t ≲[B] 1) (hg : Near (𝓝 c) (g y)) : Near (𝓝 c) (f y) := by
  simpa using (h.tend ht).add hg

lemma jet_add (h : Puff n t (f - g) y)
    (ht : t ≲[B] 1) (hg : JetAt B n 1 g y) : JetAt B n 1 f y := by
  simpa using (h.jet ht).add hg

lemma post [CompleteSpace F] (h : Puff n t (f - g) y)
    (ht : t ≲[B] 1) (hg : JetAt B n 1 g y) {c} (hgc : Near (𝓝 c) (g y)) {φ : E → F}
    (hc : ContDiffAt ℝ (n+1 : ℕ) φ c) :
    Puff n t ((φ ∘ f) - (φ ∘ g)) y :=
  let hf := h.jet_add ht hg
  let hfc := h.tend_add ht hgc
  let ⟨_, ha, hj⟩ := h
  ⟨_, ha, hj.comp_sub_of_near hf hg hc hfc hgc⟩

lemma pull {φ : Hy (G → X)} {z : Hy G}
    (h : Puff n t f y) (hφ : JetAt B n 1 φ z) (he : Ev (φ z = y)) :
    Puff n t (f ∘ φ) z :=
  let ⟨_, ha, hj⟩ := h
  ⟨_, ha, hφ.comp_left (hj.congr_point (he.mono Eq.symm)) (.const _)⟩

end Puff

lemma r_pos : Ev (0 < r) := pulse.K_pos.mono fun h => by positivity

lemma nudge : JetAt B n r (fun z : X => r • z) 0 := by
  simpa using ((JetAt.id (k:=n) (b:=B) (x:= 0) (E:=X) (by simp;exact .zero)).const_smul
    (c:=r) (.rfl))

lemma zoom_jet {a} (hj : JetAt B n a f y) :
    JetAt B n a (boost r f y) 0 := by
  refine JetAt.comp_centered (f := fun z => y + r • z)
    (hj.congr_point (.of_forall (by intro; simp))) ?_ (.const _)
  simpa using (nudge (X:=X) (n:=n)).mono (show r ≲[B] 1 by ugrow [k_small])

lemma Puff.zoom {t} (h : Puff n t f y) : Puff n t (boost r f y) 0 :=
  let ⟨_, ha, hj⟩ := h
  ⟨_, ha, zoom_jet hj⟩

lemma r_le : r ≲[B] 1 := by ugrow [k_small]

lemma Wisp.puff (h : Wisp f y) : Puff 60 r (boost r f y) 0 := h

lemma Wisp.pull [CompleteSpace X] {φ : G → X} {z : Hy G} {q}
    (h : Wisp f (φ z)) (hc : ContDiffAt ℝ (60+1 : ℕ) φ q) (hz : Near (𝓝 q) z) :
    Wisp (f ∘ φ) z := by
  let D : Hy (G → X) := fun w => r⁻¹ • (φ (z + r • w) - φ z)
  have b : JetAt B 60 1 (fun _ : G => z) 0 := JetAt.const (JetAt.of_near (k:=0) contDiffAt_id hz).val
  have a : JetAt B 60 1 (fun w => z + r • w) 0 :=
    b.add (nudge.mono r_le)
  have j : JetAt B 60 r (fun w => z + r • w - z) 0 := by simpa using nudge
  have e := j.comp_sub_of_near a b hc (by simpa) hz
  have jD : JetAt B 60 1 D 0 :=
    (e.const_smul (c:= r⁻¹) .rfl).mono (by ugrow [r_pos])
  refine (h.puff.pull jD (.of_forall (by intro; simp [D]))).congr ?_
  exact r_pos.mono fun h => .of_forall fun w => by
    simp [-inv_inv, boost, D, smul_inv_smul₀ h.ne']

lemma Wisp.tends (h : Wisp (f-g) y) {c} (hg : Near (𝓝 c) (g y)) :
    Near (𝓝 c) (f y) := by
  have : Near (𝓝 (0 : E)) (f y - g y) := by simpa [boost] using h.puff.tend r_le
  simpa using this.add hg

lemma Wisp.prodMk {g : Hy (X → F)} (h : Wisp f y) (hg : Wisp g y) :
    Wisp (fun z => (f z, g z)) y :=
  h.puff.prodMk hg.puff

lemma Wisp.post [CompleteSpace F] {φ : E → F} {c} (h : Wisp (f-g) y)
    (hg : JetAt B 60 1 g y) (hc : Near (𝓝 c) (g y))
    (hφ : ContDiffAt ℝ (60+1 : ℕ) φ c) :
    Wisp ((φ ∘ f)-(φ ∘ g)) y := by
  change Puff 60 r ((φ ∘ boost r f y)-(φ ∘ boost r g y)) 0
  exact Puff.post h.puff r_le (zoom_jet hg) (by simpa [boost]) hφ

/-- Power-saving jet convergence, at a hyperpoint `y`. -/
structure SlowAt (n : ℕ) (x : X) (y : Hy X)
    (f₀ : X → E) (f : Hy (X → E)) : Prop where
  near : Near (𝓝 x) y
  cd₀ : ContDiffAt ℝ n f₀ x
  puff : Puff n 1 (f-f₀) y

namespace SlowAt

lemma refl (hc : ContDiffAt ℝ n f₀ x) (hy : Near (𝓝 x) y) :
    SlowAt n x y f₀ f₀ := ⟨hy, hc, by simp; exact Puff.zero (.of_forall zero_lt_one)⟩

variable (h : SlowAt n x y f₀ f)
include h

lemma of_le {m} (hm : m ≤ n) : SlowAt m x y f₀ f :=
  ⟨h.near, h.cd₀.of_le (by exact_mod_cast hm), h.puff.of_le hm⟩

lemma jet₀ : JetAt B n 1 f₀ y := .of_near h.cd₀ h.near

lemma jet : JetAt B n 1 f y := h.puff.jet_add .rfl h.jet₀

lemma limit₀ : Near (𝓝 (f₀ x)) (f₀ y) :=
  h.cd₀.continuousAt.tendsto.comp h.near.tendsto

lemma limit : Near (𝓝 (f₀ x)) (f y) := h.puff.tend_add .rfl h.limit₀

lemma prodMk {g₀ : X → F} {g : Hy (X → F)} (hg : SlowAt n x y g₀ g) :
    SlowAt n x y (fun z => (f₀ z, g₀ z)) (fun z => (f z, g z)) :=
  ⟨h.near, h.cd₀.prodMk hg.cd₀, h.puff.prodMk hg.puff⟩

lemma post [CompleteSpace F] {φ : E → F} (hc : ContDiffAt ℝ (n+1 : ℕ) φ (f₀ x)) :
    SlowAt n x y (φ ∘ f₀) (φ ∘ f) :=
  ⟨h.near, (hc.of_le (by exact_mod_cast Nat.le_succ n)).comp _ h.cd₀,
    h.puff.post .rfl h.jet₀ h.limit₀ hc⟩

lemma close (hg : Puff n 1 (g-f) y) : SlowAt n x y f₀ g :=
  ⟨h.near, h.cd₀, by simpa using hg.add h.puff⟩

lemma congr {g₀} (he₀ : g₀ =ᶠ[𝓝 x] f₀) (he : Ev (g =ᶠ[𝓝 y] f)) :
    SlowAt n x y g₀ g :=
  ⟨h.near, h.cd₀.congr_of_eventuallyEq he₀, h.puff.congr
    ((he.and (h.near.ev (eventually_eventually_nhds.mpr he₀))).mono fun h => h.1.sub h.2)⟩

omit h in
lemma pull {ψ : G → X} {a} {z : Hy G} (h : SlowAt n (ψ a) (ψ z) f₀ f)
    (hc : ContDiffAt ℝ n ψ a) (hz : Near (𝓝 a) z) :
    SlowAt n a z (f₀ ∘ ψ) (f ∘ ψ) :=
  ⟨hz, h.cd₀.comp _ hc, h.puff.pull (.of_near hc hz) (.of_forall rfl)⟩

omit h in
lemma fderiv (h : SlowAt (n+1) x y f₀ f) :
    SlowAt n x y (fderiv ℝ f₀) (fderiv ℝ f) := by
  have le₁ : (1 : ℕ∞ω) ≤ ↑(n+1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  obtain ⟨_, ha, hj⟩ := h.puff
  refine ⟨h.near, h.cd₀.fderiv_right (by simp), _, ha, hj.fderiv.congr ?_⟩
  filter_upwards [h.jet.cd, h.jet₀.cd] with i hc hd
  filter_upwards [(hc.of_le le₁).eventually (by decide), (hd.of_le le₁).eventually (by decide)]
    with z hc hd using
    (fderiv_sub (hc.differentiableAt one_ne_zero) (hd.differentiableAt one_ne_zero)).symm

omit h in
lemma tends (h : ∀ y : Hy X, Near (𝓝 x) y → SlowAt n x y f₀ f) :
    TendsCAt n uf (@f) f₀ x := by
  have h0 : TendsCAt n uf (fun _ => f-f₀) 0 x := by
    refine .of_near_jet contDiffAt_const fun y hy => ?_
    obtain ⟨_, ha, hj⟩ := (h y hy).puff
    refine ⟨hj.cd, fun k hk => ?_⟩
    rw [iteratedFDeriv_zero, Pi.zero_apply, near_nhds_iff]
    simp only [dist_zero_right]
    have kn : k ≤ n := by exact_mod_cast hk
    ugrow [hj.iter (.of_forall kn), ha]
  simpa using h0.add (h _ (.const _)).cd₀.tendsCAt

end SlowAt

/-- A low-amplitude splitting into a slow and an oscillatory term. -/
structure Mild (x : X) (y : Hy X) (f₀ : X → E) (g f : Hy (X → E)) : Prop where
  slow : SlowAt 60 x y f₀ g
  wisp : Wisp (f-g) y
  cd : Ev (ContDiffAt ℝ 60 f y)

namespace Mild

lemma of_slow (h : SlowAt 60 x y f₀ f) : Mild x y f₀ f f :=
  ⟨h, by simp; exact Wisp.zero, h.jet.cd⟩

variable (h : Mild x y f₀ g f)
include h

lemma limit : Near (𝓝 (f₀ x)) (f y) :=
  h.wisp.tends h.slow.limit

lemma prodMk {k₀ : X → F} {l k : Hy (X → F)}
    (hk : Mild x y k₀ l k) :
    Mild x y (fun z => (f₀ z, k₀ z)) (fun z => (g z, l z)) (fun z => (f z, k z)) :=
  ⟨h.slow.prodMk hk.slow, h.wisp.prodMk hk.wisp, (h.cd.and hk.cd).mono fun h => h.1.prodMk h.2⟩

lemma post [CompleteSpace F] {φ : E → F} (hc : ContDiffAt ℝ 61 φ (f₀ x)) :
    Mild x y (φ ∘ f₀) (φ ∘ g) (φ ∘ f) :=
  ⟨h.slow.post hc, h.wisp.post h.slow.jet h.slow.limit hc,
    ((h.limit.ev (hc.eventually (by decide))).and h.cd).mono fun h =>
      (h.1.of_le (by decide)).comp _ h.2⟩

lemma congr {k₀} {l k : Hy (X → E)} (he₀ : k₀ =ᶠ[𝓝 x] f₀) (hl : Ev (l =ᶠ[𝓝 y] g))
    (hk : Ev (k =ᶠ[𝓝 y] f)) :
    Mild x y k₀ l k :=
  ⟨h.slow.congr he₀ hl, h.wisp.congr ((hk.and hl).mono fun h => h.1.sub h.2),
    (h.cd.and hk).mono fun h => h.1.congr_of_eventuallyEq h.2⟩

omit h in
lemma pull [CompleteSpace X] {ψ : G → X} {a} {z : Hy G}
    (h : Mild (ψ a) (ψ z) f₀ g f)
    (hc : ContDiffAt ℝ 61 ψ a) (hz : Near (𝓝 a) z) :
    Mild a z (f₀ ∘ ψ) (g ∘ ψ) (f ∘ ψ) :=
  ⟨h.slow.pull (hc.of_le (by decide)) hz, h.wisp.pull hc hz,
    (h.cd.and (hz.ev (hc.eventually (by decide)))).mono fun h =>
      h.1.comp _ (h.2.of_le (by decide))⟩

end Mild
end

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Ricci of the slow field -/

local notation "r" => pulse.K⁻¹
local notation "B" => pulse.sub
variable {x : V 4} {y : Hy (V 4)} {g₀ : Met} {l : Hy Met}

namespace SlowAt

lemma pi {ι E : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : V 4 → ι → E} {f : Hy (V 4 → ι → E)} {n}
    (h : ∀ i, SlowAt n x y (fun z => f₀ z i) (fun z => f z i)) :
    SlowAt n x y f₀ f := by
  choose a ha hj using fun i => (h i).puff
  let : LE (Hy ℝ) := ⟨fun u v => u ≲[B] v⟩
  let : IsTrans (Hy ℝ) LE.le := ⟨fun _ _ _ => Budget.Bound.trans⟩
  obtain ⟨j, -, hmax⟩ := Finset.exists_maximalFor (@a) Finset.univ Finset.univ_nonempty
  refine ⟨(h j).near, contDiffAt_pi.mpr fun i => (h i).cd₀, _, ha j, JetAt.pi fun i => ?_⟩
  exact (hj i).mono ((pulse.sub.total (a i) (a j)).elim id (hmax (Finset.mem_univ i)))

lemma partialJet {n} (h : SlowAt (n+1) x y g₀ l) (i) :
    SlowAt n x y (pd i g₀) (pd i l) :=
  h.fderiv.post (contDiffAt_id.clm_apply contDiffAt_const)

lemma jetTwo {n} (h : SlowAt (n+2) x y g₀ l) :
    SlowAt n x y (Coord.jet2 g₀) (Coord.jet2 l) := by
  unfold Coord.jet2
  refine ((h.of_le (by omega)).prodMk (pi fun i =>
    (h.partialJet i).of_le (by omega))).prodMk (pi fun i => pi fun j =>
    (h.partialJet j).partialJet i)

/-- Power estimate on the Ricci jet of the slow metric itself. -/
lemma curvature (h : SlowAt 60 x y g₀ l) (hg : Coord.IsMetricAt 2 g₀ x)
    (hl : Ev (Coord.IsMetricAt 2 l y)) :
    SlowAt 50 x y (Coord.ricci g₀) (Coord.ricci l) := by
  refine (((h.of_le (by decide)).jetTwo).post
    (Coord.analyticAt_ricciExpr hg.det_ne).contDiffAt).congr ?_ ?_
  · exact (hg.eventually (by decide)).mono fun _ hg => hg.ricci_eq_expr
  · exact hl.mono fun hl => (hl.eventually (by decide)).mono fun _ hl => hl.ricci_eq_expr

end SlowAt

/-! ## Saturating to a window -/

/-- Full uncorrected comparison in some neighborhood. -/
def Lamp (x : V 4) (g₀ : Met) (g : Hy Met) : Prop :=
  ∃ U, x ∈ U ∧ Plus uf (@g) (fun _ => Corr.unit) g₀ U

variable {g : Hy Met}

/-- Point test. Ricci *difference* is power-saving even with oscillations. -/
structure Spark (x : V 4) (y : Hy (V 4)) (g₀ : Met) (l g : Hy Met) : Prop
    extends Mild x y g₀ l g where
  curved : jnorm 50 (boost r (ricDiff l g) y) 0 ≺[B] 1

private def price (g₀ l g : Met) (R : ℝ) (z : V 4) : ℝ :=
  jnorm 60 (l - g₀) z + jnorm 50 (boost R (g - l) z) 0 / R +
    jnorm 50 (boost R (ricDiff l g) z) 0

private lemma price_low (h : Spark x y g₀ l g) :
    price g₀ l g r y ≺[B] 1 := by
  unfold price
  have h1 := Puff.iff.mp h.slow.puff
  have h2 := Puff.iff.mp (h.wisp.puff.of_le (show 50 ≤ 60 by decide))
  ugrow [h1.2, h2.2, h.curved, r_pos]

private def Test (g₀ l g : Met) (R : ℝ) (z : V 4) (δ : ℝ) : Prop :=
  price g₀ l g R z ≤ R ^ δ ∧ Sliced (g₀ z) ∧ Sliced (l z) ∧ Sliced (g z) ∧
    ContDiffAt ℝ 60 g₀ z ∧ ContDiffAt ℝ 60 l z ∧ ContDiffAt ℝ 60 g z

private lemma uniform_price (h : ∀ y : Hy (V 4), Near (𝓝 x) y → Spark x y g₀ l g)
    (hs : ∀ᶠ z in 𝓝 x, Sliced (g₀ z))
    (hm : ∀ y : Hy (V 4), Near (𝓝 x) y → Ev ((l y).IsSymm ∧ (g y).IsSymm)) :
    ∃ δ > (0 : ℝ), ∃ U, x ∈ U ∧ IsOpen U ∧ Ev (∀ z ∈ U, Test g₀ l g r z δ) := by
  have hr1 : Ev (r ≤ 1) := pulse.huge.one_lt.mono fun h => inv_le_one_of_one_le₀ h.le
  let q : Hy (ℕ → V 4 → Prop) := fun n z => Test g₀ l g r z (1 / (n + 1 : ℝ))
  have mono : Ev (∀ z, Monotone fun n => q n z) := by
    filter_upwards [r_pos, hr1] with i hr hr1 z m n hmn h
    exact ⟨h.1.trans (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by gcongr)), h.2⟩
  suffices hh : ∀ y : Hy (V 4), Near (𝓝 x) y → ∃ n : ℕ, Ev (q n y) by
    obtain ⟨n, W, hW, hq⟩ := uniformize_near q mono hh
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hW
    exact ⟨1 / (n+1 : ℝ), by positivity, U, hx, ho, hq.mono fun h _ hy => h _ (hU hy)⟩
  intro y hy
  specialize h y hy
  obtain ⟨ε, hstd, hε, hb⟩ := pulse.huge.strict_subpow_iff.mp (price_low h)
  obtain ⟨a, ha⟩ := std_zero_iff.mp hstd
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (show 0 < a from let ⟨_, he, hε⟩ := (ha.and hε).exists; he ▸ hε)
  use n
  filter_upwards [hy.ev hs, ha, hb, h.slow.jet₀.cd, h.slow.jet.cd, h.cd,
    pulse.K_pos, r_pos, hr1,
    h.slow.limit.tendsto.eventually_sliced hs.self_of_nhds ((hm y hy).mono fun h => h.1),
    h.toMild.limit.tendsto.eventually_sliced hs.self_of_nhds ((hm y hy).mono fun h => h.2)]
    with i hs he hb hc₀ hl hc hk hr hr1 hs' hs''
  refine ⟨le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hr hr1 hn.le), hs, hs', hs'', hc₀, hl, hc⟩
  rw [he, abs_one] at hb
  rw [Real.inv_rpow hk.le, ← one_div (pulse.K^a)]
  exact le_trans (le_abs_self _) ((le_div_iff₀' (by positivity)).mpr hb.le)

private lemma split {g₀ l g : Met} {R δ : ℝ} {z}
    (h : Test g₀ l g R z δ) (hr : 0 < R) :
    jnorm 60 (l - g₀) z ≤ R ^ δ ∧
    jnorm 50 (boost R (g - l) z) 0 ≤ R ^ (1 + δ) ∧
    jnorm 50 (boost R (ricDiff l g) z) 0 ≤ R ^ δ := by
  have hd := le_trans (le_add_of_nonneg_right (jnorm_nonneg ..)) h.1
  refine ⟨le_trans (le_add_of_nonneg_right (div_nonneg (jnorm_nonneg ..) hr.le)) hd, ?_, ?_⟩
  · rw [Real.rpow_add hr, Real.rpow_one]
    exact (div_le_iff₀' hr).mp (le_trans (le_add_of_nonneg_left (jnorm_nonneg ..)) hd)
  · exact le_trans (le_add_of_nonneg_left
      (add_nonneg (jnorm_nonneg ..) (div_nonneg (jnorm_nonneg ..) hr.le))) h.1

theorem Lamp.ignite [Geometry.Kernel.API]
    (hs : ∀ᶠ z in 𝓝 x, Sliced (g₀ z))
    (hm : ∀ y : Hy (V 4), Near (𝓝 x) y → Ev ((l y).IsSymm ∧ (g y).IsSymm))
    (h : ∀ y : Hy (V 4), Near (𝓝 x) y → Spark x y g₀ l g) :
    Lamp x g₀ g := by
  obtain ⟨δ, hδ, U, hx, ho, ht⟩ := uniform_price h hs hm
  have he (y : Hy (V 4)) (hy : Halo U y) : Ev (Test g₀ l g r y δ) := by
    obtain ⟨z, hz, h⟩ := hy
    exact (ht.and (h.ev (ho.eventually_mem hz))).mono fun h => h.1 _ h.2
  refine ⟨_, hx, (show Geometry.Kernel.Small U g₀ l g r δ from {
    op := ho
    sliced := fun _ hz => let ⟨_, h⟩ := ht.exists; (h _ hz).2.1
    tends := ?_
    inputs y hy := (he y hy).mono fun h =>
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
    pos := r_pos
    small := by ugrow [k_small]
    gain := hδ
    osc y hy := Bound.of_le (.of_forall (jnorm_nonneg ..))
      (((he y hy).and r_pos).mono fun h => (split h.1 h.2).2.1)
    ric y hy := Bound.of_le (.of_forall (jnorm_nonneg ..))
      (((he y hy).and r_pos).mono fun h => (split h.1 h.2).2.2)
  }).plus⟩
  intro z hz
  refine SlowAt.tends (n:=60) fun y hy => ?_
  have hh := he y ⟨z, hz, hy⟩
  refine ⟨hy, let ⟨_, h⟩ := ht.exists; (h _ hz).2.2.2.2.1,
    r ^ δ, ?_, hh.mono (fun h => h.2.2.2.2.2.1.sub h.2.2.2.2.1),
    Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
      ((hh.and r_pos).mono fun h => (split h.1 h.2).1)⟩
  have heq : Ev (r ^ δ = pulse.K ^ (-δ)) := pulse.K_pos.mono fun hk => by rw [Real.inv_rpow hk.le, Real.rpow_neg hk.le]
  have hh := pulse.Krpow_sub (neg_neg_of_pos hδ)
  simp only [Real.rpow_zero] at hh
  ugrow [heq, hh]

lemma Spark.of_slow (h : SlowAt 60 x y g₀ l) : Spark x y g₀ l l where
  toMild := .of_slow h
  curved := by
    simp only [ricDiff, sub_self]
    exact (Puff.iff.mp (Puff.zero (n:=50) (y:=y) (E:=Mat 4 4) (t:=1) (.of_forall zero_lt_one)).zoom).2

/-! ## From vacuum splittings -/

lemma Spark.vacuum (h : Mild x y g₀ l g)
    (hb : Coord.IsMetricAt 2 g₀ x) (hl : Ev (∀ᶠ z in 𝓝 y, (l z).IsSymm))
    (hv : Coord.ricci g₀ =ᶠ[𝓝 x] 0)
    (hv' : Ev (Coord.ricci g =ᶠ[𝓝 y] 0)) : Spark x y g₀ l g where
  toMild := h
  curved := by
    have hc := h.slow.curvature hb (by
      filter_upwards [h.slow.jet.cd, hl, h.slow.limit.ev
        (continuous_id.matrix_det.continuousAt.eventually_ne hb.det_ne)]
        with i hc hl hd using ⟨hc.of_le (by decide), hl, hd⟩)
    obtain ⟨a, ha, hj⟩ := hc.puff
    have hf : Puff 50 1 (ricDiff l g) y := by
      refine ⟨_, ha, hj.neg.congr ?_⟩
      filter_upwards [hv', h.slow.near.ev (eventually_eventually_nhds.mpr hv)]
        with i hv hb
      filter_upwards [hv, hb] with z hv hb
      simp [ricDiff, hv, hb]
    exact (Puff.iff.mp hf.zoom).2

private lemma amplitude (h : Spark x y g₀ l g) :
    ∃ A : Hy ℝ, A ≺[B] 1 ∧
      jnorm 52 (boost r (g-l) y) 0 ≲[B] (A*r) ∧
      jnorm 50 (boost r (ricDiff l g) y) 0 ≲[B] A := by
  let a : Hy ℝ := jnorm 52 (boost r (g-l) y) 0 / r
  have hv := (Puff.iff.mp (h.wisp.puff.of_le (show 52 ≤ 60 by decide))).2
  rcases pulse.sub.total a (jnorm 50 (boost r (ricDiff l g) y) 0) with hi|hi
  · exact ⟨_, h.curved, by dsimp [a] at hi; ugrow [hi, r_pos], .rfl⟩
  · exact ⟨a, by dsimp [a]; ugrow [hv, r_pos], by dsimp [a]; ugrow [r_pos], hi⟩

private lemma regular_cost {u : Hy ℝ} {v} (h : Near (𝓝 v) u) (hv : v ≠ 0) : u ≐[B] 1 := by
  have h1 := (JetAt.of_near (b:=B) (k:=0) contDiffAt_id h).val
  have h2 := (JetAt.of_near (b:=B) (k:=0) (contDiffAt_id.inv hv) h).val
  simp only [Real.norm_eq_abs, id_eq] at h1 h2
  have he : Ev (u ≠ 0) := h.ev_ne (.const _) hv
  change |u⁻¹| ≲[B] 1 at h2
  ugrow [h1, h2, (show Ev (0 < |u|) from he.mono (fun h => abs_pos.mpr h))]

lemma Spark.cut [CutoffAPI] {f : Hy Met} {χ : V 4 → ℝ} (h : Spark x y g₀ l g)
    (hc : ContDiffAt ℝ 60 χ x)
    (hd : (g₀ x).det ≠ 0)
    (hs : Ev (∀ᶠ z in 𝓝 y, (l z).IsSymm ∧ (g z).IsSymm))
    (he : Ev (∀ᶠ z in 𝓝 y, f z = l z + χ z • (g z - l z))) :
    Spark x y g₀ l f := by
  have hj : JetAt B 60 1 χ y := .of_near hc h.slow.near
  refine ⟨⟨h.slow, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha, hj'⟩ := h.wisp
    have hw : Wisp (fun z => χ z • (g z - l z)) y :=
      ⟨1*a, by simpa, (zoom_jet hj).smul hj' (.const _)⟩
    refine hw.congr (he.mono fun he => he.mono fun z he => ?_)
    change f z - l z = _
    rw [he, add_sub_cancel_left]

  · filter_upwards [h.slow.jet.cd, h.cd, hj.cd, he] with i hl hg hc he
    exact (hl.add (hc.smul (hg.sub hl))).congr_of_eventuallyEq he
  · obtain ⟨a, ha, hi, hk⟩ := amplitude h
    have hd' := regular_cost (h.slow.limit.map_nhds continuous_id.matrix_det.continuousAt) hd
    have j := CutoffAPI.cutoff (n:=50) (A:=a) r_pos k_small (by ugrow [ha]) hs hd'
      (h.slow.jet.of_le (.of_forall (by intro;decide))) (hj.of_le (.of_forall (by intro;decide)))
      (h.cd.mono fun h => h.of_le (by decide)) hi hk he
    exact (Puff.iff.mp ⟨_, ha, j⟩).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
