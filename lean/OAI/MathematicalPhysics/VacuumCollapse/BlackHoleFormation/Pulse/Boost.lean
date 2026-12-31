module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Fills
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Moment
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Mobius

/-!
# Choosing the marking with prescribed boost

The quiet solution is supplied with an incoming Bondi frame, normalized
by zero shear in the limit at the early end. The residual freedom
includes all Lorentz changes. We remark a whole family of fillings
using the frame-change calculations for II.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Boost

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Old (Filling Fills)
open NullInfinity.Radiation NullInfinity.Radiation.Frames
open SmoothBranching.News SmoothBranching.NP SmoothBranching.NP.Alt SmoothBranching.NP.Alt.Sphere

/-! ## The Lorentz frame of a Bondi relabeling -/

variable {l k : Label} {A : Mat 4 4}

/-- Angular part and time slope come from this linear transformation. -/
@[expose] public def Acts (A : Mat 4 4) (l : Label) : Prop :=
  ∀ n ∈ sky, A *ᵥ ray n = (l.b n)⁻¹ • ray (l.ψ n)

lemma conformal : l.Conformal ↔ ∃ A, Frame A ∧ Acts A l := by
  have ht (n) (hn : n ∈ sky) (i) :
      l.ψ n ⬝ᵥ da i (l.ψ ∘ sp) (tx 0 n) = 0 := by
    have h : l.J n *ᵥ l.ψ n = 0 := by
      simpa using l.J_radial ((tx_mem_cyl (t := 0)).mpr hn)
    rw [dotProduct_comm]; exact congrFun h i
  refine Iff.trans ?_ (Mobius.frame_iff l.sky_ψ.1 l.sky_ψ.2.1
    (fun _ => l.cd_b) (fun _ => l.pos) ht)
  constructor
  · intro h n hn
    have e := h ((tx_mem_cyl (t := 0)).mpr hn)
    rw [sp_tx] at e
    exact Matrix.ext_iff.mpr e
  · intro h p hp
    rw [show q p = q (tx 0 (sp p)) from by rw [q, q, sp_tx]]
    exact Matrix.ext_iff.mp (h _ hp)

def compose (k l : Label) : Label where
  b n := k.b (l.ψ n) * l.b n
  c n := k.b (l.ψ n) * l.c n + k.c (l.ψ n)
  ψ := k.ψ ∘ l.ψ
  pos h := mul_pos (k.pos (l.sky_ψ.1 h)) (l.pos h)
  cd_b h := ((k.cd_b (l.sky_ψ.1 h)).comp _ (l.cd_ψ h)).mul (l.cd_b h)
  cd_c h :=
    (((k.cd_b (l.sky_ψ.1 h)).comp _ (l.cd_ψ h)).mul (l.cd_c h)).add
      ((k.cd_c (l.sky_ψ.1 h)).comp _ (l.cd_ψ h))
  sky_ψ := sky_comp k.sky_ψ l.sky_ψ

lemma compose_map (k l : Label) (p : V 4) :
    (compose k l).map p = k.map (l.map p) := by
  rw [← tx_sp p, Label.map_tx, Label.map_tx, Label.map_tx]
  simp only [compose, mul_assoc, mul_add, add_assoc, Function.comp_apply]

lemma Acts.compose {B} (hk : Acts B k) (hl : Acts A l) : Acts (B * A) (compose k l) := by
  intro n hn
  rw [← Matrix.mulVec_mulVec, hl _ hn, Matrix.mulVec_smul, hk _ (l.sky_ψ.1 hn), smul_smul]
  dsimp [Boost.compose]
  rw [mul_inv_rev]

section Lorentz

variable (h : Frame A)
include h

/-- Cylinder relabeling for a Lorentz change with no translation. -/
def inertial (h : Frame A) : Label where
  b n := (factor A n)⁻¹
  c := 0
  ψ := aim A
  pos hn := inv_pos.mpr (h.pos _ hn)
  cd_b hn := (sm_factor A _ hn).inv (h.pos _ hn).ne'
  cd_c _ := contDiffAt_const
  sky_ψ := Mobius.sky_diffeo_of_frame (b := fun n => (factor A n)⁻¹)
    (fun _ => h.aim_sky) h.sm_aim (fun _ hn => inv_pos.mpr (h.pos _ hn)) h
    (fun _ hn => by rw [h.act hn, inv_inv])

lemma acts_inertial : Acts A (inertial h) := by
  intro n hn
  dsimp [inertial]
  rw [h.act hn, inv_inv]

lemma undo : LeftInvOn (inertial h.inv).map (inertial h).map cyl := by
  intro p hp
  rw [← tx_sp p, Label.map_tx, Label.map_tx]
  dsimp [inertial]
  rw [add_zero, add_zero, h.undo_aim hp, h.undo_factor hp,
    inv_mul_cancel_left₀ (inv_ne_zero (h.pos _ hp).ne')]

lemma inverse : InvOn (inertial h.inv).map (inertial h).map cyl cyl := by
  have e : inertial h.inv.inv = inertial h := by
    congr
    exact Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr (det_ne h.lor))
  exact ⟨undo h, e ▸ undo h.inv⟩

lemma admissible : (inertial h).Admissible :=
  Label.admissible_of_inv (conformal.mpr ⟨_, h, acts_inertial h⟩) (inverse h)

lemma normalized : (inertial h).Normalized := by
  intro p hp
  have af : (inertial h).a = aff (A 0 0) (-(sp (A 0))) := by
    funext n
    dsimp [Label.a, inertial, aff, factor]
    rw [inv_inv, neg_dotProduct, sub_neg_eq_add]
    change ∑ i, A 0 i * tx 1 n i = _
    rw [Fin.sum_univ_succ, tx_zero, mul_one]
    rfl
  have cf : (inertial h).c = 0 := rfl
  rw [← tx_sp p, Label.offset_formula _ _ hp, cf, mul_zero, af, hh_aff _ _ hp,
    show (0 : V 3 → ℝ) = aff 0 0 from by ext; simp [aff],
    hh_aff _ _ hp, smul_zero, smul_zero, sub_zero]

end Lorentz

/-! ## Re-marking the same physical fields -/

def change (l : Label) (x : Filling) : Filling :=
  { x with shear := l.carry x.shear, f := l.pull x.f }

lemma conv {r : Rig} {ι : Type} {filter : Filter ι}
    {u : ι → Filling} {b : Filling} (h : Filling.Conv r filter u b) :
    Filling.Conv r filter (fun i => change l (u i)) (change l b) where
  bulk := h.bulk
  face := h.face

variable {r : Rig} {b : Fills}

open SmoothBranching.Cartan SmoothBranching.NP.G in
lemma compatible [GeometryAPI] [YMAPI] [GAPI]
    (hl : l.Admissible) (hn : l.Normalized) (hg : Frames.Good l.pull)
    {z x} (h : Filling.Good x r z) :
    (change l x).Good r (z ∘ l.map) := by
  obtain ⟨_, _, hr, hs⟩ := h.frame
  obtain ⟨_, hr'⟩ := Label.Conformal.round hl.left h.valid hr
  obtain ⟨hs', hp, hv⟩ := Label.pull_mark hl hn h.valid hr hs h.primitive hr'
  exact { h with
    frame := ⟨_, _, hr', hs'⟩
    smooth_shear := l.smooth_carry (fun _ h => (hs' _ h).1)
    primitive := hp
    smooth_news := hg.smooth h.smooth_news
    chart := ⟨_, hv, h.in_body⟩ }

lemma pull_tends (h : Frames.Good k.pull) :
    Tendsto k.pull newsSmall newsSmall := by
  refine tendsto_newsSmall.mpr ⟨eventually_newsSmall_schwartz.mono
    (fun _ hf => h.schwartz hf), fun j w ε he => ?_⟩
  obtain ⟨C, hC, h⟩ := h.bound j w
  filter_upwards [eventually_newsSmall_schwartz, eventually_newsSmall_control j w (div_pos he hC)]
    with f hf hlow
  exact mul_div_cancel₀ ε hC.ne' ▸ h (fun _ hm => (hf.angular _ hm).cd) hlow

lemma pull_add (l : Label) (f g : News) : l.pull (f + g) = l.pull f + l.pull g :=
  sub_eq_iff_eq_add.mp (by rw [← l.pull_sub, add_sub_cancel_right])

lemma pull_zero (l : Label) : l.pull 0 = 0 := by simpa using l.pull_sub 0 0

lemma late_band (l : Label) (T : ℝ) :
    ∃ C, ∀ p ∈ cyl, p 0 ≤ T → l.map p 0 ≤ C := by
  let f := fun n => l.b n * T + l.c n
  have h : ContinuousOn f sky := fun n hn =>
    (((l.cd_b hn).mul contDiffAt_const).add (l.cd_c hn)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (compact_sky.image_of_continuousOn h).bddAbove
  exact ⟨C, fun p hp ht => (add_le_add_left
    (mul_le_mul_of_nonneg_left ht (l.pos hp).le) (l.c (sp p))).trans (hC ⟨_, hp, rfl⟩)⟩

open SmoothBranching.Cartan SmoothBranching.NP.G
variable [GeometryAPI] [YMAPI] [GAPI]

lemma remark (hl : l.Admissible) (hn : l.Normalized)
    (hk : k.Admissible) (hn' : k.Normalized)
    (hi : InvOn k.map l.map cyl cyl) (hb : b.Good r) :
    ∃ b' : Fills, b'.Good r ∧ b'.z = b.z ∘ l.map := by
  have hg := Label.good hl hn hi.1
  have ht := pull_tends (Label.good hk hn' hi.2)
  refine ⟨⟨b.z ∘ l.map,
    {s | s.Schwartz ∧ k.pull s ∈ b.U}, change l b.center,
    fun n s => change l (b.solve n (k.pull s))⟩, {
      centered := hb.centered
      center := compatible hl hn hg hb.center
      pulse n := ?_
      match_chop T := ?_
      origin := ⟨.zero', by rw [pull_zero]; exact hb.origin⟩
      open_news := ?_
      solve n _ hs := compatible hl hn hg (hb.solve n hs.2)
      add n s hs := ?_
      ideal := conv (hb.ideal.reindex (tendsto_id.prodMap ht))
      varies n s hs := ?_
    }, rfl⟩
  · obtain ⟨hf, R, hR⟩ := hb.pulse n
    obtain ⟨R', hr⟩ := hg.band R
    change News.Schwartz (l.pull (b.solve n (k.pull 0)).f) ∧
      News.CompactTime (l.pull (b.solve n (k.pull 0)).f)
    rw [pull_zero]
    exact ⟨hg.schwartz hf, R', hr _ hR⟩
  · obtain ⟨C, hc⟩ := late_band l T
    filter_upwards [hb.match_chop C] with n hn p hp ht
    change l.carry (b.solve n (k.pull 0)).shear p = l.carry _ p
    rw [pull_zero, l.carry_eq _ hp, l.carry_eq _ hp, hn _ (l.mem hp) (hc _ hp ht)]
  · intro s hs
    refine ⟨hs.1, ?_⟩
    filter_upwards [eventually_newsSmall_schwartz, ht.eventually (hb.open_news _ hs.2).2]
      with t ht hu using ⟨hs.1.add ht, by rw [pull_add]; exact hu⟩
  · change l.pull (b.solve n (k.pull s)).f = l.pull (b.solve n (k.pull 0)).f + s
    rw [hb.add n hs.2, pull_add, pull_zero, hl.inverse hk hi.1 hs.1.toSmooth]
    rfl
  · have h := (hb.varies n hs.2).reindex ht
    simp_rw [← pull_add] at h
    exact conv h

/-- Suppose a second marking maps by conformal label `l` to a fixed one
on the same background. We can re-mark to prescribe at will the
Lorentz frame of this map. The position compatibility is on the
whole cylinder, so it applies also to `l` obtained using just the
late tail to compare the markings. -/
public theorem prescribe {Λ : Mat 4 4} (hΛ : Frame Λ)
    (hb : b.Good r) (hl : l.Conformal) :
    ∃ (b' : Fills) (l' : Label), b'.Good r ∧ l'.Conformal ∧ Acts Λ l' ∧
      EqOn (b'.z ∘ l'.map) (b.z ∘ l.map) cyl := by
  obtain ⟨A, hA, ha⟩ := conformal.mp hl
  have h := hΛ.mul hA.inv
  obtain ⟨b', hb', he⟩ := remark (admissible h.inv) (normalized h.inv)
    (admissible h) (normalized h) (inverse h).symm hb
  have hac := (acts_inertial h).compose ha
  rw [mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne hA.lor)), mul_one] at hac
  refine ⟨b', _, hb', conformal.mpr ⟨_, hΛ, hac⟩, hac, fun p hp => ?_⟩
  rw [Function.comp_apply, compose_map, he, Function.comp_apply, undo _ (l.mem hp)]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Boost
