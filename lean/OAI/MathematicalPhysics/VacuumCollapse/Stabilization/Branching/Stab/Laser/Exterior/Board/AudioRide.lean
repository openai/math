module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Riding with a slow medium

Applications of the moving-chart calculus. We control differentiated
jets jointly at a physical point, in the moving frame, charging the
first variation an echo fee. Importantly the second jet of the slow
field costs only order 1 even near the ray: we split the field into a
smooth understudy (controlled in the moving frame *before* zooming)
and a small correction that absorbs the cost of differentiating.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

open scoped SmoothBranching.Ultra.UPar

variable {θ : Turf} {B : Board θ}
variable {β : Budget} {U : Set P} {l dl : Hy (P → Lilt θ)}
variable {z : Hy ℂ} {p : Hy P} {ℓ : Hy Lens}

theorem Medium.motion [Cusp.Engine] (h : B.Medium U l) :
    B.Motion .base U l where
  isOpen := h.ready.region.open_.exists.choose_spec
  fit := h.proper.mono fun hh p hp => (hh p hp).fit
  ξ := h.lilt.ξ
  ζ := h.lilt.ζ

structure Mic (B : Board θ) (β : Budget) (U : Set P) (z : Hy ℂ)
    (l dl : Hy (P → Lilt θ)) (p : Hy P) (ℓ : Hy Lens) : Prop where
  axle : B.Axle
  motion : B.Motion β U l
  mem : Ev (p ∈ U)
  uses : Ev (B.Uses ℓ)
  ξ : AllJetAt β (B.fee z ℓ.x) (fun u => (dl u.1).ξ u.2) (p, ℓ.x)

theorem Medium.mic [Cusp.Engine] {d : Hy (P → Duo (Lilt θ))}
    (h : B.Medium U l) (ha : B.Axle) (hd : B.MediumPair z U l d) (i)
    (hp : Ev (p ∈ U)) (he : Ev (B.Uses ℓ)) :
    B.Mic .base U z l (fun q => d q i) p ℓ :=
  ⟨ha, h.motion, hp, he, by simpa only [one_mul] using! (hd.lilt i).ξ p hp ℓ.x⟩

namespace Mic
open scoped SmoothBranching.Ultra.Grow

local notation "w" => (B.fee z ℓ.x)

variable (m : B.Mic β U z l dl p ℓ)
include m

lemma inside : Ev (ℓ.x ∈ B.E) := m.uses.mono (fun h => m.axle.toBasic.used h)

lemma near :
    Ev (∀ᶠ u in 𝓝 (p, ℓ.dot), u.1 ∈ U ∧ ℓ.cam u.2 ∈ B.E) := by
  filter_upwards [m.mem, m.uses] with _ hp he
  exact (continuousAt_fst.tendsto.eventually (m.motion.isOpen.eventually_mem hp)).and
    (((m.axle.cam_cd he).continuous.continuousAt.comp continuousAt_snd).tendsto.eventually
      (m.axle.isOpen_E.eventually_mem (m.axle.toBasic.used he)))

variable [FiniteDimensional ℝ P]

lemma warp : Warp β w ℓ.r⁻¹ (ℓ.ride l dl) p ℓ.dot :=
  m.axle.warp m.motion m.mem m.uses m.ξ

lemma wide : Warp β w 1 ((Lens.flat ℓ.x).ride l dl) p ℓ.x :=
  m.motion.warp_tangent m.mem m.ξ

omit [FiniteDimensional ℝ P] in
lemma zoom {a : Hy ℝ} {f : Hy (ℝ → P → Sp → R)}
    (hf : Warped β w a ((Lens.flat ℓ.x).ride l dl) f p ℓ.x) :
    Warped β w a (ℓ.ride l dl) f p ℓ.dot :=
  (m.axle.warp_cam β w p m.uses).warped
    (f := fun s q x => f s q ((Lens.flat ℓ.x).ride l dl s q x)) hf

variable {a : Hy ℝ} {f df : Hy (P → Sp → R)}

lemma all
    (hf : B.All β a 1 U f)
    (hd : B.All β a z U df) :
    Warped β w a (ℓ.ride l dl) (fun s => f + s • df) p ℓ.dot := by
  apply m.warp.warped
  let y : Hy Sp := ℓ.ride l dl 0 p ℓ.dot
  have hy : Ev (B.fee z y = w) := by
    filter_upwards [m.motion.fit, m.mem] with _ h hp
    dsimp only [fee, y]
    rw [Lens.ride_zero, (h _ hp).Y_time]; rfl
  have h := hf p m.mem y
  simp [fee] at h
  exact TJetAt.linearize h ((hd p m.mem y).mono (by ugrow [hy]))

variable {d : ℝ}

lemma sound
    (hf : B.Sound β a 1 U d (fun q => f q ∘ (l q).Y))
    (hd : B.Sound β a z U d (fun q => (l q).follow (dl q) (f q) (df q))) :
    Warped β w (a * ℓ.r ^ d) (ℓ.ride l dl) (fun s => f + s • df) p ℓ.dot :=
  m.warp.ride_iff.mpr ⟨by simpa [fee] using! hf.uses m.mem m.uses,
    (hd.uses m.mem m.uses).mono (by ugrow [])⟩

lemma soundA {g dg : Hy (P → Pad → R)}
    (hf : B.SoundA β a 1 U d (fun q => g q ∘ (l q).YA))
    (hd : B.SoundA β a z U d (fun q => (l q).followA (dl q) (g q) (dg q))) (t : Hy ℝ) :
    Warped β w (a * ℓ.r ^ d) (padY (ℓ.ride l dl)) (fun s => g + s • dg) p (ℓ.dot,t) :=
  m.warp.rideA_iff.mpr ⟨by simpa [fee] using! hf.uses m.mem m.uses t,
    (hd.uses m.mem m.uses t).mono (by ugrow [])⟩

lemma wide_of_all
    (hf : B.All β a 1 U (fun q => f q ∘ (l q).Y))
    (hd : B.All β a z U (fun q => (l q).follow (dl q) (f q) (df q))) :
    Warped β w a ((Lens.flat ℓ.x).ride l dl) (fun s => f + s • df) p ℓ.x := by
  apply (Warp.ride_iff (ℓ := Lens.flat ℓ.x) m.wide).mpr
  exact ⟨by simpa [fee] using! hf p m.mem ℓ.x,
    (hd p m.mem ℓ.x).mono (by ugrow [])⟩

lemma soft {g dg : Hy (P → Sp → R)}
    (hg : B.All β a 1 U (fun q => g q ∘ (l q).Y))
    (hdg : B.All β a z U (fun q => (l q).follow (dl q) (g q) (dg q)))
    (hf : B.SoftOn β a 1 U d (fun q => f q ∘ (l q).Y) (fun q => g q ∘ (l q).Y))
    (hd : B.SoftOn β a z U d (fun q => (l q).follow (dl q) (f q) (df q))
      (fun q => (l q).follow (dl q) (g q) (dg q)))
    (hc : Ev (∀ q ∈ U, ∀ x ∈ B.now (l q), DifferentiableAt ℝ (f q) x ∧
      DifferentiableAt ℝ (g q) x)) :
    Warped β w (a * ℓ.r ^ d) (ℓ.ride l dl)
      (fun s => (f - g) + s • (df - dg)) p ℓ.dot := by
  apply m.warp.ride_iff.mpr
  constructor
  · simpa [fee] using! (hf.sound_sub hg).uses m.mem m.uses
  · refine ((hd.sound_sub hdg).uses m.mem m.uses).mono (by ugrow []) |>.congr ?_
    filter_upwards [hc, m.near] with _ h hn
    filter_upwards [hn] with u hu
    obtain ⟨h1,h2⟩ := h _ hu.1 _ ⟨_, hu.2, rfl⟩
    simp only [Pi.sub_apply, Lilt.follow, along]
    rw [fderiv_sub h1 h2, sub_apply, sub_add_sub_comm]

lemma to_cam :
    Ev (Tendsto (fun y : ℝ × P × Sp => (y.1, y.2.1, ℓ.ride l dl y.1 y.2.1 y.2.2))
      (𝓝 (0,p,ℓ.dot)) (𝓝 (0,p, ℓ.ride l dl 0 p ℓ.dot))) := by
  filter_upwards [m.warp.joint.cd 1] with _ h
  exact continuousAt_fst.tendsto.prodMk_nhds h.continuousAt.tendsto

lemma warp_cd2 {g : Hy (ℝ → P → Sp → R)}
    (hg : Warped β w a (ℓ.ride l dl) g p ℓ.dot) :
    Ev (∀ᶠ y in 𝓝 (0,p,ℓ.dot),
      ContDiffAt ℝ 2 (g y.1 y.2.1) (ℓ.ride l dl y.1 y.2.1 y.2.2)) := by
  filter_upwards [m.warp.cd hg 2, m.to_cam] with _ h hd
  filter_upwards [hd.eventually (h.eventually (by decide))] with y hy
  exact hy.comp _ (f := fun x => (y.1,y.2.1,x))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma j2_zoom {g : Hy (ℝ → P → Sp → R)}
    (hg : Warped β w a ((Lens.flat ℓ.x).ride l dl) g p ℓ.x) :
    Warped β w a (ℓ.ride l dl) (fun s q => j2 (g s q)) p ℓ.dot :=
  m.zoom ((m.wide.j2 hg).mono (by ugrow []))

omit [FiniteDimensional ℝ P] in
lemma pow_nn (d : ℝ) : Ev (0 ≤ ℓ.r ^ d) :=
  m.uses.mono fun he => Real.rpow_nonneg (m.axle.r_pos he).le d

omit [FiniteDimensional ℝ P] in
lemma pow_le {b : ℝ} (h : b ≤ d) : ℓ.r ^ d ≲ ℓ.r ^ b :=
  .of_le (m.pow_nn d) (m.uses.mono fun he =>
    Real.rpow_le_rpow_of_exponent_ge (m.axle.r_pos he) (m.axle.r_le he) h)

lemma j2_split {g k : Hy (ℝ → P → Sp → R)}
    (hg : Warped β w a ((Lens.flat ℓ.x).ride l dl) g p ℓ.x)
    (hk : Warped β w (a * ℓ.r ^ d) (ℓ.ride l dl) k p ℓ.dot)
    (hd : 2 ≤ d) :
    Warped β w a (ℓ.ride l dl) (fun s q => j2 (k s q + g s q)) p ℓ.dot := by
  have hb : a * ℓ.r ^ d * ℓ.r⁻¹ ^ 2 ≲[β] a := by
    have h : ℓ.r ^ d ≲ ℓ.r ^ (2:ℕ) := by simpa using m.pow_le hd
    ugrow [h]
  refine (((m.warp.j2 hk).mono hb).add (m.j2_zoom hg)).congr ?_
  filter_upwards [m.warp_cd2 hk, m.warp_cd2 (m.zoom hg)] with _ h1 h2
  filter_upwards [h1,h2] with y h1 h2
  exact reads_j2.add h1 h2

lemma j2_soft {g dg : Hy (P → Sp → R)}
    (hg : B.All β a 1 U (fun q => g q ∘ (l q).Y))
    (hdg : B.All β a z U (fun q => (l q).follow (dl q) (g q) (dg q)))
    (hf : B.SoftOn β a 1 U d (fun q => f q ∘ (l q).Y) (fun q => g q ∘ (l q).Y))
    (hd : B.SoftOn β a z U d (fun q => (l q).follow (dl q) (f q) (df q))
      (fun q => (l q).follow (dl q) (g q) (dg q)))
    (hc : Ev (∀ q ∈ U, ∀ x ∈ B.now (l q), DifferentiableAt ℝ (f q) x ∧
      DifferentiableAt ℝ (g q) x))
    (ht : 2 ≤ d) :
    Warped β w a (ℓ.ride l dl) (fun s q => j2 ((f + s • df) q)) p ℓ.dot := by
  have hk := m.soft hg hdg hf hd hc
  have h := m.j2_split (m.wide_of_all hg hdg) hk ht
  simpa only [smul_sub, ← add_sub_add_comm, Pi.sub_apply, sub_add_cancel] using! h

end Mic

theorem drop_large (B : Board θ) (h : θ.Valid) : 100 ≤ B.baseDrop := by
  unfold baseDrop
  upar at h.tower

namespace Medium

variable [FiniteDimensional ℝ P] [Cusp.Engine] {d : Hy (P → Duo (Lilt θ))}
variable (h : B.Medium U l) (ha : B.Axle) (hd : B.MediumPair z U l d)
  (i : Bool) (hp : Ev (p ∈ U)) (he : Ev (B.Uses ℓ))

include h ha hd hp he

theorem j2_under :
    Warped .base (B.fee z ℓ.x) 1 (ℓ.ride l (fun q => d q i))
      (fun s q => j2 ((l q).under + s • (d q i).under)) p ℓ.dot := by
  have m := h.mic ha hd i hp he
  exact m.j2_zoom (m.wide_of_all (f := fun q => (l q).under)
    (df := fun q => (d q i).under) h.lilt.under (hd.lilt i).under)

theorem j2_g :
    Warped .base (B.fee z ℓ.x) 1 (ℓ.ride l (fun q => d q i))
      (fun s q => j2 ((l q).g + s • (d q i).g)) p ℓ.dot := by
  have m := h.mic ha hd i hp he
  refine m.j2_soft (g := fun q => (l q).under) (dg := fun q => (d q i).under)
    (f := fun q => (l q).g) (df := fun q => (d q i).g) h.lilt.under (hd.lilt i).under
    h.lilt.g (hd.lilt i).g ?_ (le_trans (by norm_num) (B.drop_large h.ready.valid))
  filter_upwards [h.proper] with _ H q hq x hx
  have ht := (H q hq).lit
  exact ⟨(ht.g _ hx).differentiableAt (by decide), ht.under.differentiable (by decide) _⟩

end Medium

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
