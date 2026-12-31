module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Smoke
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Echoes
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.PortTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# The past tail of nonpolar beams

In a header limit, points on sights at infinite past times have sheet
projection (back at their vertex times) converging to the seed label.
If that label is nonpolar they are close to the red ray at their own times,
with angular separation dominant.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter SmoothBranching.Ultra Smoke
open scoped Topology

/-- Put the label on its vertex section; this is the convenient datum
when comparing grazes. -/
def astral (s : Shell) (z : V 4) (p : V 3) :=
  s.sheet.label s.fi (z 0) (sp z, dir p)

abbrev Smoke.turn (s : Shell) := s.sheet.step s.fi

variable [SiteCore] {φ : Farm} {r : ℝ} {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell}
    {z₀ : V 4} {p₀ : V 3} {z y : Hy (V 4)} {p : Hy (V 3)}

/-- A flight is the perturbation of a beam to nearby sights. -/
structure Flight (φ : Farm) (r : ℝ) (s : Hy Shell) (c ci : Hy Corr) (s₀ : Shell)
    (z : Hy (V 4)) (p : Hy (V 3)) (z₀ : V 4) (p₀ : V 3) : Prop
    extends Drift φ r s c ci s₀ z p z₀ p₀ where
  shining : Beam φ s₀ z₀ p₀
  visible : Ev (Sight φ s z p)

lemma HeaderLimit.flight (h : HeaderLimit φ r s c ci s₀) (hb : Beam φ s₀ z₀ p₀)
    (hz : Near (𝓝 z₀) z) (hp : Near (𝓝 p₀) p) (hs : Ev (Sight φ s z p)) :
    Flight φ r s c ci s₀ z p z₀ p₀ :=
  ⟨⟨h, hb.sight, hz, hp, hs.mono (·.tube)⟩, hb, hs⟩

namespace Header

variable [HeaderFace] (h : Header φ r s₀)
include h

lemma raw_fi : s₀.sheet.Raw s₀.fi := h.front.setting_f.valid.raw

lemma echo_red (t : ℝ) (k : ℤ) : s₀.red (t + k * s₀.P) = s₀.red t := by
  rw [Shell.red, h.periodic_src.int_mul, ← s₀.sheet.shift_phase, h.echo_sheet]
  rfl

lemma angle_red (t : ℝ) : angle (s₀.red t).1 = s₀.src t :=
  (h.raw_fi.angle_phase _ _).trans (angle_eq (h.ns.sourcePole.orbit.rad _))

lemma red_ne (t : ℝ) : (s₀.red t).1 ≠ 0 := h.setting.valid.phase_ne _ _

variable [RayAPI]

lemma turn_inv (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    turn s₀ t (turn s₀ s x t) s = x := h.raw_fi.step_inv s hx t

end Header

namespace Flight

variable (h : Flight φ r s c ci s₀ z p z₀ p₀)
include h

/-! ## Shadow and pole separation -/

lemma away_src {x : Hy (V 3)} (hx : Near (𝓝 (astral s₀ z₀ p₀)) x) :
    ¬ Near (𝓝 0) (dist x (s.src (z 0))) :=
  fun hn => h.shining.incoming.1 (dist_eq_zero.mp (tendsto_nhds_unique
    (hx.tendsto.dist (h.smoke_src (time h.vertex)).tendsto) hn.tendsto))

lemma away_sink {x : Hy (V 3)} (hx : Near (𝓝 (astral s₀ z₀ p₀)) x) :
    ¬ Near (𝓝 0) (dist x (s.sink (z 0))) :=
  fun hn => h.shining.incoming.2 (dist_eq_zero.mp (tendsto_nhds_unique
    (hx.tendsto.dist (h.smoke_sink (time h.vertex)).tendsto) hn.tendsto))

lemma fake [BeamAPI] (hy : Ev (ReachI s z p y)) : Ev (FakeI s z p y) :=
  ((h.header.and h.visible).and hy).mono fun ⟨⟨hs, hp⟩, hy⟩ => (hs.beams.visionI hp).fake.mp hy

variable [GentleTransferAPI] (hy : Ev (FakeI s z p y)) (ht : Near atBot (y 0))
include hy ht

lemma shadow : Near (𝓝 (astral s₀ z₀ p₀)) (turn s (y 0) (angle (sp y)) (z 0)) :=
  (h.tail.project (y 0) (by simpa)).tendsto.congr' <|
    hy.mono fun m => congrArg (fun x => turn s (y 0) (angle x) (z 0)) (RayOn.dir_iff.mpr m).pos

variable [HeaderFace]

lemma angular (ε : ℝ) (he : 0 < ε) :
    Ev (|s.sheet.gap y| < ε * dist (angle (sp y)) (s.src (y 0))) := by
  have hg := h.tail.angular (y 0) (by simpa)
    (h.header.mono fun m => m.ns_f.sourcePole.orbit.rad (z 0))
    (h.smoke_src (time h.vertex)) h.shining.incoming.1.symm ε he
  filter_upwards [hg, hy, h.header] with i hg hy hs
  rwa [(RayOn.dir_iff.mpr hy).pos, tx_sp, hs.ns_f.sourcePole.orbit.step] at hg

lemma asymptote [RayAPI] : Near (𝓝 0) (dist (angle (sp y)) (s.src (y 0))) := by
  have hd : Near atBot (y 0 - z 0) := by
    simp only [sub_eq_add_neg]
    exact ht.tendsto.atBot_add (time h.vertex).tendsto.neg
  have hn := h.tracking.backward hd (.of_forall (fun [_] => rad_angle _))
    (h.away_sink (h.shadow hy ht))
  exact hn.tendsto.congr' (h.header.mono fun m =>
    congrArg (fun x => dist x _) (m.turn_inv _ (rad_angle _) _))

end Flight

/-! ## Spatial convergence

Deskew the point by an echo into finite times; there we have convergence of
the sheet and angle. -/

namespace HeaderLimit
open SmoothBranching.Ultra.Extensions

variable (h : HeaderLimit φ r s c ci s₀)
include h

lemma echo_eq : Ev (s.P = s₀.P) := h.same.mono fun e => by rw [Shell.P, e]

lemma fly_red {t : Hy ℝ} {t₀} (ht : Near (𝓝 t₀) t) :
    Near (𝓝 (s₀.red t₀).1) (s.red t).1 := by
  have hn : Near (𝓝 (s₀.red t₀)) (s.red t) := by simpa using h.tracking.zero.red _ _ ht
  exact hn.tendsto.fst_nhds

lemma center (hy : Ev (rad (sp y) ≤ Sector.R)) :
    ∃ (k : Hy ℤ) (w : V 4), Near (𝓝 w) (y + tx (k * s.P) 0) := by
  have he : Ev (∃ k : ℤ, y 0 + k * s.P ∈ Icc 0 s₀.P) := by
    filter_upwards [h.echo_eq] with i hi
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico h.seed.P_pos (y 0) 0
    exact ⟨k, Ico_subset_Icc_self (by simpa [hi, zsmul_eq_mul] using hk)⟩
  obtain ⟨k, hk⟩ := ev_exists.mp he
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near hk
  obtain ⟨q, -, hq⟩ := (isCompact_rad_le _).exists_near hy
  refine ⟨k, tx t q, (point ht hq).tendsto.congr' (.of_forall ?_)⟩
  intro i
  rw [← tx_translate, tx_sp]

lemma red_merge [HeaderFace] (hy : Ev (rad (sp y) ≤ Sector.R))
    (hg : Near (𝓝 0) (s.sheet.gap y))
    (ha : Near (𝓝 0) (dist (angle (sp y)) (s.src (y 0)))) :
    ∃ q, q ≠ 0 ∧ Near (𝓝 q) (sp y) ∧ Near (𝓝 q) (s.red (y 0)).1 := by
  obtain ⟨k, w, hn⟩ := h.center hy
  have ht : Near (𝓝 (w 0)) (y 0 + k * s.P) := by simpa using time hn
  obtain ⟨hw, hg⟩ := h.smoke_gap hn (hg.tendsto.congr'
    (h.header.mono fun m => (m.echo_gap k).symm))
  have ha : angle (sp w) = s₀.src (w 0) := by
    apply dist_eq_zero.mp
    exact tendsto_nhds_unique (hw.tendsto.dist (h.smoke_src ht).tendsto)
      (ha.tendsto.congr' (h.header.mono fun m => by
        beta_reduce; rw [m.periodic_src.int_mul, sp_add, sp_tx, add_zero]))
  have he : s₀.sheet.pt (w 0) (s₀.src (w 0)) = w := by
    rw [← ha, pt_eq _ _ (rad_angle _)]
    exact RadGraph.proj_eq hg
  refine ⟨_, h.seed.red_ne (w 0), ?_, (h.fly_red ht).tendsto.congr'
    (h.header.mono fun m => congrArg Prod.fst (m.echo_red _ k))⟩
  have hw : (s₀.red (w 0)).1 = sp w := by simpa [pt, Shell.red] using congrArg sp he
  simpa [hw, sp_add] using space hn

end HeaderLimit

theorem makePortTail [BeamAPI] [GentleTransferAPI] [HeaderFace] [RayAPI] :
    PortTailAPI where
  beam_tail h _ _ hb _ _ hz hp hs _ hy ht := by
    have f := h.flight hb hz hp hs
    have hy := f.fake hy
    have hd := f.asymptote hy ht
    obtain ⟨q, hq, hn, hr⟩ :=
      h.red_merge (hy.mono (·.mem.2)) (f.gap hy ht) hd
    refine ⟨?_, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, ?_⟩
    · simpa [Near] using hn.tendsto.sub hr.tendsto
    · simpa [dist_eq_norm] using hd.tendsto
    intro ε he
    simp only [← dist_eq_norm]
    refine ev_and.mpr ⟨?_, f.angular hy ht _ he⟩
    obtain ⟨K, U, hu, hl⟩ := (contDiffAt_angle hq).exists_lipschitzOnWith
    have hk : 0 < (K:ℝ) + 1 := by positivity
    filter_upwards [f.angular hy ht _ (div_pos he hk),
      hn.tendsto hu, hr.tendsto hu, h.header] with i hm hn hr hs
    rw [← hs.angle_red] at hm
    refine hm.trans_le ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hk, mul_assoc, mul_comm (dist _ _) (_ + _)]
    exact mul_le_mul_of_nonneg_left ((hl.dist_le_mul _ hn _ hr).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)) he.le

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.makePortTail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
