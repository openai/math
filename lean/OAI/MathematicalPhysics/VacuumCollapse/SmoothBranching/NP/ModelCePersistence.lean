module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelNewsSide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP.Evolution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Blueprint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays

/-!
# Solving from incoming news

Prepare the characteristic prescription; evolve the reduced system;
recover the parallel tractor and propagate the subsidiary system. Keep
the estimates through all finite orders in one solution (persistence),
and the marking in the fixed frame. Also retain the low transverse
representatives, so the solves can later be compared.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open Set Filter Ultra Cartan G WP WP.Buffer Alt
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Propagating the subsidiary system -/

namespace Post
open SmoothBranching.Extensions

open News
variable {r : Rig} {A : Conn} {x : V 4}

lemma radial {I : V 4 → V 6} {T : SkyFrame} {z n : V 4 → V 4} {a : V 4 → ℝ} {σ : News}
    (hz : Parametrizes z)
    (cfg : ∀ p ∈ cyl, ConfigAt T A z a n σ p)
    (hl : ∀ p ∈ cyl, T.L p = I (z p))
    (hx : x ∈ scri) (hn : x ≠ 0) (di : DifferentiableAt ℝ I x) :
    evalOne (D A I x) x = 0 := by
  obtain ⟨p, hp, rfl⟩ := hz.bij.2.2 (show x ∈ scri \ {0} from ⟨hx, hn⟩)
  have c := cfg p hp
  have dz := c.cdZ.differentiableAt (by simp)
  have dl := pd0_congr (g := I ∘ z) hp (mem_of_superset self_mem_nhdsWithin hl)
    (c.smooth.cdL.differentiableAt (by simp)) (di.comp p dz)
  rw [pd_comp di dz] at dl
  have l := c.rows.lL
  rw [dl, hl p hp] at l
  have e : evalOne (D A I (z p)) (pd 0 z p) = 0 := by rw [eval_D]; exact l
  nth_rw 2 [Face.radial_pd0 hz hp]
  rw [evalOne_smul, e, smul_zero]

lemma extend (g : Guard r A)
    (d : ∀ x ∈ scri, x ≠ 0 → evalOne (D A r.I0 x) x = 0) :
    ∃ I, EqOn I r.I0 scri ∧ ∀ x ∈ r.K,
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ I y) ∧
      pair (I x) (I x) = 0 ∧ evalOne (D A I x) x = 0 := by
  have hr := g.rig
  let S := interior {x | Regular A ∞ x}
  have sub : r.K ⊆ S := fun x hx =>
    mem_interior_iff_mem_nhds.mpr ((g.regular x hx).mono fun _ hy => hy.1)
  have h0 := hr.lower Face.apex
  obtain ⟨B, P, h, hP, cover⟩ := parallel_exists isOpen_interior
    (fun _ hx => interior_subset hx) (sub h0) isOrtho_one
  have k : r.K ⊆ B := fun x hx => cover _ fun t ht => sub (hr.radial x hx t ht)
  refine ⟨fun y => (P y)⁻¹ *ᵥ r.I0 0, ?_, fun x hx => ?_⟩
  · intro x hx
    have hx' := k (hr.lower hx)
    apply h.inj hx'
    rw [mulVec_inv_mulVec₀ (h.det hx'), h.const hx', hP, Matrix.one_mulVec]
    · intro t ht
      exact (hr.cd_I0 _ (hr.sub (hr.lower (Face.smul hx ht)))).differentiableAt (by simp)
    · intro t ht
      by_cases hz : t • x = 0
      · rw [hz, evalOne_zero]
      · exact d _ (Face.smul hx (Ioc_subset_Icc_self ht)) hz
  · refine ⟨?_, ((h.ortho (k hx)).inv.pair_map _ _).trans (hr.null _ (hr.sub h0)),
      h.radial_inv_mul (k hx) _⟩
    filter_upwards [h.open'.mem_nhds (k hx)] with y hy
    exact h.cd_inv_mul hy _

def Boundary (A : Conn) (H : V 4 → Mat 6 6) (I : V 4 → V 6) (x : V 4) : Prop :=
  H x = 0 ∧ Normal A x ∧ dK A x = 0 ∧ ∀ i j, F A x i j *ᵥ I x = 0

lemma close {H : V 4 → Mat 6 6} {I : V 4 → V 6}
    (ha : Regular A ∞ x)
    (ch : ContDiffAt ℝ ∞ H x) (ci : ContDiffAt ℝ ∞ I x)
    (fr : ∃ᶠ y in 𝓝 x, Boundary A H I y) : Boundary A H I x := by
  have cf := cd_F (k := ∞) ha.cd
  simp only [contDiffAt_pi] at cf
  have ce := contDiffAt_pi.mp (cd_e ha.cd)
  have cdk : ContDiffAt ℝ ∞ (dK A) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
      (((cf j k).matrix_mulVec (ce i)).add ((cf k i).matrix_mulVec (ce j))).add
        ((cf i j).matrix_mulVec (ce k))
  refine ⟨?_, ⟨?_, ?_⟩, ?_, fun i j => ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq ch.continuousAt
      tendsto_const_nhds (fr.mono fun _ h => h.1)
  · exact tendsto_nhds_unique_of_frequently_eq (cd_K (k := ∞) ha.cd).continuousAt
      tendsto_const_nhds (fr.mono fun _ h => h.2.1.k)
  · exact tendsto_nhds_unique_of_frequently_eq (cd_L (k := ∞) ha.cd ha.good.det).continuousAt
      tendsto_const_nhds (fr.mono fun _ h => h.2.1.l)
  · exact tendsto_nhds_unique_of_frequently_eq cdk.continuousAt
      tendsto_const_nhds (fr.mono fun _ h => h.2.2.1)
  · exact tendsto_nhds_unique_of_frequently_eq ((cf i j).matrix_mulVec ci).continuousAt
      tendsto_const_nhds (fr.mono fun _ h => h.2.2.2 i j)

lemma propagate [SubsidiaryAPI] {H : V 4 → Mat 6 6}
    (g : Guard r A)
    (e_eq : ∀ z ∈ scri, e (A z) = e (r.A0 z))
    (ch : ∀ x ∈ r.K, ContDiffAt ℝ ∞ H x)
    (red : ∀ x ∈ r.K, reduced A H x = 0)
    {T : SkyFrame} {z n : V 4 → V 4} {a : V 4 → ℝ} {σ : News}
    (hz : Parametrizes z)
    (cfg : ∀ p ∈ cyl, ConfigAt T A z a n σ p)
    (hl : ∀ p ∈ cyl, T.L p = r.I0 (z p))
    (bd : ∀ p ∈ cyl, Boundary A H r.I0 (z p)) :
    ∃ I, CapSolution r A I := by
  have hr := g.rig
  obtain ⟨I, tr, p⟩ := extend g (fun x hx hn => radial hz cfg hl hx hn
    ((hr.cd_I0 _ (hr.sub (hr.lower hx))).differentiableAt (by simp)))
  have ci x hx := (p x hx).1.self_of_nhds
  have ha x hx := (g.regular x hx).self_of_nhds.1
  have b x (hx : x ∈ scri) : Boundary A H I x := by
    have k := hr.lower hx
    refine close (ha x k) (ch x k) (ci x k) ((Face.frequent hx).mono ?_)
    rintro y ⟨hy, hn⟩
    unfold Boundary
    rw [tr hy]
    obtain ⟨q, hq, rfl⟩ := hz.bij.2.2 (show y ∈ scri \ {0} from ⟨hy, hn⟩)
    exact bd q hq
  have hs x hx := g.sliced (z := x) hx
  have base : EnergyBase r.K (toMetric A) := by
    refine conn_energyBase hr.upper ha hs ?_
    intro x hx he
    have hf : x ∈ scri := ⟨he, hr.time_K hx⟩
    rw [show metric (A x) = r.g0 x from congrArg gram (e_eq x hf)]
    exact hr.characteristic x hf
  have ok := SubsidiaryAPI.propagate base (hr.cut hs g.temporal) ha ch ci red
    (fun x hx => (p x hx).2.2) (fun x hx he => b x ⟨he, hr.time_K hx⟩)
  exact ⟨I, g, fun x hx => (p x hx).1, fun x hx => (ok x hx).2.2.1,
    fun x hx => (ok x hx).2.2.2, fun x hx => (p x hx).2.1, tr, e_eq⟩

end Post

/-! ## Reading out the cone traces in the actual solution -/

namespace SE

lemma cx_traces {b : BField} {u v : WField} {z : V 4}
    (hb : ContDiffAt ℝ ∞ b z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z)
    (h : u z = v z) (hg : grad u z = grad v z) :
    cx b u z = cx b v z ∧ F (cx b u) z = F (cx b v) z := by
  have db := hb.differentiableAt (by simp)
  have du := hu.differentiableAt (by simp)
  have dv := hv.differentiableAt (by simp)
  have dd (p) := (cd_decode (x := p) (k := ∞) contDiffAt_fst contDiffAt_snd).differentiableAt
    (by simp)
  have eq : cx b u z = cx b v z := congrArg (decode _) h
  have pd_eq (i) : pd i (cx b u) z = pd i (cx b v) z := by
    let D := fun p : _ × _ => decode p.1 p.2
    change pd i (D ∘ fun x => (b x, u x)) z = pd i (D ∘ fun x => (b x, v x)) z
    have hi : pd i u z = pd i v z := congrFun hg i
    rw [pd_comp (dd _) (db.prodMk du), pd_comp (dd _) (db.prodMk dv),
      pd_prodMk db du, pd_prodMk db dv, h, hi]
  exact ⟨eq, funext fun i => funext fun j => by rw [F, F, pd_eq, pd_eq, eq]⟩

lemma Admissible.seal {r : Rig} {k : Reference} {a : Seed r k} (h : Admissible a)
    [SubsidiaryAPI] [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI]
    {σ : WP.Seed} (hgauge : σ.h = a.h) (habove : Above a.u σ.w)
    {u : WField} (hu : Restored r σ u) (g : Guard r (total r u)) :
    ∃ I, CapSolution r (total r u) I ∧
      (CapFields r (total r u) I → Seal r k a.f (total r u) I) := by
  have fields z hz := (hu.fields z hz).self_of_nhds
  have val z hz := (hu.trace z hz).1.trans (habove.eq hz)
  have grad_eq z hz := (hu.trace z hz).2.trans ((habove.face z hz).grad_eq (h.sound hz).uSm)
  have traces z hz :=
    cx_traces (fields z (g.rig.lower hz)).cdB (fields z (g.rig.lower hz)).cdW (h.sound hz).uSm.cd
      (val z hz) (grad_eq z hz)
  have cfg p hp := (h.config (p := p) hp).copy_eq
    (ReducedAPI.regular_cx (fields _ (g.rig.lower (h.kit.face hp)))) (traces _ (h.kit.face hp)).1
  have m p hp := (h.mixed (p := p) hp).copy (traces _ (h.kit.face hp)).2
  suffices (∃ I, CapSolution r (total r u) I) from
    this.imp fun _ s => ⟨s, fun c => ⟨c, h.kit.valid, h.decay, cfg, m⟩⟩
  refine Post.propagate g
    (fun z hz => (congrArg e (traces z hz).1).trans (h.frame_all hz))
    (fun z hz => ReducedAPI.cd_gauge (fields z hz)) ?_
    h.kit.valid.parametrizes cfg h.kit.valid.L_eq ?_
  · intro z hz
    unfold total
    rw [ReducedAPI.reduced_eq (fields z hz), hu.reduced z hz, (lin_decode _).map_zero]
  · intro p hp
    have hz := h.kit.face hp
    refine ⟨?_, ?_⟩
    · rw [gauge, drive, hgauge, val _ hz, grad_eq _ hz]
      exact h.gauge_zero hp
    · rw [← h.kit.valid.L_eq _ hp]
      exact GAPI.mixed_normal hp (mem_of_superset self_mem_nhdsWithin cfg)
        (h.aspects hp) (m p hp)

end SE

namespace WP.Buffer

variable {r : Rig} {P : Buffer r}
variable [RefAPI] [ReducedAPI] [Profile] [ProfileAPI] [SampleAPI]

lemma lasts {σ : Seed} {u : WField} (hu : P.Reached σ topTime u)
    (hp : CE.Persists (.tail r.a) (P.back σ topTime u))
    (hd : SE.Stands r σ.v σ.h) :
    Lasts r (total r u) := by
  have out := hp (back_input (.of_forall hu) hd (.of_forall zero_lt_one))
  intro _ _ _ hx
  have h := late_total out hx
  simp only [one_mul] at h
  exact ⟨h 1 (.inl le_rfl), fun he _ n => h n (.inr he)⟩

lemma Solved.lasts [CE.API] {σ : Hy Seed} {u : Hy WField} {ε : Hy ℝ} (h : P.Solved σ u ε)
    (hd : Ev (SE.Stands r σ.v σ.h)) :
    Ev (Lasts r (total r u)) := by
  filter_upwards [h.reached, h.back_full.2, hd] with _ hu hp hd using Buffer.lasts hu hp hd

end WP.Buffer

@[expose] public section

/-! ## Storing the solution

This is an interface for continuity tests in VI.
-/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Objects we'll retain from solving on a seed:

* `ψ` gives a first formal correction, hence low transverse jet representative;
* `w` is the completed formal preparation, fed into wave evolution;
* `u` is the actual wave solution;
* `I` gives the scale (computed after wave evolution).
-/
structure Batch where
  ψ : WField
  w : WField
  u : WField
  I : V 4 → V 6

instance : Nonempty Batch := ⟨0, 0, 0, 0⟩

open SE

variable {r : Rig} {k : Reference}

def Batch.seed (b : Batch) (a : SE.Seed r k) : WP.Seed :=
  ⟨b.w, Formal.correct r k.κ 0 a.u b.ψ, a.h⟩

/-- A stored solve. We will prove continuity for **any** choices of such solves.
This includes bounds for the low transverse representatives;
we won't need them for the full formal preparation.
-/
structure Stored [Profile] (P : Buffer r) (a : SE.Seed r k) (b : Batch) : Prop where
  adm : Admissible a
  fine : ∀ z ∈ r.S, z ≠ 0 → Fine a z
  corr : Formal.Solves r k.κ 0 a.u a.h b.ψ
  reached : P.Reached (b.seed a) topTime b.u
  sealed : Seal r k a.f (total r b.u) b.I

variable [SampleAPI] [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI] [GaugeAPI]
  [Profile] [ProfileAPI] [YMAPI] [IndicialAPI] {ε : Hy ℝ} {a : Hy (SE.Seed r k)}

lemma small (h : Family ε a) {ψ : Hy WField} (w : Hy WField)
    (hp : Ev (Formal.Solves r k.κ 0 a.u a.h ψ)) :
    Small r ⟨w, Formal.correct r k.κ 0 a.u ψ, a.h⟩ ε :=
  ⟨h.pos, h.tiny, Formal.control_first h.kit.collar
    (h.admissible.mono fun ha => ha.ready.toBoundary) h.controlled hp⟩

/-- Persistence with uniform estimates. Constructs a solution
for a sufficiently small perturbation (in a nonstandard family).
The object kept at each index also satisfies the persistence
condition `Lasts` through all orders.
-/
lemma store [SubsidiaryAPI] [CE.API] [ConeWaveAPI]
    (h : Family ε a) (P : Buffer r) :
    ∃ b : Hy Batch, RecoveryIn r (total r b.u) ε ∧ Ev (Stored P a b) := by
  have ready := h.admissible.mono fun ha => ha.ready
  obtain ⟨w, hw⟩ := ev_exists.mp (ready.mono (Formal.formal h.kit.collar))
  obtain ⟨ψ, hp⟩ := ev_exists.mp hw
  let σ : Hy WP.Seed := ⟨w, Formal.correct r k.κ 0 a.u ψ, a.h⟩
  have hs : Small r σ ε := small h w (hp.mono fun hp => hp.2)
  obtain ⟨u, hu⟩ := P.solve hs ((h.admissible.and hp).mono fun t => t.1.prepared t.2.1)
  have sol : P.Solved σ u ε := ⟨hs, hu⟩
  have estimates := sol.recovery
  obtain ⟨I, hI⟩ := ev_exists.mp
    (((h.admissible.and hp).and (sol.restored.and estimates.ready)).mono
      (fun h => h.1.1.seal rfl h.1.2.1.above h.2.1 h.2.2))
  have per : Perturb r (total r u) ε I := ⟨estimates, hI.mono And.left⟩
  have cap := per.cap (sol.lasts ((h.admissible.and hp).mono fun h => h.1.stands h.2.2))
  refine ⟨⟨ψ, w, u, I⟩, estimates, ?_⟩
  filter_upwards [h.admissible, h.fine, hp, hu, hI, cap] with _ h hf hp hu hi c
  exact ⟨h, hf, hp.2, hu, hi.2 c⟩

theorem makePersistAPI [SubsidiaryAPI] [CE.API] [ConeWaveAPI] : PersistAPI where
  solve {r k f} hr hk hf := by
    obtain ⟨ε, hp, ht, hc⟩ := hf.close
    let a : Hy (SE.Seed r k) := SE.pack f ε
    have h : Family ε a := Family.pack ⟨hr, hk⟩ hf.schwartz hp ht hc
    obtain ⟨P⟩ := exists_buffer hr
    obtain ⟨b, estimates, hb⟩ := store h P
    exact ⟨total r b.u, ε, b.I, estimates, hb.mono fun hs => hs.sealed⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.makePersistAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
