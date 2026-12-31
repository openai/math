module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Factory
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover

/-!
# Data estimates for detuned lanes

* Uniformly small, highly regular anchor data from the Engine reference.
* Quantitative comparison between the target data from any post and the
  anchor data.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

/-! ## The fixed template -/

namespace Template
open ElasticDrive

private structure Room (f : Qpkt) : Prop where
  good : Good .narrow f
  pale : Pale .narrow f size
  cap : CapSmall f (‖P‖⁻¹ ^ 10)

private theorem ready {f : Ypk} (hf : BoreBounds.Small .narrow f)
    (r : Ypk.YRate f) : Room (liftQ f) := by
  have p : Pale .narrow (liftQ f) size :=
    (vert_liftQ.pale ⟨hf.bound, hf.good.macro, hf.good.real⟩).mono (by tfast)
  exact ⟨vert_liftQ.good hf.good, p, rate_cap r.liftQ (dq_liftQ _) (p.norm.trans (by tfast))⟩

private theorem Room.plus {f g} (h : Room f) (hg : CapSmall g (‖P‖⁻¹ ^ 10)) :
    CapSmall (g + f) (‖P‖⁻¹ ^ 5) := by
  intro r hr ht hz
  rw [map_add]
  spend2 [hg r hr ht hz, h.cap r hr ht hz]

variable [Reference] [Vacuum]

section
variable [AxisymmetricTransport] [BedEst] [BedLaneLaw] [BedVelvet]

private theorem anchor_of {b} (i) (y : Room (area b)) (q : Room (pressure b))
    (d : ∀ z, WOver (pressure b) tWeight (ZPatch z) (.const (fee * zGain z))) :
    Anchor b i := by
  refine ⟨y.good, y.pale, q.good, d, y.plus (AxisymmetricTransport.cap_Y b i),
    ?_, AxisymmetricTransport.cap_k _ _, AxisymmetricTransport.cap_shift _ _⟩
  intro r hr ht hz
  rw [Prod.fst_neg, Prod.snd_neg, map_neg, map_neg, gpred_fst, gpred_snd, pd_gz, pd_da]
  change ‖-gpred _‖ ≤ _
  rw [norm_neg]
  unfold p
  spend2 [q.plus (AxisymmetricTransport.cap_p b i) r hr ht hz]
end

variable [ElasticDrive.Base] [Capacity] [Elastic] [DirectMap] [Rectification.Solver] [Demand]
  [GratingSpectrum] [Ride.Solver] [ActiveCore] [ReferenceLaw] [BoreLaw] [ElasticLaw]
  [AxisymmetricTransport] [BedEst] [BedLaneLaw] [BedVelvet]

theorem anchor (b i) : Anchor b i := by
  have h := curtain b
  exact anchor_of (b := b) i (ready h.areaSmall h.aRate) (ready h.pressureSmall h.pRate)
    (fun z => vert_liftQ.wPatch (h.decay z))

end Template

/-!
## Extracting detuned target fields
-/

section

namespace HamiltonJacobi.Factory

open Post

theorem read_play {w} {x} (h : RMacro w x) : deckQ.recover (playQ x) = x :=
  deckQ.recover_play h.macro.t

section
variable {t : Track} {w : Width}

theorem ticket {x r} (ht : t ≠ .compact) (h : x ∈ Ticket w t r) :
    Good w (deckQ.recover x) ∧ Tagged (deckQ.recover x) r ∧ playQ (deckQ.recover x) = x := by
  obtain ⟨y, g, rfl⟩ := h.1.pale ht
  rw [read_play ⟨g.macro, g.real⟩]
  exact ⟨⟨g.macro, (silent_playQ_iff g.macro.t).mp h.2, g.real⟩, g.bound, rfl⟩

theorem recover_disc {x : 𝓡 → PhysQ} {r}
    (ht : t ≠ .compact) (h : ∀ z, ‖z‖ < 1 → TrackFit w t (x z) r) (dx : Disc x) :
    Disc (fun z => deckQ.recover (x z)) := by
  have aux (y) (hy : TrackFit w t y r) :
      TSlow w (deckQ.recover y) ∧ playQ (deckQ.recover y) = y := by
    obtain ⟨u, g, rfl⟩ := TrackFit.pale hy ht
    rw [read_play ⟨g.macro, g.real⟩]
    exact ⟨g.macro.t, rfl⟩
  rw [← deckQ.disc_play (fun z hz => (aux _ (h z hz)).1)]
  exact dx.congr fun z hz => (aux _ (h z hz)).2.symm

end

end HamiltonJacobi.Factory

namespace Post

private theorem read_zero : deckQ.recover 0 = 0 := by
  simpa only [ContinuousLinearMap.map_zero] using
    deckQ.recover_play (TSlow.zero (w := .narrow))

variable [Challenge]

private theorem scratch_fit {t r} (ht : t ≠ .compact)
    {x : Duo PhysQ} (h : ∀ w, TrackFit w.width t (x w) r)
    (s : ∀ w, TrigonometricField.Silent (x w)) {k}
    (he : ‖duoGap‖⁻¹ * r ≤ k) :
    Fits (fun w => deckQ.recover (x w)) k ∧
    ∀ w, playQ (deckQ.recover (x w)) = x w :=
  have g := fun w => Factory.ticket ht ⟨h w, s w⟩
  have pale : ∀ w, Pale w.width (deckQ.recover (x w)) r :=
    fun w => ⟨(g w).2.1, (g w).1.macro, (g w).1.real⟩
  ⟨((Clear.small pale).fits fun w => (g w).1.silent).mono he, fun w => (g w).2.2⟩

variable [AxisymmetricTransport] [Vacuum] [SceneRule] {b : Block} {i : Strip}

theorem target_arc [SceneRigLaw] (ht : track b i ≠ .compact)
    {p : 𝓡 → Post} (d : Disc p) (h : ∀ x, ‖x‖ < 1 → p x ∈ Post.box b i)
    (w : World) : Arc p b w := by
  have sc := fun x hx => (h x hx).scene
  have dY := ((SceneRigLaw.dY b d.fst sc).apply w).cmap liftQ
  have dp := ((SceneRigLaw.dp b d.fst sc).apply w).cmap liftQ
  have s := d.snd.apply w
  have a := fun x hx => (h x hx).scratch w
  have y := Factory.recover_disc ht (fun x hx => (a x hx).Y) s.fst.fst
  have q := Factory.recover_disc ht (fun x hx => (a x hx).p) s.fst.snd
  have z := Factory.recover_disc ht (fun x hx => (a x hx).fz) s.snd.fst
  have u := Factory.recover_disc ht (fun x hx => (a x hx).fa) s.snd.snd.fst
  have m := Factory.recover_disc ht (fun x hx => (a x hx).fm) s.snd.snd.snd
  exact ⟨dY.add y, (dp.cmap gpred).neg.add ((q.cmap grad).neg.add (z.prodMk u)), m⟩

end Post
end

section

variable [Challenge]

namespace HamiltonJacobi.VFits

variable {f g : Duo V} {k l : ℝ}

private lemma neg (h : VFits f k) : VFits (-f) k := ⟨h.1.neg, h.2.neg⟩

private lemma add (h : VFits f k) (hg : VFits g l) : VFits (f + g) (max k l) :=
  ⟨h.1.add hg.1, h.2.add hg.2⟩

private lemma gpred {f} (h : Fits f k) : VFits (fun i => gpred (f i)) (‖K‖ * k) :=
  ⟨h.gz, h.da.mono (by cost_le [h.nonneg])⟩

end HamiltonJacobi.VFits

namespace Post

open ElasticDrive

variable [AxisymmetricTransport] [Vacuum] [Reference] {b : Block} {i : Strip}
variable {p : Post}

private theorem area_estimate (anchor : Template.Anchor b i)
    (d : Fits (fun w => (p.scene w).dY b - Template.staticY b) Template.tolerance)
    (y : Fits p.mark hiss) :
    Fits (p.area b) Template.size ∧ Fits (p.area b - fun _ => Template.area b) error := by
  let f : Duo Qpkt := fun _ => Template.area b
  have e : Fits (p.area b - f) error := by
    have h := vert_liftQ.fits d
    simp only [map_sub] at h
    rw [area, add_sub_right_comm]
    exact (h.add y).mono (by tfast)
  refine ⟨?_, e⟩
  rw [← sub_add_cancel (p.area b) f]
  exact (e.add (Fits.const anchor.good anchor.pale.bound)).mono (by tfast)

private theorem force_estimate
    (g : Fits (p.pressure b) (Scene.pCost b))
    (d : b ≠ .cap →
      Fits (fun w => (p.scene w).dp b - Template.staticP b) Template.tolerance)
    (n : VFits p.noise (Real.exp (-1e32))) :
    VFits (p.forces b) (Real.exp (3 * Ex.H)) ∧
    (b ≠ .cap → VFits (p.forces b - fun _ => -gpred (Template.pressure b)) error) := by
  unfold forces
  constructor
  · have : Scene.pCost b ≤ Real.exp (2 * Ex.H) := by cases b <;> rw [Scene.pCost] <;> tfast
    exact ((VFits.gpred (g.mono this)).neg.add n).mono (by tfast)
  · intro hb
    have h := VFits.gpred (vert_liftQ.fits (d hb))
    simp only [map_sub] at h
    rw [add_sub_right_comm]
    let a : Duo V := fun _ => gpred (Template.pressure b)
    change VFits (-_ - -a + _) _
    rw [← neg_sub']
    exact (h.neg.add n).mono (by tfast)

open ContinuousLinearMap renaming map_add → ladd, map_neg → lneg

variable [SceneRule] [SceneLaw] [Capacity] [Playbook]
    [SceneEngineLaw] [FullBounds] [Template.Law]

theorem fields (ht : track b i ≠ .compact) (p) (hp : p ∈ Post.box b i) :
    Targets p b i := by
  -- The scratches are restored correctly; even their duo differences are tiny.
  have r := hp.scratch
  have s : ‖duoGap‖⁻¹ * scratchRadius ≤ hiss := by cost_le
  have f : ‖duoGap‖⁻¹ * forceRadius ≤ hiss := by cost_le
  have m : ‖duoGap‖⁻¹ * continuityRadius ≤ Real.exp (-2.5e33) := by cost_le
  obtain ⟨y, plY⟩ := scratch_fit ht (fun w => (r w).Y) (fun w => (r w).sil_Y) s
  obtain ⟨q, plP⟩ := scratch_fit ht (fun w => (r w).p) (fun w => (r w).sil_p) s
  obtain ⟨z, plZ⟩ := scratch_fit ht (fun w => (r w).fz) (fun w => (r w).sil_z) f
  obtain ⟨a, plA⟩ := scratch_fit ht (fun w => (r w).fa) (fun w => (r w).sil_a) f
  obtain ⟨c, plM⟩ := scratch_fit ht (fun w => (r w).fm) (fun w => (r w).sil_m) m
  have n : VFits p.noise (Real.exp (-1e32)) :=
    ⟨(q.dz.neg.add z).mono (by tfast), (q.da.neg.add a).mono (by tfast)⟩
  -- Add them to the large-scale post data.
  have sc := SceneLaw.bounds hp.scene
  have g : Fits (p.pressure b) _ := vert_liftQ.fits (sc.dp b)
  obtain ⟨dy, dp⟩ := Template.delta sc (FullBounds.bounds (SceneEngineLaw.full hp.scene)) b
  obtain ⟨hy, hy'⟩ := area_estimate (Template.Law.anchor b i) dy y
  obtain ⟨hf, hf'⟩ := force_estimate g dp n
  refine ⟨?_, ?_, ?_, plM, ?_, c, y, n, g, hy, hf, hy', hf'⟩
  · simp only [targetY, area, mark, Pi.add_apply, ladd, plY, Y, Scene.Ybase, add_assoc,
      implies_true]
  · intro w
    simp only [targetG, forces, Pi.add_apply, Pi.neg_apply, pressure, noise, Prod.fst_add,
      Prod.fst_neg, gpred_fst, grad_fst, ladd, lneg, playQ_dz, plP, plZ, pz, Scene.pbase]
    abel
  · intro w
    simp only [targetG, forces, Pi.add_apply, Pi.neg_apply, pressure, noise, Prod.snd_add,
      Prod.snd_neg, gpred_snd, grad_snd, ladd, lneg, Restore.da, plP, plA, pa, Scene.pbase]
    abel
  · refine ⟨_, (g.good .dry).add (q.red.good .dry), ?_⟩
    rw [forces, Pi.add_apply, Pi.neg_apply, noise, Scratch.fz, Scratch.fa, (r .dry).dry rfl,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, read_zero, Prod.mk_zero_zero,
      add_zero, ladd, gpred_red, neg_add]

end Post
end

end HarmonicTransfer

namespace HarmonicTransfer
open ElasticDrive

namespace Template

theorem wire : WStep (ReferenceLaw ActiveCore BoreLaw ElasticLaw BedEst BedLaneLaw BedVelvet)
    (: Law) := by
  filter_upwards with p
  intros
  exact ⟨anchor⟩

end Template

namespace Post

theorem wireTarget : WStep (SceneLaw SceneRigLaw SceneEngineLaw FullBounds Template.Law)
    (: TargetLaw) := by
  filter_upwards with p
  intros
  exact ⟨fields, target_arc⟩

end Post
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
