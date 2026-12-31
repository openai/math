module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.AudioRide
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Score
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Sensing waves

The sensors are at physical points outside the support of coordinate
changes. Thus estimates in the moving frame imply estimates at sensors
with the full fee and no loss.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg

variable {θ : Turf} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

variable {B : Board θ}

namespace Axle

variable (a : B.Axle)
include a

section
variable {l dl : Lilt θ} (h : B.Fitted l) {x : Sp}

lemma sensor_flat (hx : x ∈ B.τ.scene.setup.sensors) : x ∈ B.flat :=
  a.locus (.inl hx)

lemma sensor_off (hx : x ∈ B.τ.scene.setup.sensors) : x ∉ B.chip :=
  fun h => Set.disjoint_left.mp a.chip_off h (.inl hx)

include h

lemma sensor_now (hx : x ∈ B.τ.scene.setup.sensors) : x ∈ B.now l := by
  rw [← a.Y_off h (a.sensor_off hx), h.Y_mem_now]
  exact (a.sensor_flat hx).1

lemma YA_off (hx : x ∉ B.chip) (t) : l.YA (x,t) = (x,t) :=
  Prod.ext (a.Y_off h hx) rfl

lemma follow_off (hv : B.FitVar l dl) (hx : x ∉ B.chip) (f g : Sp → R) :
    l.follow dl f g x = g x := by
  simp [Lilt.follow, along, a.Y_off h hx, a.dξ_off hv hx]

lemma followA_off (hv : B.FitVar l dl) (hx : x ∉ B.chip) (t) (f g : Pad → R) :
    l.followA dl f g (x,t) = g (x,t) := by
  have e : dl.ξA (x,t) = 0 := Prod.ext (a.dξ_off hv hx) rfl
  simp [Lilt.followA, along, a.YA_off h hx, e]

end

section

variable {l : Lilt θ} (hf : B.Fitted l)
include hf

lemma sensor_reg {s : Scroll θ} (hl : B.Lit l s.l) (hw : B.Flash l s.w) :
    Sample.Reg B.τ.scene s.rep where
  g x hx := (hl.g x (a.sensor_now hf hx)).of_le (by decide)
  φ x hx := (hw.φ x (a.sensor_now hf hx)).of_le (by decide)
  amp x hx t := (hw.amp x (a.sensor_now hf hx) t).of_le (by decide)

lemma near_sensor {x} (hx : x ∈ B.τ.scene.setup.sensors) : ∀ᶠ y in 𝓝 x, y ∈ B.now l :=
  (a.isOpen_now hf).eventually_mem (a.sensor_now hf hx)

lemma sensor_rounds {s : Scroll θ} (hw : B.Flash l s.w) :
    Sample.Rounds B.τ.scene s.rep :=
  ⟨fun _ hx => (a.near_sensor hf hx).mono fun _ hy => (hw.circular _ hy).1,
   fun _ hx => (hw.circular _ (a.sensor_now hf hx)).2⟩

lemma sensor_decho {z : ℂ} {d : Duo (Scroll θ)}
    (hl : B.LiltEcho l z (fun i => (d i).l)) (hw : B.WaveEcho l z (fun i => (d i).w)) :
    Sample.DEcho B.τ.scene B.P z (fun i => (d i).rep) := by
  intro x hx
  filter_upwards [a.near_sensor hf hx] with y hy
  refine ⟨hl.g y hy, hw.φ y hy, fun t => ?_⟩
  have e := hw.amp (y,t) hy
  rwa [Prod.mk_add_mk, add_zero] at e

end

lemma sensor_echo {s : Scroll θ} (h : B.ScrollProper s) :
    Sample.Echo B.τ.scene B.P s.rep := by
  intro x hx
  filter_upwards [a.sensor_decho (d := fun _ => s) h.lilt.fit h.lilt.echo h.wave_echo x hx]
    with y hy
  exact ⟨(turns_one.mp hy.1 false), (turns_one.mp hy.2.1 false), fun t => turns_one.mp (hy.2.2 t) false⟩

end Axle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {z : Hy ℂ}

namespace Axle

variable {β : Budget} {b : Hy ℝ} {p : Hy P} {x : Hy Sp} {d : ℝ}
variable (a : B.Axle) (hu : IsOpen U)
include a hu

lemma sensor_near {f g : Hy (P → Sp → R)}
    (hf : B.On β b z U B.flat f)
    (he : Ev (∀ p ∈ U, ∀ x, x ∉ B.chip → g p x = f p x)) :
    Sample.Near B.τ.scene U β (fun t => b * fare B.P z t) g := by
  intro p hp x hx
  apply (hf p hp x (hx.mono fun h => a.sensor_flat h)).congr
  filter_upwards [hp,hx,he] with _ hp hx he
  filter_upwards [(hu.prod a.closed.isOpen_compl).eventually_mem ⟨hp,a.sensor_off hx⟩]
    with y hy using he _ hy.1 _ hy.2

lemma sensor_nearA {f g : Hy (P → Pad → R)}
    (hf : B.SoundA β b z U d f)
    (he : Ev (∀ p ∈ U, ∀ x, x ∉ B.chip → ∀ t, g p (x,t) = f p (x,t)))
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.τ.scene.setup.sensors)) (t : Hy ℝ) :
    AllJetAt β (b * fare B.P z (x 0)) (Function.uncurry g) (p,x,t) := by
  apply (hf.flat p hp x (hx.mono fun h => a.sensor_flat h) t).congr
  filter_upwards [hp,hx,he] with _ hp hx he
  have hc := (continuousAt_fst.prodMk continuousAt_snd.fst (x := (p,x,t))).tendsto
  filter_upwards [hc.eventually ((hu.prod a.closed.isOpen_compl).eventually_mem
    ⟨hp,a.sensor_off hx⟩)] with y hy using he _ hy.1 _ hy.2 _

variable {l dl : Hy (P → Lilt θ)}
  (hf : Ev (∀ p ∈ U, B.Fitted (l p)))
include hf

lemma sensor_Y {f : Hy (P → Sp → R)}
    (h : B.On β b z U B.flat (fun p => f p ∘ (l p).Y)) :
    Sample.Near B.τ.scene U β (fun t => b * fare B.P z t) f :=
  a.sensor_near hu h (hf.mono fun hh p hp _ hx => congrArg _ (a.Y_off (hh p hp) hx).symm)

lemma sensor_YA {f : Hy (P → Pad → R)}
    (h : B.SoundA β b z U d (fun p => f p ∘ (l p).YA))
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.τ.scene.setup.sensors)) (t : Hy ℝ) :
    AllJetAt β (b * fare B.P z (x 0)) (Function.uncurry f) (p,x,t) :=
  a.sensor_nearA hu h
    (hf.mono fun hh p hp _ hx t => congrArg (f p) (a.YA_off (hh p hp) hx t).symm)
    hp hx t

variable (hv : Ev (∀ p ∈ U, B.FitVar (l p) (dl p)))
include hv

lemma sensor_follow {f g : Hy (P → Sp → R)}
    (h : B.On β b z U B.flat (fun p => (l p).follow (dl p) (f p) (g p))) :
    Sample.Near B.τ.scene U β (fun t => b * fare B.P z t) g := by
  apply a.sensor_near hu h
  filter_upwards [hf,hv] with _ hf hv p hp x hx
  exact (a.follow_off (hf p hp) (hv p hp) hx _ _).symm

lemma sensor_followA {f g : Hy (P → Pad → R)}
    (h : B.SoundA β b z U d (fun p => (l p).followA (dl p) (f p) (g p)))
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.τ.scene.setup.sensors)) (t : Hy ℝ) :
    AllJetAt β (b * fare B.P z (x 0)) (Function.uncurry g) (p,x,t) := by
  refine a.sensor_nearA hu h ?_ hp hx t
  filter_upwards [hf,hv] with _ hf hv p hp x hx t
  exact (a.followA_off (hf p hp) (hv p hp) hx t _ _).symm

end Axle

def SafeBeat (B : Board θ) (U : Set P) (p : Hy (P → ℝ)) (s : Hy (P → Scroll θ)) : Prop :=
  ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ x ∈ K, Reduced.Good x) ∧
    Ev (∀ q ∈ U, ∀ x ∈ B.now (s q).l, ∀ t : ℝ,
      (s q).l.g x + p q • (s q).w.amp (x,t) ∈ K)

variable [Cusp.Engine]

namespace Axle
open scoped SmoothBranching.Ultra.Grow

variable (a : B.Axle)
variable {p : Hy (P → ℝ)} {s : Hy (P → Scroll θ)} {ds : Hy (P → Duo (Scroll θ))}
variable (h : B.Medium U (fun q => (s q).l))
  (hs : B.Spark U (fun q => (s q).l) (fun q => (s q).w))

include a h

lemma dpack (hd : B.MediumPair z U (fun q => (s q).l) (fun q i => (ds q i).l))
    (hw : B.SparkPair z U (fun q => (s q).l) (fun q i => (ds q i).l)
      (fun q => (s q).w) (fun q i => (ds q i).w))
    (hz : ‖z‖ ≐ 1) (i) :
    Sample.DPack B.τ.scene B.P U .base 1 z (fun q => (ds q i).rep) := by
  have hv := h.motion
  have hdv : Ev (∀ q ∈ U, B.FitVar (s q).l (ds q i).l) :=
    hd.proper.mono fun h q hq => (h q hq).fit i
  refine ⟨⟨?_,?_,?_⟩, rate_bound B.P hz⟩
  · exact a.sensor_follow hv.isOpen hv.fit hdv (f := fun q => (s q).l.g) (hd.lilt i).g.flat
  · exact a.sensor_follow hv.isOpen hv.fit hdv (hw.phase i).flat
  · exact fun _ hp _ hx => a.sensor_followA hv.isOpen hv.fit hdv (hw.amp i) hp hx

include hs

lemma pack (hb : B.SafeBeat U p s)
    (hp : ∀ q : Hy P, Ev (q ∈ U) → AllJetAt .base 1 p q) :
    Sample.Pack B.τ.scene U p (fun q => (s q).rep) := by
  have hv := h.motion
  refine ⟨⟨?_,?_,?_⟩, hp, ?_⟩
  · simpa only [fare_one, one_mul] using!
      a.sensor_Y hv.isOpen hv.fit (f := fun q => (s q).l.g) h.lilt.g.flat
  · simpa only [fare_one, one_mul] using! a.sensor_Y hv.isOpen hv.fit hs.phase.flat
  · intro _ hq _ hx t
    simpa only [fare_one, one_mul] using! a.sensor_YA hv.isOpen hv.fit hs.amp hq hx t
  · obtain ⟨K,hc,hg,he⟩ := hb
    refine ⟨K,hc,hg,?_⟩
    filter_upwards [he,hv.fit] with _ he hf q hq x hx
    exact he q hq x (a.sensor_now (hf q hq) hx)

lemma medium_amp {q : Hy P} {x : Hy Sp} (hq : Ev (q ∈ U))
    (hx : Ev (x ∈ B.now (s q).l)) (t : Hy ℝ) :
    ‖(s q).w.amp (x,t)‖ ≲ 1 := by
  obtain ⟨y,hy⟩ := ev_exists.mp hx
  obtain ⟨ℓ,he,ek⟩ := exists_lens (hy.mono fun h => h.1)
  have j := (hs.amp.uses hq he t).val
  simp only [fee, fare_one, one_mul, Function.comp_apply] at j
  have e : Ev ((s q).l.YA (ℓ.cam ℓ.dot,t) = (x,t)) := by
    filter_upwards [hy, ek] with _ h e
    exact Prod.ext ((congrArg (s q).l.Y e).trans h.2) rfl
  have hd : 0 ≤ B.baseDrop := le_trans (by norm_num) (B.drop_large h.ready.valid)
  have j' : ‖(s q).w.amp ((s q).l.YA (ℓ.cam ℓ.dot,t))‖ ≲ ℓ.r ^ B.baseDrop := by ugrow [j]
  refine Bound.trans (.of_ev_eq (e.mono fun h => by rw [h])) (j'.trans (.of_abs_le ?_))
  filter_upwards [he] with _ h
  rw [abs_of_pos (Real.rpow_pos_of_pos (a.r_pos h) _), abs_one]
  exact Real.rpow_le_one (a.r_pos h).le (a.r_le h) hd

lemma beat (hp : ∀ q : Hy P, Ev (q ∈ U) → p q ≺ 1) : B.SafeBeat U p s := by
  obtain ⟨K,hc,hg,he⟩ := h.valid
  obtain ⟨r,hr,hK⟩ := hc.exists_cthickening_subset_open Reduced.isOpen_good (fun x => hg x)
  refine ⟨_,hc.cthickening, fun _ hx => hK hx,
    ev_forall.mpr fun q => ev_imp.mpr fun hq =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun t => ?_⟩
  have ht : ‖p q‖ * ‖(s q).w.amp (x,t)‖ ≺ 1 := by
    ugrow [hp q hq, a.medium_amp h hs hq hx t]
  have htr : ‖p q‖ * ‖(s q).w.amp (x,t)‖ ≺ r := by ugrow [ht,hr]
  filter_upwards [hq,hx,he,htr.lt] with _ hq hx he ht
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ (he _ hq _ hx)
  rw [abs_of_pos hr] at ht
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (le_abs_self _).trans ht.le

end Axle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
