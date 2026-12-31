module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Projection
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Seed
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Dynamics
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Rain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.IterateProof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Weave
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolutionReplay
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Robustness theorem for the long program

At any NSA scale choose a design (`design`): model return map,
marks, error tolerance, and circle size. After choosing the small
physical scale and producing a polynomial enactment of this model,
we can replay the enactment and the relevant parts of the model at
lesser NSA scales. There, the projected target works for long motion
as specified in `Long.Statement`; this flexibility allows us an absolute
degree bound.

For the motion, translate an effective program to a return map on
the torus cover. The sprinkle/coast combination has all the structure
needed to generate turns there; meanwhile the sprinkle trajectories
at safe points project correctly, following the effective motion
inside a fixed box. Thus we obtain the full effective geometry.
-/

open OAI.Analysis.AsymptoticField.ChangeOfScale OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.StandardScale
open scoped Zoom OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField Asymptotic.Zoom Set Transit
open scoped FastCol
open Disk (Fat Frame Sample Enacts)

@[expose] public section

/-- Success, even with data projected to a lesser scale. -/
def Replayable [a : Scale] {b} (r : 𝓡) (M : 𝓡 → PolyB b 𝓡) : Prop :=
  ∀ (s : Scale) (h : Ev i, s.n i ≤ a.n i),
    letI : Zoom := ⟨a, s, h⟩
    ∀ M', Avg.Sends M M' → ∃ r', r ↡ r' ∧ ↓z[Successful r' M']

lemma Replayable.descend [Zoom] {b} {r : ↑z[𝓡]} {M : ↑z[𝓡 → PolyB b 𝓡]} {M'}
    (h : ↑z[Replayable r M]) (hm : Avg.Sends M M') :
    ∃ r', r ↡ r' ∧ ↓z[Successful r' M'] :=
  h Zoom.wee Zoom.smaller M' hm

structure Design [Scale] where
  D : Plane → Plane
  marks : List Plane
  ε : 𝓡
  L : 𝓡
  sample : Sample D marks
  fat : Fat ε
  fatL : Fat L
  smallL : L ≤ 1
  replay {δ} : Fat δ → δ ≤ 1 / 20 → ∀ {b} {M : 𝓡 → PolyB b 𝓡},
    Enacts D marks ε δ M → Replayable (δ * L) M

end

/-! ## Performance -/

section

variable [Scale] {b : ℕ} {M : 𝓡 → PolyB b 𝓡}
variable {p : Pillow} {D : Plane → Plane} {τ ε δ : 𝓡}

/-- One day from a safe point: stays in the box; ends exactly at the
placement of the landing point (sprinkle followed by coast). -/
lemma steer {P : Avg.Program b} {N : 𝓡} {f : Frame} (program : Avg.Works P N 0 M)
    (hf : f.Works P D p.marks N ε δ) (reflect : Reflects p D) (h : Rain p τ ε f N)
    {x} (hx : Safe x) :
    (∀ t ∈ day, step P t (f.place 0 (p.proj x)) ∈ promise) ∧
      step P 1 (f.place 0 (p.proj x)) = f.place 0 (p.proj (land p f N x)) := by
  let y t := sprinkle p f N t x
  let z t := f.place t (p.proj (y t))
  have safe {t} (ht : t ∈ day) : Safe (y t) := hx.transfer (h.change ht x)
  have nc {t} (ht : t ∈ day) := (safe ht).pclear.not_center
  have inside {t} (ht : t ∈ day) : p.proj (y t) ∈ disk :=
    (h.good.inside (safe ht).hot.not_deck).le
  have box {t} (ht : t ∈ day) : z t ∈ promise := by
    have bnd := hf.position t ht _ (inside ht)
    norm_num only [cmag_plane, max_le_iff, Prod.fst_sub, Prod.snd_sub, abs_le,
      sub_le_iff_le_add, le_sub_iff_add_le] at bnd
    exact bnd
  have traj : CTraj (field P) z day := by
    have hy : CTraj (drops p f N) y day := h.wind.toCFlowOn.traj day_l trivial
    have lim {t} (ht : t ∈ day) := (day_limited ht).prod (Disk.disk_lim (inside ht))
    have ni := h.good.reg.ni.comp hy.ni (fun _ ht => nc ht)
    refine ⟨hf.avr_place.regOn.ni.comp (.prod .id ni) (fun _ ht => lim ht), ?_⟩
    intro t ht
    rw [field_eq program _ (box ht), ← hf.intertwine t ht _ (inside ht),
      ← h.intertwine (safe ht) ht]
    have d := (h.good.proj_regularAt (nc ht)).diff.hasFDerivAt
    exact (hf.avr_place (lim ht)).reg.diff.hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (d.comp_hasDerivWithinAt t (hy.deriv t ht)))
  have pos {t} (ht : t ∈ day) : step P t (f.place 0 (p.proj x)) = z t :=
    ((Transit.flow program).good clock₀ (clock_short (day_limited ht)) trivial).eq
      (traj.mono (h.wind.between day_l ht)) (by simp [z, y, sprinkle, cflow_self])
      right_mem_uIcc |>.symm
  refine ⟨fun _ ht => pos ht ▸ box ht, ?_⟩
  exact (pos day_r).trans ((hf.seam _ (inside day_r)).trans
    (congrArg _ (reflect _ (safe day_r).hot)))

lemma perform (hp : p.Good) (reflect : Reflects p D)
    (fat : Fat ε) (gauge : Gauge p τ ε) (hδ : Fat δ) (small : δ < 1 / 10)
    (acts : Enacts D p.marks ε δ M) :
    Successful (δ * p.latitude) M := by
  intro N hN fast P program
  obtain ⟨f, hf⟩ := acts.realizes hδ P N hN.ne' program
  let a : Atlas := ⟨p, f.place 0, f.unplace 0, δ⟩
  have good : a.Good :=
    ⟨hp, hf.avr_place.comp ((AvReg.const limited_zero).prod .id),
      hf.avr_unplace.comp ((AvReg.const limited_zero).prod .id),
      hf.left_inv _ limited_zero _, hf.right_inv _ limited_zero _,
      hf.area _ limited_zero _, ⟨hδ.pos, small⟩, hδ.unit, hf.outer _⟩
  refine ⟨a, good, ?_⟩
  intro u hu

  -- Lift the short meridian, then iterate it on the cover.
  have rain : Rain p τ ε f N := by
    refine ⟨hp, gauge, fat, hf.avr_E, hf.avr_J, ?_, fast⟩
    intro t ht y hy ds hl hv
    rcases p.nick_cases y with e | ⟨i, e⟩
    · simpa [e] using hf.small t ht y hy ds hl hv
    · rw [e]
      exact hf.vanish t ht y hy ds hl hv _ (Pillow.mem_marks.mpr ⟨i, rfl⟩)
  obtain ⟨w₀, β, seed, h₀⟩ := seed_lift good gauge.inner hu hf.base
  change ∀ s, f.place 0 (p.proj (w₀ s)) = u s at h₀
  obtain ⟨w, hw, rfl⟩ := iteration rain.ride seed

  -- Check projected positions.
  have placed {t} (hj : t ∈ stages) (s) :
      step P t (u s) = f.place 0 (p.proj (w t s)) := by
    have ni := hp.reg.ni.comp (hw.ni s) fun _ hj => (hw.safe hj s).pclear.not_center
    have ni' : NearlyInternalOn (fun j => f.place 0 (p.proj (w j s))) stages :=
      good.place_avr.regOn.ni.comp ni
        fun _ hj => Disk.disk_lim (hp.inside (hw.safe hj s).hot.not_deck).le
    rw [← h₀]
    refine follow program ni' (fun j hj => ?_) hj
    rw [(steer program hf reflect rain (hw.safe hj s)).2, hw.step hj s]
  have stays {t} (ht0 : t ∈ run) (s) : track P u t s ∈ promise := by
    obtain ⟨j, hj, t, ht, rfl⟩ := Transit.begin ht0
    rw [track, transition program hj (clock_short (day_limited ht)), placed hj s]
    exact (steer program hf reflect rain (hw.safe hj s)).1 t ht

  refine ⟨⟨track P u, step P, unstep P, a, w⟩, ?_, rfl⟩
  exact {
    start := funext fun _ => cflow_self
    reg := track_regular program hu.reg
    period _ := fun s => congrArg (step P _) (hu.periodic s)
    motion ht s := motion program ht.1 (stays ht s)
    position := stays
    step_avr := step_av program
    unstep_avr := unstep_av program
    step_left_inv ht _ := left program (clock_short ht) _
    step_right_inv ht _ := right program (clock_short ht) _
    transition hj _ ht _ := transition program hj (clock_short ht) _
    atlas := good
    placed := placed
    winding := hw.winding
    initial_rate s := (seed.rate s).2
    expansion_lo := hw.lo
    expansion_hi := hw.hi
  }

end

/-! ## Replaying at lesser scales -/

lemma play [Zoom] {p : ↑z[Pillow]} {D τ ε δ} {b} {M : ↑z[𝓡 → PolyB b 𝓡]} {M'}
    (hp : ↑z[p.Good]) (hs : ↑z[Sample D p.marks]) (reflect : ↑z[Reflects p D])
    (fat : ↑z[Fat ε]) (gauge : ↑z[Gauge p τ ε]) (hδ : ↑z[Fat δ]) (small : δ ≤ 1 / 20)
    (acts : ↑z[Enacts D p.marks ε δ M]) (hm : Avg.Sends M M') :
    ∃ r', ↑z[δ * p.latitude] ↡ r' ∧ ↓z[Successful r' M'] := by
  obtain ⟨p', hp', l⟩ := Pillow.Good.descend hp
  have h := Zoom.Twin.shadow (X' := ↓z[Plane]) (Y' := ↓z[Plane]) ↑z[hs.avr]
  have r := (Zoom.both_lower ↓z[𝓡] ↑z[hδ.limited]).rel
  have e := (Zoom.both_lower ↓z[𝓡] ↑z[fat.limited]).rel
  have t := (Zoom.both_lower ↓z[𝓡] ↑z[gauge.fat.limited]).rel
  have hε : ε ∈ Icc 0 1 :=
    ↑z[⟨fat.pos.le, gauge.inner.trans (sub_le_self _ (sq_nonneg _))⟩]
  have good := Disk.descend_enacts acts hs h hε e r hm
  rw [Replay.marks l] at good
  refine ⟨_, r.mul l.latitude, ↓z[perform hp'
    (Replay.reflects hp l reflect (fun hx p => h.eqn ⟨p, hx⟩))
    (Disk.descend_fat e fat) (Replay.gauge hp hp' l gauge t e)
    (Disk.descend_fat r hδ) ?_ good]⟩
  exact (r.le (Zoom.Rel.one.div (.ofNat _) (by norm_num)) small).trans_lt (by norm_num)

public theorem design [a : Scale] : Nonempty Design := by
  obtain ⟨p, hp⟩ := exists_pillow
  obtain ⟨D, sample, reflect⟩ := sample_exists hp
  obtain ⟨τ, ε, fat, gauge⟩ := hp.gauge
  obtain ⟨lo, hi⟩ := hp.latitude_bounds
  refine ⟨⟨D, _, ε, _, sample, fat, lo, hi, ?_⟩⟩
  intro δ hδ small b M acts s h
  let : Zoom := ⟨a, s, h⟩
  exact fun _ => play hp sample reflect fat gauge hδ small acts

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
