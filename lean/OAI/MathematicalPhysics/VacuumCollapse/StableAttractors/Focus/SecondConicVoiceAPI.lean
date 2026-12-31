module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondConicVoice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSeed
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.Jac -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailSeedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondConicVoice

-- internal

/-!
# Leading radiation properties

* `Sound.seeded`: basis comes from TT data at past end.
* `Sound.voice`: regularity and stereo polarization
  for the underlying amplitudes.
* `Voice.tip_OK`: admissible radiation at the vertex.
* `Sound.strum_liftTip`: expresses strum in corner coordinates,
  given the vertex data.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
set_option synthInstance.maxSize 512

open Set Filter Topology Veil ER Conic
open scoped Matrix Matrix.Norms.Elementwise Accelerate

variable {c : Source.Config} {j : Job c}

namespace blend

local notation "Stereo" => (Fin 2 → Ten ℝ)
local notation "Pair" => (Fin 2 → ℂ)

public lemma zero (v : Stereo) : blend v 0 = 0 := /-impl-/ by simp [blend]

public lemma conj (v : Stereo) (z : Pair) : blend v (star z) = star (blend v z) := /-impl-/ by
  ext; simp [blend]

public lemma smul (v : Stereo) (z : Pair) (w : ℂ) : blend v (w • z) = w • blend v z := /-impl-/ by
  simp only [blend, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

public lemma reg {v : X → Stereo} {z : X → Pair} {p : X}
    (hv : CAt ⊤ v p) (hz : CAt ⊤ z p) :
    CAt ⊤ (fun x => blend (v x) (z x)) p := /-impl-/
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hz i).smul <|
    contDiffAt_pi.mpr fun l => Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_pi.mp (contDiffAt_pi.mp hv i) l)

public lemma sym {G : Gauge} [Axes X ι] {d : ℋ (ι → ℝ)} {s : ℋ ℝ}
    {v : ℋ (X → Stereo)} {z : ℋ (X → Pair)} {p : ℋ X}
    (hv : G.Sym ⊤ v p d s) (hz : G.Sym ⊤ z p d 1) :
    G.Sym ⊤ (fun x => blend (v x) (z x)) p d s := /-impl-/ by
  refine Gauge.Sym.sum Finset.univ (f := fun i x => z x i • Complex.ofReal ∘ v x i) ?_
  intro i _
  refine ((hz.apply i).smul (Gauge.Sym.pi
    (fun l => ((hv.apply i).apply l).clm Complex.ofRealCLM))).mono ?_
  simp only [one_mul]
  exact Gauge.Dom.refl

-- begin internal

lemma cast_mv (M : Square ℝ) (v : Ten ℝ) (c : ℝ) :
    (fun i => Complex.ofReal ((c • M *ᵥ v) i)) =
      c • (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v) := by
  ext
  simp [Matrix.mulVec, dotProduct]

lemma mv (M : Square ℝ) (v : Stereo) (z : Pair) (c : ℝ) :
    blend (fun i => c • M *ᵥ v i) z = c • (M.map Complex.ofReal) *ᵥ blend v z := by
  simp only [blend, cast_mv, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

-- end internal

end blend

namespace Job.Venue

variable {v : Venue j}

public theorem Sound.seeded [c.Ready] (hv : v.Sound) (hd : j.root.Deck j.D) (i : j.Id) :
    v.Seeded i (v.basis i) := /-impl-/
  Classical.epsilon_spec (p := v.Seeded i) (hv.exists_seeded hd i)

/-! ## Radiation data -/

-- begin internal

open Corner (Hub)

lemma unit_label {h : Hub} {x : Pt} (hx : x ∈ h.unit) : Label x :=
  mem_shell.mpr hx.2

lemma safe {h : Hub} {x : ℋ Pt} (hx : Ev (x ∈ h.unit)) (G : Gauge) :
    G.Safe {x | Label x} x := by
  let o := X.cons h.t (0 : X 3)
  have hx' : Ev (x ∈ Labels o (max h.R 1)) :=
    hx.mono fun hm => labels_iff.mpr ⟨unit_label hm, by
      rw [show o 0 = h.t from X.cons_zero ..]
      exact le_max_of_le_left (le_of_lt hm.1), by
      rw [X.tail_cons, sub_zero]
      exact le_max_of_le_right ((norm_le_len _).trans (le_of_eq hm.2))⟩
  exact (Gauge.Safe.of_compact (labels_compact ..) hx').mono (fun _ hm => hm.1)

-- end internal

public theorem Voice.tip_OK {K : Scale} {b : ℝ} {u : ℋ (Harp j)}
    (hv : v.Voice) (hu : Harp.OK j K b u)
    (i : j.Id) (z : Tick) :
    Corner.Tip.OK (v.hub i b) K z (v.tip u i) := /-impl-/ by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      exact blend.sym ((safe hx _).sym (hv.smooth i)) (hu.sym i _ x (hx.mono unit_label))
    · refine (hu.smooth i k.k).mono fun hm x hx => (safe hx _).sym ?_
      exact fun y hy => blend.reg (hv.smooth i y hy) (hm y hy)
    · intro e he
      refine (hu.support i k.k e he).mono fun hs y hy hne =>
        ⟨unit_label hy, hs y (unit_label hy) fun hc => hne ?_⟩
      rw [tip, hc, blend.zero]
  · intro k _
    refine (hu.real i k.k).mono fun hr y hy => ?_
    rw [tip, tip, hr y (unit_label hy), blend.conj]
  · intro _ _ _
    refine (hu.mean i).mono fun hm y hy => ?_
    rw [tip, hm y (unit_label hy), blend.zero]

/-! ## Lifting the vertex value -/

variable (v)

public theorem strum_eq (u : Harp j) (i : j.Id) (k : ℤ) (p : Pt) :
    let x := (j.beam i).dec p
    let r := Conic.RC (j.beam i).a j.base.ice j.base.pull x (p 0)
    v.strum u i k p = (x 0 - p 0)⁻¹ • r.mulVec (v.tip u i k x) := /-impl-/
  blend.mv ..

variable {v}

public theorem Sound.strum_liftTip (hv : v.Sound)
    (u : Harp j) (i : j.Id) (k : ℤ) (b : ℝ) (B : Branch)
    (x : Pt) (hp : x ∈ (v.hub i b).punct)
    (hl : (v.hub i b).label B x ∈ Labels (j.beam i).o (8*j.w)) :
    radius x • v.strum u i k ((j.beam i).a.lab x) =
      (-B.sgn) • Corner.liftTip (v.hub i b) B (v.tip u i k) x := /-impl-/ by
  have hx : x ∈ diamond (j.tv i) v.T := le_of_lt (show |x 0 - j.tv i| + 4*radius x < v.T from hp.1)
  have hr : 0 < radius x := hp.2
  have hl' := labels_mono (show 8*j.w ≤ 32*j.w by linarith only [hv.pos]) hl
  have e₀ := (hv.phase_germ hx hr hl').eq_of_nhds
  have e₁ := (hv.dec_germ hx hr hl').eq_of_nhds
  rw [Function.comp_apply, Beam.phase, Heart.phase] at e₀
  rw [Function.comp_apply] at e₁
  have hsgn : B.sgn⁻¹ = B.sgn := by cases B <;> simp [Branch.sgn]
  rw [strum_eq, Axis.lab_time, e₀, e₁, Corner.liftTip, smul_smul, smul_smul,
    sub_right_comm, sub_self, zero_sub, inv_neg, mul_inv,
    show (B.polar x).1 = B.sgn * radius x from rfl,
    mul_inv, hsgn]
  congr 1
  rw [mul_neg, ← mul_assoc, mul_comm B.sgn, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, neg_mul]

/-! ## Propagation -/

-- begin internal

local notation "W" => (8*j.w)

lemma beam8 (hv : v.Sound) (i : j.Id) : (j.beam i).Good j.G j.arena W :=
  (hv.beam i).mono (by linarith only [hv.pos])

lemma at_vertex [c.Ready] (hv : v.Sound) (hd : j.root.Deck j.D)
    (i : j.Id) (x : Pt) (hx : x ∈ Labels (j.beam i).o W) :
    let p := (j.beam i).a.pos (x 0)
    Carve.Stereo (j.base.pull p) ((j.G p).skyQ (X.tail x)) (v.basis i x) :=
  (hv.seeded hd i).stereo x (labels_mono (by linarith only [hv.pos] : W ≤ 16*j.w) hx)

section
open VacuumCollapse.Extensions Conic.Extensions

variable {i : j.Id} {p : Pt}

local notation "β" => (j.beam i)
local notation "A" => (Beam.a β)
local notation "g" => (j.base.pull)
local notation "s" => (j.base.ice)
local notation "x" => (Beam.dec β p)
local notation "t" => (p 0)
local notation "F" => (Axis.fire A j.G x)

variable (hv : v.Sound) (hp : p ∈ j.arena ∩ (j.beam i).punct j.G (8*j.w))
include hv hp

lemma along (u) (hu : u ∈ uIcc (x 0) t) : F u ∈ j.arena := by
  have h := beam8 hv i
  exact h.along (h.mem hp.2) hp.2.1 (by rw [h.fire_dec hp.2]; exact hp.1) hu

variable [c.Ready] (hd : j.root.Deck j.D)
include hd

lemma good : Conic.Good A s g x t := by
  have h := beam8 hv i
  have hx := h.mem hp.2
  exact ⟨⟨hx.1, h.launch hx, h.clear _ hx _ hp.2.1, fun _ => ⟨_, h.decoder hp.2⟩⟩,
    fun u hu => hd.ice_a _ (along hv hp u hu).1⟩

lemma regular : CAt ⊤ (v.amp i) p := by
  have hv' := (hv.seeded hd i).smooth
  have h := beam8 hv i
  have ht : CAt ⊤ (fun q : Pt => q 0) p := contDiffAt_pi.mp contDiffAt_id 0
  have hdec := h.dec_reg hp.2
  have hr := ((h.phase_reg hp.2).sub ht).inv (sub_ne_zero.mpr (h.ne hp.2).symm)
  have hb := (hv' _ (h.mem hp.2).1).then_of hdec rfl
  have hm := (good hv hp hd).smooth.then_of (hdec.prodMk ht) rfl
  exact contDiffAt_pi.mpr fun k => without_expected_type
    hr.smul (hm.mulVec (contDiffAt_pi.mp hb k))

/-! ### The stereo pair off the vertex -/

lemma wave : Carve.Stereo (g p) (grad4 (β).phase p) (v.amp i p) := by
  have h := beam8 hv i
  have hg := good hv hp hd
  have he : F t = p := h.fire_dec hp.2
  have hne := sub_ne_zero.mpr (h.ne hp.2).symm
  let c := (x 0 - t)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hne
  have hs : Carve.Stereo (g ((A).pos (x 0))) ((A).q j.G x (x 0)) (v.basis i x) := by
    rw [hg.launch.q_self hg.label]
    exact at_vertex hv hd i _ (h.mem hp.2)
  have grad : grad4 (β).phase p = (A).q j.G x t :=
    (Beam.Good.grad_phase ((h.dec_reg hp.2).differentiableAt (by simp))).trans (h.jac_dec hp.2)
  rw [grad]
  constructor
  · intro k
    have hl := (hg.lorenz _).mpr (hs.lorenz k)
    rw [he] at hl
    rw [amp, (Raw.symC_linear ..).map_smul, hl, smul_zero]
  · obtain ⟨b, hb, hpair⟩ := hs.pair
    let ℓ : ScalF := fun y => -y 0
    have hℓ : ScaleOK A s g x t ℓ := fun u hu =>
      ⟨(contDiffAt_apply ℝ ℝ 0 _).neg, hd.ice_z (along hv hp u hu).1⟩
    let d := fun r => Conic.density A g x r ℓ
    have ht : 0 < d t := hg.density_pos ℓ
    have hx : 0 < d (x 0) := hg.vertex.density_pos ℓ
    refine ⟨c ^ 2 * (d (x 0) * b / d t), mul_pos (sq_pos_of_ne_zero hc)
      (div_pos (mul_pos hx hb) ht), ?_⟩
    intro k l
    have heq := hg.action hℓ (hs.lorenz k) (hs.lorenz l)
    rw [he, hpair, mul_comm] at heq
    rw [amp, (Raw.deWitt_linear ..).map_smul, Raw.deWitt_comm,
      (Raw.deWitt_linear ..).map_smul, smul_eq_mul, smul_eq_mul, Raw.deWitt_comm,
      (eq_div_iff ht.ne').mpr heq]
    split
    · exact (mul_assoc _ _ _).symm.trans (by rw [sq])
    · simp

end

-- end internal

public theorem Sound.voice [c.Ready] (hv : v.Sound) (hd : j.root.Deck j.D) :
    v.Voice := /-impl-/
  ⟨fun i => (hv.seeded hd i).smooth,
   at_vertex hv hd,
   fun _ _ hp => regular hv hp hd,
   fun _ _ hp => wave hv hp hd⟩

end Job.Venue

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
