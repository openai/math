module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Drive.Lock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Through laws in a charging step

After sampling, we have through derivatives of Hamiltonian coefficients
around a fixed point. For this, we differentiate the suffix geometric
dependencies using the sector test.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Drive

open Analysis.AsymptoticField Set Filter Topology
open MovingLoop
open scoped FastPack

variable [Scale] [Params] [FarApart]

section Chain

/-! q chain rule for fields real on each character. -/

private def loc (y z : TrigonometricField mike) (x : PlainPt) : Off :=
  (point x, cre (y x), cre (z x))

variable {x : PlainPt} {y z : TrigonometricField mike}

private theorem reg_c (y : TrigonometricField mike) (hx : x ∈ mike.dom) :
    RegularAt (fun x => cre (y x)) x :=
  (y.reg.regAt (mike.isOpen.mem_nhds hx)).cre

private theorem dirDerivWithin_c (hy : star y = y) (hx : x ∈ mike.dom) :
    cOfReal (dirDerivWithin univ (0, 1) (fun x => cre (y x)) x) =
      TrigonometricField.pd (0, 1) y x := by
  rw [← (reg_c _ hx).cdr.dirDerivWithin_ofReal, TrigonometricField.pd_apply _ _ hx]
  have e : (fun x => (cre (y x) : 𝓒)) = (y : PlainPt → 𝓒) :=
    funext (TrigonometricField.ofReal_cre_apply hy)
  rw [e]

section
omit [Params] [FarApart]

private theorem reg_point (x : PlainPt) : RegularAt point x :=
  RegularAt.id.fst.fst

private theorem dirDerivWithin_point (x : PlainPt) :
    dirDerivWithin univ (0, 1) point x = 0 := by
  change dirDerivWithin univ (0, 1) (fun x => x.1.1) x = 0
  rw [RegularAt.id.fst.cdr.dirDerivWithin_fst,
    RegularAt.id.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ]
  rfl

private theorem expand {a b : 𝓡} :
    ((0, a, b) : Off) = a • (0, 1, 0) + b • (0, 0, 1) := by ext <;> simp

end

private theorem chain {f : Off → 𝓡} {u : TrigonometricField mike}
    (hx : x ∈ mike.dom) (hy : star y = y) (hz : star z = z)
    (hf : RegularAt f (loc y z x))
    (hu : ∀ x ∈ mike.dom, u x = cOfReal (f (loc y z x))) :
    TrigonometricField.pd (0, 1) u x =
      cOfReal (dirDerivWithin univ (0, 1, 0) f (loc y z x)) * TrigonometricField.pd (0, 1) y x +
      cOfReal (dirDerivWithin univ (0, 0, 1) f (loc y z x)) * TrigonometricField.pd (0, 1) z x := by
  have h := (reg_c y hx).prod (reg_c z hx)
  have k : RegularAt (loc y z) x := (reg_point x).prod h
  have dl : dirDerivWithin univ (0, 1) (loc y z) x =
      (0, dirDerivWithin univ (0, 1) (fun x => cre (y x)) x,
        dirDerivWithin univ (0, 1) (fun x => cre (z x)) x) := by
    unfold loc
    rw [(reg_point x).cdr.dirDerivWithin_prod h.cdr, dirDerivWithin_point,
      (reg_c y hx).cdr.dirDerivWithin_prod (reg_c z hx).cdr]
  have eq : (u : PlainPt → 𝓒) =ᶠ[𝓝 x] (fun x => (f (loc y z x) : 𝓒)) :=
    (mike.isOpen.eventually_mem hx).mono hu
  rw [TrigonometricField.pd_apply _ _ hx, dirDerivWithin_congr_near eq,
    (hf.comp k).cdr.dirDerivWithin_ofReal,
    hf.cdr.dirDerivWithin_after k.cdr, dl, expand, dirDerivWithin_add_dir,
      dirDerivWithin_smul_dir, dirDerivWithin_smul_dir,
    smul_eq_mul, smul_eq_mul,
    map_add, map_mul, map_mul, dirDerivWithin_c hy hx, dirDerivWithin_c hz hx]
  exact congrArg₂ (· + ·) (mul_comm ..) (mul_comm ..)

open Pack

private theorem chain_term {χ} {a : 𝓒} {u : Sound} (h : sector χ u x = a) (v : Sound) :
    sector χ (u * dqS v) x = a * TrigonometricField.pd (0, 1) (sector χ v) x := by
  simp only [dqS, map_mul, Packet.sector_pd, TrigonometricField.mul_apply, h]

private theorem real_sector (χ) {w : Sound} (h : star w = w) : star (sector χ w) = sector χ w :=
  (sector_star χ w).symm.trans (congrArg _ h)

variable [MovingLoop]

private theorem packet_chain {y z : Sound} (hy : star y = y) (hz : star z = z)
    (W : (Off → 𝓡) → Sound)
    (mem : ∀ χ, ∀ x ∈ mike.dom, loc (sector χ y) (sector χ z) x ∈ offTube)
    (eq : ∀ f, Symbol f → ∀ χ, ∀ x ∈ mike.dom,
      sector χ (W f) x = cOfReal (f (loc (sector χ y) (sector χ z) x)))
    {f} (hf : Symbol f) :
    dqS (W f) =
      W (dirDerivWithin univ (0, 1, 0) f) * dqS y +
      W (dirDerivWithin univ (0, 0, 1) f) * dqS z := by
  refine Packet.ext_sector fun χ =>
    (Packet.sector_pd ..).trans (Eq.trans ?_ (map_add ..).symm)
  exact TrigonometricField.ext fun x hx => (chain hx (real_sector χ hy) (real_sector χ hz)
    (hf.reg.regAt (offTube_open.mem_nhds (mem χ x hx))) (eq _ hf χ)).trans
    (congrArg₂ (· + ·)
      (chain_term (eq _ (symbol_dy hf) χ x hx) y).symm
      (chain_term (eq _ (symbol_dz hf) χ x hx) z).symm)

end Chain

/-! ## Through derivative calculus after sampling -/

private theorem dq_mul (u v) : dqS (u * v) = dqS u * v + u * dqS v := Packet.pd_mul ..

local notation "H" => (1 / 2 : 𝓡)

private theorem dq_half (a u : Sound) :
    dqS (H • (a * u ^ 2)) = a * u * dqS u + H • (dqS a * u ^ 2) := by
  rw [ContinuousLinearMap.map_smul_of_tower, pow_two, dq_mul, dq_mul,
    mul_comm (dqS u), mul_add, ← mul_assoc a, smul_add, smul_add,
    ← add_smul, show H + H = 1 by norm_num, one_smul, add_comm]

variable [MovingLoop] [Wind] [Choir] [Play] [Meter]

abbrev earshot (i : Input) (b s) := (notes i b s).hear b s

abbrev pitch (s : Strip) := eta * s.sgn

def Dotted (i : Input) (b : Block) (s : Strip) (f f' : Echo) : Prop :=
  dqS (earshot i b s f) = pitch s • earshot i b s f'

variable {slow red : Bool} {i : Input} {b : Block} {s : Strip}
variable {f g f' g' : Echo}

local notation "L" => earshot i b s

namespace Dotted

theorem add (hf : Dotted i b s f f') (hg : Dotted i b s g g') :
    Dotted i b s (f + g) (f' + g') := by
  unfold Dotted at *
  rw [map_add, map_add, hf, hg, map_add, smul_add]

theorem sub (hf : Dotted i b s f f') (hg : Dotted i b s g g') :
    Dotted i b s (f - g) (f' - g') := by
  unfold Dotted at *
  rw [map_sub, map_sub, hf, hg, map_sub, smul_sub]

end Dotted

variable [Room] [Protocol] [Riff] [MeterLaw] [PlayPrice]

namespace Legal
variable (h : Legal slow red i)
include h

theorem ear_mul (f g) : L (f * g) = L f * L g :=
  (dial b s).sample_mul (h.price ..).phase_le f g

theorem ear_sing (u) : L (sing u) = audible (castSkin u) :=
  (dial b s).sample_call (h.price ..).phase_le _

theorem dq_sing (u) : dqS (L (sing u)) = 0 := by
  rw [h.ear_sing, dqS_audible, dqP_castSkin, map_zero]

theorem real_ear (hf : Voice slow (dial b s) f) : star (L f) = L f :=
  ((dial b s).sample_star (h.price ..).phase_le f).symm.trans (congrArg _ hf.real)

theorem ear_bar {u} (hu : Song u) : L (bar u i b s) = strideS (L (u i b s)) :=
  ((h.price ..).strideS_hear (hu.voice h ..).toClearEcho).symm

theorem dot_bar {u v} (hu : Song u) (hv : Song v)
    (hd : Dotted i b s (u i b s) (v i b s)) :
    Dotted i b s (bar u i b s) (bar v i b s) := by
  unfold Dotted at *
  rw [h.ear_bar hu, h.ear_bar hv, dqS_strideS, hd,
    ContinuousLinearMap.map_smul_of_tower]

end Legal

namespace Dotted

theorem sing_add (hf : Dotted i b s f f') (h : Legal slow red i) (u) :
    Dotted i b s (sing u + f) f' := by
  unfold Dotted at *
  rw [map_add, map_add, h.dq_sing, zero_add, hf]

theorem mul (hf : Dotted i b s f f') (hg : Dotted i b s g g') (h : Legal slow red i) :
    Dotted i b s (f * g) (f' * g + f * g') := by
  unfold Dotted at *
  rw [h.ear_mul, dq_mul, hf, hg, map_add, h.ear_mul, h.ear_mul,
    smul_mul_assoc, mul_smul_comm, smul_add]

theorem sing_mul (hf : Dotted i b s f f') (h : Legal slow red i) (u) :
    Dotted i b s (sing u * f) (sing u * f') := by
  unfold Dotted at *
  rw [h.ear_mul, dq_mul, h.dq_sing, zero_mul, zero_add, hf, mul_smul_comm, h.ear_mul]

theorem sing_sq (hf : Dotted i b s f f') (h : Legal slow red i) (u) :
    Dotted i b s (sing u ^ 2 * f) (sing u ^ 2 * f') := by
  rw [pow_two, mul_assoc, mul_assoc]
  exact (hf.sing_mul h u).sing_mul h u

end Dotted

namespace Legal

variable (h : Legal slow red i)
include h

/-! ### Chain rule for geometry -/

section Hat

open Pack

private abbrev ptEcho (i : Input) (b s) (x : PlainPt) :=
  (x, (dial b s).angle (key i b s) x)

private theorem sector_ear (χ) (f) {x} (hx : x ∈ mike.dom) :
    sector χ (L f) x = sector χ f (ptEcho i b s x) := by
  rw [Packet.sector_apply, Packet.sector_apply]
  exact congrArg _ ((dial b s).sample_apply (h.price ..).phase_le f hx)

private theorem loc_ear (χ) {x} (hx : x ∈ mike.dom)
    {y z} (hs : StageSpot slow (dial b s) y z) :
    loc (sector χ (L (fitE y))) (sector χ (L (fitE z))) x =
      aimSector χ y z (ptEcho i b s x) := by
  have hp : ptEcho i b s x ∈ drum.dom := ⟨hx, trivial⟩
  have e (f) (hf : Voice slow (dial b s) f) :
      cre (sector χ (L (fitE f)) x) =
        cre (sector χ f (ptEcho i b s x)) / r (point x) ^ 2 :=
    (congrArg cre ((h.sector_ear _ _ hx).trans (sector_fit hf χ hp))).trans (cre_ofReal _)
  exact Prod.ext rfl (Prod.ext (e _ hs.y_ok) (e _ hs.z_ok))

private theorem meter_chain {y z} (hs : StageSpot slow (dial b s) y z)
    {a} (ha : Symbol a) :
    dqS (L (meter a y z)) =
      L (meter (dirDerivWithin univ (0, 1, 0) a) y z) * dqS (L (fitE y)) +
      L (meter (dirDerivWithin univ (0, 0, 1) a) y z) * dqS (L (fitE z)) := by
  have v := Song.invR.sq.voice h b s
  exact packet_chain (y := L (fitE y)) (z := L (fitE z))
    (h.real_ear (hs.y_ok.mul v)) (h.real_ear (hs.z_ok.mul v))
    (fun f => L (meter f y z))
    (fun χ x hx => by rw [h.loc_ear _ hx hs]; exact hs.aimSector_mem χ _ ⟨hx, trivial⟩)
    (fun f hf χ x hx => by
      rw [h.loc_ear _ hx hs, h.sector_ear _ _ hx]
      exact hs.sector_meter hf χ _ ⟨hx, trivial⟩) ha

private theorem fit_term (hf : Dotted i b s f f') (g) :
    L g * dqS (L (fitE f)) = pitch s • L (sing invR ^ 2 * (g * f')) := by
  rw [fitE, mul_comm f, mul_left_comm _ g]
  have e := hf.sing_sq h invR
  rw [Dotted] at e
  rw [e, mul_smul_comm, ← h.ear_mul]

end Hat

/-! ### Stress and kinetic terms -/

theorem dq_stress :
    dqS (L (stress i b s)) = i.load.1 • audible (dqP (thread b s)) := by
  rw [stress, ContinuousLinearMap.map_smul_of_tower, earshot, Note.hear,
    Dial.sample_call _ (h.price ..).phase_le,
    ContinuousLinearMap.map_smul_of_tower, dqS_audible]

private theorem kinetic (ha : Dotted i b s f f') (u) :
    dqS (L (H • (f * u ^ 2))) =
      L (f * u) * dqS (L u) + pitch s • L (H • (f' * u ^ 2)) := by
  have sq : L (u ^ 2) = L u ^ 2 := by rw [pow_two, h.ear_mul, pow_two]
  unfold Dotted at ha
  rw [ContinuousLinearMap.map_smul_of_tower, h.ear_mul, sq, dq_half, ha, h.ear_mul,
    ContinuousLinearMap.map_smul_of_tower, h.ear_mul, sq, smul_mul_assoc, smul_comm H]

private theorem bias_term (hg : Dotted i b s g g') (u) :
    dqS (L (g * u)) = L g * dqS (L u) + pitch s • L (g' * u) := by
  unfold Dotted at hg
  rw [h.ear_mul, dq_mul, hg, smul_mul_assoc, h.ear_mul, add_comm]

private theorem sum_term (hf : Dotted i b s f f') (hg : Dotted i b s g g') (u) :
    dqS (L (H • (f * u ^ 2) + g * u)) =
      L (f * u + g) * dqS (L u) + pitch s • L (H • (f' * u ^ 2) + g' * u) := by
  rw [map_add, map_add, h.kinetic hf, h.bias_term hg, add_add_add_comm,
    map_add, add_mul, map_add, smul_add]

/-! ### Rough estimates to see that dq is tiny -/

theorem ear_cost (f) : ‖L f‖ ≤ ‖f‖ :=
  (dial b s).norm_sample (h.price ..).phase_le f

theorem ear_pitch {k u} (hu : Due k u) :
    ‖pitch s • L (u i b s)‖ ≤ scalePowerNorm (-70) := by
  have hs : ‖(s.sgn : 𝓡)‖ = 1 := by unfold Strip.sgn; split <;> simp
  rw [norm_smul, pitch, norm_mul, hs, mul_one]
  trop [(h.ear_cost (b := b) (s := s) _).trans (hu.rough h b s)]

omit h [Wind] [Room] [Meter] [MeterLaw] in
private theorem thread_cost (b s) : ‖audible (dqP (thread b s))‖ ≤ scalePowerNorm 1 := by
  have hv : ns (-1) • ((0, 1) : PlainPt) ∈ plain.cap := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact ⟨mem_of_mem_nhds (skin.prod yBand.tile).cap_mem,
      show ‖ns (-1)‖ ≤ Real.exp (-1e26) by trop []⟩
  have e := (TrigonometricField.pd_bound hv (thread b s)).trans (PlayPrice.thread_le ..)
  rw [TrigonometricField.pd_smul_dir, norm_smul] at e
  rw [norm_audible, dqP]
  trop [e]

private theorem small_dot {u k} (hu : Due k u) (hd : Dotted i b s f (u i b s)) :
    ‖dqS (L f)‖ ≤ scalePowerNorm (-70) := by
  rw [Dotted] at hd
  rw [hd]
  exact h.ear_pitch hu

end Legal

/-! ## Derivative identities -/

variable [RiffLaw]

namespace Legal

variable (h : Legal slow red i)
include h

theorem dot_take {u} (hu : Song u) : Dotted i b s (takeUp u i b s) (u i b s) :=
  (hu.rollable h).dq_roll b s

theorem dot_y : Dotted i b s (graphY i b s) (density i b s) :=
  (h.dot_take Song.D).sing_add h _

theorem dot_z : Dotted i b s (slope i b s) (bar density i b s) :=
  h.dot_bar song_y Song.D h.dot_y

theorem dot_G : Dotted i b s (fluxG i b s) (fluxG' i b s) :=
  (h.dot_take song_fluxG').sing_add h _

theorem dot_psi : Dotted i b s (psi i b s) (psi' i b s) :=
  h.dot_take song_psi'

theorem dot_corr : Dotted i b s (corr i b s) (corr' i b s) :=
  (h.dot_bar song_psi song_psi' h.dot_psi).sing_add h _

theorem dot_hat {a} (ha : Symbol a) : Dotted i b s (hat a i b s) (hat' a i b s) := by
  rw [Dotted, hat, h.meter_chain (h.spot b s) ha, h.fit_term h.dot_y, h.fit_term h.dot_z,
    hat', mul_add, map_add, smul_add]
  rfl

theorem dot_newA : Dotted i b s (newA i b s) (newA' i b s) :=
  (h.dot_hat symbol_aHat).sing_sq h _

theorem dot_newB : Dotted i b s (newB i b s) (newB' i b s) := by
  have da : Dotted i b s (1 + newA i b s) (newA' i b s) := by
    rw [← sing_one]
    exact h.dot_newA.sing_add h _
  have db : Dotted i b s (bias i b s) (bias' i b s) :=
    h.dot_corr.sub ((h.dot_hat symbol_mHat).mul h.dot_G h)
  exact ((h.dot_hat symbol_vHat).sing_sq h _).add (da.mul db h)

theorem dot_radius : Dotted i b s (radiusNow i b s) (radiusNow' i b s) :=
  (h.dot_hat symbol_rHat).sing_mul h _

/-- The stress term does not carry the pitch factor. -/
theorem dq_newI :
    dqS (L (newI i b s)) = pitch s • L (raw i b s) +
      i.load.1 • (L (radiusNow i b s) * audible (dqP (thread b s))) := by
  have ds := h.dot_take (b := b) (s := s) song_source
  have dr := h.dot_radius (b := b) (s := s)
  unfold Dotted at ds dr
  rw [newI, map_add, map_add, ds, source, map_sub, h.ear_mul, h.ear_mul, dq_mul, dr,
    h.dq_stress, mul_smul_comm, smul_mul_assoc, smul_sub, ← add_assoc, sub_add_cancel]

theorem small_newI : ‖dqS (L (newI i b s))‖ ≤ scalePowerNorm (-70) := by
  have hr : ‖L (radiusNow i b s)‖ ≤ 1 :=
    (h.ear_cost _).trans ((dial b s).norm_le
      (fun _ hx => (h.cost_radius b s hx).at_small sticker_small))
  rw [h.dq_newI]
  refine um_add (h.ear_pitch due_raw) ?_
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _)).trans ?_
  trop [PlayPrice.stress h.valid, hr, thread_cost b s]

/-! ### Conclusions -/

theorem dq_flux :
    dqS (L ((update i b s).flux (notes i b s).u)) =
      L ((update i b s).vel (notes i b s).u) * dqS (L (notes i b s).u) +
      i.load.1 • (L (radiusNow i b s) * audible (dqP (thread b s))) := by
  have ha : Dotted i b s (1 + newA i b s) (newA' i b s) := by
    rw [← sing_one]
    exact h.dot_newA.sing_add h _
  dsimp only [Co.flux, Co.vel, update, Co.a, Co.b, Co.i]
  rw [map_add, map_add, h.sum_term ha h.dot_newB, h.dq_newI, raw,
    map_neg, smul_neg, ← add_assoc, add_neg_cancel_right]

theorem g_eq :
    dqS (L (fluxG i b s)) =
      -strideS (dqS (L (graphY i b s)) * L (current i b s)) := by
  have hg := h.dot_G (b := b) (s := s)
  have hy := h.dot_y (b := b) (s := s)
  unfold Dotted at hg hy
  rw [hg, hy, fluxG', map_neg, h.ear_bar song_advect, advect, h.ear_mul, smul_mul_assoc,
    ContinuousLinearMap.map_smul_of_tower, smul_neg]

theorem psi_eq :
    dqS (L (psi i b s)) =
      dqS (L (graphY i b s)) * L (transverse i b s) := by
  have hp := h.dot_psi (b := b) (s := s)
  have hy := h.dot_y (b := b) (s := s)
  unfold Dotted at hp hy
  rw [hp, hy, psi', h.ear_mul, smul_mul_assoc]

theorem c_eq :
    L (corr i b s) = audible (castSkin i.trace.1) + strideS (L (psi i b s)) := by
  rw [corr, map_add, h.ear_sing, h.ear_bar song_psi]

theorem small_update : Co.All (fun f => ‖dqS (L f)‖ ≤ scalePowerNorm (-70)) (update i b s) :=
  ⟨h.small_dot due_newA' h.dot_newA, h.small_dot due_newB' h.dot_newB, h.small_newI⟩

end Legal

theorem Fixed.through (h : Fixed slow red i) : Reel.Through i.load i.trace b s (reels i b s) where
  dq_y := h.dot_y
  z := h.ear_bar song_y
  dq_g := h.g_eq
  dq_psi := h.psi_eq
  c := h.c_eq
  dq_flux := by
    have e := h.dq_flux (b := b) (s := s)
    rw [← h.staff] at e
    exact e
  tiny := by
    have e := h.small_update (b := b) (s := s)
    rw [← h.staff] at e
    exact e

end HarmonicTransfer.LayerCharging.Drive

end

end OAI.MathematicalPhysics.NavierStokes
