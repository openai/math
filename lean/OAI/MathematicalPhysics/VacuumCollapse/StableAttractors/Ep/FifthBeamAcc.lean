module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthCarrierRemAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierDenEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin

-- internal

/-!
# Estimates for the complex acceleration

Crude bounds for the rational operation, on small fields through
the carrier cap. Domain a view in the LF region; use bare weights.

Write the operation as follows:

* Take jets (affine) to get the input.
* Scale derivative slots at the cap upper bound K. All scaled slots
  are bounded subpower, and estimates of differences see the same
  scaling; the denominator (metric slots only) is close to the base unit.
* Apply the rational formula in this bounded regime.
* Undo scaling on the output by homogeneity.

For the plot assertion, the derivative step uses regularity and the
reciprocal uses that the denominator has a common reference unit.

For reality we compare to taking the real part first via the difference
estimate, then use an exact algebraic identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open scoped Price

open Fifth ER
open scoped Accelerate FastAdditive

/-! ## Simple jets -/

@[expose] public section

/-- Bundle LF slots into a (real, seen as complex) jet.
LF includes settings variables; set lambda to zero. -/
def jetLF (f : LF) : X 4 → Inp ℂ :=
  let s : Frozen := ⟨(fun x => (f x).2.1), 0, fun x => (f x).2.2⟩
  fun x i => s.input (fun y => (f y).1) x i

/-- Base jet (from real nominal inputs). -/
def baseInp [Epoch] [Cur] : X 4 → Inp ℂ :=
  fun x i => frozenStar.input g0 x i

namespace Cell

/-- Jet on two arguments (LF fields with settings; extra displacement). -/
def jetF (f : LF) (h : CTenF) : X 4 → Inp ℂ :=
  jetLF f + jetC h

def scaledJet (s : ℂ) (j : X 4 → Inp ℂ) : X 4 → Inp ℂ :=
  fun x => (j x).scale s

/-- Deflation factor for cap exponent b. -/
def defl [Cur] (b : ℝ) : ℂ :=
  (K.val ^ (-b) : ℝ)

end Cell

end

open Cell

-- begin internal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The jet operations here have each slot given by a single pd-word,
of length at most the slot weight, wrapped by fixed linear operations. -/
inductive SimpleSlot (J : (X 4 → F) → X 4 → Inp ℂ) (i : IdI) : Prop where
  | intro (w : List (Fin 4)) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : F →L[ℝ] G) (B : G →L[ℝ] ℂ) (hw : w.length ≤ i.weight)
      (he : ∀ f x, J f x i = B (pds w (fun y => A (f y)) x))

def SimpleJet (J : (X 4 → F) → X 4 → Inp ℂ) : Prop :=
  ∀ i, SimpleSlot J i

lemma c_simple : SimpleJet jetC
  | .g i => ⟨[], .id ℝ _, .proj i, le_rfl, fun _ _ => rfl⟩
  | .p k i => ⟨[k], .id ℝ _, .proj i, le_rfl, fun _ _ => rfl⟩
  | .q k l i => ⟨[k, l], .id ℝ _, .proj i, le_rfl, fun _ _ => rfl⟩
  | .data _ => ⟨[], .id ℝ _, 0, Nat.zero_le _, fun _ _ => rfl⟩

def pickReal {ι : Type} (i : ι) : (ι → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (.proj i)

lemma lf_simple : SimpleJet jetLF
  | .g i => ⟨[], .fst .., pickReal i, le_rfl, fun _ _ => rfl⟩
  | .p k i => ⟨[k], .fst .., pickReal i, le_rfl, fun _ _ => rfl⟩
  | .q k l i => ⟨[k, l], .fst .., pickReal i, le_rfl, fun _ _ => rfl⟩
  | .data (.a i) =>
    ⟨[], .comp (.fst ..) (.snd ..), pickReal i, Nat.zero_le _, fun _ _ => rfl⟩
  | .data (.da k i) =>
    ⟨[k], .comp (.fst ..) (.snd ..), pickReal i,
      Nat.succ_le_succ (Nat.zero_le _), fun _ _ => rfl⟩
  | .data (.f i) =>
    ⟨[], .comp (.snd ..) (.snd ..), pickReal i, Nat.zero_le _, fun _ _ => rfl⟩
  | .data .lam => ⟨[], .id ℝ _, 0, Nat.zero_le _, fun _ _ => rfl⟩

lemma wt_le : ∀ i : IdI, i.weight ≤ 2 := by
  rintro (_ | _ | _ | (_ | _ | _ | _)) <;>
    simp [IdI.weight, IdD.weight]

namespace SimpleJet
variable {J : (X 4 → F) → X 4 → Inp ℂ}

lemma add (h : SimpleJet J) {f g : X 4 → F} {x : X 4} (hf : CAt 2 f x) (hg : CAt 2 g x) :
    J (f + g) x = J f x + J g x := by
  funext i
  obtain ⟨w, A, B, hw, he⟩ := h i
  have hw' : (w.length : ℕ∞) ≤ 2 := by exact_mod_cast hw.trans (wt_le _)
  have e : (fun y => A ((f + g) y)) = (fun y => A (f y) + A (g y)) :=
    funext fun _ => map_add A _ _
  rw [Pi.add_apply, he, he, he, e, pds_add w ((hf.clm A).lower hw') ((hg.clm A).lower hw'),
    map_add]

lemma zero (h : SimpleJet J) : J 0 = 0 := by
  funext x
  have hz : CAt 2 (0 : X 4 → F) x := contDiffAt_const
  simpa using h.add hz hz

variable {K : Scale} {d : View K (X 4)} {e b : ℝ} {f : ℋ (X 4 → F)}

lemma scaled (h : SimpleJet J) (hf : d.Band 0 e b f) (he : 0 ≤ e)
    {s : ℋ ℂ} (hs : K.Bd (-e) s) :
    d.Band 0 e b (fun x => (J f x).scale s) := by
  refine .pi (fun i => ?_)
  obtain ⟨w, A, B, hw, he'⟩ := h i
  simp only [Inp.scale, he']
  refine ((((hf.map A).pds w).map B).const_mul (hs.pow i.weight)).grow ?_
  rw [max_eq_left he]
  price only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) he]

lemma scaled_sub (h : SimpleJet J) {g : ℋ (X 4 → F)}
    (hg : ∀ x : ℋ (X 4), d.has x → UCAt ⊤ g x)
    (hd : d.Band 0 e b (f - g)) (he : 0 ≤ e) {s : ℋ ℂ} (hs : K.Bd (-e) s) :
    d.Band 0 e b (scaledJet s (J f) - scaledJet s (J g)) := by
  refine (h.scaled hd he hs).germ fun x hx => ?_
  evt [hd.uc x hx 2 le_top, hg x hx 2 le_top] with hd hg
  filter_upwards [hd.ev_nat, hg.ev_nat] with y hd hg
  have e := h.add hd hg
  rw [sub_add_cancel] at e
  funext i
  simp only [scaledJet, Pi.sub_apply, Inp.scale, e, Pi.add_apply, mul_add,
    add_sub_cancel_right]

end SimpleJet

-- end internal

public theorem jetLF_zero : jetLF 0 = 0 := /-impl-/
  lf_simple.zero

public theorem jetC_zero : jetC 0 = 0 := /-impl-/
  c_simple.zero

public theorem jetLF_add {f g : LF} {x : X 4} (hf : CAt 2 f x) (hg : CAt 2 g x) :
    jetLF (f + g) x = jetLF f x + jetLF g x := /-impl-/
  lf_simple.add hf hg

public theorem jetC_add {f g : CTenF} {x : X 4} (hf : CAt 2 f x) (hg : CAt 2 g x) :
    jetC (f + g) x = jetC f x + jetC g x := /-impl-/
  c_simple.add hf hg

section Scale

variable {K : Scale} {d : View K (X 4)} {e b : ℝ} {s : ℋ ℂ}

public theorem jetLF_band {f : ℋ LF} (hf : d.Band 0 e b f) (he : 0 ≤ e)
    (hs : K.Bd (-e) s) :
    d.Band 0 e b (fun x => (jetLF f x).scale s) := /-impl-/
  lf_simple.scaled hf he hs

public theorem jetC_band {h : ℋ CTenF} (hh : d.Band 0 e b h) (he : 0 ≤ e)
    (hs : K.Bd (-e) s) :
    d.Band 0 e b (fun x => (jetC h x).scale s) := /-impl-/
  c_simple.scaled hh he hs

public theorem Cell.scaledJet_add (s : ℂ) (j k : X 4 → Inp ℂ) :
    scaledJet s (j + k) = scaledJet s j + scaledJet s k := /-impl-/
  funext fun _ => funext fun _ => mul_add ..

public theorem Cell.jetF_band {f : ℋ LF} {h : ℋ CTenF}
    (hf : d.Band 0 e b f) (hh : d.Band 0 e b h) (he : 0 ≤ e) (hs : K.Bd (-e) s) :
    d.Band 0 e b (scaledJet s (jetF f h)) := /-impl-/ by
  simp only [jetF, scaledJet_add]
  exact (jetLF_band hf he hs).add (jetC_band hh he hs)

public theorem Cell.jetC_sub_band {h h' : ℋ CTenF}
    (hh : ∀ x : ℋ (X 4), d.has x → UCAt ⊤ h' x)
    (hd : d.Band 0 e b (h - h')) (he : 0 ≤ e) (hs : K.Bd (-e) s) :
    d.Band 0 e b (scaledJet s (jetC h) - scaledJet s (jetC h')) := /-impl-/
  c_simple.scaled_sub hh hd he hs

end Scale

namespace Cell

/-! Small helpers here and downstream (for congruence / scaling). -/

public theorem null_refl {d : View K (X 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℋ (X 4 → E)} : d.Null (A - A) := /-impl-/
  .congr .zero (Ev.all (sub_self _).symm)

public theorem mag_complex {b : ℝ} {u : ℋ ℝ} (h : K.Mag b u) :
    K.Mag b (u : ℋ ℂ) := /-impl-/
  .of_norm (h.norm.congr (Ev.all (Complex.norm_real _).symm))

public theorem defl_mag (t : ℝ) : K.Mag (-t) (defl t) := /-impl-/
  mag_complex (K.pow_mag _)

public theorem defl_below {e t : ℝ} (ht : e ≤ t) : K.Bd (-e) (defl t) := /-impl-/
  (defl_mag t).bd.mono (neg_le_neg ht)

public theorem defl_sq (t : ℝ) : K.Mag (-(2*t)) (defl t ^ 2) := /-impl-/ by
  simpa only [neg_mul, Nat.cast_ofNat, mul_comm t] using (defl_mag t).pow 2

public theorem defl_up (t : ℝ) : K.Bd (2*t) (defl t ^ 2)⁻¹ := /-impl-/
  ((defl_sq t).lo.inv).mono (by rw [neg_neg])

end Cell

/-! ## Base estimates -/

-- begin internal

def nom [Epoch] [Cur] : LF :=
  fun x => (g0 x, frozenStar.a x, frozenStar.f x)

lemma nom_beam [Epoch] [Cur] (f : LF) (h : CTenF) :
    beamInput f h = jetLF (nom + f) + jetC h :=
  rfl

lemma ofReal_den (j : Inp ℝ) :
    Inp.den (fun i => (j i : ℂ)) = j.den :=
  (Rem.map_den Complex.ofRealHom j).symm

-- end internal

variable [Epoch] [BeamOK]

-- begin internal

omit [BeamOK] in
lemma z_nn : 0 ≤ z := (Epoch.tiny_pos _).le

lemma z_eps : z ≤ eps0 := by have : Ladder := inferInstance; price only

lemma ground : lfView.Band 0 z 0 nom := by
  have : LowBook := BeamOK.book
  have sub : lfView.Sub (View.of K (Cyl.tube 1)) :=
    fun _ hx => ⟨Ev.mono hx (fun h => h.1), .refl⟩
  exact (LowBook.cap.restrict View.of_sub_all).prod
    (((BeamOK.fir.a.restrict sub).widen z_nn).prod
      (BeamOK.fir.f.restrict View.of_sub_all).band)

lemma base_eq : Ev (baseInp = jetLF nom) := by
  evt [BeamOK.fir.now] with h0
  have hz : frozenStar.lam = 0 := h0.freeze_lam gStar
  have h : frozenStar = ⟨frozenStar.a, 0, frozenStar.f⟩ := by rw [← hz]
  unfold baseInp
  rw [h]
  rfl

-- end internal

public theorem baseInp_band {s : ℋ ℂ} (hs : K.Bd (-z) s) :
    lfView.Band 0 z 0 (fun x => (baseInp x).scale s) := /-impl-/ by
  refine (jetLF_band ground z_nn hs).congr ?_
  evt [base_eq] with h
  rw [h]

/-- Base unit for denominator control; valid globally, since only the
metric matters and it is uniformly temporal. -/
public theorem baseInp_den (x : ℋ (X 4)) :
    K.Mag 0 (baseInp x).den := /-impl-/ by
  have : LowBook := BeamOK.book
  have h := Scale.den_mag_base (K := K) LowBook.temporal LowBook.size frozenStar x
  exact (mag_complex h).congr (Ev.all (ofReal_den _).symm)

/-! ## Complex acceleration

Here d the domain, e the frequency cap; f the LF change (including
settings), h the complex metric perturbation. -/

/-- Data domain for complex accelerations. Pass bare view. -/
public structure CanF (d : View K (X 4)) (e : ℝ) (f : ℋ LF) (h : ℋ CTenF) : Prop where
  min : eps0 ≤ e
  max : e ≤ 1
  sub : d.Sub lfView
  bare : d.bare = d
  lf : d.Band 0 e (-1) f
  inc : d.Band 0 e (-1) h

namespace CanF

variable {d : View K (X 4)} {e : ℝ} {f f' : ℋ LF} {h h' : ℋ CTenF}

omit [BeamOK] in
public theorem restrict {d' : View K (X 4)} (H : CanF d e f h) (hs : d'.bare.Sub d) :
    CanF d'.bare e f h := /-impl-/
  ⟨H.min, H.max, hs.trans H.sub, rfl, H.lf.restrict hs, H.inc.restrict hs⟩

-- begin internal

lemma nominal (H : CanF d e f h) :
    d.Band 0 e 0 nom := (ground.restrict H.sub).widen (z_eps.trans H.min)

lemma nn (H : CanF d e f h) : 0 ≤ e := z_nn.trans (z_eps.trans H.min)

lemma stock (H : CanF d e f h) : d.Band 0 e 0 (nom + f) :=
  H.nominal.add (H.lf.grow (by norm_num))

-- end internal

/-- Local affine formula for the input jet. -/
public theorem input (H : CanF d e f h) {x : ℋ (X 4)} (hx : d.has x) :
    Ev (beamInput f h =ᶠ[nhds x] (baseInp + jetLF f + jetC h)) := /-impl-/ by
  evt [base_eq, H.nominal.uc x hx 2 le_top, H.lf.uc x hx 2 le_top] with hb hn hf
  rw [nom_beam, hb]
  filter_upwards [hn.ev_nat, hf.ev_nat] with y hn hf
  exact congrArg (· + jetC h y) (jetLF_add hn hf)

-- begin internal

lemma base_g (H : CanF d e f h) :
    d.bare.Band 0 e 0 (fun y => (baseInp y).g) :=
  H.bare.symm ▸ View.Band.pi (fun i => (H.nominal.fst.eval i).complex)

omit [BeamOK] in
lemma delta_g (H : CanF d e f h) :
    d.bare.Band 0 e (-1) (fun y => (beamInput f h y).g - (baseInp y).g) := by
  rw [H.bare]
  refine .pi (fun i => ((H.lf.fst.eval i).complex.add (H.inc.eval i)).congr ?_)
  evt []
  funext y
  change _ = ↑(g0 y i + (f y).1 i) + h y i - (g0 y i : ℂ)
  rw [Complex.ofReal_add, add_assoc, add_sub_cancel_left]

lemma beam_g (H : CanF d e f h) :
    d.bare.Band 0 e 0 (fun y => (beamInput f h y).g) :=
  ((H.delta_g.grow (by norm_num)).add H.base_g).congr
    (Ev.all (funext fun _ => sub_add_cancel ..))

lemma den_delta (H : CanF d e f h) (x : ℋ (X 4)) (hx : d.has x) :
    K.Mag 0 (beamInput f h x).den ∧
      K.Bd (-1) ((beamInput f h x).den - (baseInp x).den) :=
  Scale.den_perturb (H.base_g.bd.bare_val x hx) (baseInp_den x)
    (by norm_num) (H.delta_g.bd.bare_val x hx)

-- end internal

/-- The denominator remains a unit on our data domain. -/
public theorem den (H : CanF d e f h) (x : ℋ (X 4)) (hx : d.has x) :
    K.Mag 0 (beamInput f h x).den := /-impl-/
  (H.den_delta x hx).1

-- begin internal

def scaled [Cur] (f : LF) (h : CTenF) : X 4 → Inp ℂ :=
  scaledJet (defl 1) (beamInput f h)

lemma scaled_band (H : CanF d e f h) :
    d.bare.Band 0 e 0 (scaled f h) := by
  rw [H.bare]
  exact jetF_band H.stock (H.inc.grow (by norm_num)) H.nn (defl_below H.max)

lemma scaled_lo (H : CanF d e f h) (x : ℋ (X 4)) (hx : d.has x) :
    K.Lo 0 (scaled f h x).den := by
  simp only [scaled, scaledJet, Inp.den_scale]
  exact (H.den x hx).lo

lemma scaled_sub_band (H : CanF d e f h) (H' : CanF d e f' h') {b : ℝ}
    (hf : d.Band 0 e b (f - f')) (hi : d.Band 0 e b (h - h')) :
    d.Band 0 e b (scaled f h - scaled f' h') := by
  have hs := defl_below H.max
  simp only [scaled, nom_beam, scaledJet_add, add_sub_add_comm]
  refine (lf_simple.scaled_sub H'.stock.uc ?_ H.nn hs).add (jetC_sub_band H'.inc.uc hi H.nn hs)
  simpa only [add_sub_add_left_eq_sub]

omit [Epoch] [BeamOK] in
lemma unscale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ ℂ Y] (n : ℕ) {u : ℋ (X 4 → Y)} {b b' : ℝ} (hb : n+b ≤ b')
    (hu : d.Band 0 e b (fun y => defl 1 ^ n • u y)) :
    d.Band 0 e b' u := by
  have hs : K.Bd n (defl 1 ^ n)⁻¹ := by
    simpa only [neg_one_mul, neg_neg] using ((defl_mag 1).lo.pow n).inv
  refine ((hu.const_smul hs).grow hb).congr ?_
  evt [(defl_mag 1).lo.ne_zero] with hn
  funext y
  exact inv_smul_smul₀ (pow_ne_zero _ hn) _

-- end internal

public theorem input_band (H : CanF d e f h) : d.Band 0 e 2 (beamInput f h) := /-impl-/ by
  have ht := H.scaled_band
  rw [H.bare] at ht
  exact .pi fun i => unscale i.weight (b := 0) (by rw [add_zero]; exact_mod_cast wt_le i)
    (ht.eval i)

/-- Crude acceleration estimate (slack in the exponent). -/
public theorem band (H : CanF d e f h) : d.Band 0 e 4 (beamF f h) := /-impl-/ by
  have ht := View.acc_band H.scaled_band H.scaled_lo
  rw [H.bare] at ht
  refine unscale 2 (b := 0) (by norm_num) ?_
  simpa only [scaled, scaledJet, Inp.acc_scale, beamF] using ht

/-- Dependence estimate; again the fixed expense here has slack. -/
public theorem lipschitz (H : CanF d e f h) (H' : CanF d e f' h') {b : ℝ}
    (hf : d.Band 0 e b (f - f')) (hi : d.Band 0 e b (h - h')) :
    d.Band 0 e (b + 5) (beamF f h - beamF f' h') := /-impl-/ by
  have ht := View.acc_sub_band H.scaled_band H'.scaled_band
    (H.scaled_sub_band H' hf hi) H.scaled_lo H'.scaled_lo
  refine unscale 2 (b := b) (by price only) ?_
  simpa only [scaled, scaledJet, Inp.acc_scale, beamF, Pi.sub_apply, smul_sub] using ht

/-- Invariance modulo null fields. -/
public theorem transfer (H : CanF d e f h)
    (hf : d.Null (f - f')) (hi : d.Null (h - h')) :
    CanF d e f' h' ∧ d.Null (beamF f h - beamF f' h') := /-impl-/ by
  have H' : CanF d e f' h' := { H with lf := H.lf.of_null hf, inc := H.inc.of_null hi }
  exact ⟨H', (View.null_iff_band 0 e).mpr fun b =>
    (H.lipschitz H' (b := b-5) hf.band hi.band).grow (by rw [sub_add_cancel])⟩

/-! ## Reality -/

-- begin internal

omit [Epoch] [BeamOK] in
lemma pd_coe_add {g h : TenF} {x : X 4} (hg : CAt 2 g x) (hh : CAt 2 h x)
    (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ 2) (i : IdS) :
    ↑(pds w g x i) + pds w (toC h) x i = (pds w (g + h) x i : ℂ) := by
  let L : Ten ℝ →L[ℝ] Ten ℂ := .piMap fun _ => Complex.ofRealCLM
  suffices L (pds w g x) + pds w (fun y => L (h y)) x = L (pds w (fun y => g y + h y) x) by
    exact congrFun this i
  rw [pds_clm L _ (hh.lower hw), pds_add _ (hg.lower hw) (hh.lower hw), map_add]

omit [BeamOK] in
lemma real_input [Cur] {f : LF} {h : TenF} {x : X 4}
    (hf : CAt 2 (metric f) x) (hh : CAt 2 h x) :
    beamInput f (toC h) x = (fun i => (((frozen f).input (metric f + h) x i) : ℂ)) := by
  funext i
  cases i with
  | g i => exact pd_coe_add hf hh [] (by simp) i
  | p k i => exact pd_coe_add hf hh [k] (by simp) i
  | q k l i => exact pd_coe_add hf hh [k, l] (by simp) i
  | data i => exact add_zero _

omit [BeamOK] in
lemma real_val [Cur] {f : LF} {h : TenF} {x : X 4}
    (hf : CAt 2 (metric f) x) (hh : CAt 2 h x)
    (hd : (beamInput f (toC h) x).den ≠ 0) :
    beamF f (toC h) x = toC ((frozen f).F (metric f + h)) x := by
  rw [real_input hf hh, ofReal_den, Ne, Complex.ofReal_eq_zero] at hd
  let j := (frozen f).input (metric f + h) x
  rw [beamF, real_input hf hh]
  have hm := Inp.map_acc Complex.ofRealHom j
  rw [Inp.real_acc_of_den (j := j) hd] at hm
  exact hm.symm

lemma real_germ {g : ℋ TenF} (H : CanF d e f (toC g))
    (x : ℋ (X 4)) (hx : d.has x) :
    Ev (beamF f (toC g) =ᶠ[nhds x] toC ((frozen f).F (metric f + g))) := by
  have hg : d.Band 0 e (-1) g := .pi fun i => (H.inc.eval i).re
  have hm : d.Band 0 e 0 (metric f) := H.stock.fst
  evt [hm.uc x hx 2 le_top, hg.uc x hx 2 le_top,
    (View.den_band H.beam_g).uc x hx 0 le_top, (H.den x hx).lo.ne_zero] with hf hg hc hn
  filter_upwards [hf.ev_nat, hg.ev_nat, hc.continuousAt.eventually_ne hn] with y hy hy' hn
  exact real_val hy hy' hn

-- end internal

/-- For waves real modulo null fields, this computes the acceleration
of the real part modulo null fields. -/
public theorem reality (H : CanF d e f h) (hr : d.Null (h - star h)) :
    d.Null (beamF f h - toC ((frozen f).F (metric f + unC h))) := /-impl-/ by
  have hn : d.Null (h - toC (unC h)) := by
    refine (hr.const_smul ⟨_, K.const_bd (2 : ℂ)⁻¹⟩).congr ?_
    evt []
    funext x i
    change 2⁻¹ * (h x i - (starRingEnd ℂ) (h x i)) = h x i - ↑(h x i).re
    rw [Complex.re_eq_add_conj]
    ring
  obtain ⟨H', hd⟩ := H.transfer null_refl hn
  exact hd.germ fun x hx => (H'.real_germ x hx).mono fun e => Filter.EventuallyEq.rfl.sub e

/-! ## Plots -/

-- begin internal

section
variable {m : PlotKind}
omit [Epoch] [BeamOK]

def plotRel (m : PlotKind) : PolyRel (Cur × ℝ) ℂ ℂ where
  rel _ f _ := K.Plot m (fun [i : Cur] t => f (i, t))
  zero _ := .zero
  rat _ := .const_bd (K.const_bd _)
  add := Scale.Plot.add
  mul := Scale.Plot.mul

lemma acc_plot {j : ℋ (ℝ → Inp ℂ)} (hj : K.Plot m j) {z : ℋ ℂ} (hz : K.Mag 0 z)
    (hd : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd (-1) ((j t).den - z)) :
    K.Plot m (fun t => (j t).acc) := by
  have hden : K.Plot m (fun t => (j t).den) :=
    Inp.den.polyrel (plotRel m) 0 (fun p => @j p.1 p.2) 0 (fun i => hj.eval i)
  have hnum : K.Plot m (fun t => (j t).num) :=
    .pi (Inp.num.polyrel (plotRel m) 0 (fun p => @j p.1 p.2) 0 (fun i => hj.eval i))
  exact (hden.recip_of_fine hz (fun t ht => (hd t ht).fine (by norm_num))).smul hnum

lemma simple_plot {J : (X 4 → F) → X 4 → Inp ℂ} (h : SimpleJet J)
    (hr : d.bare.Reg e) {g : ℋ (ℝ → X 4 → F)} (pg : d.Plot m g) {b : ℝ}
    (hg : ∀ t : ℋ ℝ, K.PlotDom m t → d.bare.Band 0 e b (g t)) :
    d.Plot m (fun t => J (g t)) := by
  intro x hx
  refine .pi (fun i => ?_)
  obtain ⟨w, A, B, _, he⟩ := h i
  have p : d.Plot m (fun t y => A (g t y)) :=
    fun y hy => (pg y hy).map A
  have pd := p.pds_reg (fun t ht => ((hg t ht).map A).cap) hr w x hx
  simp only [he]
  exact pd.map B

end

-- end internal

/-- Acceleration preserves plot dependence, on regular domains. -/
public theorem plot {m : PlotKind} {f : ℋ (ℝ → LF)} {h : ℋ (ℝ → CTenF)}
    (hreg : d.Reg e)
    (H : ∀ t : ℋ ℝ, K.PlotDom m t → CanF d e (f t) (h t))
    (pf : d.Plot m f) (ph : d.Plot m h) :
    d.Plot m (fun t => beamF (f t) (h t)) := /-impl-/ by
  have H1 := H 1 .one
  have hr : d.bare.Reg e := H1.bare.symm ▸ hreg
  have pn : d.Plot m (fun _ => nom) := by
    have hb := H1.nominal.bd
    rw [← H1.bare] at hb
    exact fun y hy => .const_bd (hb.bare_val y hy)
  have pi : d.Plot m (fun t => beamInput (f t) (h t)) := by
    simp only [nom_beam]
    exact (simple_plot lf_simple hr (pn.add pf)
      (fun t ht => H1.bare.symm ▸ (H t ht).stock)).add
      (simple_plot c_simple hr ph (fun t ht => H1.bare.symm ▸ (H t ht).inc))
  intro x hx
  exact acc_plot (pi x hx) (baseInp_den x)
    (fun t ht => ((H t ht).den_delta x hx).2)

end CanF

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
