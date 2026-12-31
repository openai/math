module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.WKB
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.FourthAxialComplexAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

/-!
# Physical representatives

An amplitude keyed by a spacetime frequency is understood to have the carrier
removed. `Pitch.Phys` relates it to a physical representative (a wave with
carrier). We relate
* amplitude wave residual `sound` to `ShortWave.P`;
* amplitude `send` to a spacetime first order operator.

In particular we use the real Einstein identities via real and imaginary
parts (the two `Tint` projections). Followed by `Leakage`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Dominance Est Pad.Q

open ER PS Pad
open scoped Matrix Matrix.Norms.Elementwise

abbrev Patch.Av {S : Scope} (P : Patch S) (ι : Type) [Fintype ι] := P.amp.Q (ι → ℂ)

variable {S : Scope} {P : Patch S} {x : ℋ (X 4)} {m : ℝ}

/-! ## Physical representatives on the spot -/

section Physical

open Fog
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {v : ℋ (X 4 → B)}

namespace Patch

section
variable [Cur] (P : Patch S) (τ : ℝ) (v : X 4 → B)

theorem put_drop : P.put τ (P.drop τ v) = v := by
  ext
  simp [put, drop, smul_smul, ← Complex.exp_add]

theorem drop_put : P.drop τ (P.put τ v) = v := by
  ext
  simp [put, drop, smul_smul, ← Complex.exp_add]

theorem norm_drop (x : X 4) : ‖P.drop τ v x‖ = ‖v x‖ := by
  rw [drop, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]

end

theorem bd_drop (τ : ℋ ℝ) :
    S.K.Bd m (P.drop τ v x) ↔ S.K.Bd m (v x) := by
  unfold Scale.Bd
  simp only [norm_drop]

end Patch

namespace Pitch
open scoped PD

variable (p : Pitch P)

def arg [Cur] : X 4 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (dotCLM _ (X.cons p.τ P.z.2)))

theorem arg_axis [Cur] (i : Fin 4) :
    p.arg (axis (X 4) i) = Complex.I * (X.cons p.τ P.z.2 i : ℝ) := by
  change Complex.I * (X.cons p.τ P.z.2 ⬝ᵥ Pi.single i 1 : ℝ) = _
  rw [dotProduct_single, mul_one]

theorem put_sym (hv : S.K.Sym (0.63 * S.r) m v x) :
    S.K.Sym P.ℓ m (P.put p.τ v) x := by
  have he : S.K.Sym P.ℓ 0 (fun y => Complex.exp (p.arg y)) x := by
    apply Gauge.Drift.cexp
    · apply Gauge.Drift.of_linear
      intro i
      simp only [arg_axis]
      have h : S.K.Bd P.ℓ (Complex.I * (X.cons p.τ P.z.2 i : ℝ)) :=
        (p.iw spot i).ok.cost _ (ball_self P spot)
      dominance
    · have h : Ev (‖Complex.exp (p.arg x)‖ = 1) :=
        Ev.all (Complex.norm_exp_I_mul_ofReal _)
      dominance
  have hw : S.K.Sym P.ℓ m v x := hv.cost (fun _ => by dominance [P.pos, P.lower])
  exact (he.smul hw).mono (by dominance)

theorem put_pd [Cur] {v : X 4 → B} {x : X 4} (i : Fin 4)
    (hv : CAt 1 v x) :
    pd i (P.put p.τ v) x =
      P.put p.τ (fun y => pd i v y + p.arg (axis (X 4) i) • v y) x := by
  change pd i (fun y => Complex.exp (p.arg y) • v y) x =
    Complex.exp (p.arg x) • (pd i v x + p.arg (axis (X 4) i) • v x)
  pdiff
  rw [smul_add, smul_smul, add_comm]

/-- A physical representative (waveform with carrier). -/
@[estimate u -v]
def Phys (u : P.amp.Q B) (v : ℋ (X 4 → B)) : Prop :=
  u.Has (P.drop p.τ v)

namespace Phys

variable {p} {u u' : P.amp.Q B} {w : ℋ (X 4 → B)}

theorem has (h : p.Phys u v) : u.Has (P.drop p.τ v) := h

theorem put (h : u.Has v) : p.Phys u (P.put p.τ v) := by
  simpa only [Phys, Patch.drop_put]

theorem exists_phys (p : Pitch P) (u : P.amp.Q B) : ∃ v, p.Phys u v :=
  ⟨_, put u.has_get⟩

theorem sym (h : p.Phys u v) (hu : u.Bd m) (hx : P.amp.cell x) :
    S.K.Sym P.ℓ m v x := by
  simpa only [Patch.put_drop] using p.put_sym (h.has.ok hu x hx)

theorem uc (h : p.Phys u v) (hx : P.amp.cell x) : UCAt ⊤ v x := by
  obtain ⟨_, hu⟩ := u.exists_bd
  exact (h.sym hu hx).uc

theorem zero_iff (h : p.Phys u v) :
    u = 0 ↔ P.ZeroAt v := by
  rw [h.has.zero_iff]
  unfold Pad.Negl Patch.ZeroAt Scale.Negl
  simp only [Patch.bd_drop]
  rfl

theorem cost (h : p.Phys u v) (hu : u.Bd m) : P.Cost m v :=
  fun _ hx => by dominance [(h.sym hu hx).val]

theorem bd (h : p.Phys u v) (hv : P.Cost m v) : u.Bd m :=
  h.has.bd (Pad.Cost.renew (fun _ hx => (Patch.bd_drop _).mpr (hv _ hx))
    (P.ball_round spot) h.has.modt)

theorem congr (h : p.Phys u v)
    (he : ∀ x : ℋ (X 4), P.amp.cell x → Ev (v x = w x)) : p.Phys u w := by
  refine h.has.congr fun x hx => ?_
  evt [he x hx] with hw
  unfold Patch.drop; rw [hw]

theorem eq (h : p.Phys u v) (h' : p.Phys u' v) : u = u' :=
  h.has.eq h'.has (Like.of_eq (fun _ _ => Ev.all rfl))

@[est]
theorem add (h : p.Phys u v) (hw : p.Phys u' w) :
    p.Phys (u + u') (fun x => v x + w x) :=
  (h.has.add hw.has).congr (fun _ _ => Ev.all (smul_add ..).symm)

@[est]
theorem sub (h : p.Phys u v) (hw : p.Phys u' w) :
    p.Phys (u - u') (fun x => v x - w x) :=
  (h.has.sub hw.has).congr (fun _ _ => Ev.all (smul_sub ..).symm)

@[est]
theorem diff (h : p.Phys u v) (i : Fin 4) : p.Phys (p.diff i u) (pd i v) := by
  obtain ⟨_, hh⟩ := h.has.modt
  refine ((p.diff i).has h.has).congr fun x hx => ?_
  evt [(hh x hx).uc 1 le_top] with hd
  have e := p.put_pd i hd
  rw [Patch.put_drop, arg_axis] at e
  unfold Patch.drop
  rw [e]
  exact (congrFun (P.drop_put ..) x).symm

@[est]
theorem sum {J : Type} (s : Finset J) {u : J → P.amp.Q B} {v : J → ℋ (X 4 → B)}
    (h : ∀ i, p.Phys (u i) (v i)) :
    p.Phys (∑ i ∈ s, u i) (fun x => ∑ i ∈ s, v i x) :=
  (Q.Has.sum s (fun i => (h i).has)).congr (fun _ _ => Ev.all (Finset.smul_sum ..).symm)

theorem scale (h : p.Phys u v) {t : ℋ ℝ} (ht : S.K.Bd m t) :
    p.Phys (push ht u) (fun y => t • v y) :=
  ((push ht).has h.has).congr (fun _ _ => Ev.all (smul_comm t _ _))

end Phys
end Pitch

variable {A C : Type} [NormedAddCommGroup A] [NormedAddCommGroup C]
    [NormedSpace ℂ A] [NormedSpace ℂ C] [Join A B C] [Join.OK A B C]
    {a : P.pad.Q A}

namespace Pitch.Phys

variable {p : Pitch P} {u : P.amp.Q B} {f : ℋ (Z4 → A)}

@[est]
theorem point {b : P.amp.Q A} {g : ℋ (X 4 → A)} (hb : b.Has g) (h : p.Phys u v) :
    p.Phys (b ⋅₀ u) (fun x => Join.m (g x) (v x)) :=
  (Q.point.has hb h.has).congr (fun _ _ => Ev.all (Join.m_smul_right ..))

@[est]
theorem slow (ha : a.Has f) (h : p.Phys u v)
    (hs : ∀ [Cur] z, f z = f (z.1, P.z.2)) :
    p.Phys (a ▶ u) (fun x => Join.m (f (x, P.z.2)) (v x)) := by
  rw [slow_play (g := fun x => f (x, P.z.2)) (ha.congr fun _ _ => Ev.all (hs _))]
  exact point (spot.lock.has ha) h

end Pitch.Phys

theorem play_xi (p : Pitch P) (N : Node P) (i : Fin 3) {u : P.amp.Q B}
    [Join A ℂ A] [Join.OK A ℂ A] [Assoc A ℂ B A B C] :
    (a ⋅₀ (N.xi i).q) ▶ u = a ▶ p.diff i.succ u := by
  rw [p.diff_x N, ← star_play]
  rw [Coin.fast_right _ (g := fun ξ => Complex.I * (ξ i : ℂ)) (N.xi i).has]

end Physical

variable {ι κ : Type}

/-! ## Differential polynomials -/

namespace Node

variable [Fintype ι] (N : Node P) (L : Rule ι)

def ppC (i j : Fin 3) : P.pad.Ink 0 ℂ where
  rep z := (L.wave N.g z.1).p.c i j
  ok := (((N.geo.wp L).fst.eval i).eval j).okPad.clm Complex.ofRealCLM

def ppD (i : Fin 3) : P.pad.Ink 0 ℂ where
  rep z := (2 * (L.wave N.g z.1).p.d i : ℝ)
  ok := ((N.geo.wp L).snd.eval i).okPad.clm
    (Complex.ofRealCLM.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))

theorem c_poly :
    (N.rho.q - N.sigma.q) ⋅₀ N.rho.q =
      ∑ i, ∑ j, (N.ppC L i j).q ⋅₀ (N.xi i).q ⋅₀ (N.xi j).q := by
  pages
  apply Like.of_eq
  intro z hz
  evt [N.reg hz] with h
  dsimp only [Q.point, rho, sigma, xi, ppC]
  simp only [Join.m_scalar, smul_eq_mul, h.factor, L.prin, Glass.xi]
  push_cast
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination
    -((N.g.prin z.1).c i j : ℂ) * (z.2 i : ℂ) * (z.2 j : ℂ) * Complex.I_mul_I

theorem d_poly :
    N.sigma.q = ∑ i, (N.ppD L i).q ⋅₀ (N.xi i).q := by
  leafwise
  dsimp only [Q.point, sigma, xi, ppD]
  simp only [Join.m_scalar, smul_eq_mul, L.prin,
    Glass.xi, Glass.sigma, Glass.beta, dotProduct]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma lower_poly (G : Glass) (v : CF ι) (x : X 4) :
    (L.wave G x).lower (Wave.jet v (pd 0 v) x) =
      (∑ i : Fin 3, L.b (some i.succ) G x *ᵥ pd i.succ v x) +
      L.b none G x *ᵥ v x +
      L.b (some 0) G x *ᵥ pd 0 v x := by
  funext i
  rw [Wave.Coeff.lower, Fintype.sum_option, Fin.sum_univ_succ]
  simp only [Wave.jet, Fin.cases_zero, Fin.cases_succ, Complex.real_smul,
    Pi.add_apply, Finset.sum_apply]
  rw [add_comm, add_assoc, add_comm]
  rfl

variable [DecidableEq ι]
variable {p : Pitch P} {u : P.amp.Q (ι → ℂ)} {v : ℋ (CF ι)}

/-- The formal wave operator on amplitudes lifts the physical one. -/
@[est]
theorem sound_phys (hu : p.Phys u v) :
    p.Phys (N.sound L p u) (ShortWave.P (L.wave N.g) v) := by
  rw [sound, a0, root, ← point_assoc, N.c_poly L, a1, N.d_poly L]
  simp only [Coin.push_one, Pairing.add_left, scalar_play]
  simp only [Pairing.sum_left, ← point_scalar, play_xi p]
  refine Pitch.Phys.congr (by est <;> intros <;> rfl) fun x _ => Ev.all ?_
  intro
  dsimp only [ppC, ppD, b]
  rw [ShortWave.P, Wave.Coeff.acc, Wave.Coeff.vel, lower_poly, Wave.WP.vel]
  simp only [Join.m_vec, Join.m_scalar, Complex.coe_smul]
  rw [add_add_add_comm]
  rfl

end Node

/-! ## Real representatives

Apply a real operator separately on real and imaginary parts (`cpx`).
Unlike a complex-linear extension this doesn't require checking linearity
or smoothness; thus composition on actual representatives is exact.
-/

abbrev RF (ι : Type) := X 4 → ι → ℝ

inductive Tint where
  | re | im

def Tint.part : Tint → ℂ →L[ℝ] ℝ
  | .re => Complex.reCLM
  | .im => Complex.imCLM

def rp (r : Tint) : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => r.part.comp (.proj i)

theorem rp_mul [Fintype κ] (r : Tint) (M : Matrix ι κ ℝ) (u : κ → ℂ) :
    rp r (cx M *ᵥ u) = M *ᵥ rp r u := by
  funext i
  change r.part (∑ j, ↑(M i j) * u j) = ∑ j, M i j • r.part (u j)
  rw [map_sum]
  simp only [← map_smul, Complex.real_smul]

theorem rp_ext {u v : ι → ℂ} (h : ∀ r, rp r u = rp r v) : u = v := by
  funext i
  exact Complex.ext (congrFun (h .re) i) (congrFun (h .im) i)

def cpx (F : RF κ → RF ι) (v : CF κ) : CF ι :=
  fun x i => ⟨F (fun y => rp .re (v y)) x i, F (fun y => rp .im (v y)) x i⟩

theorem rp_cpx (r : Tint) (F : RF κ → RF ι) (v : CF κ) (x : X 4) :
    rp r (cpx F v x) = F (fun y => rp r (v y)) x := by cases r <;> rfl

variable [Fintype ι] [Fintype κ]

namespace Body
open scoped Price

variable [DecidableEq κ] (L : Body ι κ) (N : Node P) (p : Pitch P)

/-- First order operator on amplitudes: zeroth and first (time
derivative) slots. -/
def send (u : P.amp.Q (κ → ℂ)) :=
  L.d0.q N 1 ▶ u + L.d1.q N 1 ▶ p.diff 0 u

@[est]
theorem send_bd {u : P.amp.Q (κ → ℂ)} (hu : u.Bd m) :
    (L.send N p u).Bd (m + P.ℓ) := by unfold send; est; price

def lowInk : P.pad.Ink S.slot (Mx ι κ) where
  rep z := cx (L.low (N.g.input z.1))
  ok := (N.geo.low L).okPad

def highInk (a : Fin 4) : P.pad.Ink 0 (Mx ι κ) where
  rep z := cx (L.high (N.g.input z.1) a)
  ok := (N.geo.high L a).okPad

theorem d0_poly : L.d0.q N 1 = (L.lowInk N).q +
    ∑ i, (L.highInk N i.succ).q ⋅₀ (N.xi i).q := by
  leafwise
  dsimp only [d0]
  rw [show (1 : Coin P).val = 1 from rfl, one_smul]
  rfl

theorem d1_poly : L.d1.q N 1 = (L.highInk N 0).q := by
  leafwise
  rfl

theorem send_phys {u : P.amp.Q (κ → ℂ)} {v : ℋ (CF κ)}
    (hu : p.Phys u v) :
    p.Phys (L.send N p u)
      (cpx (fun w x => L.fn (N.g.input x) (w x) (grad4 w x)) v) := by
  simp only [send, d0_poly, d1_poly, Pairing.add_left, Pairing.sum_left, play_xi p]
  refine Pitch.Phys.congr (by est <;> intros <;> rfl) fun x hx => ?_
  evt [(hu.uc hx).diff le_top] with hd
  refine rp_ext fun r => ?_
  dsimp only [highInk, lowInk]
  rw [rp_cpx, formula, Fin.sum_univ_succ (n := 3)]
  simp only [Join.m_vec, map_add, map_sum, rp_mul, grad4, pd_clm _ _ hd]
  rw [add_assoc, add_comm _ (_ *ᵥ _)]

end Body

namespace Pitch.Phys

variable {p : Pitch P} (N : Node P)
variable {u : P.Av ι} {v : ℋ (CF ι)}

theorem rp_sym (h : p.Phys u v) (hu : u.Bd m) (r : Tint) (hx : P.amp.cell x) :
    S.K.Sym P.ℓ m (fun y => rp r (v y)) x :=
  (h.sym hu hx).clm (rp r)

theorem rp_bd (h : p.Phys u v)
    (hf : ∀ r (x : ℋ (X 4)), P.amp.cell x → S.K.Sym P.ℓ m (fun y => rp r (v y)) x) :
    u.Bd m := by
  refine h.bd fun x hx => Scale.Bd.pi fun i => ?_
  have hb r : S.K.Bd m (rp r (v x)) := by dominance [(hf r x hx).val]
  have hr : S.K.Bd m (v x i).re := (hb .re).coord i
  have hi : S.K.Bd m (v x i).im := (hb .im).coord i
  have hc : S.K.Bd m ((v x i).re + (v x i).im * Complex.I) := by dominance
  simpa using hc

theorem sound [DecidableEq ι]
    (L : Rule ι) (F : Glass → RF ι → RF ι)
    (he : ∀ G v x, Temporal (tensor G.g x) → CAt 2 v x →
      F G v x = pds [0, 0] v x - (L.wave G x).acc v x)
    (h : p.Phys u v) :
    p.Phys (N.sound L p u) (cpx (F N.g) v) := by
  refine (N.sound_phys L h).congr fun x hx => ?_
  evt [h.uc hx 2 le_top, N.reg (ball_box hx)] with hd ht
  refine rp_ext fun r => ?_
  rw [rp_cpx, he _ _ _ ht.metric (hd.clm (rp r)), ShortWave.P, map_sub,
    pds_clm _ [0, 0] hd]
  exact congrArg (_ - ·) (Wave.Coeff.acc_clm _ r.part hd).symm

/-! Thus we can mix and compose the wave/constraint/gauge operators **on
actual representatives**. Also record compatibility with the project's
complex `linCℂ`, `Jℂ`. -/

section
variable {u : P.Av IdS} {v : ℋ (CF IdS)} (h : p.Phys u v)
include h

theorem linF : p.Phys (N.sound .e p u) (cpx (N.g.fr.linF N.g.g) v) :=
  sound N _ (fun G => G.fr.linF G.g) (fun _ _ _ ht hv => Frozen.linF_eq_acc _ ht hv) h

theorem linC : p.Phys (Body.C.send N p u) (cpx (N.g.fr.linC N.g.g) v) :=
  Body.C.send_phys N p h

theorem linCℂ : p.Phys (Body.C.send N p u) (N.g.fr.linCℂ N.g.g v) := by
  refine (h.linC N).congr fun x hx => ?_
  evt [(h.uc hx).diff le_top] with hd
  refine rp_ext fun r => ?_
  rw [rp_cpx]
  exact funext fun i => (Frozen.linCℂ_real _ _ r.part hd i).symm

end

section
variable {u : P.Av (Fin 4)} {v : ℋ (CF (Fin 4))} (h : p.Phys u v)
include h

theorem cF : p.Phys (N.sound .c p u) (cpx (N.g.fr.cF N.g.g) v) :=
  sound N _ (fun G => G.fr.cF G.g) (fun _ _ _ ht hv => Frozen.cF_eq_acc _ ht hv) h

theorem xF : p.Phys (N.sound .x p u) (cpx (N.g.fr.xF N.g.g) v) :=
  sound N _ (fun G => G.fr.xF G.g) (fun _ _ _ ht hv => Frozen.xF_eq_acc _ ht hv) h

theorem J : p.Phys (Body.J.send N p u) (cpx (N.g.fr.J N.g.g) v) :=
  Body.J.send_phys N p h

theorem Jℂ : p.Phys (Body.J.send N p u) (N.g.fr.Jℂ N.g.g v) := by
  refine (h.J N).congr fun x hx => ?_
  evt [(h.uc hx).diff le_top] with hd
  refine rp_ext fun r => ?_
  rw [rp_cpx]
  exact funext fun i => (Frozen.Jℂ_real _ _ r.part hd i).symm

end

end Pitch.Phys

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
