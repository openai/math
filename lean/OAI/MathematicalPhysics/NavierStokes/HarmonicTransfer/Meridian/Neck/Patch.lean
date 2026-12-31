module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.WeightedPolynomials
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Uniform
public import OAI.Analysis.AsymptoticField.ChangeOfScale.OrdinaryScaleCalculus


open OAI.Analysis.AsymptoticField.ChangeOfScale OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastAv

namespace Patch
variable [Scale]

/-! ## Top-weight arithmetic -/

def cap (x : Plane) := x.1 * ((x.1 - 1) * (x.1 - 9))
def tip (x : Plane) := (x.2 + 5) * (x.2 - 1) * (x.2 * e x)

variable {n : ℕ}

/-- Split off powers 30 of a or 60 of z. -/
def wide (Z : Bin n 𝓡) (x : Plane) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n / 2 + 1) ↦ 30 ≤ i.val),
    Z i * x.1 ^ (i.val - 30) * x.2 ^ (n - 2 * i.val)

def tall (Z : Bin n 𝓡) (x : Plane) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n / 2 + 1) ↦ ¬30 ≤ i.val),
    Z i * x.1 ^ i.val * x.2 ^ (n - 2 * i.val - 60)

def implant (Z : Bin n 𝓡) (x : Plane) :=
  wide Z x * (cap x) ^ 10 + tall Z x * (tip x) ^ 10

theorem split_eval (hn : 120 ≤ n) (Z : Bin n 𝓡) (x : Plane) :
    Z.eval x = wide Z x * x.1 ^ 30 + tall Z x * x.2 ^ 60 := by
  unfold Bin.eval wide tall
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => 30 ≤ i.val), Finset.sum_mul,
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_right_comm _ (x.2 ^ _) (x.1 ^ _), mul_assoc (Z i) _ (x.1 ^ _), ← pow_add,
      Nat.sub_add_cancel (Finset.mem_filter.mp hi).2]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hj := (Finset.mem_filter.mp hi).2
    rw [mul_assoc _ _ (x.2 ^ 60), ← pow_add, Nat.sub_add_cancel (by omega)]

theorem poly_wide (Z : Bin n 𝓡) : IsPoly (n - 60) (wide Z) :=
  IsPoly.sum fun i hi ↦ .monomial _ _ _ (by have := (Finset.mem_filter.mp hi).2; omega)

theorem poly_tall (hn : 120 ≤ n) (Z : Bin n 𝓡) : IsPoly (n - 60) (tall Z) :=
  IsPoly.sum fun i hi ↦ .monomial _ _ _ (by have := (Finset.mem_filter.mp hi).2; omega)

private theorem power {f g : Plane → 𝓡}
    (hg : IsPoly 6 g) (h : IsPoly 4 (fun x ↦ f x - g x)) :
    IsPoly 58 (fun x ↦ (f x) ^ 10 - (g x) ^ 10) := by
  have hf : IsPoly 6 f := ((h.mono (by decide : 4 ≤ 6)).add hg).congr fun _ ↦ sub_add_cancel _ _
  suffices ∀ k, IsPoly (4 + 6 * k) (fun x ↦ (f x) ^ (k + 1) - (g x) ^ (k + 1)) from this 9
  intro k
  induction k with
  | zero => simpa only [zero_add, pow_one] using h
  | succ k ih =>
    refine ((h.mul (hf.pow (k + 1))).add ((ih.mul hg).mono (by omega))).congr fun x ↦ ?_
    ring

private theorem cap_low : IsPoly 58 (fun x : Plane ↦ (cap x) ^ 10 - x.1 ^ 30) := by
  have h : IsPoly 4 (fun x : Plane ↦ cap x - x.1 ^ 3) :=
    ((IsPoly.monomial (-10 : 𝓡) 2 0 (le_refl 4)).add (.monomial 9 1 0 (by decide))).congr
      fun x ↦ by unfold cap; ring
  simpa only [← pow_mul] using power (IsPoly.fst.pow 3) h

private theorem tip_low : IsPoly 58 (fun x : Plane ↦ (tip x) ^ 10 - x.2 ^ 60) := by
  have h : IsPoly 4 (fun x : Plane ↦ tip x - x.2 ^ 6) := by
    refine IsPoly.monomial (-25 : 𝓡) 0 4 (le_refl 4)
      |>.add (.monomial 20 0 3 (by decide))
      |>.add (.monomial 84 0 2 (by decide))
      |>.add (.monomial (-80) 0 1 (by decide))
      |>.congr (fun x ↦ ?_)
    unfold tip e; ring
  simpa only [← pow_mul] using power (IsPoly.snd.pow 6) h

theorem low (hn : 120 ≤ n) (Z : Bin n 𝓡) :
    IsPoly (n - 2) (fun x ↦ implant Z x - Z.eval x) := by
  refine (poly_wide Z).mul cap_low
    |>.add ((poly_tall hn Z).mul tip_low)
    |>.mono (by omega)
    |>.congr (fun x ↦ ?_)
  rw [implant, split_eval hn]
  ring

theorem poly_P : IsPoly 60 P := by
  have hs : IsPoly 1 (fun x : Plane ↦ x.2 - 1) := IsPoly.snd.sub (.const _)
  have hd : IsPoly 2 d := IsPoly.fst.add (hs.pow 2)
  have hj : IsPoly 4 j := (hd.sub (.const _)).mul (hd.sub (.const _))
  have he : IsPoly 3 e := (IsPoly.snd.sub (.const _)).mul ((hs.pow 2).sub (.const _))
  have hf : IsPoly 6 (fun x : Plane ↦ x.1) := IsPoly.fst.mono (by decide)
  have hb : IsPoly 7 b := hs.mul (hf.add (he.pow 2))
  have hq : IsPoly 14 square := ((hj.pow 2).mono (by decide)).add (hb.pow 2)
  exact (hj.const_mul normer).mul (hq.pow 4)

/-- A scaling factor and normalized bin inputs. -/
abbrev Input (m : ℕ) := 𝓡 × Bin m 𝓡 × Bin (m - 1) 𝓡

def extra (p : Input n) (x : Plane) := implant p.2.1 x + implant p.2.2 x

def target (p : Input n) (x : Plane) :=
  P x + p.1 * extra p x

theorem target_low (hn : 200 ≤ n) (p : Input n) :
    IsPoly (n - 2) (fun x ↦ target p x - Bin.eval (p.1 • p.2.1) x - Bin.eval (p.1 • p.2.2) x) := by
  have h := (low (by omega) p.2.1).add ((low (by omega) p.2.2).mono (by omega))
  refine ((poly_P.mono (by omega)).add (h.const_mul p.1)).congr fun x ↦ ?_
  rw [target, extra, Bin.eval_smul, Bin.eval_smul]
  ring

theorem poly_target (hn : 200 ≤ n) (p : Input n) : IsPoly n (target p) := by
  refine (target_low hn p).mono (Nat.sub_le ..)
    |>.add (Bin.isPoly (p.1 • p.2.2) (Nat.sub_le ..))
    |>.add (Bin.isPoly (p.1 • p.2.1) le_rfl)
    |>.congr (fun x ↦ ?_)
  rw [sub_add_cancel, sub_add_cancel]

def output (p : Input n) : PolyB n 𝓡 := extractPoly n (target p)

theorem eval_output (hn : 200 ≤ n) (p : Input n) : (output p).eval = target p :=
  funext (poly_target hn p).eval_extract

theorem top (hn : 200 ≤ n) (p : Input n) :
    output p (Fin.last n) = p.1 • p.2.1 ∧ output p ⟨n - 1, by omega⟩ = p.1 • p.2.2 := by
  apply PolyB.top_two _ _ _ (by omega)
  rw [eval_output hn]
  exact target_low hn p

/-! ## Target estimates -/

@[fun_prop] theorem av_cap : AvReg cap := by unfold cap; fun_prop (disch := ptrop)
@[fun_prop] theorem av_tip : AvReg tip := by unfold tip; fun_prop (disch := ptrop)

@[fun_prop] theorem av_wide : AvReg (fun z : Bin n 𝓡 × Plane ↦ wide z.1 z.2) := by
  unfold wide
  fun_prop

@[fun_prop] theorem av_tall : AvReg (fun z : Bin n 𝓡 × Plane ↦ tall z.1 z.2) := by
  unfold tall
  fun_prop

@[fun_prop] theorem av_implant : AvReg (fun z : Bin n 𝓡 × Plane ↦ implant z.1 z.2) := by
  unfold implant
  fun_prop

@[fun_prop] theorem av_target : AvReg (fun z : Input n × Plane ↦ target z.1 z.2) := by
  unfold target extra
  fun_prop

@[fun_prop] theorem av_output : AvReg (output (n := n)) :=
  avReg_extractPoly n av_target

/-- Vanishing requirements for implants: value and directional derivatives. -/
structure Error (x : Plane) (f : Plane → 𝓡) : Prop where
  reg : RegularAt f x
  val : f x ≼ₐ (ρ x) ^ 9 * cmag x
  der {v} : Limited v → dirDerivWithin univ v f x ≼ₐ (ρ x) ^ 8 * cmag x

variable {x : Plane} {f g : Plane → 𝓡}

theorem Error.add (hf : Error x f) (hg : Error x g) : Error x (fun x ↦ f x + g x) where
  reg := hf.reg.add hg.reg
  val := by ctrop [hf.val, hg.val]
  der hv := by
    rw [hf.reg.cdr.dirDerivWithin_add hg.reg.cdr]
    ctrop [hf.der hv, hg.der hv]

theorem Error.zero (hf : Error 0 f) : f 0 = 0 ∧ dirDerivWithin univ (0, 1) f 0 = 0 :=
  ⟨by ptrop [hf.val], by ptrop [hf.der (limited_zero.prod limited_one)]⟩

/-- Tenth power pays the required vanishing at both the slow vertices and origin. -/
private theorem chunk (hx : Limited x) (hf : AvReg f) (hg : AvReg g)
    (hz : g 0 = 0) (h : g x ≼ₐ ρ x) :
    Error x (fun y ↦ f y * (g y) ^ 10) := by
  have hb : g x ≼ₐ cmag x := by
    have := lip hg hx limited_zero
    rw [hz, sub_zero, sub_zero] at this
    actrop [this]
  refine ⟨?_, by actrop [hb, h, (hf hx).limited], ?_⟩
  · exact (hf hx).reg.mul ((hg hx).reg.pow _)
  intro v hv
  rw [(hf hx).reg.cdr.dirDerivWithin_mul ((hg hx).reg.pow 10).cdr, (hg hx).reg.cdr.dirDerivWithin_pow]
  actrop [hb, h, (hf hx).limited, (hg hx).limited, (hf.cd hv hx).limited, (hg.cd hv hx).limited]

private theorem root (hx : Zone x) :
    x.1 * (x.2 - 1) ≼ₐ ρ x := by
  have hb := (parts_ρ x).2.1
  unfold b at hb
  ctrop [hb, hx.1]

private theorem cap_bound (hx : Zone x) : cap x ≼ₐ ρ x := by
  rw [show cap x = x.1 * j x - x.1 * (x.2 - 1) ^ 2 * (x.1 + d x - 10) by
    unfold cap j d; ring]
  ptrop [hx.lim, (av_d hx.lim).limited, root hx, (parts_ρ x).1]

private theorem tip_bound (hx : Zone x) : tip x ≼ₐ ρ x := by
  unfold tip
  rw [show x.2 * e x = j x - x.1 * (d x + (x.2 - 1) ^ 2 - 10) by rw [j_axis, add_sub_cancel_right],
    mul_sub]
  ptrop [hx.lim, (av_d hx.lim).limited, root hx, (parts_ρ x).1]

theorem implant_error (hx : Zone x) {Z : Bin n 𝓡} (hZ : Limited Z) :
    Error x (implant Z) := by
  have hw : AvReg (wide Z) := by fun_prop (disch := exact hZ)
  have ht : AvReg (tall Z) := by fun_prop (disch := exact hZ)
  exact (chunk hx.lim hw av_cap (by simp [cap]) (cap_bound hx)).add
    (chunk hx.lim ht av_tip (by simp [tip]) (tip_bound hx))

variable {p : Input n}

private theorem error (hx : Zone x) (hp : Limited p) : Error x (extra p) :=
  (implant_error hx hp.snd.fst).add (implant_error hx hp.snd.snd)

private theorem dirDerivWithin_target (hx : Zone x) (hp : Limited p) (v) :
    dirDerivWithin univ v (target p) x = dirDerivWithin univ v P x +
      p.1 * dirDerivWithin univ v (extra p) x := by
  change dirDerivWithin univ v (fun y ↦ P y + p.1 * extra p y) x = _
  chain_cd [(av_P hx.lim).reg, (error hx hp).reg]
  ring

theorem target_zero (hp : Limited p) :
    target p 0 = 0 ∧ dirDerivWithin univ (0, 1) (target p) 0 = 1 := by
  have hx : Zone 0 := by norm_num [Zone, d]
  rw [dirDerivWithin_target hx hp]
  change P 0 + p.1 * extra p 0 = 0 ∧ Pz 0 + _ = 1
  rw [(error hx hp).zero.1, (error hx hp).zero.2, P_zero, Pz_zero]
  simp

/-! ## Installing both top weights

With the inputs normalized, for infinitesimal scaling we can make target
errors less than half the permitted tolerance anywhere in the zone.
By saturation this works also at a sufficiently small fat scaling. -/

def Slack (r : 𝓡) (f : Plane → 𝓡) (x : Plane) : Prop :=
  Close (r / 2) x (f x, dirDerivWithin univ (1, 0) f x, dirDerivWithin univ (0, 1) f x)

def Good (r : 𝓡) (p : Input n) (x : Plane) : Prop :=
  cmag (output p) * p.1 < 1 ∧
  (Zone x →
    |target p x - P x| < r / 2 * tol 9 x ∧
    |dirDerivWithin univ (1, 0) (target p) x - Pa x| < r / 2 * tol 8 x ∧
    |dirDerivWithin univ (0, 1) (target p) x - Pz x| < r / 2 * tol 8 x)

open Sat
attribute [local fun_prop] NearlyInternalOn.abs ni_cmag

theorem strict_good (r) {s : Set (Input n × Plane)} (hs : s ⊆ {z | Limited z}) :
    Strict (here s) fun z ↦ Good r z.1 z.2 := by
  have hout : NearlyInternalOn (fun z => output z.1) s :=
    av_output.regOn.ni.comp NearlyInternalOn.id.fst (fun _ h => (show Limited _ from hs h).fst)
  have ht := av_target.regOn.ni.mono hs
  -- NI for the spatial partials
  have hcd (v : Plane) (hv : Limited v) : NearlyInternalOn
    (fun z => dirDerivWithin univ v (target z.1) z.2) s := by
    refine ((av_target.cd (limited_zero.prod hv)).regOn.ni.mono hs).congr fun z hz ↦ ?_
    exact (av_target (hs hz)).reg.cds_right [v]
  have ha := hcd _ (limited_one.prod limited_zero)
  have hz := hcd _ (limited_zero.prod limited_one)
  unfold Good Zone tol
  with_reducible_and_instances repeat' first
    | apply Strict.and
    | apply Strict.lt
    | apply Strict.imp
    | apply Weak.and
    | apply Weak.le
  all_goals apply measured_here; fun_prop

variable {r : 𝓡}

private theorem gain (hr : Radius r) {v δ : 𝓡} {k : ℕ} (hδ : δ ≺ₐ 1)
    (h : v ≼ₐ (ρ x) ^ k * cmag x) :
    |δ * v| < r / 2 * tol k x := by
  have he : (ρ x) ^ k * cmag x ≼ₐ tol k x := by
    unfold tol
    ctrop [mul_nonneg (pow_nonneg (ρ_nn x) k) (cmag_nonneg x), pow_pos χpos 9]
  ctrop [he, h, hδ, tol_pos k x, hr.pos, hr.fat]

private theorem good (hr : Radius r) (hp : Limited p) (hd : p.1 ≺ₐ 1) : Good r p x := by
  refine ⟨by ctrop [hd, show cmag (output p) ≼ₐ 1 from (av_output hp).limited], fun hx ↦ ?_⟩
  unfold Pa Pz
  rw [dirDerivWithin_target hx hp, dirDerivWithin_target hx hp,
    target, add_sub_cancel_left, add_sub_cancel_left,
    add_sub_cancel_left]
  have he := error hx hp
  exact ⟨gain hr hd he.val, gain hr hd (he.der (by ptrop)), gain hr hd (he.der (by ptrop))⟩

theorem implant_top (hr : Radius r) (hn : 200 ≤ n) :
    ∃ δ ∈ Ioo (0 : 𝓡) 1, 1 ≼ₐ δ ∧
      ∀ (Z : Bin n 𝓡) (W : Bin (n - 1) 𝓡), cmag Z ≤ δ → cmag W ≤ δ →
        ∃ m : PolyB n 𝓡, Limited m ∧ cmag m ≤ δ⁻¹ ∧
          m (Fin.last n) = Z ∧ m ⟨n - 1, by omega⟩ = W ∧
          (m.eval 0 = 0 ∧ dirDerivWithin univ (0, 1) m.eval 0 = 1) ∧
          ∀ x, Zone x → Slack r m.eval x := by
  let s := {z : Input n × Plane | cmag z ≤ 16}
  have hs : KSet s := by
    simpa only [sub_zero] using kSet_cmag_ball (0 : Input n × Plane) 16
  have hl {z} (hz : z ∈ s) : Limited z := by actrop [show cmag z ≤ 16 from hz]
  obtain ⟨δ, a, h, b⟩ := underflow_here .arch hs NearlyInternalOn.id.fst.fst
    (strict_good r (fun _ hz ↦ hl hz)) (fun _ hz => good hr (hl hz).fst)
  refine ⟨δ, a, h, fun Z W hz hw ↦ ?_⟩
  -- Divide the prescribed terms by δ to reduce to normalized inputs.
  let p : Input n := (δ, δ⁻¹ • (Z, W))
  have hpd : |p.1| ≤ δ := (abs_of_pos a.1).le
  have hp1 : cmag p ≤ 1 := by
    rw [cmag_prod, cmag_real]
    refine max_le (hpd.trans a.2.le) ?_
    dsimp only [p]
    rw [cmag_smul, abs_of_pos (inv_pos.mpr a.1), inv_mul_le_iff₀ a.1, mul_one, cmag_prod]
    exact max_le hz hw
  have all {x : Plane} (hx : cmag x ≤ 16) : (p, x) ∈ s := by
    show cmag (p, x) ≤ 16
    rw [cmag_prod]
    exact max_le (hp1.trans (by norm_num)) hx
  have zero := all (x := 0) (by rw [cmag_zero]; norm_num)
  have hp := (hl zero).fst
  refine ⟨output p, (av_output hp).limited, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← one_div, le_div_iff₀ a.1]
    exact (b _ zero hpd).1.le
  · exact (top hn p).1.trans (smul_inv_smul₀ a.1.ne' Z)
  · exact (top hn p).2.trans (smul_inv_smul₀ a.1.ne' W)
  · rw [eval_output hn]
    exact target_zero hp
  · intro x hx
    rw [eval_output hn]
    obtain ⟨u, v, w⟩ := (b _ (all hx.bound) hpd).2 hx
    exact ⟨u.le, v.le, w.le⟩

end Patch

/-!
## Descending static data

To descend success to lesser scales, only the static network approximations
need to be transported. Each edge of the zone lifts, and so does every point
inside. The tolerance term from averaging uses χ; it can only relax as we
descend.
-/

open Zoom
variable [Zoom]

section zone
variable {x : ↑z[Plane]} {x' : ↓z[Plane]}

lemma lift_zone (h : ↓z[Zone x']) : ∃ x, ↑z[Zone x] ∧ x ↡ x' := by
  have hle : x'.1 ≤ 16 - (x'.2 - 1) ^ 2 := le_sub_iff_add_le.mpr h.2
  obtain ⟨y, hy, py⟩ := (Rel.ofNat 4).neg.lift_uIcc (.ofNat 4)
    (mem_uIcc.mpr (.inl (abs_le.mp ↓z[h.strip])))
  obtain ⟨a, ha, pa⟩ := Rel.zero.lift_uIcc ((Rel.ofNat 16).sub (py.pow 2))
    (mem_uIcc.mpr (.inl ⟨h.1, hle⟩))
  rw [uIcc_of_le (by norm_num)] at hy
  rw [uIcc_of_le (sub_nonneg.mpr (↑z[(strip y).mpr] (abs_le.mpr hy)))] at ha
  refine ⟨(a, y + 1), ⟨ha.1, ?_⟩, pa.prod ?_⟩
  · simpa only [d, add_sub_cancel_right] using le_sub_iff_add_le.mp ha.2
  · simpa using py.add .one

lemma copies : Copied ↑z[square] ↓z[square] ∧ Copied ↑z[P] ↓z[P] := by
  have t := Copied.snd.sub_const .one
  have h : Copied ↑z[d] ↓z[d] := .add .fst (t.pow 2)
  have jh : Copied ↑z[j] ↓z[j] := .mul (h.sub_const .one) (h.sub_const (.ofNat 9))
  have eh : Copied ↑z[e] ↓z[e] :=
    .mul (Copied.snd.sub_const (.ofNat 2)) ((t.pow 2).sub_const (.ofNat 9))
  have bh : Copied ↑z[b] ↓z[b] := t.mul (.add .fst (eh.pow 2))
  have sq := (jh.pow 2).add (bh.pow 2)
  have c : normer ↡ normer := by
    simp only [normer, weight_zero]
    exact ((Rel.ofNat 16).mul (((Rel.ofNat 16).pow 2).pow 8)).inv (by positivity)
  exact ⟨sq, .mul (.mul (.const c) jh) (sq.pow 4)⟩

private lemma lift_χ : ∃ y, ↑z[χ ≤ y] ∧ y ↡ χ := by
  obtain ⟨t, h, p⟩ := lift_clogN
  unfold χ
  refine ⟨_, ?_, p.crpow ↓z[clogN_pos.ne'] _⟩
  have hp := p.pos ↓z[clogN_pos]
  let := big
  rw [neg_div, crpow_neg, crpow_neg]
  exact inv_anti₀ (crpow_pos hp.ne' _) (crpow_le_crpow hp.le h (by norm_num))

lemma lift_tol (p : x ↡ x') (n) : ∃ y, ↑z[tol n x ≤ y] ∧ y ↡ tol n x' := by
  obtain ⟨t, h, e⟩ := lift_χ
  exact ⟨_, add_le_add le_rfl (pow_le_pow_left₀ ↑z[χpos.le] h _),
    (((copies.1.value p).csqrt.pow n).mul p.cmag).add (e.pow 9)⟩
end zone

lemma slack_descend {r : ↑z[𝓡]} {r' : ↓z[𝓡]} {f : ↑z[Plane → 𝓡]} {f' : ↓z[Plane → 𝓡]}
    (p : r ↡ r') (hp : 0 < r) (pf : Copied f f')
    (h : ↑z[∀ x, Zone x → Patch.Slack r f x]) :
    ↓z[∀ x, Zone x → Patch.Slack r' f' x] := by
  intro x' hx'
  obtain ⟨x, hx, q⟩ := lift_zone hx'
  have pass (n) (v v') (t : v ↡ v')
      (hv : ↑z[|v| ≤ r / 2 * tol n x]) :
      ↓z[|v'| ≤ r' / 2 * tol n x'] := by
    obtain ⟨y, hy, w⟩ := lift_tol q n
    exact t.abs.le ((p.div (.ofNat 2) two_ne_zero).mul w)
      (hv.trans (mul_le_mul_of_nonneg_left hy (half_pos hp).le))
  obtain ⟨u, v, w⟩ := h x hx
  have pp := copies.2
  have a : ((1, 0) : Plane) ↡ ((1, 0) : Plane) := Rel.one.prod Rel.zero
  have z : ((0, 1) : Plane) ↡ ((0, 1) : Plane) := Rel.zero.prod Rel.one
  exact ⟨pass _ _ _ ((pf.value q).sub (pp.value q)) u,
    pass _ _ _ (((pf.cd a).value q).sub ((pp.cd a).value q)) v,
    pass _ _ _ (((pf.cd z).value q).sub ((pp.cd z).value q)) w⟩

lemma radius_descend {r : ↑z[𝓡]} {r' : ↓z[𝓡]} {n} (p : r ↡ r')
    (h : ↑z[r ∈ Ioc (0 : 𝓡) (Sat.radius .arch n)]) (f : ↑z[1 ≼ₐ r]) :
    ↓z[r' ∈ Ioc (0 : 𝓡) (Sat.radius .arch n) ∧ 1 ≼ₐ r'] := by
  have q : Sat.radius .arch n ↡ Sat.radius .arch n :=
    ((Rel.ofNat 2).pow _).inv (by positivity)
  have g := Rel.one.arch p f
  have hn : r' ≠ 0 := ↓z[by ctrop [g]]
  exact ⟨⟨lt_of_le_of_ne (p.nonneg h.1.le) (Ne.symm hn), p.le q h.2⟩, g⟩

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
