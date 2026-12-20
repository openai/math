module
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawTwo
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

/-!
# Put estimate on hatted intervals

This bound is single-index, for any coded slice. For fixed hat slot
width u, compare the put there with the put of the upper endpoint of
the input slice. We test by evaluation at width v≥u. The radix arrow
is sharp; the corresponding depth gives the put strike on the slot
at width u.

The bound is strong enough even when u co-varies with the index.
-/

public section

set_option linter.unusedSectionVars false

noncomputable section
open OAI.NumberTheory.BSD.RADCOM Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh}

open Filter Topology

namespace Renew.RawProof
variable [W.Here] {A B X : W.C.Ob}

private theorem shift_same (p : Option Nat.Primes) (t : ℝ) :
    (W.D ((W.place p).shift t A)).Same ((W.D A).shift t) := by
  refine ⟨fun _ => (W.place p).reg_shift t, fun {x} h => ?_⟩
  change W.deg _ x = W.deg _ x + t * len x
  rw [(W.place p).deg_shift t (((W.place p).reg_shift t).mp h), W.place_weight, one_mul]

theorem putShift (a : W.Bundle A) (p : Option Nat.Primes) (t v : ℝ) :
    (W.slope ((W.place p).shift t A)).put v = (W.slope A).put (v-t) := by
  rw [(a.shift _ _).slope_put,a.slope_put,(shift_same p t).H, Deg.H_shift,
    Place.d_shift,Place.r_shift,W.place_weight]
  ring

private theorem hi_full (n : W.Neutral X) (p : Nat.Primes) (t : ℝ) :
    W.hi ((W.place p).shift t X) t = (W.η.ob ((W.place p).shift t X)).full := by
  change (W.D _).hi _ = _
  rw [(shift_same (some p) t).hi, Deg.hi_shift, sub_self, Place.eta_shift]
  exact n.bundle.lower_iff_hi.mp n.lower

/-- Pull back a neutral evaluation through a sharp radix of upper depth d.
It hits the HN prefix at -d, bounding the prefix corank. -/
private theorem hi_corank {p : Nat.Primes} {f g : W.C.Arr} {lo d : ℝ}
    (hf : (W.place p).Sharp A B f lo d) (n : W.Neutral X) (hg : g :ₒ X ⟶ B) :
    W.r A - len (W.hi A (-d)) ≤ W.r B - len (W.η.arr g).im := by
  let k := (g ⊚ (W.place p).incoming d X).into f
  have hk : k :ₒ (W.place p).shift (-d) X ⟶ A := by unfold k; wt
  have e : f ⊚ k = g ⊚ (W.place p).incoming d X := by
    apply Arr.comp_into hf.mono (by wt)
    rw [Arr.im_comp]
    exact ((W.place p).map_power_le d hg).trans hf.upper
  have eta : W.η.arr f ⊚ W.η.arr k = W.η.arr g := by
    rwₒ [← W.η.arr_compT,e,W.η.arr_compT,(W.place p).eta_incoming hf.hi_nonneg,Arr.comp_id]
  have le := (W.integral_eta (n.bundle.shift ..) hf.source hk).map_hi (-d)
  rw [hi_full n p, Arr.map_full (W.η.arr_on hk).src] at le
  rw [hf.r_eq, ← eta, Arr.len_im, hf.generic.mono.len_comp (by wt), ← Arr.len_im]
  exact sub_le_sub_left (len_mono le) _

private theorem step (a : W.Bundle A) (u v : ℝ) :
    (W.slope A).put u - (W.slope A).put v ≤
      (u - v) * (W.r A - len (W.hi A u)) := by
  have o := a.good.hi_opt u
  have test := a.good.score_le_H v o.1
  rw [a.slope_put, a.slope_put, ← o.2]
  unfold hi Deg.score at *
  linarith only [test]

private theorem telescope {f : ℝ → ℝ} {v m : ℝ}
    (hm : 0 < m) (step : ∀ x, v ≤ x → f x ≤ f (x+m)) (l : Tendsto f atTop (𝓝 0)) :
    f v ≤ 0 := by
  have seq : Tendsto (fun n : ℕ => v + n * m) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hm)
  refine ge_of_tendsto' (l.comp seq) (fun n => show f v ≤ f (v + n*m) from ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact ih.trans (step _ (le_add_of_nonneg_right (by positivity)))

end Renew.RawProof

open Renew.RawProof
namespace PhaseRF.Ready
variable [EvalTheory] [W.Here] [W.Scaled] [W.TorComplete]
    [InputThm] [KernelTheory] [PrSlotTheory] [C08.SectionTheory] [HatTheory]
    {S : GoodSet} {G : QGroup} {F F' : PhaseRF W S G}
    {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
    (h : F.Ready R) {s : W.C.Slice} (c : Coded R.rotor.action s)
    {p q : Nat.Primes} {b d u v w : ℝ} {B A : Box} {P : Profile G}
variable (mP : F.Mark B P) (hp : p ∈ S)
include h c mP hp

local notation "X" => fun z => Slice.obj (F.hatSlice R s B P z)

private theorem corank (hu : u ≤ v) (hv : 0 ≤ v) :
    W.r (X u) - len (W.hi (X u) (-(B.highDepth p (v-u)))) ≤
      F.fam.ρ * ((hiLaw s).put (-(v-P.mass)) - (hiLaw s).put (-v)) := by
  have sh := h.rawProfileSharp c mP hp hu
  have ev := (h.span_eval c mP v).over
  refine (hi_corank sh (h.gammaPlain c v).neutral ev.obj).trans ?_
  refine ((ev.map W.η).target_deficit).trans ?_
  rw [← (h.hatted c mP v).sat.r_mid, h.rMid c mP,
    (h.gammaHatted c v).hi]
  change _ - len (F.evaluated R B P v s.host (W.η.slice s).hi) ≤ _
  rw [h.hats.len_evaluated mP v c.hi,max_eq_left hv,c.sat.cap_hi,c.sat.cap_hi]
  exact le_of_eq (by ring)

private theorem putEstimate' (hu : u ≤ v) (hv : 0 ≤ v)
    {m : ℝ} (hm : 0 < m) (hm' : P.mass ≤ m) :
    (W.slope (X u)).put (-B.highDepth p (v-u)) ≤
      (m * B.nuHi * F.fam.ρ) * (hiLaw s).put (-(v-m)) := by
  let g (x : ℝ) := -B.highDepth p (x-u)
  let f (x : ℝ) := (W.slope (X u)).put (g x) -
      (m * B.nuHi * F.fam.ρ) * (hiLaw s).put (-(x-m))
  refine sub_nonpos.mp (telescope (f := f) (v := v) hm ?_ ?_)
  · intro x hx
    have est := step (h.hatted c mP u).sat.obj (g x) (g (x+m))
    rw [show g x - g (x+m) = m * B.nuHi by dsimp [g,Box.highDepth]; ring] at est
    have cor := h.corank c mP hp (hu.trans hx) (hv.trans hx)
    have ineq := est.trans <| mul_le_mul_of_nonneg_left
      (cor.trans (mul_le_mul_of_nonneg_left (sub_le_sub ((hiLaw s).put_monotone
        (show -(x-P.mass) ≤ -(x-m) by linarith)) le_rfl) h.ρ_pos.le))
      (mul_nonneg hm.le B.nuHi_pos.le)
    dsimp only [f]
    rw [add_sub_cancel_right]
    linarith only [ineq]
  · have shift (a : ℝ) : Tendsto (fun x => x-a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have lg : Tendsto g atTop atBot := tendsto_neg_atTop_atBot.comp
      ((tendsto_atTop_add_const_right _ _ (shift u)).atTop_mul_const B.nuHi_pos)
    have k := ((W.slope (X u)).put_tail.comp lg).sub
      (((hiLaw s).put_tail.comp (tendsto_neg_atTop_atBot.comp (shift m))).const_mul
        (m * B.nuHi * F.fam.ρ))
    rw [mul_zero,sub_zero] at k
    exact k

/-- Negative tail estimate on any hatted representative at width u.
The step m is arbitrary positive at least the profile mass
(in particular no argument by cases at mass zero). -/
theorem putEstimate (hu : u ≤ v) (hv : 0 ≤ v)
    {m : ℝ} (hm : 0 < m) (hm' : P.mass ≤ m) {t}
    (ht : Hatted (F.PS B P u) (F.hat R B P u) s t) :
    (W.slope t.obj).put (-B.highDepth p (v-u)) ≤
      (m * B.nuHi * F.fam.ρ) * (hiLaw s).put (-(v-m)) := by
  obtain ⟨_, hf, iso⟩ := ht.exists_iso (h.hatted c mP u)
  rw [W.slope_iso ht.sat.obj hf iso]
  exact h.putEstimate' c mP hp hu hv hm hm'

omit c hp in
theorem rawNegative (w : ℝ)
    {ι : Type*} {U : Ultrafilter ι} {b : ι → ℝ} (hb : Tendsto b U atTop)
    {s t : ι → W.C.Slice} (boost : Boosted U b s)
    (code : ∀ᶠ i in U, Coded R.rotor.action (s i))
    (adm : Adm U (fun _ => W) (fun i => (W.place none).shift (b i) (s i).obj))
    (hat : ∀ᶠ i in U,
      Hatted (F.PS B P (w+b i)) (F.hat R B P (w+b i)) (s i) (t i)) :
    ∀ ε : ℝ, 0 < ε → ∃ a, ∀ᶠ i in U, (W.slope (t i).obj).put a ≤ ε := by
  intro ε hε
  obtain ⟨p,hp⟩ := S.exists_mem
  let m := max 1 P.mass
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let k := m * B.nuHi * F.fam.ρ
  have hk : 0 < k := mul_pos (mul_pos hm B.nuHi_pos) h.ρ_pos
  have pos := half_pos (div_pos hε hk)
  obtain ⟨x,hx⟩ := adm.ui.2 _ pos
  let z := max w (x+m)
  refine ⟨-B.highDepth p (z-w), ?_⟩
  filter_upwards [code, hat, hb.eventually (eventually_ge_atTop (-z)), hx,
    (boost (-x)).eventually (gt_mem_nhds pos)] with i c t' hi a bnd
  have est := h.putEstimate c mP hp
    (show w + b i ≤ z + b i by gcongr; exact le_max_left ..) (by linarith)
    hm (le_max_right ..) t'
  rw [add_sub_add_right_eq_sub] at est
  refine est.trans ((le_div_iff₀' hk).mp ?_)
  have le : -(z+b i-m) ≤ -x - b i := by linarith [show x+m ≤ z from le_max_right ..]
  refine ((hiLaw _).put_monotone le).trans ((c.sat.put_hiLaw_le _).trans ?_)
  rw [← putShift c.sat.obj none, ← add_halves (ε/k)]
  exact add_le_add (le_of_lt bnd) a.2
end PhaseRF.Ready
end OAI.NumberTheory.BSD.RADCOM
