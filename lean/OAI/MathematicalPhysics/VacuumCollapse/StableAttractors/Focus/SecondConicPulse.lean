module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondConicTry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI

/-!
# A single localized pulse

Produce a pair of probes, leading term prescribed by blending the two
basis polarizations, localized with a bump in label space. Allow any
fixed nonzero frequency factor; the negative case is achieved by
conjugating and multiplying by i, i.e., simply swapping the probes.
Main theorem: `Pulse.play`, used both for aiming (at a regular event)
and to produce waves for the linearized jet gate.

Two bookkeeping tools: `envelope` (bump at arbitrary center and
width) and `Alt` (equivalent frequency).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
set_option synthInstance.maxSize 512

open Set Filter Topology
open scoped Accelerate

open scoped Dominance

open Veil ER

/-! ### Equivalent positive scales -/

variable {K L : Scale}

/-- Scales comparable up to constant factors. -/
structure Alt (K L : Scale) : Prop where
  lo : ordinary.Dom K.val L.val
  hi : ordinary.Dom L.val K.val

namespace Alt

lemma flip (h : Alt K L) : Alt L K := ⟨h.hi, h.lo⟩

lemma mag (h : Alt K L) : K.Mag 1 L.val := by
  dominance only [h.lo, h.hi]

variable (h : Alt K L)
include h

lemma dom {E : Type} [Norm E] {x : ℋ E} {y : ℋ ℝ} (hx : L.g.Dom x y) :
    K.g.Dom x y := by
  intro ε hε
  have he : Ev (L.val ^ (ε/2) ≤ K.val ^ ε) := by dominance only [h.mag, hε]
  exact ((hx (ε/2) (half_pos hε)).and he).mono fun hx' =>
    hx'.1.trans (mul_le_mul_of_nonneg_right hx'.2 (abs_nonneg _))

lemma bd {E : Type} [Norm E] {x : ℋ E} {a : ℝ} (hx : L.Bd a x) : K.Bd a x := by
  intro b hb
  obtain ⟨m, ham, hmb⟩ := exists_between hb
  have he : Ev (L.val ^ m ≤ K.val ^ b) := by dominance only [h.mag, hmb]
  exact ((hx m ham).and he).mono fun hx' => hx'.1.trans hx'.2

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {n : ℕ}

lemma mod (hf : Tail.CMod L n f) : Tail.CMod K n f := by
  obtain ⟨r, ⟨b, hb⟩, he⟩ := hf
  exact ⟨r, ⟨b, h.bd hb⟩, he⟩

lemma neg (hf : Tail.CNeg L n f) : Tail.CNeg K n f := by
  obtain ⟨r, hb, he⟩ := hf
  exact ⟨r, fun b => h.bd (hb b), he⟩

lemma sym {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} (hf : L.g.Sym k f x c s) :
    K.g.Sym k f x c s := ⟨hf.uc, fun w hw _ => h.dom (hf.bound w hw)⟩

end
end Alt

variable {c : Source.Config} {j : Job c} {b b' : ℝ}

lemma Alt.harp {u : ℋ (Harp j)} (h : Alt K L) (hu : Harp.OK j L b u) :
    Harp.OK j K b u :=
  {hu with sym := fun i k x hx => h.sym (hu.sym i k x hx)}

section
variable (h : Alt K L) {p : ℋ Probe}
include h

lemma Alt.plus {n} (hp : Probe.Plus j L n p) : Probe.Plus j K n p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, fun d => h.mod (hq d), he⟩

lemma Alt.good (hb : b ≤ b') (hp : Probe.Good j L b p) : Probe.Good j K b' p := by
  refine ⟨hp.lin, hp.periodic, hp.profile, fun n => h.mod (hp.msg n), h.neg hp.force,
    h.mod hp.metric, h.mod hp.tail, hp.below, ?_, ?_⟩
  · intro x hx
    refine ((h.sym (hp.cost x hx)).cost ?_).mono ?_
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      dominance only [h.mag]
    · dominance only [h.mag]
  · intro e he x hx haw σ
    obtain ⟨r, hr, hd⟩ := haw
    have ha : Job.Away (j.vertices b) x := by
      refine ⟨r, hr, hd.mono fun h' y hy => h' y ?_⟩
      obtain ⟨i, m, t, h₁, h₂⟩ := hy
      exact ⟨i, m, t, h₁, h₂.trans hb⟩
    refine (h.sym (hp.dark e (hb.trans_lt he) x hx ha σ)).mono ?_
    dominance only [h.mag]

lemma Alt.leading {r : ℋ Probe} {A : ℋ (Pt → Ten ℂ)} {w : ℝ} {i : j.Id}
    (he : Ev (L.val = K.val * w))
    (hp : Probe.Leading j L 1 i p r A) : Probe.Leading j K w i p r A := by
  intro x hx hx'
  refine ((h.sym (hp x hx hx')).mono ?_).congr ?_
  · unfold a
    dominance only [h.mag]
  · exact he.mono fun e => by rw [mul_one, e]

end

lemma alt (K : Scale) {w : ℝ} (hw : 0 < w) :
    ∃ L : Scale, Alt K L ∧ Ev (L.val = K.val * w) := by
  have h (r : ℝ) : Ev (r ≤ K.val * w) :=
    (K.large (r/w)).mono fun h => (div_le_iff₀ hw).mp h
  let L : Scale := {
    val := max 2 (K.val * w)
    one_lt := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    large r := (h r).mono fun h => le_max_of_le_right h }
  have he : Ev (L.val = K.val * w) := (h 2).mono fun h => max_eq_right h
  exact ⟨L, ⟨by dominance only [he, hw], by dominance only [he]⟩, he⟩

/-! ### Changing sign by swapping probes -/

namespace Flip

def f (z : ℂ) : ℂ := Complex.I * star z

lemma invol (z : ℂ) : f (f z) = z := by
  simp only [f, star_mul', starRingEnd_self_apply, Complex.star_def, Complex.conj_I, ← mul_assoc,
    mul_neg, Complex.I_mul_I, neg_neg, one_mul]

def op : ℂ →L[ℝ] ℂ := Complex.I • Complex.conjCLE.toContinuousLinearMap

open Focus.Probe

lemma swap (freq : ℝ) (i : j.Id) (p r : Probe) (x : Pt) (m : IdS) :
    unphase j (-freq) i r p x m = f (unphase j freq i p r x m) := by
  have e : duo j r p x m = f (duo j p r x m) := by apply Complex.ext <;> simp [duo, f]
  simp only [unphase, Pi.smul_apply, smul_eq_mul, e, f, Complex.star_def, map_mul,
    ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

lemma leading {p r : ℋ Probe} {A A' : ℋ (Pt → Ten ℂ)} {w : ℝ} {i : j.Id}
    (hp : Leading j K w i p r A)
    (hA : Ev (∀ x m, A' x m = f (A x m))) : Leading j K (-w) i r p A' := by
  intro x hx hx'
  refine Gauge.Sym.pi fun m => (((hp x hx hx').apply m).clm op).congr ?_
  exact hA.mono fun h => Eventually.of_forall fun y => by
    simp only [Pi.sub_apply, mul_neg, swap, h, map_sub]
    rfl

end Flip

namespace Pulse
open scoped Price VPrice

/-! ### Packet production -/

public lemma dec_nominal {v : j.Venue} (hv : v.Sound) {i : j.Id} {x : Pt}
    (hx : x ∈ (j.beam i).punct j.G 0) : (j.beam i).dec x = (j.beam i).o :=
  dist_le_zero.mp (((hv.beam i).mono (by price only [hv.pos])).mem hx).2

local notation "Pair" => (Fin 2 → ℂ)

/-- Leading wave with a label-space bump. -/
@[expose] public def packet (v : j.Venue) (i : j.Id) (y : Pt) (d : ℝ) (z : Pair)
    (x : Pt) : Ten ℂ :=
  envelope d y ((j.beam i).dec x) • blend (v.amp i x) z

lemma flip (v : j.Venue) (i : j.Id) (y : Pt) (d : ℝ) (z : Pair) (x : Pt) (m : IdS) :
    packet v i y d z x m = Flip.f (packet v i y d (Complex.I • star z) x m) := by
  suffices e : packet v i y d (Complex.I • star z) x m = Flip.f (packet v i y d z x m) by
    rw [e, Flip.invol]
  rw [packet, packet, blend.smul, blend.conj]
  simp [Flip.f, mul_left_comm]

def factor (z : Pair) (k : ℤ) : Pair :=
  if k = 1 then z else if k = -1 then star z else 0

def harp (j : Job c) (y : Pt) (d : ℝ) (z : Pair) : Harp j :=
  fun _ k x => envelope d y x • factor z k

lemma reality (z : Pair) (k : ℤ) : factor z (-k) = star (factor z k) := by
  unfold factor
  split_ifs <;> first | omega | simp

lemma strum (v : j.Venue) (i : j.Id) (y : Pt) (d : ℝ) (z : Pair) :
    v.strum (harp j y d z) i 1 = packet v i y d z := by
  funext x
  unfold Job.Venue.strum harp packet factor
  rw [ite_eq_left rfl, ← Complex.coe_smul, blend.smul, Complex.coe_smul]

lemma width {o x : Pt} (hx : dist x o ≤ b / 2) :
    |x 0 - o 0| ≤ b ∧ len (X.tail x - X.tail o) ≤ b := by
  have hb : dist x o ≤ b := by price only [dist_nonneg (x := x) (y := o), hx]
  refine ⟨?_, (len_le _).trans ?_⟩
  · vprice only [hb]
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    have ht : ‖X.tail x - X.tail o‖ ≤ dist x o := by
      rw [dist_eq_norm]; exact X.norm_tail_le (x - o)
    price only [ht, hx, norm_nonneg (X.tail x - X.tail o)]

lemma factor_dom {z : ℋ Pair} {G : Gauge} (hz : G.Dom z 1) (k : ℤ) :
    G.Dom (factor z k) 1 := by
  unfold factor
  split
  · exact hz
  split
  · exact Gauge.Dom.of_norm (by simp only [norm_star]; exact hz.norm)
  · exact Gauge.Dom.const _

variable {v : j.Venue} (hj : j.Testable) (i : j.Id)
    (hb : b ∈ Ioc 0 (j.w / 8))
    {y : ℋ Pt} (hy : Cv y (j.beam i).o)
    {d : ℋ ℝ} (hd : Ev (d ∈ Ioc 0 (b / 8))) (hd' : K.g.Dom d⁻¹ 1)
    {z : ℋ (Fin 2 → ℂ)} (hz : K.g.Dom z 1)
include hj hb hy hd hd' hz

lemma ok : Harp.OK j K (b/2) (harp j y d z) where
  smooth _ _ := Ev.all fun _ _ => (envelope_reg d y _).smul contDiffAt_const
  real _ _ := Ev.all fun x _ => by rw [harp, harp, reality, star_smul, star_trivial (envelope ..)]
  mean _ := Ev.all fun x _ => by simp [harp, factor]
  support i' k e he := by
    have hc : i' = i := Fin.ext (by have := hj.count; omega)
    subst i'
    have hy' : Ev (dist y (j.beam i).o < b/8) :=
      hy.ev (Metric.ball_mem_nhds _ (by price only [hb.1]))
    refine (hd.and hy').mono fun h x _ hx => width ?_
    have hn : envelope d y x ≠ 0 := fun hn => hx (by rw [harp, hn, zero_smul])
    vprice only [h.2, h.1.2, he, envelope_support h.1.1 hn]
  sym _ k x _ := by
    refine ((envelope_sym y x (fun _ => hd')).smul (.const (factor_dom hz k))).mono ?_
    dominance only

variable [c.Ready] (hv : v.Sound) (n : ℕ) {w : ℝ}
include hv

open Focus.Probe

lemma positive (hw : 0 < w) :
    ∃ p r : ℋ Probe, Good j K b p ∧ Good j K b r ∧ Plus j K n p ∧ Plus j K n r ∧
      Leading j K w i p r (packet v i y d z) := by
  obtain ⟨L, h, e⟩ := alt K hw
  have hu := h.flip.harp (ok hj i hb hy hd hd' hz)
  obtain ⟨p, r, hp, hr, hp', hr', hlead⟩ := probing hj hv (by price only [hb.1])
    (by price only [hb.1, hb.2]) hu n i
  have hle : b/2 ≤ b := by price only [hb.1]
  simp only [strum] at hlead
  exact ⟨p, r, h.good hle hp, h.good hle hr, h.plus hp', h.plus hr', h.leading e hlead⟩

/-- Play the localized packet. Parameters (above): aperture `b`, center
`y` infinitesimally near the nominal label, width `d` not too narrow
(inverse costs at most a subpower of `K`), blending coefficients `z`
with at most subpower cost, number `n` of primitives required on the source,
and fixed nonzero carrier factor `w`. -/
public theorem play (hw : w ≠ 0) :
    ∃ p r : ℋ Probe, Good j K b p ∧ Good j K b r ∧ Plus j K n p ∧ Plus j K n r ∧
      Leading j K w i p r (packet v i y d z) := by
  rcases hw.lt_or_gt with hw | hw
  · have h : K.g.Dom (Complex.I • star z) 1 :=
      Gauge.Dom.of_norm (by
        simp only [norm_smul, Complex.norm_I, norm_star, one_mul]; exact hz.norm)
    obtain ⟨p, r, hp, hr, hp', hr', hl⟩ := positive hj i hb hy hd hd' h hv n (neg_pos.mpr hw)
    refine ⟨r, p, hr, hp, hr', hp', ?_⟩
    rw [← neg_neg w]
    exact Flip.leading hl (Ev.all (flip _ _ _ _ _))
  · exact positive hj i hb hy hd hd' hz hv n hw

end Pulse

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
