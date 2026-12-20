module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.TraceGap
import OAI.NumberTheory.BSD.RADCOM.ST.PNT

/-!
# Reception upper bound

Tape trace gaps disappear in iterated limit (first low frequency of B,
then large width of tape). Use parcel approximation in the receiving filter.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter Topology

noncomputable section

private abbrev F : Filter (ℕ × ℝ) := atTop.curry atBot

variable {s t : ℝ}

private def band : Band := .ofEll 0 (1/2) (by norm_num) (by norm_num)
private def lower (t : ℝ) (n : ℕ) := band.box (n*(t*2))

private lemma ell (t n) : (lower t n).ell = 1/2 := by simp [lower,band]

private lemma height (ht : 0 < t) (n) : (lower t n).h = n*(t*2) :=
  Band.h_box_of_nonneg _ (by positivity)

private lemma mass (ht : 0 < t) (n) : (lower t n).mass = n*t := by
  rw [Box.mass, height ht, ell]; ring

private def surplus (A : Box) (p : Nat.Primes) (w : ℝ) (B : Box) :=
  (∑ q ∈ B.window A, B.windowDepth A q) - A.highDepth p w

private def Thin (s t : ℝ) (A : Box) : Prop :=
  A.ell ≤ 1/2 ∧ s * Real.exp A.ell < (1/2-A.ell) * (t*2)

private lemma surplus_top (ht : 0 < t) (A : Box) (ha : Thin s t A) (p : Nat.Primes) :
    Tendsto (fun x : ℕ × ℝ => surplus A p (x.1*s) ((lower t x.1).translate x.2)) F atTop := by
  let c := A.nuLo * (1/2-A.ell)
  let d := c * (t*2) - s * A.nuHi
  have e : A.nuHi = A.nuLo * Real.exp A.ell := by
    simp [Band.nuLo,Band.nuHi,Band.ell,←Real.exp_add]
  have hd : 0 < d := by
    unfold d c
    rw [sub_pos, e, mul_left_comm, mul_assoc]
    exact mul_lt_mul_of_pos_left ha.2 A.nuLo_pos
  rw [tendsto_atTop]
  intro b
  refine eventually_curry_iff.mpr ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
    (eventually_gt_atTop (b + c*A.h + A.h * logPrime p * A.nuHi))] with n hn
  have l := (lower t n).tendsto_windowDepth_left A logDensity_pWeight (by
    rw [ell]; exact ha.1)
  rw [ell,height ht] at l
  have he : b + A.highDepth p (n*s) < c * (n*(t*2) - A.h) := by
    dsimp only [Box.highDepth]
    dsimp only [d] at hn
    linarith only [hn]
  exact (l.eventually (lt_mem_nhds he)).mono (fun _ h => le_sub_iff_add_le.mpr h.le)

variable {W : Coh} [W.Here] [BackAPI] [BackLocal] [DrumAPI]
  {D : Drum W}

private def sbox (t : ℝ) (x : ℕ × ℝ) := (lower t x.1).translate x.2

variable {V : Thread W} {a : ℝ} (h : D.Good) (v : D.Coherent V a)
include h v

private lemma trace_cost_zero (hs : 0 < s) (t : ℝ) :
    Tendsto (fun x : ℕ × ℝ => W.cost (D.T (x.1*s)) (D.traceSlot V (sbox t x) (x.1*s)))
      F (𝓝 0) :=
  Tendsto.curry
    (f := fun (n : ℕ) z => W.cost (D.T (n*s)) (D.traceSlot V (sbox t (n,z)) (n*s)))
    (Eventually.of_forall (fun n => v.trace_low h (lower t n) (by positivity)))

private lemma gap_zero_thin (hs : 0 < s) (ht : 0 < t) (A : Box) (ha : Thin s t A) :
    Tendsto (fun x : ℕ × ℝ =>
      gap (D.traceSlot V A (x.1*s)) (D.traceSlot V (sbox t x) (x.1*s))) F (𝓝 0) := by
  have c := (trace_cost_zero h v hs t).const_add (D.cost A (V A) 0 + D.dent A)
  have u := surplus_top ht A ha D.p
  have high : ∀ᶠ x in F, A.h ≤ (sbox t x).h := by
    simp only [F, eventually_curry_iff, sbox, Box.h_translate, height ht, eventually_const]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < t*2)).eventually
      (eventually_ge_atTop A.h)
  have win : ∀ᶠ x in F, ∀ p ∈ (sbox t x).window A, D.PaidTrace V p :=
    eventually_curry_iff.mpr (Eventually.of_forall fun n =>
      (lower t n).eventually_window_left A (v.paidTrace h))
  refine squeeze_zero' (Eventually.of_forall (fun _ => gap_nonneg ..)) ?_ (c.div_atTop u)
  filter_upwards [u.eventually (eventually_gt_atTop 0), high, win] with x hx hy hz
  exact (le_div_iff₀' hx).mpr (trace_charge h v.toStitched (by positivity) hy hz)

private lemma gap_zero (hs : 0 < s) (ht : s < t) (A : Box) :
    Tendsto (fun x : ℕ × ℝ =>
      gap (D.traceSlot V A (x.1*s)) (D.traceSlot V (sbox t x) (x.1*s))) F (𝓝 0) := by
  have e : ∀ᶠ l in 𝓝 (0:ℝ), l < 1/2 ∧ s * Real.exp l < (1/2-l) * (t*2) :=
    (gt_mem_nhds (by norm_num)).and (((isOpen_lt (by fun_prop : Continuous (fun l => s * Real.exp l))
      (by fun_prop : Continuous (fun l => (1/2-l) * (t*2)))).eventually_mem) (by simp; linarith))
  obtain ⟨δ,hd,thin⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp e
  obtain ⟨ι,_,C,hC,small⟩ := A.exists_split_fine hd
  have th (i) : Thin s t (C i) := by
    obtain ⟨e₁,e₂⟩ := thin (show (C i).ell ∈ Metric.closedBall 0 δ from
      by simpa [abs_of_pos (C i).ell_pos] using small i)
    exact ⟨e₁.le,e₂⟩
  exact squeeze_zero (fun _ => gap_nonneg ..) (fun _ => v.trace_split h hC ..)
    (by simpa using tendsto_finsetSum Finset.univ (fun i _ =>
      gap_zero_thin h v hs (hs.trans ht) (C i) (th i)))

private lemma approximants (hs : 0 < s) (ht : s < t) :
    ∃ f, Tendsto f F (D.listen V s s) ∧ ∀ᶠ x in F, len (f x) ≤ D.ρ * t * a := by
  have npos : ∀ᶠ x in F, (1:ℝ) ≤ (x.1:ℝ) :=
    eventually_curry_iff.mpr ((eventually_ge_atTop 1).mono fun _ hn =>
      Eventually.of_forall fun _ => by exact_mod_cast hn)
  have sw := npos.mono (fun _ hn => le_mul_of_one_le_left hs.le hn)
  have reg (x : ℕ × ℝ) := v.reg_trace h (sbox t x) (x.1*s)
  have tc := trace_cost_zero h v hs t
  refine ⟨(fun x : ℕ × ℝ => D.parcel (x.1*s) s (D.traceSlot V (sbox t x) (x.1*s))),
    tendsto_listen.mpr ⟨?_,?_,?_⟩,?_⟩
  · exact sw.mono (fun x hx => h.reg_parcel hs.le hx (reg x))
  · exact squeeze_zero' (sw.mono (fun x hx =>
        (h.reg_parcel hs.le hx (reg x)).cost_nonneg (h.neutral s)))
      (sw.mono (fun x hx => h.cost_parcel hs.le hx (reg x))) tc
  · intro B d hd
    exact squeeze_zero' (Eventually.of_forall fun _ => h.miss_nonneg hd)
      (sw.mono (fun x hx => h.miss_parcel hs.le hx (reg x) v.toStitched B hd))
      (by simpa using tc.add ((gap_zero h v hs ht B).const_mul d))
  · filter_upwards [npos] with x hx
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hx)
    apply (v.len_parcel h (sbox t x) hs.le x.1).trans
    rw [sbox, Box.mass_translate, mass (hs.trans ht)]
    exact le_of_eq (by ring)

end

public theorem reception [BackAPI] [BackLocal] [DrumAPI] : Reception where
  least h V w s := by
    obtain ⟨X,x,_⟩ := h.receiver_compact V w s
    exact ⟨X,x⟩
  upper {W _ D} h {V a} v {s} hs := by
    obtain ⟨X,x,l⟩ := h.receiver_compact V s s
    refine ⟨X,x.1,?_⟩
    have c : Continuous (fun t => D.ρ * t * a) := by fun_prop
    refine ge_of_tendsto (c.continuousWithinAt (s := Set.Ioi s)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨_,m,r⟩ := approximants h v hs ht
    refine le_of_not_gt fun e => ?_
    obtain ⟨_,k⟩ := (eventually_curry_iff.mp (r.and (m.eventually (l _ e)))).exists
    obtain ⟨_,u,w⟩ := k.exists
    exact u.not_gt w

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
