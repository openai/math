module

public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
public import OAI.NumberTheory.BSD.Cat.Form.Metric
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.Cat.Form.Complete
import OAI.NumberTheory.BSD.Cat.Form.Pole
import OAI.NumberTheory.BSD.Cat.Form.Slope
import OAI.NumberTheory.BSD.C03.Form.Transport
import OAI.NumberTheory.BSD.Cat.Ultra.Corr
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Prob.Law.Limits
import OAI.NumberTheory.BSD.Prob.Degree.Law
import Mathlib.Tactic.DeriveFintype

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Corr Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

private lemma chain_of_form {A : AC} (hc : ∀ X, CompleteSpace (A.Form X)) :
    A.ChainComplete := by
  constructor
  intro X L hL hb
  have hm : Monotone (fun n => (L n).mass) := fun _ _ h => Form.mass_mono (hL h)
  have hcm := (tendsto_atTop_ciSup hm hb).cauchySeq
  have he (i j : ℕ) (h : i ≤ j) : edist (L i) (L j) = edist (L i).mass (L j).mass := by
    rw [Form.edist_of_le (hL h), edist_comm, edist_dist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hm h))]
  have hcL : CauchySeq L := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := EMetric.cauchySeq_iff.mp hcm ε hε
    refine ⟨n, fun i hi j hj => ?_⟩
    rcases le_total i j with h|h
    · exact (he i j h).trans_lt (hn i hi j hj)
    · rw [edist_comm]
      exact (he j i h).trans_lt (hn j hj i hi)
  obtain ⟨M,hM⟩ := cauchySeq_tendsto_of_complete hcL
  exact ⟨M, fun i => ge_of_tendsto hM ((eventually_ge_atTop i).mono fun _ h => hL h),
    (Form.continuous_mass.tendsto M).comp hM⟩

variable {ι : Type*} {u : Ultrafilter ι}

/-- Diagonalization for countably many errors tending to zero. -/
private lemma diagonal [UFree u] {τ : Type} [Finite τ]
    (f : τ → ℕ → ℕ → ι → ℝ) (hf : ∀ t m n, Tendsto (f t m n) u (𝓝 0)) :
    ∃ d : ι → ℕ, Tendsto d u atTop ∧
      ∀ t m, Tendsto (fun i => f t m (d i) i) u (𝓝 0) := by
  obtain ⟨b, -, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (n : ℕ) : ∀ᶠ i in (u : Filter ι), ∀ t (m : Fin n), ‖f t m n i‖ < b n := by
    simp only [eventually_all]
    intro t m
    exact (hf t m n).norm.eventually_lt_const (by rw [norm_zero]; exact hp n)
  obtain ⟨d,hd,hg⟩ := UFree.diagonal h
  refine ⟨d, hd, fun t m => squeeze_zero_norm' ?_ (ht.comp hd)⟩
  filter_upwards [hg, hd.eventually (eventually_gt_atTop m)] with i hi hmi
  exact (hi t ⟨m, hmi⟩).le

private def tail (L : Law) (k : ℕ) : ℝ :=
  L.call k + L.put (-k)

private lemma tail_tendsto_zero (L : Law) : Tendsto (tail L) atTop (𝓝 0) := by
  unfold tail
  simpa only [Function.comp_def, zero_add] using
    (L.call_tendsto.add (L.put_tendsto.comp tendsto_neg_atTop_atBot)).comp
      tendsto_natCast_atTop_atTop

private lemma tail_law {B : AC} (D : B.Bundle) (k : ℕ) :
    tail D.law k = D.call k + D.put (-k) := by
  rw [tail, Bundle.law, D.closed_D.call_law, D.closed_D.put_law]
  rfl

private lemma tails {B : AC} {X : B.G.Obj} {L : ℕ → B.Form X} (h : CauchySeq L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k, ∀ᶠ n in atTop, tail (L n).bundle.law k < ε := by
  obtain ⟨N,hN⟩ := Form.cauchySeq_iff_paid.mp h (ε / 3) (by positivity)
  obtain ⟨k,hk⟩ := ((tail_tendsto_zero (L N).bundle.law).eventually_lt_const
    (show 0 < ε / 3 by positivity)).exists
  refine ⟨k, (eventually_ge_atTop N).mono fun n hn => ?_⟩
  rw [tail_law] at hk ⊢
  have hc := (hN n hn N le_rfl).call_le Function.injective_id k
  have hp := (hN N le_rfl n hn).put_le Function.surjective_id (-k)
  linarith only [hc, hp, hk]

variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {X : B.G.Obj} (P : Transport u A B) (L : ℕ → B.Form X)

/-- Lift each bundle, and lift the transitions as correspondences, recovering
their prices. Not trying to lift as arrows. -/
private structure Lifts where
  D : ℕ → ∀ i, (A i).Bundle
  l : ∀ n, P.Link (D n) (L n).bundle
  R : ∀ m n i, Corr (D m i).fiber (D n i).fiber
  h : ∀ m n, ((l m).prod (l n)).Recover (fun i => (R m n i).cut) (diag X).cut

private lemma lifts_nonempty [P.IsOnto]
    (h : ∀ m n, (L m).bundle.Rational (L n).bundle X.id) :
    Nonempty (Lifts P L) := by
  choose D hl using fun n => Transport.lift (P := P) (L n).bundle
  let l n := (hl n).some
  have hg (m n : ℕ) : ((L m).bundle ×ᵦ (L n).bundle).Good (diag X).cut := (h m n).good_graph
  choose G hG using fun m n => ((l m).prod (l n)).lift_recover (hg m n)
  exact ⟨D, l, fun m n i => .ofCut (G m n i), hG⟩

private def err {C : Stage} {x y : C.Obj} (r s : Corr x y) : ℝ :=
  d1 r.cut s.cut

variable {P L}

private lemma corr_eq {V W : ∀ i, (A i).G.Obj} {x y : B.G.Obj}
    {l : P.G.Link V x} {m : P.G.Link W y} {R S r s}
    (h : l.relCorr m R r) (k : l.relCorr m S s) :
    r = s ↔ Tendsto (fun i => err (R i) (S i)) u (𝓝 0) := by
  have t := P.limit.eq_iff h.cut k.cut
  simp only [Pi.one_apply, one_mul] at t
  exact t

namespace Lifts

variable (F : Lifts P L)

private lemma rel (m n) : (F.l m).fiber.relCorr (F.l n).fiber (F.R m n) (diag X) :=
  (F.h m n).rel

set_option backward.isDefEq.respectTransparency false in
private inductive Test where
  | rank | tail | mass | price | left | right | compat
deriving Fintype

/-- Errors that will have limit zero also along a slow diagonal n = n(i). -/
private def error (t : Test) (m n : ℕ) (i : ι) : ℝ :=
  match t with
  | .rank => (F.D n i).law.mass - X.vol
  | .tail => tail (F.D n i).law m - tail (L n).bundle.law m
  | .mass => (F.D n i).mass - (L n).mass
  | .price => (F.D m i ×ᵦ F.D n i).price (F.R m n i).cut -
      ((L m).bundle ×ᵦ (L n).bundle).price (diag X).cut
  | .left => err (F.R 0 n i ;;ₒ (F.R 0 n i).rev) (diag _)
  | .right => err ((F.R 0 n i).rev ;;ₒ F.R 0 n i) (diag _)
  | .compat => err (F.R m n i) (F.R m 0 i ;;ₒ F.R 0 n i)

private lemma tendsto_error (t : Test) (m n : ℕ) :
    Tendsto (F.error t m n) u (𝓝 0) := by
  have sub {f : ι → ℝ} {c : ℝ} (h : Tendsto f u (𝓝 c)) :
      Tendsto (fun i => f i - c) u (𝓝 0) := sub_self c ▸ h.sub_const c
  have hl := (F.l n).tendsto_law
  have r := F.rel 0 n
  cases t with
  | rank =>
    have hm : (L n).bundle.law.mass = X.vol := (L n).bundle.closed_D.mass_law
    exact sub (hm ▸ hl.law_mass)
  | tail => exact sub ((hl.law_call m).add (hl.law_put (-m)))
  | mass => exact sub (F.l n).tendsto_mass
  | price => exact sub (F.h m n).tendsto
  | left =>
    refine (corr_eq (r.trans r.rev) (F.l 0).fiber.rel_diag).mp ?_
    change diag X ;;ₒ (diag X).rev = diag X
    simp
  | right =>
    refine (corr_eq (r.rev.trans r) (F.l n).fiber.rel_diag).mp ?_
    change (diag X).rev ;;ₒ diag X = diag X
    simp
  | compat =>
    exact (corr_eq (F.rel m n) ((F.rel m 0).trans r)).mp (diag_trans (diag X)).symm

variable {F} {d : ι → ℕ} (hc : CauchySeq L)
  (hd : Tendsto d u atTop)
  (he : ∀ t m, Tendsto (fun i => F.error t m (d i) i) u (𝓝 0))

include hc hd he in
private lemma ui_diag : UI u (fun i => F.D (d i) i) := by
  constructor
  · refine ⟨1 + X.vol, ?_⟩
    filter_upwards [(he .rank 0).eventually_lt_const zero_lt_one] with i hi
    exact sub_le_iff_le_add.mp hi.le
  intro ε hε
  obtain ⟨k,hk⟩ := tails hc _ (half_pos hε)
  refine ⟨k, ?_⟩
  filter_upwards [hd.eventually hk, (he .tail k).eventually_lt_const (half_pos hε)]
    with i h₁ h₂
  change tail _ _ - _ < _ at h₂
  change tail (F.D (d i) i).law k ≤ _
  exact (sub_le_iff_le_add.mp h₂.le).trans
    ((add_le_add le_rfl h₁.le).trans_eq (add_halves ε))

variable {Z : B.Bundle} (l : P.Link (fun i => F.D (d i) i) Z)
include l he

include hc hd in
private lemma tendsto_mass : Tendsto (fun m => (L m).mass) atTop (𝓝 Z.mass) := by
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete
    (Form.lipschitz_mass.uniformContinuous.comp_cauchySeq hc)
  have hz := tendsto_nhds_unique
    (l.tendsto_mass.sub (hr.comp hd)) (he .mass 0)
  rw [sub_eq_zero.mp hz]
  exact hr

/-- The diagonal fiber is identified with X. Crucially, this identification
works for the correspondence coming from *each* m, by the compatibility test. -/
private lemma exists_iso :
    ∃ e : X ≅ₒ Z.fiber, ∀ m, (F.l m).fiber.relCorr l.fiber
      (fun i => F.R m (d i) i) e.hom.corr := by
  let r (m : ℕ) : Corr X Z.fiber :=
    (F.l m).fiber.corr l.fiber (fun i => F.R m (d i) i)
  have h (m) : (F.l m).fiber.relCorr l.fiber (fun i => F.R m (d i) i) (r m) := rfl
  obtain ⟨e,he'⟩ := iso_of_orthogonal (r 0)
    ((corr_eq ((h 0).trans (h 0).rev) (F.l 0).fiber.rel_diag).mpr (he .left 0))
    ((corr_eq ((h 0).rev.trans (h 0)) l.fiber.rel_diag).mpr (he .right 0))
  refine ⟨e, fun m => ?_⟩
  have hr : r m = diag X ;;ₒ r 0 :=
    (corr_eq (h m) ((F.rel m 0).trans (h 0))).mpr (he .compat m)
  rw [he', ← diag_trans (r 0), ← hr]
  exact h m

include hc hd in
private lemma paid (e : X ≅ₒ Z.fiber)
    (hr : ∀ m, (F.l m).fiber.relCorr l.fiber (fun i => F.R m (d i) i) e.hom.corr)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ m in atTop, (L m).bundle.Paid Z e.hom a := by
  obtain ⟨N,hN⟩ := Form.cauchySeq_iff_paid.mp hc a ha
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [Bundle.paid_iff_deg, Bundle.coe_le_deg]
  have hg : ((F.l m).prod l).fiber.cut (fun i => (F.R m (d i) i).cut) = e.hom.graph :=
    hr m
  rw [← hg]
  refine ((F.l m).prod l).upper _ _ (fun s hs => ?_)
  filter_upwards [hd.eventually (eventually_ge_atTop N),
    (he .price m).eventually_const_lt (sub_neg.mpr hs)] with i hi hprice
  refine ⟨(F.h m (d i)).all i, ?_⟩
  have h1 : (L m).bundle.mass - a ≤
      ((L m).bundle ×ᵦ (L (d i)).bundle).price (diag X).cut :=
    (hN _ hm _ hi).le_price
  exact (sub_le_sub_iff_right _).mp ((sub_le_sub_left h1 s).trans hprice.le)

include hc hd in
private lemma tendsto : ∃ M, Tendsto L atTop (𝓝 M) := by
  obtain ⟨e,hr⟩ := exists_iso he l
  let M := Z.form.transport e.symm
  refine ⟨M, Form.tendsto_of_graph ?_ (fun a ha => ?_)⟩
  · dsimp only [M]
    rw [Form.mass_transport, Bundle.form_mass]
    exact tendsto_mass hc hd he l
  · have ht : Z.form.bundle.Integral M.bundle e.symm.hom :=
      Form.integral_transport _ _
    have hf : Z.Integral M.bundle e.symm.hom :=
      ht.comp Z.bundleIso.hom.integral
    filter_upwards [paid hc hd he l e hr a ha] with m hm
    exact (hf.comp_paid hm).congr (Hom.ext fun x => e.symm_apply_apply x)

end Lifts

variable (P) [P.IsLimit]

include P

public theorem Transport.completeSpace_form (X : B.G.Obj) :
    CompleteSpace (B.Form X) := by
  have := P.ufree
  refine Form.complete_of_cauchy fun L hc h => ?_
  obtain ⟨F⟩ := lifts_nonempty P L h
  obtain ⟨d,hd,he⟩ := diagonal _ F.tendsto_error
  exact Lifts.tendsto hc hd he (P.root (Lifts.ui_diag hc hd he))

private lemma get : B.TorsionComplete ∧ B.ChainComplete :=
  ⟨torsionComplete_of_form P.completeSpace_form, chain_of_form P.completeSpace_form⟩

omit P

public theorem limitCompleteAPI : LimitCompleteAPI :=
  ⟨get, get⟩

end OAI.NumberTheory.BSD.AC
