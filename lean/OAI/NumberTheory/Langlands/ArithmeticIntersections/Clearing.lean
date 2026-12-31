module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Market.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest

/-!
# Booking the full trial on credit, `transfer:finite`
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample.Market

variable {R : Arith} {P : PrimePlaces R} {G : Type} [MeasurableSpace G]
  [Arith.EvalRank] [Arith.Excess R] [Arith.Coherent R]
  {s : Sample P G} {A B : R.Bundle}
  (M : s.Market A B)
  [Group G] [TopologicalSpace G]

/-- Test X has cleared at cost c; baseline degree D. -/
def Cleared (D : Degree B.Cut) (δ v r h : ℝ) (X : A.Cut) (c : ℝ) : Prop :=
  ∃ F, ∃ hF : M.Admits F,
    (∀ x, D x ≤ hF.degree x) ∧ D.PerturbBound hF.degree δ v ∧ s.Buys A F r h X c

variable {M} {r h : ℝ} {F : A.Cut → ℝ}

/-- Take one offered discount. Put the discounted fee into the stock F and
pop the corresponding (undiscounted) charge from the pending orders.
Perturbation estimate for the resulting change in quotient degree. -/
lemma step (hs : s.Action) (ha : A.Neutral) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hF : M.Admits F) {X : A.Cut} {c : ℝ} (hb : s.Buys A F r h X c)
    {b : NNReal} {T : B.Cut} {Y : ℝ → A.Cut} {d : ℝ}
    (ho : s.Offer A r h b (M.p.pull T) Y d)
    (J : CutTilt B.Cut) {ε v : ℝ} (hε : 0 < ε) (hv : (b : ℝ)^2 ≤ v ∨ 0 ≤ v ∧ T = ⊥) :
    let D := hF.degree + CutTilt.charges ((b,T) :: J)
    ∃ n F', ∃ hF' : M.Admits F',
      s.Buys A F' r h (X ⊓ Y n) (c+d) ∧
      (∀ x, D x ≤ (hF'.degree + J.charges) x) ∧
      D.PerturbBound (hF'.degree + J.charges) ε v := by
  intro D
  obtain ⟨S,hS,hstep⟩ := hF.tests (CutTilt.charges ((b,T)::J)) hε b.prop
  obtain ⟨V,hV⟩ := hF.2
  obtain ⟨n,W,f,hd,hf,hfS,hb'⟩ := (ho V S hS _ (half_pos hε)).exists
  have hF' : M.Admits (F+f) := ⟨by
    rw [Pi.add_apply,hF.1,zero_add,hf.free _ (M.ker_le_pull _)], _,hV.add hf.toCredit M.sound hd⟩
  have he (x) : (hF'.degree + J.charges) x = D x + ↑(rebate A b (M.p.pull T) f (M.p.pull x)) := by
    simp only [D,Degree.add_apply,Admits.degree_apply,Pi.add_apply,CutTilt.charges_apply,
      CutTilt.charge_cons,rebate,M.gap_pull,add_assoc (B.d x), ← EReal.coe_add]
    congr 2
    ring
  refine ⟨n,_,hF',hb.inf hb' hF.mono hf.mono hr hh hs ha, fun x => ?_,
    hstep hf hfS _ he (hv.imp_right (fun ⟨hv,ht⟩ => ⟨hv,by rw [ht,M.p.pull_bot]⟩))⟩
  rw [he]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (hf.rebate_nonneg _))

/-- Bounds after clearing: perturbation premium and (optionally)
an approximation to lifted competitors by core cuts, in terms of
optimization deficit and curvature effects. -/
lemma Cleared.bounds {D : Degree B.Cut} {δ v c : ℝ} {X : A.Cut}
    (hclr : M.Cleared D δ v r h X c) (hs : s.Action)
    (hr : 0 ≤ r) (hh : 0 ≤ h)
    {t ε : ℝ} (ht : A.degree.capacity M.p.ker t = 0)
    (hk : s.Core A M.p.ker)
    (he : ∀ Y : A.Cut, r * rk Y ≤ t * rk Y + ε) :
    let err := δ + B.rank * √v
    r*rk X ≤ D.profit (-t) + c + err + ε ∧
      (0 < h → ∃ W, s.Core A W ∧ M.p.ker ≤ W ∧
        ∀ U (b : ℝ), (↑b : EReal) ≤ D.reward t U →
          r*rk X + h * dist W (M.p.pull U) ≤
            D.profit (-t-h) + D.profit (-t+h) - b + c + 2*err + ε) := by
  intro err
  obtain ⟨fee,hf,hdom,hpert,Y,Z,hy,hz,hb⟩ := hclr
  have hcash := hf.cash hy ht
  rw [Degree.reward_eq_net] at hcash
  have hlow : r*rk X + h * dist Y Z ≤ A.valD Y - fee Y + t*rk Y + c + ε := by
    have hgap : rk X - rk Y ≤ gap X Y :=
      sub_le_sub le_rfl (rk_mono inf_le_right)
    linarith only [hb,he Y,mul_le_mul_of_nonneg_left hgap hr]
  have hp (u) : hf.degree.profit u - D.profit u ≤ err := by
    have h := hpert.upper u
    rw [Sb.rk_top] at h
    exact h
  constructor
  · have hl := EReal.coe_le_coe_iff.mp (hcash.trans (Degree.net_le_profit ..))
    linarith only [hl,hlow,hp (-t),mul_nonneg hh (dist_nonneg (x := Y) (y := Z))]
  intro hpos
  refine ⟨Z ⊔ M.p.ker, hs.core_sup (hz hpos) hk, le_sup_right, ?_⟩
  intro U b hu
  have hu' : ↑b ≤ hf.degree.net (-t) U := by
    rw [← Degree.reward_eq_net]
    exact hu.trans (add_le_add (hdom _) le_rfl)
  have hd := hf.degree.diameter hcash hu' h
  rw [← dist_eq_rdist] at hd
  rw [← M.p.pull_push, M.dist_pull]
  have htr : dist (M.p.push Z) U ≤ dist Y Z + dist (M.p.push Y) U := by
    rw [dist_comm Y]
    exact (dist_triangle ..).trans (add_le_add (M.p.dist_push_le ..) le_rfl)
  linarith only [hd,hp (-t-h),hp (-t+h),hlow,mul_le_mul_of_nonneg_left htr hh]

end Sample.Market

open FiniteTest

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [CoreAPI] [GermAPI] [Arith.EvalRank] [Arith.Excess R]
  {k : KernelSource R G} (hk : k.Good s m)
  {A : R.Bundle} {v h : ℝ}
include hk

/-- Place a trial with arbitrary initial stock and choice of quotient. -/
lemma book (ha : A.Neutral) (hv : 0 < v) (hh : 0 ≤ h)
    (q : Trial G A) (hq : q.Valid s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in k.focusing v 1,
      ∀ {B : R.Bundle} (M : s.Market (A.tensor (k.T v)) B) (t : A.Cut → B.Cut),
        t ⊥ = ⊥ → (∀ Y, M.p.pull (t Y) = Y.boxPlus (k.ker v F)) →
      ∀ {fee X c} (hf : M.Admits fee), s.Buys _ fee (k.focal F / k.mult) h X c →
        ∃ p : Placement G A, p.trial = q ∧
          M.Cleared (hf.degree + (q.tilt.refMap t).charges) (k.focal F * ε) q.squares
            (k.focal F / k.mult) h (X ⊓ p.cut k s v) (c + k.focal F * (q.error (s.err m) + ε)) := by
  induction q generalizing ε with
  | nil =>
    filter_upwards [hk.focal_pos v 1] with F hp B M t _ _ fee X c hf hb
    refine ⟨[],rfl,?_⟩
    simp
    exact ⟨_,hf, fun _ => le_rfl,(Degree.PerturbBound.refl _).mono (by positivity) le_rfl,
      hb.mono (le_add_of_nonneg_right (by positivity))⟩
  | cons i q ih =>
    have hi := hq i List.mem_cons_self
    filter_upwards [ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) (half_pos hε),
      hk.sale hv hh hi (half_pos hε),hk.focal_pos v 1]
      with F ih ho hp B M t ht hM fee X c hf hb
    rw [← hM] at ho
    classical
    obtain ⟨n,_,hf',hb',hle,hp'⟩ := Sample.Market.step hk.sample.action
      (ha.tensor (hk.source.neutral hv.le)) (div_nonneg hp.le hk.mult_pos.le) hh
      hf hb ho ((Trial.tilt q).refMap t) (mul_pos hp (half_pos hε))
      (v := if i.target = ⊥ then 0 else (i.mass : ℝ)^2) (by
        split
        · exact .inr ⟨le_rfl,by rwa [‹i.target = ⊥›]⟩
        · exact .inl le_rfl)
    obtain ⟨p,he,_,hf'',hle',hp'',hb''⟩ := ih M t ht hM hf' hb'
    refine ⟨⟨i,tauBack n⟩::p, by rw [Placement.trial_cons,he], ?_⟩
    rw [Trial.tilt_cons,CutTilt.refMap_cons, Trial.squares_cons, Placement.cut_cons,
      ← inf_assoc, Trial.error_cons]
    refine ⟨_,hf'',fun x => (hle x).trans (hle' x), ?_, hb''.mono (by apply le_of_eq; ring)⟩
    simpa only [← mul_add, add_halves] using hp'.trans hp''

lemma book_mask (ha : A.Neutral) (hv : 0 < v) (hh : 0 ≤ h)
    (q : Trial G A) (hq : q.Valid s) (g : Profile G)
    {X : ℝ → A.Cut} (hx : A.IsMask X) (htop : 0 < h → ∀ n, X n = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in k.focusing v 1,
      ∀ {B : R.Bundle} (M : s.Market (A.tensor (k.T v)) B) (t : A.Cut → B.Cut),
        t ⊥ = ⊥ → (∀ Y, M.p.pull (t Y) = Y.boxPlus (k.ker v F)) →
      ∀ᶠ n in atTop, ∀ b : NNReal, ∃ p : Placement G A, p.trial = q ∧
        M.Cleared (B.degree + (CutTilt.refMap ((b,X n) ::
          (⟨g.mass,g.mass_nonneg⟩,⊥) :: q.tilt) t).charges)
          (k.focal F * ε) q.squares (k.focal F / k.mult) h
          ((tRight (k.T v).gen).sub (X n) ⊓
            (tLeft A.gen).sub (k.ker v (g.right (tauBack n))) ⊓ p.cut k s v)
          (k.focal F * (q.error (s.err m) + ε)) := by
  let i : Request G A := ⟨⊥,g⟩
  have hs := hk.sample.action
  have hn := hk.source.neutral hv.le
  have hat := ha.tensor hn
  have hi : s.Core A i.target := hs.core_bot ha
  have he := (Sample.small_err ha hk.sample hs).clear i (A.d_bot)
  have hhalf := half_pos (half_pos hε)
  filter_upwards [hk.book ha hv hh q hq (half_pos hε), hk.sale hv hh hi hhalf, hk.focal_pos v 1]
    with F hbook hg hp B M t ht hM
  rw [← hM, he, mul_zero, zero_add, show i.target = ⊥ from rfl, ht] at hg
  have htend := hx.tendsto.mul_const (rk (⊤ : (k.T v).Cut))
  rw [zero_mul] at htend
  filter_upwards [hg ∅ ∅ (by simp) 1 zero_lt_one,
    htend.eventually (le_mem_nhds (neg_neg_of_pos (mul_pos hp hhalf)))]
    with n hg hd b
  obtain ⟨W,f,hdj,hf,_,hb⟩ := hg
  rw [test, hs.act_bot ha, Sb.bot_boxPlus] at hb
  let y := M.p.pull (t (X n))
  let fee := fun z => (b : ℝ) * gap z y
  have hw := M.sound.billed _ b.prop y
  have ha' : M.Admits (fee + f) := ⟨by
    rw [Pi.add_apply, hf.free _ (M.ker_le_pull _), add_zero]
    exact hw.free _ (M.ker_le_pull _), _, hw.toCredit.add hf.toCredit M.sound hdj⟩
  have hx' : s.Buys (A.tensor (k.T v)) fee (k.focal F / k.mult) h
      ((tRight (k.T v).gen).sub (X n)) (k.focal F * (ε/2/2)) := by
    have hx := hx.rational n
    rw [← Sb.tensor_top]
    refine ⟨_,(X n).tensor ⊤,hx.tensor (k.T v).rational_top, fun hh => ?_, ?_⟩
    · simpa [htop hh n, Sb.tensor_top] using hs.core_top hat
    · unfold fee
      rw [gap_self, dist_self, mul_zero, mul_zero, add_zero, add_zero,
        hx.valD_tensor (k.T v).rational_top, Arith.Bundle.valD_top, hn.deg, zero_mul, add_zero]
      erw [hw.free ((X n).tensor ⊤) (by unfold y; rw [hM,Sb.tensor_top]; exact le_sup_left),zero_sub]
      exact neg_le.mp hd
  obtain ⟨p,hep,hc⟩ := hbook M t ht hM ha' (hx'.inf hb hw.mono hf.mono
    (div_nonneg hp.le hk.mult_pos.le) hh hs hat)
  have heq : B.degree + (CutTilt.refMap ((b,X n)::(i.mass,⊥)::q.tilt) t).charges =
      ha'.degree + (q.tilt.refMap t).charges := by
    ext x
    simp only [Degree.add_apply,CutTilt.charges_apply,CutTilt.refMap_cons,CutTilt.charge_cons, ht,
      Sample.Market.Admits.degree_apply, Pi.add_apply, fee, y]
    rw [hf.eq _ (M.p.pull_mono bot_le), M.gap_pull, M.gap_pull,
      add_assoc, ← EReal.coe_add, neg_add, neg_add, neg_add, add_assoc]
    rfl
  refine ⟨p,hep,?_⟩
  change M.Cleared (B.degree + (CutTilt.refMap ((b,X n)::(i.mass,⊥)::q.tilt) t).charges) ..
  rw [heq]
  obtain ⟨_,had,hdom,hpert,hb⟩ := hc
  exact ⟨_,had,hdom,hpert.mono (mul_le_mul_of_nonneg_left (half_le_self hε.le) hp.le) le_rfl,
    hb.mono (by apply le_of_eq; ring)⟩

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
