module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Sounding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat
open P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Polynomial hiding X

variable {I : Type*}

/-- Moderate family of real polynomials on [0,1]. -/
structure UnitTest (v : I → ℝ) (p : I → ℝ[X]) : Prop where
  deg : Moderate v (fun i => (p i).natDegree)
  sup : ∃ M, Moderate v M ∧ ∀ i x, x ∈ Set.Icc 0 1 → |(p i).eval x| ≤ M i

namespace UnitTest
variable {v : I → ℝ} {p : I → ℝ[X]}

lemma variable_ok (v : I → ℝ) : UnitTest v (fun _ => Polynomial.X) :=
  ⟨.const _ _, _, .const _ 1, fun i x hx => by rw [eval_X,abs_of_nonneg hx.1]; exact hx.2⟩

lemma reindex (h : UnitTest v p) {J : Type*} (f : J → I) :
    UnitTest (fun j => v (f j)) (fun j => p (f j)) :=
  let ⟨_,b,s⟩ := h.sup
  ⟨h.deg.comp f,_,b.comp f,fun j => s (f j)⟩

variable {D : Type*} [Category* D] [Preadditive D] [CostCat D]
  [Linear ℝ D] [CostLinear ℝ D]
  {x : I → D} {b : ∀ i, Bit (x i)}

lemma weight (h : UnitTest v p) (hb : Bit.Controlled v b) :
    Weight v (fun _ => 0) (fun i => (aeval (b i).time (p i)).coeHom) := by
  obtain ⟨_,m,s⟩ := h.sup
  exact (hb.exp.test_moderate m s h.deg).congr fun i => Formal.moment_Exp ..

lemma tail (h : UnitTest v p) (hb : Bit.Controlled v b)
    {n : I → ℕ} (hn : Moderate v (fun i => n i)) :
    Weight v (fun i => -(Real.log 2 * n i))
      (fun i => (aeval (b i).time (p i) - aeval ((b i).pref (n i)) (p i)).coeHom) := by
  obtain ⟨_,m,s⟩ := h.sup
  refine ((hb.exp_tail hn).test_moderate m s h.deg).congr (fun i => ?_)
  erw [map_sub, LinearMap.sub_apply, Formal.moment_Exp, Formal.moment_Exp]
  rfl

end UnitTest

section limit
open Filter Topology

variable {D : Type*} [Category* D] [Preadditive D] [CostCat D] [Linear ℝ D]
  {X Y : D} {p : Pane X} {q : Pane Y} {g : Ticks}

private lemma bits_mem (hp : p.Resolves)
    (t : Tendsto (p.bits g).pref atTop (𝓝 (p.bits g).time))
    (s : Subalgebra ℝ (End X)) (hs : IsClosed (s : Set (End X)))
    (x : ∀ U, p.x.p U ∈ s) (y : ∀ V, p.y.p V ∈ s)
    (P : ℝ[X]) :
    aeval (p.bits g).time P ∈ s := by
  suffices m : (p.bits g).time ∈ s by
    induction P using Polynomial.induction_on' with
    | add _ _ ih jh => rw [map_add]; exact add_mem ih jh
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      exact mul_mem (s.algebraMap_mem _) (pow_mem m n)
  refine hs.mem_of_tendsto t (Eventually.of_forall fun n => ?_)
  exact sum_mem fun _ _ => s.smul_mem (hp.stripe_mem s hs x y _) _

private lemma bits_through {a : X ⟶ Y} (h : p.Through q a)
    (hp : p.Resolves) (hq : q.Resolves)
    (t : Tendsto (p.bits g).pref atTop (𝓝 (p.bits g).time))
    (s : Tendsto (q.bits g).pref atTop (𝓝 (q.bits g).time))
    (P : ℝ[X]) :
    aeval (p.bits g).time P ≫ a = a ≫ aeval (q.bits g).time P := by
  suffices k : (p.bits g).time ≫ a = a ≫ (q.bits g).time by
    have ok := congrArg (fun w => moment w P) (Formal.Exp_square k)
    rw [moment_comp_const,moment_const_comp,Formal.moment_Exp,Formal.moment_Exp] at ok
    exact ok
  refine tendsto_nhds_unique (tendsto_cost_comp t tendsto_const_nhds)
    ((tendsto_cost_comp tendsto_const_nhds s).congr fun _ => ?_)
  dsimp only [Bit.pref]
  erw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  erw [Bit.term,Bit.term,Pane.bit_bits,Pane.bit_bits,Linear.smul_comp,Linear.comp_smul,h.stripe hp hq]

end limit

variable {C : Context} {W : WX C}
variable {X Y : Daylit W} {x y : W.I} {d : W.T} {R : W.arch.Cat}

@[no_expose] def phasePoly (X : Daylit W) (x y : W.I)
    (g : W.α → Ticks) (P : W.α → ℝ[X]) : X ⟶ X :=
  Pattern.lift fun (v : Sunlit X ∧ Watches X x y) {_ _} r i =>
    aeval ((v.1.pane v.2 r i).bits (g i)).time (P i)

namespace Sunlit
variable (h : Sunlit X) (m : Watches X x y)
  {g : W.α → Ticks} (hg : Ticks.Allowed W.b.u g)
  {P : W.α → ℝ[X]} (hp : UnitTest W.b.u P)
include hg

lemma bits (r : Sample X d R) :
    Bit.Controlled W.b.u (fun i => (h.pane m r i).bits (g i)) :=
  (h.controlled m r).bits hg

include hp

lemma see_phasePoly (r : Sample X d R) (i) :
    r.see i (phasePoly X x y g P) = aeval ((h.pane m r i).bits (g i)).time (P i) :=
  Pattern.lift_seen h.light h.pm
    (fun (v : Sunlit X ∧ Watches X x y) {_ _} r i =>
      aeval ((v.1.pane v.2 r i).bits (g i)).time (P i)) ⟨h,m⟩
    { supported := fun r i =>
        bits_mem (h.resolves m r i) ((h.bits m hg r).tendsto_pref i)
          (supportAlg W i _) (support_closed ..)
          (h.supported m.xmark r i) (h.supported m.ymark r i) _
      weight := fun r => hp.weight (h.bits m hg r)
      compatible := fun r s i u =>
        bits_through (h.pane_rise m r s i u)
          (h.resolves m r i) (h.resolves m s i)
          ((h.bits m hg r).tendsto_pref i) ((h.bits m hg s).tendsto_pref i) _ } r i

include h m
lemma phasePoly_sat (l : Sunlit Y) (n : Watches Y x y) (f : Sat X Y d) :
    f.prepend (phasePoly X x y g P) = f.append (phasePoly Y x y g P) := by
  refine natural_shot_sat h.pm l.pm f (fun r s i => ?_)
  rw [h.see_phasePoly m hg hp,l.see_phasePoly n hg hp]
  exact bits_through (h.pane_sat l m n r s i f le_rfl)
    (h.resolves m r i) (l.resolves n s i)
    ((h.bits m hg r).tendsto_pref i) ((l.bits n hg s).tendsto_pref i) _

lemma phasePoly_natural (l : Sunlit Y) (n : Watches Y x y) (f : X ⟶ Y) :
    phasePoly X x y g P ≫ f = f ≫ phasePoly Y x y g P := by
  apply NatTrans.ext; funext d
  have e := h.phasePoly_sat m hg hp l n (.ofNat f)
  have e' := congrArg (fun g => g.app d d (add_zero _).le) e
  simpa using e'

lemma phasePoly_txn
    {V : WX C} {Z : Daylit V} {x' y' : V.I} {K : W.arch.Cat ⥤ V.arch.Cat} [K.Additive]
    {τ : TMap W.T V.T} {ι : V.α → W.α} (l : Sunlit Z) (n : Watches Z x' y')
    (G : Txn (Obj.change K) τ X Z)
    (lit : W.arch.Illuminates V.arch ι K) (rays : τ.Rays W.rays V.rays)
    (sx : Sync τ ι x x') (sy : Sync τ ι y y')
    (hg' : Ticks.Allowed V.b.u (g ∘ ι)) (hp' : UnitTest V.b.u (P ∘ ι)) :
    G.NatRel G (phasePoly X x y g P) (phasePoly Z x' y' (g ∘ ι) (P ∘ ι)) := by
  refine txn_of_beam G lit rays h.pm l.pm (fun r j b => ?_)
  rw [h.see_phasePoly m hg hp,l.see_phasePoly n hg' hp']
  exact bits_through (h.pane_beam l G sx sy m n r b)
    (h.resolves m r _) (l.resolves n _ _)
    ((h.bits m hg r).tendsto_pref _) ((l.bits n hg' _).tendsto_pref _) _

end Sunlit
namespace Ticks
variable (g : Ticks)

/-- Displacement from the grid. For quoting fees. -/
def phasePart (g : Ticks) (t : ℝ) := t - g.round t

lemma round_translate (t : ℝ) (k : ℤ) :
    g.round (t+k*g.h) = g.round t + k*g.h := by
  unfold round atBin
  rw [bin_translation]; push_cast; ring

lemma phase_period (t : ℝ) (k : ℤ) :
    g.phasePart (t+k*g.h) = g.phasePart t := by
  unfold phasePart
  rw [round_translate]; ring

lemma wrap_phase {p : Seam} (l : Nat.Primes) (n : ℤ) (e : Real.log l.val = n * g.h) :
    Wrap p l g.phasePart := by
  intro x _ y _ k d
  rw [e, ← mul_assoc, ← Int.cast_mul] at d
  rw [show y = x + ((k*n : ℤ) : ℝ)*g.h by linarith, phase_period]

private def truncated (n : ℕ) (P : ℝ[X]) (t : ℝ) :=
  P.eval (((g.dyadic n).round t - g.round t) / g.h)

private lemma truncated_print (n : ℕ) (P : ℝ[X]) (p : Seam) :
    Printed (g.dyadic n) p (g.truncated n P) := by
  intro x _ y _ e
  have eq : g.bin x = g.bin y := by
    simpa only [dyadic_zero] using g.bin_coarser (Nat.zero_le _) e
  unfold truncated round
  rw [eq,e]

private lemma truncated_eq (n : ℕ) (P : ℝ[X]) {x y : ℝ} (h : g.phasePart x = g.phasePart y) :
    g.truncated n P x = g.truncated n P y := by
  let k := g.bin y - g.bin x
  have e : y = x+k*g.h := by
    unfold phasePart round atBin at h
    unfold k
    push_cast
    linarith
  have d : (g.dyadic n).round y = (g.dyadic n).round x + k*g.h := by
    have w : k*g.h = ((k*2^n : ℤ) : ℝ) * (g.dyadic n).h := by
      dsimp [dyadic]
      push_cast
      field_simp
    rw [e,w,round_translate]
  unfold truncated
  rw [d,e,g.round_translate,add_sub_add_right_eq_sub]

end Ticks
variable {e : Crossing W} {f : Cut W.P}

lemma Forecast.of_poly
    (h : Sunlit X) (m : Watches X e.x e.y)
    (k : QSlot.Killed X e.cut)
    (t : Sample X d R)
    {v N : I → ℝ} {ι : I → W.α}
    (hv : Poly v (fun i => W.b.u (ι i)))
    {g : I → Ticks} (hg : Ticks.Allowed v g)
    {P : I → ℝ[X]} (hp : UnitTest v P)
    (hN : Moderate v N)
    {δ : I → ℝ} (hδ : Poly v δ)
    (pay : ∀ i, ∃ w, Pole.uniform w ≤ f.val (ι i) ∧
      Paid (e.p (ι i)) (N i + (g i).loss - δ i) w (g i).phasePart) :
    let b i := (h.pane m t (ι i)).bits (g i)
    let z i := aeval (b i).time (P i)
    Forecast e f v N ι h m t z := by
  intro b z
  have hb : Bit.Controlled v b :=
    (((h.controlled m t).reindex ι).mono hv).bits hg
  let D (p : I × ℝ) := |p.2| + |δ p.1|
  let n (p : I × ℝ) := ⌊(N p.1 - D p) / Real.log 2⌋₊
  have hD : Poly (weather v) D :=
    (gust v).abs.add ((mild v).trans (hδ.abs.comp Prod.fst))
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have low (p : I × ℝ) : N p.1 - D p < ((n p : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ l).mp (Nat.lt_floor_add_one _)
  have high p : D p ≤ N p.1 → (n p : ℝ) * Real.log 2 ≤ N p.1 - D p :=
    fun a => (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr a) l.le))
  have cap p : (n p : ℝ) * Real.log 2 ≤ |N p.1| := by
    rcases le_or_gt (D p) (N p.1) with a|a
    · exact (high p a).trans
        ((sub_le_self _ (show 0 ≤ D p by unfold D; positivity)).trans (le_abs_self _))
    · have q : n p = 0 := Nat.floor_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a.le) l.le)
      rw [q,Nat.cast_zero,zero_mul]
      exact abs_nonneg _
  have hn : Moderate (fun p : I × ℝ => v p.1) (fun p => n p) :=
    ((hN.abs.comp Prod.fst).mul (.const _ (Real.log 2)⁻¹)).of_le' fun p => by
      rw [Nat.abs_cast, ← div_eq_mul_inv]
      exact (le_div_iff₀ l).mpr (cap p)
  refine ⟨(fun p => (g p.1).dyadic (n p)), (fun p => aeval ((b p.1).pref (n p)) (P p.1)),
    _,_,hg.loss.add hN.abs,hD,?_,?_⟩
  · exact ((((hp.reindex Prod.fst).tail (hb.reindex Prod.fst) hn).mono (mild v)).of_le_add
      (hD.add (.const _ (Real.log 2))) (fun p => by linarith [low p]))
  intro p cheap
  obtain ⟨w,le,paid⟩ := pay p.1
  have loss := (g p.1).loss_dyadic (n p)
  refine ⟨loss.trans (by linarith [cap p]), (g p.1).truncated (n p) (P p.1),
    ⟨Ticks.truncated_print _ _ _ _,w,le,(paid.factor
      (fun _ _ _ _ => (g p.1).truncated_eq _ _)).mono ?_⟩, ?_⟩
  · have cost := high p cheap.le
    unfold D at cost
    linarith [le_abs_self (δ p.1)]
  · exact ((Pane.bit_law (h.resolves m t _).has (h.covered e k m t _) (g p.1)).pref (n p)).poly _

lemma Predicts.of_poly (k : QSlot.Killed X e.cut)
    {g : W.α → Ticks} (hg : Ticks.Allowed W.b.u g)
    {P : W.α → ℝ[X]} (hp : UnitTest W.b.u P)
    {N : W.α → ℝ} (hN : Moderate W.b.u N)
    (rate : e.Rate f (fun i => N i + (g i).loss) (fun i => (g i).phasePart)) :
    Predicts e f N (phasePoly X e.x e.y g P) := by
  intro h m d R t
  simp only [h.see_phasePoly m hg hp]
  obtain ⟨δ,hδ,pay⟩ := rate
  exact Forecast.of_poly h m k t (.refl _) hg hp hN hδ pay

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
