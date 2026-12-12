module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.PuncturedLines
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.Conclusion
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
PairingBounds and mode rate uniform over all Stoves.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter Real
open scoped _root_.Topology Alphabet

open Nonstandard Protocol OAI.NumberTheory.Transcendence.MumfordTate.Spec

private lemma cover {s : Set ℝ} {ε : ℝ} (pos : 0 < ε) (h : ∀ x ∈ s, x ≤ 1) :
    ∃ y, (y = 0 ∨ y ∈ s) ∧ ∀ x ∈ s, x ≤ max y 0 + ε := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,.inl rfl,by simp⟩
  have b : BddAbove s := ⟨1,h⟩
  obtain ⟨y,hy,e⟩ := exists_lt_of_lt_csSup hs (sub_lt_self (sSup s) pos)
  exact ⟨y,.inr hy,fun x hx => (le_csSup b hx).trans (by linarith [le_max_left y 0])⟩

private theorem edge :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
      ∀ (d : ★ ℕ), Standard d →
        ∃ r : ★ ℝ, Tiny r ∧ 0 ≤ r ∧ ∀ s i, pitch i ≤ d →
          ☆(edgeH ⬡(W s) i) ≤ r * (S.ρ / S.k) := by
  eventually M =>
  intro _ S g P W w d hd
  obtain ⟨f,agr⟩ := w.common
  let t := ☆({x : ℝ | ∃ s i, (i:ℤ).natAbs ≤ d ∧ x = ⬡(S.k) * edgeH (f s) i / ⬡(S.ρ)})

  have small (x : ★ ℝ) (hx : ☆(x ∈ t)) : Tiny x := by
    obtain ⟨(s : GridParameters S),i,hi,h⟩ : ∃ (s : GridParameters S) (i : ★ ℤ), pitch i ≤ d ∧
        x = S.k * ☆(edgeH (f s) i) / S.ρ := by
      transfer +merge +zeta [hx]; exact hx
    convert w.edge s i (hd.of_le hi) using 1
    have a := agr s
    transfer +merge [a,h]; rw [h,a]
  have top (x : ★ ℝ) (hx : ☆(x ∈ t)) : x ≤ 1 :=
    (le_abs_self _).trans (small x hx).abs_lt_one.le
  have pos := inv_pos.mpr g.k.pos
  obtain ⟨y,hy,up⟩ : ∃ y : ★ ℝ, (y = 0 ∨ ☆(y ∈ t)) ∧ ∀ x : ★ ℝ,
      ☆(x ∈ t) → x ≤ max y 0 + S.k⁻¹ := by
    transfer [top,pos]; exact cover pos top
  have ty : Tiny y := by rcases hy with rfl|h; exact .zero; exact small y h
  refine ⟨_,(ty.max .zero).add (tiny_inv g.k.not_limited),
    add_nonneg (le_max_right ..) pos.le,fun s i hi => ?_⟩
  rw [← mul_div_assoc,le_div_iff₀ g.k.pos,← div_le_iff₀ g.k.log.pos,
      mul_comm _ S.k]
  apply up
  have a := agr s
  transfer +merge +zeta [a,hi]; exact ⟨s,i,hi,by rw [a]⟩

private theorem slow :
    ∀ᵂ M, ∀ {e ρ : ★ ℝ}, Tiny e → 0 ≤ e → Huge ρ →
      ∃ η, Tiny η ∧ 0 < η ∧ Huge (η*ρ) ∧ Tiny (e/η) := by
  eventually M =>
  intro e ρ t p h
  let η := sSqrt (e+ρ⁻¹)
  have ty : Tiny η := (t.add (tiny_inv h.not_limited)).sqrt
  have r := h.pos
  obtain ⟨pos,hi,lo⟩ : 0 < η ∧ sSqrt ρ ≤ η*ρ ∧ e ≤ η*η := by
    transfer +zeta [r,p]
    refine ⟨by positivity, le_of_sq_le_sq ?_ (by positivity),?_⟩
    · rw [mul_pow,sq_sqrt r.le,sq_sqrt (by positivity),add_mul,pow_two,inv_mul_cancel_left₀ r.ne']
      exact le_add_of_nonneg_left (by positivity)
    · rw [←pow_two,sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
  exact ⟨η,ty,pos,h.sqrt.of_le hi,ty.of_le (div_nonneg p pos.le) ((div_le_iff₀ pos).mpr lo)⟩

theorem wind :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
      ∀ (n : Ix), Standard n.card →
      ∀ (R : ★ Region) (B : ★(Pairing n.α)), Standard ☆B.L →
      ∀ (N : ★ ℕ), Standard N →
        ∃ e η : ★ ℝ, Tiny η ∧ 0 < η ∧ Huge (η*S.ρ) ∧ Tiny (e/η) ∧ 0 ≤ e ∧
          ∀ s, ☆(PairingBounds ⟨n,R⟩ B ⬡(W s) ⬡(S.C) e N) := by
  have f : Budgeted force := by unfold force gain; fun_prop (disch := positivity)
  eventually M =>

  intro _ S g P W w n hn R B bd N hN
  let pow := ☆(power ⟨n,R⟩)
  have lp : Limited pow := by
    convert (SafeBill.limited (‡f n.card hn)) using 1
    transfer +zeta; rfl
  let cost := ((N:★ ℝ)+1) * ((N:★ ℝ)+1) * ☆tide
  have lc : Limited cost := ((hN.limited.add .one).mul (hN.limited.add .one)).mul ‡(limited_fixed tide)
  obtain ⟨r,ty,pos,h⟩ := ‡edge g w _ bd
  let e := pow*r*cost
  have te : Tiny e := (lp.mul_tiny ty).mul_limited lc
  have pos' : 0 ≤ e := by
    have p : 0 ≤ pow := by transfer +zeta; exact (force_pos _).le
    have c : 0 ≤ ☆tide := by transfer; exact tide_spec.1.le
    exact mul_nonneg (mul_nonneg p pos) (mul_nonneg (mul_self_nonneg _) c)
  obtain ⟨η,t,pη,hη,lo⟩ := ‡slow te pos' g.k.log
  refine ⟨e,η,t,pη,hη,lo,pos',fun s => ?_⟩
  have force : pow ≤ sExp (S.k/2) := by
    by_contra! small
    exact lp.not_huge ((g.k.div_limited (.ofNat 2) (by norm_num)).exp.of_le small.le)
  have l := w.localized s
  have m (i) (hi : Protocol.pitch i ≤ ☆B.L) := w.maxwell s i (bd.of_le hi)
  have sp (q : ★(n.α → ℤ)) := w.speed s n q _ hn bd
  have k := g.k.pos
  have lq := g.k.log.pos
  have h' := h s
  transfer +zeta [force,l,m,h',sp,pos,k,lq]
  refine ⟨l,m,_,_,exp_pos _ |>.le, mul_nonneg pos (div_nonneg lq.le k.le), h',sp, ?_, ?_⟩
  · rw [Nat.cast_ofNat] at force
    refine (mul_le_mul_of_nonneg_right force (exp_pos _).le).trans_eq ?_
    unfold halfStep; rw [← exp_add]; congr 1; ring
  · exact le_of_eq (by ring)

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
