module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.WarpBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat

/-!
# From deterministic loom exactness to good warp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith Filter

private lemma rep {R : Arith} {B : R.Bundle} {X : B.Cut} (h : B.Rational X) :
    ∃ (A : R.Bundle) (f : Mor A.obj B.obj), f.SatMono ∧ (A.map B f).range = X :=
  ⟨h.subbundle, (B.sat X).incl, (B.sat X).satMono_incl h.isSat.2, by rw [h.subbundle_map, X.range_incl]⟩

private lemma d_range {R : Arith} (A B : R.Bundle) {f : Mor A.obj B.obj} (h : f.SatMono) :
    B.d (A.map B f).range = A.deg := by
  rw [← Mor.push_top, A.d_push_sat B h, A.d_top]

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {A B : Bundles R} {A' B' : S.Bundle} {w : Warp M}

namespace Warp

lemma Exact.range (h : w.Exact) (x : M.ticket A A') (y : M.ticket B B') (f : Arr A B) :
    w.cut y (fun i => ((A i).map (B i) (f i)).range) (A'.map B' (M.send x y f)).range := by
  simpa only [Mor.push_top] using h.push y f (h.top x)

lemma Exact.win_dist (h : w.Exact) (p) {a b} (hab : a ≤ b)
    (x : M.ticket A A') (r s : M.Local p a b A) :
    M.mix.has (fun i => Dist.dist (r i) (s i)) (Dist.dist (w.win p a b x r) (w.win p a b x s) * M.lens.k) := by
  simp_rw [dist_eq_rdist, rdist_eq, ← h.win_inf p hab, ← h.win_sup p hab, sub_mul]
  exact (h.win_deg p hab x _).sub (h.win_deg p hab x _)

lemma Exact.continuous_win [Finite ι] (h : w.Exact) (p) {a b} (hab : a ≤ b)
    (x : M.ticket A A') : Continuous (w.win p a b x) := by
  cases nonempty_fintype ι
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨_,div_nonneg M.mix.nonneg M.lens.kpos.le⟩) ?_).continuous
  intro r s
  change _ ≤ M.mix.mass / M.lens.k * _
  rw [div_mul_eq_mul_div, le_div_iff₀ M.lens.kpos]
  exact (h.win_dist p hab x r s).le' (M.mix.const _) (dist_le_pi_dist r s)

namespace Total

variable (h : w.Total)
include h

def induced (x : M.ticket A A') (r : Cuts A) : A'.Cut := (h.maps x r).choose

lemma makes (x : M.ticket A A') (r : Cuts A) : w.cut x r (h.induced x r) := (h.maps x r).choose_spec

lemma continuous [Finite ι] (x : M.ticket A A') : Continuous (h.induced x) := by
  cases nonempty_fintype ι
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_, M.mix.nonneg⟩) ?_).continuous
  intro r s
  exact (h.dist (h.makes x r) (h.makes x s)).le' (M.mix.const _) (dist_le_pi_dist r s)

variable {x : M.ticket A A'} {r : Cuts A} {r' : A'.Cut}

private lemma sat_rep (hr : w.cut x r r') (hrat : ∀ i, (A i).Rational (r i)) :
    ∃ (C : Bundles R) (C' : S.Bundle) (z : M.ticket C C') (f : Arr C A),
      (∀ i, (f i).SatMono) ∧ (M.send z x f).SatMono ∧
      r = (fun i => ((C i).map (A i) (f i)).range) ∧
      r' = (C'.map A' (M.send z x f)).range := by
  choose C f sat rg using fun i => rep (hrat i)
  obtain ⟨C', ⟨z⟩⟩ := h.can C
  exact ⟨C, C', z, f, sat, h.sat z x f sat, (funext rg).symm,
    h.eq hr (h.range z x f) (.of_forall fun i => (rg i).symm)⟩

lemma cut_le (hr : w.cut x r r') {f d}
    (hd : M.mix.has f (d * M.lens.k)) (hf : ∀ i, f i ≤ (A i).d (r i)) : d ≤ A'.d r' := by
  obtain ⟨C,C',z,g,sat,sat',rfl,rfl⟩ := h.sat_rep hr
    (fun i => Bundle.d_ne_bot.mp ((EReal.bot_lt_coe (f i)).trans_le (hf i)).ne')
  rw [d_range _ _ sat', EReal.coe_le_coe_iff]
  apply le_of_mul_le_mul_right _ M.lens.kpos
  exact hd.le' (h.deg z) fun i =>
    EReal.coe_le_coe_iff.mp ((hf i).trans (d_range _ _ (sat i)).le)

lemma sp_rat (p) {a b} (hab : a ≤ b)
    [∀ i, ((P i).spec p).Good] [(Q.spec p).Good]
    (hr : w.cut x r r') (hrat : ∀ i, (A i).Rational (r i)) :
    w.win p a b x (fun i => (P i).sp p _ _ (A i) (r i)) = Q.sp p a b A' r' := by
  obtain ⟨C,C',z,f,sat,sat',rfl,rfl⟩ := h.sat_rep hr hrat
  unfold PrimePlaces.sp
  rw [Specialization.sp_range_sat _ _ _ _ _ sat', h.reduce p z x f hab,
    ← h.win_range p hab]
  exact congrArg (w.win p a b x) (funext fun i =>
    Specialization.sp_range_sat ((P i).spec p) _ _ (C i) (A i) (sat i))

lemma sp [Finite ι] [∀ i, IsDense (R i)] (p) {a b} (hab : a ≤ b)
    [∀ i, ((P i).spec p).Good] [(Q.spec p).Good]
    (hr : w.cut x r r') :
    w.win p a b x (fun i => (P i).sp p _ _ (A i) (r i)) = Q.sp p a b A' r' := by
  rw [h.unique hr (h.makes x r)]
  have hd := dense_pi Set.univ fun i _ => (A i).dense
  let f (s : Cuts A) := w.win p a b x (fun i => (P i).sp p _ _ (A i) (s i))
  let g := (Q.sp p a b A') ∘ h.induced x
  have hf : Continuous f := (h.continuous_win p hab x).comp (continuous_pi (fun i =>
    (((P i).spec p).continuous_sp _ _ _).comp (continuous_apply i)))
  have hg : Continuous g := ((Q.spec p).continuous_sp a b A').comp (h.continuous x)
  refine closure_minimal ?_ (isClosed_eq hf hg) (hd r)
  intro s hs
  exact h.sp_rat p hab (h.makes x s) (fun i => hs i trivial)

theorem good [Finite ι] [∀ i, IsDense (R i)]
    [∀ i p, ((P i).spec p).Good] [∀ p, (Q.spec p).Good]
    (sl : w.Slide) : w.Good where
  toExact := h.toExact
  toSlide := sl
  congr hr he := by
    rw [h.support, eventually_top] at he
    rwa [← funext he]
  tight x _ _ := h.maps x _
  cut_le hr hd hf := h.cut_le hr hd (by rwa [h.support, eventually_top] at hf)
  sp p _ _ hab _ _ hr := h.sp p hab hr

end Total

end Warp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
