module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.BertiniSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Bertini
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundStep
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Difference
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Uniform regularity of torsion lines

On a smooth projective geometrically connected variety, infinite base.

Induct on dimension. Restrict to a smooth cut, where we have uniform
regularity b by induction. By the restriction exact sequence, this gives
uniform vanishing in degrees ≥2. For high twist c, the Euler characteristic
is positive (and torsion does not affect it), so each such twisted line
has sections, so h⁰ is uniformly bounded by that of the double twist of
the trivial line. Hence a uniform bound on h¹. But h¹ drops with each
further twist until zero: a plateau implies restriction of sections to
the cut is surjective, which persists after twisting (by regularity on
the cut), so the plateau continues and we already had zero.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k : Type} [Field k] {X Y : Scheme.{0}} {D : X.Line}

open Function ModSh

section

variable (f : X ⟶ Sp k) [IsProper f] {K M N : X.Mod}

private lemma sections_of_h_le {u : K.Hom M} {v : M.Hom N}
    (s : ShortExact u v) (k' : K.FP) (m : M.FP) (n : N.Acyclic)
    (h : K.h f 1 ≤ M.h f 1) :
    Surjective v.sections := by
  let := K.scalar f.spSections
  let := M.scalar f.spSections
  have := k'.finite_H f 1
  have := m.finite_H f 1
  have sur : Surjective (u.HLinear f.spSections 1) :=
    fun x => (s.les.mid 1 x).mp ((n 1 (by decide)).elim ..)
  have inj : Injective (u.H 1) :=
    ((u.HLinear f.spSections 1).injective_iff_surjective_of_finrank_eq_finrank
      (h.antisymm (LinearMap.finrank_le_finrank_of_surjective sur))).mpr sur
  intro x
  have eq : s.conn (show (0:ℤ)+1 = 1 from rfl) (N.hZero x) = 0 := by
    apply inj
    rw [map_zero]
    exact (s.les.left (show (0:ℤ)+1 = 1 from rfl) _).mpr ⟨_, rfl⟩
  obtain ⟨y,hy⟩ := (s.les.right rfl _).mp eq
  obtain ⟨z,rfl⟩ := M.hZero.surjective y
  exact ⟨z, N.hZero.injective ((v.H_hZero z).symm.trans hy)⟩

private lemma plateau (g : ℤ → ℕ) (b : ℤ) :
    ∃ i, b ≤ i ∧ i ≤ b + g b ∧ g i ≤ g (i+1) := by
  suffices ∀ j : ℕ, ∀ b, g b ≤ j → ∃ i, b ≤ i ∧ i ≤ b + j ∧ g i ≤ g (i+1) from
    this _ _ le_rfl
  intro j
  induction j with
  | zero => exact fun b _ => ⟨b, by omega⟩
  | succ j ih =>
    intro b hb
    by_cases h : g b ≤ g (b+1)
    · exact ⟨b, by omega⟩
    obtain ⟨i,hi⟩ := ih (b+1) (by omega)
    exact ⟨i, by omega⟩

/-- Regularity from regularity on a cut, with cost bounded by h¹. -/
private lemma regular_cut (ha : D.IsVeryAmple f) :
    ∃ C : ℤ, ∀ {M N : X.Mod}, M.FP → N.QC →
      ∀ {u : (M.twist D⁻¹).Hom M} {v : M.Hom N}, ShortExact u v →
      ∀ b : ℤ, N.Regular D (b-C) →
        (∀ i : ℤ, 2 ≤ i → Subsingleton ((M.twist (D^b)).H i)) ∧
        M.Regular D (b + (M.twist (D^b)).h f 1) := by
  have := f.noetherian_dom
  have pol := ha.isAmple.polarized f
  obtain ⟨C, hC, prop⟩ := pol.regular_step ha.globallyGenerated
  refine ⟨C, fun {M N} fp qc {u v} s b reg => ?_⟩
  obtain ⟨B, -, high⟩ := fp.exists_regular pol
  have shift (n : ℤ) : (M.twist D⁻¹).twist (D^n) = M.twist (D^(n-1)) := by
    rw [twist_twist, zpow_sub, zpow_one]
  constructor
  · intro i hi
    suffices ∀ n : ℤ, b ≤ n → Subsingleton ((M.twist (D^n)).H i) from this b le_rfl
    intro n hn
    obtain ⟨m, hm, h⟩ := exists_ge_ge B n
    induction n, h using Int.leInductionDown with
    | base => exact high m hm i (by omega)
    | pred n _ ih =>
      rw [← shift]
      exact Cx.zero_of_exact_zero ((s.twist _).les.left (sub_add_cancel i 1))
        (reg n (by omega) _ (by omega)) (ih (by omega))
  · obtain ⟨j, hj, hj', hj''⟩ := plateau (fun i => (M.twist (D^i)).h f 1) b
    have surj (i : ℤ) (hi : j + 1 ≤ i) : Surjective (v.twist (D^i)).sections := by
      induction i, hi using Int.leInduction with
      | base =>
        apply sections_of_h_le f (s.twist _) ((fp.twist _).twist _) (fp.twist _)
          (reg _ (by omega))
        rw [shift, add_sub_cancel_right]
        exact hj''
      | succ i hi ih =>
        rw [zpow_add, zpow_one, mul_comm]
        exact (Hom.surjective_sections_equiv _ _
          (M.twistTwist ..) (N.twistTwist ..) (fun _ _ => rfl)).mp
            (prop (qc.twist _) ((reg.twist i).mono (by omega)) _ ih)
    intro n hn
    obtain ⟨m, hm, h⟩ := exists_ge_ge B n
    induction n, h using Int.leInductionDown with
    | base => exact high m hm
    | pred n _ ih =>
      rw [← shift]
      exact (s.twist _).acyclic_left (ih (by omega)) (reg n (by omega)) (surj n (by omega))

open LineBundle

variable [IsIntegral X]

private lemma bound_one {E : X.Line} (pos : 0 < E.toMod.euler f)
    (van : ∀ L : X.Line, IsOfFinAddOrder (X.pic L) → ∀ i : ℤ, 2 ≤ i →
      Subsingleton ((E * L).toMod.H i))
    (L : X.Line) (h : IsOfFinAddOrder (X.pic L)) :
    (E * L).toMod.h f 1 ≤ (E * E).toMod.h f 0 := by
  have := f.noetherian_dom
  have lt (L : X.Line) (h : IsOfFinAddOrder (X.pic L)) :
      (E * L).toMod.h f 1 < (E * L).toMod.h f 0 := by
    have χ : 0 < (E * L).toMod.euler f := by
      obtain ⟨r,hr,kill⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
      rw [← X.pic_pow, X.pic_eq_zero] at kill
      rw [mul_comm, toMod_mul, euler_twist_torsion f hr.ne' kill E.fp]
      exact pos
    rw [euler_eq_sum_of_vanish f 2 (fun i hi => h_eq_zero f (van L h i (by omega)))] at χ
    norm_num [Finset.sum_range_succ] at χ
    omega
  refine (lt L h).le.trans ?_
  obtain ⟨s,hs,hn⟩ := exists_section_of_h_pos ((lt L⁻¹
    (by rw [X.pic_inv]; exact h.neg)).trans_le' (Nat.zero_le _))
  have := hs.cut.closed
  have se := hs.cut.shortExact_cut_vb hs
    (fun x => isRegular_iff_mem_nonZeroDivisors.mp (hs.isRegular hn x))
    (E*E).vb ((X.cutι s).map𝒪.isBC_mapLine _)
  have ineq := se.h_left_le f ((E*E).fp.twist _) ((LineBundle.fp _).fwd _) 0
  rw [h_neg _ _ (show 0 - 1 < (0:ℤ) by decide), zero_add, ← toMod_mul,
    show (E * L⁻¹)⁻¹ * (E * E) = E * L by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_comm]] at ineq
  exact ineq

private lemma exists_high (ha : D.IsVeryAmple f) (b : ℤ) :
    ∃ n : ℤ, b ≤ n ∧ 0 < (D^n).toMod.euler f := by
  have := f.noetherian_dom
  obtain ⟨m,hm,h⟩ := (1 : X.Line).fp.exists_regular (ha.isAmple.polarized f)
  obtain ⟨n,hn,hn'⟩ := exists_ge_ge m b
  have ac := h n hn
  rw [← toMod_mul, mul_one] at ac
  refine ⟨n,hn',?_⟩
  rw [euler_of_acyclic f ac, Int.natCast_pos, Nat.pos_iff_ne_zero,
      Ne, (D^n).fp.h_zero_eq_zero_iff f, not_subsingleton_iff_nontrivial,
      nontrivial_sections_iff]
  let x : X := Classical.ofNonempty
  have gen : (D^n).GloballyGenerated := by
    lift n to ℕ using by omega
    rw [zpow_natCast]
    exact ha.globallyGenerated.pow _
  obtain ⟨s,p,q⟩ := gen x
  exact ⟨s,p,fun e => q.ne_zero (congrFun e x)⟩

private def Uniform (D : X.Line) : Prop :=
  ∃ b : ℤ, ∀ L : X.Line, IsOfFinAddOrder (X.pic L) → L.toMod.Regular D b

private lemma induct_step (ha : D.IsVeryAmple f)
    {s : X.Raw} (hs : D.Reg s) (hr : ∀ x, IsRegular (s x))
    {i : Y ⟶ X} (hi : i.IsHypersurface s)
    (u : Uniform (i.lineMap D)) : Uniform D := by
  have := f.noetherian_dom
  have := hi.closed
  obtain ⟨B,ih⟩ := u
  obtain ⟨C,cut⟩ := regular_cut f ha
  obtain ⟨b,hb,pos⟩ := exists_high f ha (B+C)
  have aux (L : X.Line) (h : IsOfFinAddOrder (X.pic L)) :
      (∀ j : ℤ, 2 ≤ j → Subsingleton (((D^b)*L).toMod.H j)) ∧
      L.toMod.Regular D (b + ((D^b)*L).toMod.h f 1) := by
    rw [toMod_mul]
    refine cut L.fp (((i.lineMap L).fp.fwd i).qc)
      (hi.shortExact_cut_vb hs (fun x => isRegular_iff_mem_nonZeroDivisors.mp (hr x))
        L.vb (i.map𝒪.isBC_mapLine L)) b ?_
    exact (ih (i.lineMap L) (i.picMap.isOfFinAddOrder h)).fwd i (i.lineMap L).fp.qc
      (q := 1) (by rw [zpow_one]) (by decide) (by omega)
  refine ⟨b + ((D^b)*(D^b)).toMod.h f 0, fun L h => (aux L h).2.mono ?_⟩
  exact add_le_add_right (Int.ofNat_le.mpr
    (bound_one f pos (fun L h => (aux L h).1) L h)) _

end

variable (f : X ⟶ Sp k)

private lemma dim_zero [IsProper f] (h : Order.krullDim X ≤ (0 : ℕ)) : Uniform D := by
  have := f.noetherian_dom
  exact ⟨0,fun _ _ _ _ _ _ => H_vanish _ h (by omega)⟩

variable [Infinite k] [IsProjective f] [Smooth f] [GeometricallyConnected f]

private lemma uniform (ha : D.IsVeryAmple f) {d : ℕ} (hd : ∀ x, f.rdim x = d) :
    Uniform D := by
  induction d generalizing X with
  | zero =>
    have := IsProjective.isProper f
    have := GeometricallyConnected.connectedSpace f f.isOpenMap
    apply dim_zero f
    rw [← Scheme.topologicalKrullDim_eq, ← f.rdim_eq_dim Classical.ofNonempty, hd]
  | succ d ih =>
    have := bertini
    have := IsProjective.isProper f
    have := GeometricallyConnected.connectedSpace f f.isOpenMap
    have := f.isIntegral_of_smooth
    have dim : Order.krullDim X = d.succ := by
      rw [← Scheme.topologicalKrullDim_eq, ← f.rdim_eq_dim Classical.ofNonempty, hd]
    obtain ⟨s,hs⟩ := Bertini.exists_goodCut (by rw [dim]; exact_mod_cast d.succ_pos) ha
    have hi := hs.reg.cut
    have := hi.closed
    apply induct_step f ha hs.reg hs.regular hi
    by_cases hz : d = 0
    · subst d
      exact dim_zero (X.cutι s ≫ f) (hi.krullDim_le hs.regular (by simp [dim]))
    have := f.noetherian_dom
    have := Bertini.connected f (by rw [dim]; exact_mod_cast show 2 ≤ d.succ by omega)
      ha.isAmple hs.reg hs.regular hi
    have := IsProjective.comp_isClosedImmersion (X.cutι s) f
    have := hs.smooth hi
    exact ih _ (ha.pull_immersion _) (fun y =>
      Nat.add_right_cancel ((hs.rdim hi y).trans (hd _)))

/-- Uniform regularity of torsion lines. -/
public theorem regular_torsion (ha : D.IsVeryAmple f) :
    ∃ b : ℤ, ∀ L : X.Line, IsOfFinAddOrder (X.pic L) → L.toMod.Regular D b := by
  have := GeometricallyConnected.connectedSpace f f.isOpenMap
  let x : X := Classical.ofNonempty
  exact uniform f ha (d := f.rdim x) (fun y => by
    exact_mod_cast (f.rdim_eq_dim y).trans (f.rdim_eq_dim x).symm)

include f in
/-- A fixed twist makes all torsion lines globally generated. -/
public theorem generated_torsion :
    ∃ H : X.Line, ∀ L : X.Line, IsOfFinAddOrder (X.pic L) →
      (H * L).GloballyGenerated := by
  have := IsProjective.isProper f
  have := f.noetherian_dom
  obtain ⟨D,ha⟩ := IsProjective.exists_isVeryAmple f
  obtain ⟨b,hb⟩ := regular_torsion f ha
  obtain ⟨c, -, hc⟩ := (ha.isAmple.polarized f).regular_generated
  refine ⟨D^(b+c),fun L h => Generated.globallyGenerated ?_⟩
  rw [LineBundle.toMod_mul]
  exact hc L.fp (hb L h) _ le_rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
