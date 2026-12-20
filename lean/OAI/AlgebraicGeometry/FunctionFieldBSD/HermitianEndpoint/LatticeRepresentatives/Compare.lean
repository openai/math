module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.LatticeRepresentatives.Root
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.LatticeRepresentatives.Jet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Dual
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualPB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTwist

/-!
# Uniform regularity after rounding a lattice class
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open Filter ModSh

section
variable {G : Type*} [CommGroup G] {b : ℕ} (L : Fin b → G)

/-- The list of lattice points in a small box. -/
def lattice {m : ℕ} (v : Fin b → Fin m) : G := ∏ i, L i ^ (v i).val

lemma lattice_round {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (v : Fin b → Fin n) :
    ∃ (u : Fin b → Fin r) (w : Fin b → Fin n),
      lattice L v ^ r * ((lattice L u)⁻¹) ^ n = lattice L w := by
  let a i := (v i).val*r
  refine ⟨fun i ↦ ⟨a i / n, (Nat.div_lt_iff_lt_mul hn).mpr ?_⟩,
          fun i ↦ ⟨a i % n, Nat.mod_lt _ hn⟩, ?_⟩
  · rw [mul_comm r]
    exact Nat.mul_lt_mul_of_pos_right (v i).isLt hr
  · unfold lattice
    rw [inv_pow, mul_inv_eq_iff_eq_mul, ←Finset.prod_pow, ←Finset.prod_pow, ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [←pow_mul, ←pow_mul, ←pow_add]
    exact congrArg _ (by rw [mul_comm _ n, Nat.mod_add_div])
end

namespace Cost

variable {X : Scheme.{0}} {H : X.Line}

/-- Additive cost of twisting by inverse line bundle. -/
def Le (H L : X.Line) (c : ℤ) :=
  ∀ ⦃M : X.Mod⦄ ⦃a : ℤ⦄, M.VB → M.Regular H a →
    (M.twist L⁻¹).Regular H (a + c)

variable {L K : X.Line} {c d : ℤ}
lemma Le.mono (h : Le H L c) (hc : c ≤ d) : Le H L d :=
  fun _ _ v r ↦ (h v r).mono (by omega)

lemma one : Le H 1 0 := by
  intro M a _ h
  simpa [twist_one] using h

lemma Le.mul (h : Le H L c) (k : Le H K d) : Le H (L*K) (c + d) := by
  intro M a v r
  have step := k (v.twist _) (h v r)
  rwa [twist_twist, ←mul_inv_rev, add_assoc] at step

lemma Le.pow (h : Le H L c) (n : ℕ) : Le H (L^n) (n*c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma line (p : H.Polarized) (L : X.Line) : ∃ c, 0 ≤ c ∧ Le H L c := by
  obtain ⟨c, _, t⟩ := p.regular_tensor
  obtain ⟨a, r⟩ := (L⁻¹).vb.fp.exists_regular p
  refine ⟨max 0 (a + c), le_max_left .., fun _ _ v h ↦ ?_⟩
  exact ((t (L⁻¹).vb r.2 v.fp.qc h).of_equiv (tensorTwist ..)).mono (by omega)

lemma box (pol : H.Polarized) {b} (L : Fin b → X.Line) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ {n} (v : Fin b → Fin n), Le H (lattice L v) (n*c) := by
  induction b with
  | zero =>
    refine ⟨0, le_rfl, fun v ↦ ?_⟩
    rw [lattice, Fin.prod_univ_zero, mul_zero]
    exact one
  | succ b ih =>
    obtain ⟨c, pc, h⟩ := line pol (L 0)
    obtain ⟨d, pd, g⟩ := ih (fun i ↦ L i.succ)
    refine ⟨c + d, add_nonneg pc pd, fun v ↦ ?_⟩
    rw [lattice, Fin.prod_univ_succ, mul_add]
    exact ((h.pow (v 0).val).mono (mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (v 0).isLt.le) pc)).mul (g _)

end Cost

open Scheme

/-- A valid rounded T: (T C)^n lies in the bounded lattice box. -/
def Small {X : Scheme.{0}} {b} (L : Fin b → X.Line)
    (n : ℕ) (T : X.TL) (C : X.Line) :=
  ∃ w : Fin b → Fin n, ((T * X.tl C) ^ n) = X.tl (lattice L w)

lemma curvature_pow {X : Scheme.{0}} {b} {L : Fin b → X.Line}
    {n : ℕ} {T : X.TL} {C : X.Line} (h : Small L n T C) :
    T.curv ^ n = 1 := by
  obtain ⟨_, e⟩ := h
  simpa using congrArg TL.curv e

lemma power_decomp {Q n : ℕ} (hQ : 1 ≤ Q) (h : Q ≡ 1 [MOD n]) :
    ∃ t, Q = n*t + 1 := by
  obtain ⟨t, e⟩ := (Nat.modEq_iff_dvd' hQ).mp h.symm
  exact ⟨t, by omega⟩

lemma pow_mod_one {G : Type*} [Monoid G] {x : G} {Q n : ℕ}
    (ex : x ^ n = 1) (hQ : 1 ≤ Q) (h : Q ≡ 1 [MOD n]) :
    x ^ Q = x := by
  obtain ⟨t, rfl⟩ := power_decomp hQ h
  rw [pow_succ, pow_mul, ex, one_pow, one_mul]

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
variable {b : ℕ} (L : Fin b → P.X.Line)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

abbrev pushClosed (P : Panel k d) {I : Type} [Fintype I] [DecidableEq I]
    (G : P.X.TB I) (T : P.X.TL) (q : ℕ) :=
  (G.tw (T ^ p ^ q)⁻¹).sheaf.fwd (P.X.iterateFrobenius p (P.π.charP p) q)

lemma budget :
    ∃ D, ∀ {n T C}, Small L n T C →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (G : P.X.TB I), G.Charge T.curv →
      ∀ᶠ q in atTop, p ^ q ≡ 1 [MOD n] →
        ((pushClosed P G T q).twist C⁻¹).Regular P.F.H D := by
  have pol := P.surface.ample.polarized P.π
  obtain ⟨c, pc, box⟩ := Cost.box pol L
  have pr := (Fact.out : Nat.Prime p)
  refine ⟨c + 1, ?_⟩
  intro n T C h I _ _ G hg
  let A := T * P.X.tl C
  have ha : (G.tw A⁻¹).Neutral := TB.neutral_tw_inv_iff.mpr (by simpa [A] using hg)
  have va := ha.rank.vb
  obtain ⟨d, _, rd⟩ := va.fp.exists_regular pol
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt pr.one_lt).eventually
    (eventually_ge_atTop d.toNat)] with q ge
  intro hq
  have pq : 1 ≤ p ^ q := pow_pos pr.pos _
  have neutral : (G.tw (T ^ p ^ q)⁻¹).Neutral := TB.neutral_tw_inv_iff.mpr
    (by rw [map_pow, pow_mod_one (curvature_pow h) pq hq]; exact hg)
  obtain ⟨w, e⟩ := h
  obtain ⟨t, eq⟩ := power_decomp pq hq
  have ident :
      (G.tw (T ^ p ^ q)⁻¹).twist (C⁻¹ ^ p ^ q) =
      (G.tw A⁻¹).twist ((lattice L w ^ t)⁻¹) := by
    unfold TB.twist
    rw [TB.tw_tw, TB.tw_tw, map_pow, map_inv, inv_pow, ←mul_inv, ←mul_pow,
      map_inv, map_pow, ←e, ←mul_inv, ←pow_mul, ←pow_succ', ←eq]
  apply Regular.of_equiv _ (fwdTwist ..).symm
  rw [Scheme.iterateFrobenius_lineMap]
  apply Regular.of_equiv _ ((neutral.twistSheaf _).fwd _)
  rw [ident]
  apply Regular.of_equiv _ ((ha.twistSheaf _).symm.fwd _)
  let f := P.X.iterateFrobenius p (P.π.charP p) q
  have : IsAffineHom f := by constructor; exact fun _ a ↦ a
  refine Regular.fwd f (((box w).pow t) va rd) (va.twist _).fp.qc
    (q:=↑(p ^ q : ℕ)) ?_ (by omega) ?_
  · rw [Scheme.iterateFrobenius_lineMap, zpow_natCast]
  · have ee : (↑(p ^ q : ℕ) : ℤ) = n*t + 1 := by exact_mod_cast eq
    rw [mul_add, mul_one, ee]
    have ec : d ≤ (↑n:ℤ)*t + 1 := by omega
    linarith

/-- For each charge, choose the rounding data and matching root once,
without specifying any twisted bundle to be approximated later. -/
lemma rounded [EtIntegralBC.{1}] (triv : ∀ i, (P.ι 1).lineMap (L i) = 1)
    {R : P.Path} {j m a} (hj : 0 < j) (hm : 0 < m)
    (s : Return R j m a)
    {n : ℕ} (hn : 0 < n) (cp : Nat.Coprime p n)
    {g} (ad : Admissible P L n g) :
    ∃ (u : Fin b → Fin (p ^ a)) (T : P.X.TL) (M : (P.D 1).Line),
      TL.curv T = g ∧ Small L n T (lattice L u)⁻¹ ∧
      (M ^ n).Isomorphic 1 ∧ Matches hj s n T M := by
  obtain ⟨v, T, rfl, tp⟩ := ad.root _ (cp.pow_left a)
  obtain ⟨u, w, e⟩ := lattice_round L hn (pow_pos (Fact.out : Nat.Prime p).pos a) v
  obtain ⟨M, mn, ma⟩ := s.match_line hj hm cp
    (by simp [map_prod, triv]) tp ad.pointed
  refine ⟨u, T, M, rfl, ⟨w, ?_⟩, mn, ma⟩
  rw [mul_pow, tp, ←map_pow, ←map_mul, ←e]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

/-!
# Twisted-proxy comparison
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open Filter ModSh

/-- Compare two bundles, repeating to equal ranks. -/
def Cross {X : Scheme.{0}} {ι : Type} (b : ι → X) (A : X.Mod) (a : ℕ)
    (E : X.Mod) (e : ℕ) :=
  Hit b (pi fun _ : Fin e ↦ A) (pi fun _ : Fin a ↦ E)

namespace Cross
variable {X Y : Scheme.{0}} {ι : Type} {b : ι → X} {A E : X.Mod} {a e : ℕ}

lemma pb (h : Cross b A a E e) (f : Y ⟶ X)
    {c : ι → Y} (hc : ∀ i, f (c i) = b i) :
    Cross c (A.pb f) a (E.pb f) e :=
  Hit.trans (Hit.equiv (pbPi ..).symm) ((Hit.pb h f hc).trans (.equiv (pbPi ..)))

lemma twist (h : Cross b A a E e) (L : X.Line) : Cross b (A.twist L) a (E.twist L) e := by
  obtain ⟨f, h⟩ := h
  refine Hit.trans (Hit.equiv (twistPi ..).symm)
    (Hit.trans ?_ (.equiv (twistPi ..)))
  exact ⟨f.twist L, h⟩

lemma right (h : Cross b A a E e) {E'} (u : E.Equiv E') : Cross b A a E' e :=
  Hit.trans h (.equiv (.piCongrRight (fun _ ↦ u)))

end Cross

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

variable [IsAlgClosed k]

omit [Fact (ringChar k).Prime] in
lemma compare_jet (D : ℤ) :
    ∃ d₁, ∀ {j} (hj : 0 < j) (C : P.X.Line) {a e} {B E : (R.Jet j).Mod},
      B.VBOfRank a → E.VBOfRank e →
      ((B.pb (R.closed hj)).dual.twist C).Regular P.F.H d₁ →
      ((E.pb (R.closed hj)).twist C⁻¹).Regular P.F.H D →
      Cross (R.point hj) B a E e := by
  have pol := P.surface.ample.polarized P.π
  obtain ⟨t, _, tensor⟩ := pol.regular_tensor
  obtain ⟨g, g0, gen⟩ := pol.regular_generated
  refine ⟨-g-t-D, ?_⟩
  intro j hj C a e B E b v rb re
  apply hit_copies (R.jetSp j) _ b v
  have wh := b.vb.dual.tensor v.vb
  have bound : ((B.dual.tensor E).pb (R.closed hj)).Regular P.F.H (-g) := by
    have s := tensor ((b.vb.pb _).dual.twist C) rb
      ((v.vb.pb _).twist _).fp.qc re
    have r := s.of_equiv (twistTensor ..)
    rw [mul_inv_cancel, twist_one, sub_add_cancel, sub_add_cancel] at r
    exact r.of_equiv (((b.vb.pbDual _).symm.tensor (.refl _)).trans (pbTensor ..).symm)
  apply R.generated_jet wh hj _ (bound.acyclic (by omega))
  simpa only [zpow_zero, twist_one] using gen (wh.pb _).fp bound 0 (by omega)

open Scheme.TB

variable {I : Type} [Fintype I] [DecidableEq I]

lemma cancel_tl {X Y : Scheme.{0}} (f : Y ⟶ X)
    {T : X.TL} {G : X.TB I} (h : (G.tw T⁻¹).Neutral)
    {N : Y.Line} (iso : (f.tlMap T).Isomorphic (Y.tl N)) :
    Nonempty ((((G.tw T⁻¹).sheaf.pb f).twist N).Equiv (G.pull f).sheaf) := by
  let G' := (G.tw T⁻¹).pull f
  have n : G'.Neutral := h.pull _
  have b : (G'.twist N).Isomorphic (G.pull f) := by
    have e := (Isomorphic.refl G').tw_congr iso.symm
    unfold G' at *
    simpa [Scheme.TB.twist, pull_tw, tw_tw] using e
  exact ⟨(((h.isBC_pull f).pbEquiv.twist N).trans (n.twistSheaf _).symm).trans
    (b.equivSheaf (n.twist N))⟩

variable {R} {j m : ℕ}

abbrev Return.proxy {a} (s : Return R j m a) (B : (R.Jet j).Mod) (M : (P.D 1).Line) :=
  (B.pb ((R.jetF j).ι m)).twist (s.div.lineMap M)

lemma regular_of_iter {X : Scheme.{0}} {A B : X.Mod} {n} (h : IterExt A n B)
    {H C : X.Line} {d₁} (r : (A.twist C).Regular H d₁) :
    (B.twist C).Regular H d₁ := by
  induction h with
  | one e => exact r.of_equiv (e.twist C)
  | add s _ _ i j => exact (s.twist C).regular_mid i j

variable (R) [SmoothOfRelativeDimension 2 R.π]

lemma compare_samples {b} (L : Fin b → P.X.Line) :
    ∃ d₁, ∀ {j m a} (hj : 0 < j) (hm : 0 < m) (s : Return R j m a)
      {c limit} (K : Templates R hj hm c limit) {n T C M} {B : (R.Jet j).Mod},
      Small L n T C →
      Matches hj s n T M →
      B.VBOfRank K.a →
      ((B.pb (R.closed hj)).dual.twist C).Regular P.F.H d₁ →
      Tame R hj hm c K.a (s.proxy B M) →
      (∃ i, Tracks (R.pointD hj hm) (s.proxy B M) K.b (K.model i)) →
      Samples R hj hm K n T.curv := by
  obtain ⟨D, reg⟩ := budget L
  obtain ⟨d₁, cross⟩ := compare_jet R D
  refine ⟨d₁, ?_⟩
  intro j m a hj hm s c limit K n T C M B h ma vb rb tame tr I _ _ _ G cg
  obtain ⟨i, _, it, hit⟩ := tr
  filter_upwards [reg h G cg] with q rq
  intro hq g' G' gn cg' cl lift
  have pq : 1 ≤ p^q := pow_pos (Fact.out : Nat.Prime p).pos _
  obtain ⟨T', ct, closed, iso⟩ := ma q g' gn (by rwa [pow_mod_one (curvature_pow h) pq hq])
  let E := G'.tw T'⁻¹
  have en : E.Neutral := neutral_tw_inv_iff.mpr (by rwa [ct])
  have re : (((E.sheaf.fwd (R.jetFrob q j)).pb (R.closed hj)).twist C⁻¹).Regular P.F.H D := by
    apply regular_of_iter (R.layers_jetFrob q hj en.rank.vb)
    apply Regular.of_equiv _
      (((en.isBC_pull _).pbEquiv.symm.fwd _).twist _)
    unfold E
    rw [pull_tw, lift, map_inv, closed]
    exact rq hq
  refine ⟨_, _, i, tame, ?_, it, hit⟩
  have step := ((cross hj C vb (R.fwd_jet q en.rank) rb re).pb _ (fun x ↦ R.ι_pointD hj hm x)).twist
    (s.div.lineMap M)
  exact step.right (((pbFwd (R.jetFrobD_sq q j m).flip en.rank.fp.qc).twist _).trans
    ((fwdTwist ..).trans ((cancel_tl _ en iso).some.fwd _)))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
