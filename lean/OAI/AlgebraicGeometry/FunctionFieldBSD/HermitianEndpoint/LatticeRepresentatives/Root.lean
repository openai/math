module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PathLayers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Retreat
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.LiftRoot
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Line
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafUnit

/-!
# Root transport
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

variable {j m : ℕ} (hj : 0 < j) (hm : 0 < m)

open Panel.Path

omit [Fact (ringChar k).Prime] in
abbrev core {j m} (hj : 0 < j) (hm : 0 < m) : P.D 1 ⟶ (R.jetF j).D m :=
  P.X.thickIncl P.F.x hm ≫ R.closedD hj m

omit [Fact (ringChar k).Prime] in
@[reassoc] lemma core_ι :
    core R hj hm ≫ (R.jetF j).ι m = P.ι 1 ≫ R.closed hj := by
  rw [core, Category.assoc, (R.closedDSq hj m).w, ← Category.assoc, Scheme.thickIncl_ι]

/-- A high-power transition from the jet and its thick divisor
back to the closed fiber and the curve. -/
structure Return (j m a : ℕ) where
  jet : R.Jet j ⟶ P.X
  div : (R.jetF j).D m ⟶ P.D 1
  over : jet ≫ R.i =
    (R.Jet j).iterateFrobenius p ((R.jetSp j).charP p) a ≫ R.jetι j
  compat : div ≫ P.ι 1 = (R.jetF j).ι m ≫ jet

namespace Return
attribute [reassoc] over compat
variable {R} {a : ℕ} (s : Return R j m a)

@[reassoc] lemma jet_closed :
    s.jet ≫ R.closed hj =
      (R.Jet j).iterateFrobenius p ((R.jetSp j).charP p) a := by
  rw [←cancel_mono (R.jetι j), Category.assoc, closed_jetι, over]

@[reassoc] lemma closed_jet :
    R.closed hj ≫ s.jet = P.X.iterateFrobenius p (P.π.charP p) a := by
  rw [←cancel_mono (R.closed hj), Category.assoc, jet_closed]
  exact Scheme.iterateFrobenius_naturality ..

@[reassoc] lemma div_core :
    s.div ≫ core R hj hm =
      ((R.jetF j).D m).iterateFrobenius p (((R.jetF j).ι m ≫ R.jetSp j).charP p) a := by
  rw [←cancel_mono ((R.jetF j).ι m), Category.assoc, core_ι,
    compat_assoc, jet_closed]
  exact Scheme.iterateFrobenius_naturality ..

lemma core_div :
    core R hj hm ≫ s.div = (P.D 1).iterateFrobenius p ((P.ι 1 ≫ P.π).charP p) a := by
  rw [←cancel_mono (core R hj hm), Category.assoc, div_core]
  exact Scheme.iterateFrobenius_naturality ..

lemma div_point (b) :
    s.div (R.pointD hj hm b) = P.pointD zero_lt_one b := by
  apply (P.ι 1).isClosedEmbedding.injective
  rw [←Scheme.Hom.comp_apply, compat, Scheme.Hom.comp_apply, ι_pointD, P.ι_pointD,
    point, ←Scheme.Hom.comp_apply, closed_jet]
  rfl

def extend (q : ℕ) : Return R (j * p^q) (m * p^q) (q + a) where
  jet := R.jetFrob q j ≫ s.jet
  div := R.jetFrobD q j m ≫ s.div
  compat := by rw [Category.assoc, compat, jetFrobD_ι_assoc]
  over := by
    rw [Category.assoc, over,
      Scheme.iterateFrobenius_naturality_assoc p ((R.jetSp _).charP p), Scheme.thickFrob_ι,
      Nat.add_comm, Scheme.iterateFrobenius_add, Category.assoc,
      Scheme.iterateFrobenius_naturality _ ((R.jetSp _).charP p)]

end Return

lemma return_exists (a : ℕ) (hj : 0 < j) (gj : j ≤ p^a) (gm : m ≤ p^a) :
    Nonempty (Return R j m a) := by
  have h : ∃ f, f ≫ P.ι 1 = (R.jetF j).ι m ≫ R.retreat hj a gj := by
    apply (P.F.reg_x.thick _).lift
    rw [pow_one, ← R.pull_closed hj]
    change Scheme.Hom.rawMap _ ((R.closed hj).rawMap _) = _
    rw [← RingHom.comp_apply, ←Scheme.Hom.comp_rawMap, Category.assoc, retreat_closed,
      Scheme.Hom.comp_rawMap, RingHom.comp_apply, Scheme.iterateFrobenius_rawMap, map_pow]
    apply pow_eq_zero_of_le gm
    rw [←map_pow]
    exact ((R.jetF j).reg_x.thick m).eq_zero
  obtain ⟨_, h⟩ := h
  exact ⟨⟨_, _, by rw [←closed_jetι R hj, retreat_closed_assoc], h⟩⟩

open _root_.AlgebraicGeometry.Scheme

section
variable {X : Scheme.{0}} {T U : X.TL} {n r : ℕ}

lemma tl_iso_coprime (h : r.Coprime n)
    (a : (T ^ r).Isomorphic (U ^ r)) (b : (T ^ n).Isomorphic (U ^ n)) :
    T.Isomorphic U := by
  rw [← zpow_one T, ← zpow_one U, ← show (Nat.gcd r n : ℤ) = 1 from by rw [h.gcd_eq_one]; rfl,
    Nat.gcd_eq_gcd_ab]
  simp only [zpow_add, zpow_mul, zpow_natCast]
  exact (a.zpow _).mul (b.zpow _)

lemma neutral_root (h : r.Coprime n) (c : T.curv = 1) (t : T ^ n = 1) :
    ∃ M, (X.tl M ^ n).Isomorphic 1 ∧ T.Isomorphic (X.tl M ^ r) := by
  obtain ⟨M, e⟩ := (@TL.curv_eq_one_iff X (T ^ r.gcdA n)).mp (by rw [map_zpow, c, one_zpow])
  refine ⟨M, ?_, ?_⟩
  · convert e.symm.pow n using 1
    rw [←zpow_natCast, ←zpow_mul, mul_comm, zpow_mul, zpow_natCast, t, one_zpow]
  · rw [← zpow_one T, ← show (Nat.gcd r n : ℤ) = 1 from by rw [h.gcd_eq_one]; rfl,
      Nat.gcd_eq_gcd_ab, zpow_add, mul_comm (r : ℤ), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      t, one_zpow, mul_one]
    exact e.pow _

/-- For neutral twisted lines the absolute Frobenius pulls back to a power,
up to isomorphism. -/
lemma neutral_frob {l : ℕ} [Fact l.Prime] (hl : (l : Γ(X, ⊤)) = 0) (a : ℕ)
    (c : T.curv = 1) :
    (T ^ l ^ a).Isomorphic ((X.iterateFrobenius l hl a).tlMap T) := by
  obtain ⟨M, e⟩ := TL.curv_eq_one_iff.mp c
  refine (e.pow _).trans ?_
  simpa only [Hom.tlMap_tl, iterateFrobenius_lineMap, map_pow] using
    (e.symm.pull (X.iterateFrobenius l hl a))

omit [Fact (ringChar k).Prime] in
lemma unit_nat (π : X ⟶ Sp k) (h : Nat.Coprime p n) : IsUnit (n : Γ(X, ⊤)) := by
  have hc := h.isCoprime.map (Int.castRingHom Γ(X, ⊤))
  simp only [map_natCast, π.charP p] at hc
  exact hc.isUnit_of_dvd' (dvd_zero _) dvd_rfl

end

variable {R} {n : ℕ} (cp : Nat.Coprime (ringChar k) n) [EtIntegralBC.{1}]

include cp hm in
lemma Return.neutral_match {a : ℕ} (s : Return R j m a)
    {M : (P.D 1).TL} (mn : (M ^ n).Isomorphic 1)
    {T : ((R.jetF j).D m).TL} (hT : T ^ n = 1)
    (h : ((core R hj hm).tlMap T).Isomorphic (M ^ p^a))
    (hc : ((core R hj hm).tlMap T).curv = 1) :
    T.Isomorphic (s.div.tlMap M) := by
  have c : T.curv = 1 := by
    have : AlgebraicGeometry.Surjective (core R hj hm) :=
      ⟨fun x ↦ ⟨s.div x, by rw [←Scheme.Hom.comp_apply, s.div_core];rfl⟩⟩
    apply (core R hj hm).gerbMap_root_inj (unit_nat ((R.jetF j).ι m ≫ R.jetSp j) cp)
    · rw [← map_pow, hT, map_one, one_pow]
    · rw [← Hom.curv_tlMap, hc, map_one]
  apply tl_iso_coprime (cp.pow_left a)
  · have e := h.pull s.div
    rw [←Hom.tlMap_comp, s.div_core, map_pow] at e
    exact (neutral_frob (((R.jetF j).ι m ≫ R.jetSp j).charP p) a c).trans e
  · simpa only [hT, map_pow, map_one] using mn.symm.pull s.div

include cp hm in
lemma Return.lift_root {a : ℕ} (s : Return R j m a)
    {V : P.X.Line} (tv : (P.ι 1).lineMap V = 1)
    {T : P.X.TL} (tp : T ^ n = P.X.tl (V ^ p ^ a))
    (point : ((P.ι 1).tlMap T).curv = 1)
    {M : (P.D 1).Line} (mn : ((P.D 1).tl M ^ n).Isomorphic 1)
    (e : ((P.ι 1).tlMap T).Isomorphic ((P.D 1).tl M ^ p ^ a))
    {g : (R.Jet j).Gerb} (gn : g ^ n = 1)
    (cg : T.curv = (R.closed hj).gerbMap g) :
    ∃ T', TL.curv T' = g ∧ (R.closed hj).tlMap T' = T ∧
      (((R.jetF j).ι m).tlMap T').Isomorphic
        (((R.jetF j).D m).tl (s.div.lineMap M)) := by
  let K := (R.Jet j).tl (s.jet.lineMap V)
  obtain ⟨T', c, t, cl⟩ := (R.closed hj).lift_curv (unit_nat (R.jetSp j) cp)
    (show K.curv = g ^ n by rw [gn]; exact curv_tl _) cg
    (by rw [tp]; unfold K; rw [Hom.tlMap_tl, ←MonoidHom.comp_apply _ _ V, ←Hom.comp_lineMap,
      s.closed_jet, iterateFrobenius_lineMap])
  refine ⟨T', c, cl, ?_⟩
  rw [←Hom.tlMap_tl]
  apply s.neutral_match hj hm cp mn
  · rw [← map_pow, t]
    unfold K
    rw [Hom.tlMap_tl, ←MonoidHom.comp_apply _ _ V, ←Hom.comp_lineMap, ← s.compat,
      Hom.comp_lineMap, MonoidHom.comp_apply, tv, map_one, map_one]
  · rwa [← Hom.tlMap_comp, core_ι, Hom.tlMap_comp, cl]
  · rwa [← Hom.tlMap_comp, core_ι, Hom.tlMap_comp, cl]

omit [EtIntegralBC.{1}] in
def Matches {a : ℕ} (s : Return R j m a) (n : ℕ) (T : P.X.TL)
    (M : (P.D 1).Line) : Prop :=
  ∀ (q : ℕ) (g : (R.Jet (j * p^q)).Gerb), g ^ n = 1 →
    (R.closed (mul_pow_pos' hj q)).gerbMap g = T.curv ^ p^q →
    ∃ T', TL.curv T' = g ∧
      (R.closed (mul_pow_pos' hj q)).tlMap T' = T ^ p^q ∧
      let D := (R.jetF (j * p^q)).D (m * p^q)
      (((R.jetF (j * p^q)).ι (m * p^q)).tlMap T').Isomorphic
        (D.tl ((R.jetFrobD q j m).lineMap (s.div.lineMap M)))

include cp hm in
lemma Return.match_line {a : ℕ} (s : Return R j m a)
    {V : P.X.Line} (tv : (P.ι 1).lineMap V = 1)
    {T : P.X.TL} (tp : T ^ n = P.X.tl (V ^ p ^ a))
    (point : (P.ι 1).gerbMap T.curv = 1) :
    ∃ M : (P.D 1).Line, (M ^ n).Isomorphic 1 ∧ Matches hj s n T M := by
  rw [← Hom.curv_tlMap] at point
  obtain ⟨M, mn, e⟩ := neutral_root (cp.pow_left a) point
    (by rw [←map_pow, tp, Hom.tlMap_tl, map_pow, tv, one_pow, map_one])
  refine ⟨M, Scheme.tl_iso_iff.mp (by simpa using mn), ?_⟩
  intro q g gn eqg
  simp only
  rw [← MonoidHom.comp_apply _ _ M, ←Hom.comp_lineMap]
  exact (s.extend q).lift_root (mul_pow_pos' hj q) (mul_pow_pos' hm q) cp tv
    (by rw [pow_right_comm, tp, ←map_pow, ←pow_mul, pow_add, mul_comm])
    (by rw [map_pow, map_pow, point, one_pow]) mn
    (by rw [map_pow, pow_add, mul_comm, pow_mul];exact e.pow _)
    gn (by rw [map_pow, eqg])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
