module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import Mathlib.Analysis.Complex.Polynomial.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Flute.Chimes

open Common Modular.Geo CategoryTheory

variable {R : Type} [CommRing R] {m : ℕ}

section Grid

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {P : FrameGrid R A B} {a a' : A} {b b' : B} {w w' : P.E} {r r' : Rˣ}

structure Fr (m : ℕ) (w : P.E) (a : A) (b : B) (r : Rˣ) : Prop where
  left : P.fst w = a
  right : P.snd w = b
  eqn : P.v.mul m w = r • P.v.zero a

namespace Fr

lemma smul (h : Fr m w a b r) (s : Rˣ) : Fr m (s • w) a b (s^m*r) :=
  ⟨by simp [h.left], by simp [h.right], by simp [h.eqn, mul_smul]⟩

lemma hadd (h : Fr m w a b r) (h' : Fr m w' a' b r') :
    Fr m (P.h.add w w') (a+a') b (r*r') := by
  have e := h.right.trans h'.right.symm
  refine ⟨?_, ?_, ?_⟩
  · simp [e, h.left, h'.left]
  · simp [e, h'.right]
  rw [P.vmul_hadd _ e, h.eqn, h'.eqn]
  simp [P.h_add_smul]

lemma vadd (h : Fr m w a b r) (h' : Fr m w' a b' r') :
    Fr m (P.v.add w w') a (b+b') (r*r') := by
  have e := h.left.trans h'.left.symm
  refine ⟨?_, ?_, ?_⟩
  · simp [e, h'.left]
  · simp [e, h.right, h'.right]
  rw [P.v.mul_add _ e, h.eqn, h'.eqn]
  simp [P.v_add_smul]

lemma uniq (h : Fr m w a b r) (h' : Fr m w a b r') : r = r' :=
  (P.eq_ratio r h.eqn.symm).trans (P.eq_ratio r' h'.eqn.symm).symm

lemma compare (h : Fr m w a b r) (h' : Fr m w' a b r') :
    ∃ s : Rˣ, s • w' = w ∧ s^m * r' = r := by
  obtain ⟨s, rfl⟩ := (P.torsor (h.left.trans h'.left.symm)
    (h.right.trans h'.right.symm)).exists
  exact ⟨s, rfl, (h'.smul s).uniq h⟩

lemma hmul (h : Fr m w a b 1) (n : ℤ) :
    Fr m (P.h.mul n w) (n • a) b 1 := by
  refine ⟨by simp [h.left], by simp [h.right], ?_⟩
  rw [← P.hmul_vmul, h.eqn]
  simp

lemma diff (h : Fr m w a b 1) (h' : Fr m w' a' b 1)
    (e : P.h.mul m w' = P.h.mul m w) :
    ∃ u, P.fst u = a'-a ∧ P.snd u = b ∧ P.weil m u = 1 := by
  have hn := h.hmul (-1)
  have hs := h'.hadd hn
  rw [neg_one_smul, ← sub_eq_add_neg, mul_one] at hs
  refine ⟨_, hs.left, hs.right, (P.weil_eq (r := 1) (s := 1) ?_ ?_).trans (div_one _)⟩
  · rw [hs.right, one_smul, P.h.mul_add _ (h'.right.trans hn.right.symm), e, P.h.mul_mul,
      ← P.h.add_mul]
    simp [h.right]
  · rw [hs.left, hs.eqn]

end Fr
end Grid

variable {A B : GS R} {P : Biext A B}
  {S T : Type} [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T}
  {x x' : A.pt f} {y y' : B.pt f}
  {w : (P.obj f).E} {r : Sˣ}

lemma Fr.map (h : Fr m w x y r) (i : S →+* T) (e : i.comp f = g) :
    Fr m (P.map i e w) (A.map i e x) (B.map i e y) (Units.map i.toMonoidHom r) := by
  refine ⟨by simp [h.left], by simp [h.right], ?_⟩
  rw [← P.map_v_mul, h.eqn, P.map_smul, P.map_v_zero]

variable [IsLocalRing S] [IsLocalRing T]

/-- Vertical power pairing against torsion (junk when the second input
is not killed by m). -/
@[no_expose]
def bell (P : Biext A B) (m : ℕ) (x : A.pt f) (y : B.pt f) : Kum m S :=
  Kum.unit _ ((P.obj f).ratio ((P.obj f).v.mul m (P.pick x y))
    ((P.obj f).v.zero x))

variable (P)

lemma exists_fr (x : A.pt f) (hy : m • y = 0) :
    ∃ (w : (P.obj f).E) (r : Sˣ), Fr m w x y r ∧ bell P m x y = Kum.unit m r :=
  ⟨P.pick x y, _, ⟨by simp, by simp, ((P.obj f).ratio_smul (by simp)
    (by simp [hy])).symm⟩, rfl⟩

lemma Fr.bell_eq {P : Biext A B} {w : (P.obj f).E}
    (h : Fr m w x y r) (hy : m • y = 0) : bell P m x y = Kum.unit m r := by
  obtain ⟨_, _, h', e⟩ := exists_fr P x hy
  obtain ⟨_, _, g⟩ := h'.compare h
  exact e.trans (Kum.unit_eq.mpr ⟨_, g⟩)

lemma bell_add_left (x x' : A.pt f) (hy : m • y = 0) :
    bell P m (x+x') y = bell P m x y + bell P m x' y := by
  obtain ⟨_, _, h, e⟩ := exists_fr P x hy
  obtain ⟨_, _, h', e'⟩ := exists_fr P x' hy
  rw [e, e', ← Kum.unit_mul]
  exact (h.hadd h').bell_eq hy

lemma bell_add_right (x : A.pt f) (hy : m • y = 0) (hy' : m • y' = 0) :
    bell P m x (y+y') = bell P m x y + bell P m x y' := by
  obtain ⟨_, _, h, e⟩ := exists_fr P x hy
  obtain ⟨_, _, h', e'⟩ := exists_fr P x hy'
  rw [e, e', ← Kum.unit_mul]
  exact (h.vadd h').bell_eq (by rw [smul_add, hy, hy', add_zero])

lemma bell_map (i : S →+* T) (e : i.comp f = g) (x : A.pt f) (hy : m • y = 0) :
    Kum.map i (bell P m x y) =
      bell P m (A.map i e x) (B.map i e y) := by
  obtain ⟨_, _, h, h'⟩ := exists_fr P x hy
  rw [h', Kum.map_unit]
  exact ((h.map i e).bell_eq (by rw [← map_nsmul, hy, map_zero])).symm

lemma fr_normalize (hy : m • y = 0) (hz : bell P m x y = 0) :
    ∃ w : (P.obj f).E, Fr m w x y 1 := by
  obtain ⟨_, _, h, h'⟩ := exists_fr P x hy
  obtain ⟨s, rfl⟩ := Kum.unit_zero.mp (h'.symm.trans hz)
  exact ⟨_, by simpa only [inv_pow, inv_mul_cancel] using h.smul s⁻¹⟩

variable {P}

lemma bell_adj {A' B' : GS R} {Q : Biext A' B'} {u : A ⟶ A'} {v : B' ⟶ B}
    (h : P.IsAdjoint Q u v)
    (x : A.pt f) {y : B'.pt f} (hy : m • y = 0) :
    bell Q m (u.app _ x) y = bell P m x (v.app _ y) := by
  obtain ⟨k⟩ := h
  have hv : m • v.app _ y = 0 := by rw [← map_nsmul, hy, map_zero]
  obtain ⟨w, r, pw, b⟩ := exists_fr P x hv
  let G := k.graph f
  obtain ⟨z, hz, e⟩ := (G.forth w y pw.right).exists
  have hu : (Q.obj f).fst z = u.app _ x := by rw [G.fst e, pw.left]
  have pz : Fr m z (u.app _ x) y r := by
    refine ⟨hu, hz, ?_⟩
    rw [(P.obj f).eq_ratio r pw.eqn.symm, G.ratio (G.mul_v _ e) (G.zero_v _)
        (by simp [pw.left]) (by simp [hz, hy]), (Q.obj f).ratio_smul
          (by simp [hu]) (by simp [hz, hy])]
  exact (pz.bell_eq hy).trans b.symm

/-- Criterion aimed at x a generic point, on which the maps d and t
respectively multiply by m and translate by m-torsion a. -/
theorem bell_detect (hy : m • y = 0) (hz : bell P m x y = 0)
    {a : A.pt f} (ha : m • a = 0)
    (d t : S →+* S) (hd : d.comp f = f) (ht : t.comp f = f)
    (fix : t.comp d = d) (roots : ∀ s : S, s^m = 1 → t s = s)
    (dx : A.map d hd x = m • x) (tx : A.map t ht x = a + x)
    (dy : B.map d hd y = y) (ty : B.map t ht y = y) :
    P.weil f m a y = 1 := by
  obtain ⟨w, h⟩ := fr_normalize P hy hz
  have H := h.hmul m
  rw [natCast_zsmul] at H
  have D := h.map d hd
  rw [dx, dy, map_one] at D
  obtain ⟨s, hs, hs'⟩ := H.compare D
  rw [mul_one] at hs'
  have e : (P.obj f).h.mul m (P.map t ht w) = (P.obj f).h.mul m w := by
    have k : Units.map t.toMonoidHom s = s := Units.ext (roots _ (congrArg Units.val hs'))
    rw [← P.map_h_mul, ← hs, P.map_smul, k, P.map_map]
    congr 2
  have T := h.map t ht
  rw [tx, ty, map_one] at T
  obtain ⟨_, u, v, p⟩ := h.diff T e
  rw [add_sub_cancel_right] at u
  exact (P.weil_eq u v ha hy).trans p

end BSD.P8.Flute.Chimes

namespace BSD.P8.Flute.Chimes

open Common Modular.Geo CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  [IsLocalRing R] [IsLocalRing S]
  (B : AV ℚ) {m : ℕ}

/-- Dual torsion over ℂ. -/
abbrev Tongue (m : ℕ) := ntors (B.dual.pt (via ℂ)) m

omit [IsLocalRing R] in
lemma kon (y : Tongue B m) : m • konst R y.val = 0 := by
  rw [← map_nsmul, ntors.smul_val, map_zero]

def key (m : ℕ) :
    B.pt (via R) →+ Tongue B m →+ Kum m R :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => bell B.poincare m x (konst R y.val)) (by
      intro y z
      rw [AddSubgroup.coe_add, map_add]
      exact bell_add_right _ _ (kon B y) (kon B z)))
    (fun _ _ => AddMonoidHom.ext fun y => bell_add_left _ _ _ (kon B y))

lemma key_map (i : R →ₐ[ℂ] S) (x : B.pt (via R)) (y : Tongue B m) :
    Kum.map i (key B m x y) = key B m (remap i.toRingHom x) y := by
  refine (bell_map B.poincare i.toRingHom (Subsingleton.elim _ (via S)) x (kon B y)).trans ?_
  change bell _ _ _ (remap _ (konst _ _)) = _
  rw [remap_konst]
  rfl

lemma key_same (hm : 0 < m) {x x' : B.pt (via R)} (h : Same x x') :
    key B m x = key B m x' := by
  obtain ⟨b, rfl⟩ := h
  rw [map_add]
  suffices key B m (konst R b) = 0 by rw [this, add_zero]
  refine AddMonoidHom.ext fun y => (key_map B (Algebra.ofId ℂ R) b y).symm.trans ?_
  have z : key B m b y = 0 := by
    obtain ⟨_, hu⟩ := (key B m b y).rep_exists
    exact hu.zero_iff.mpr (IsAlgClosed.exists_pow_nat_eq _ hm)
  rw [z, map_zero]; rfl

lemma key_semi (i : R →+* S) (σ : ℂ →+* ℂ)
    (e : i.comp (algebraMap ℂ R) = (algebraMap ℂ S).comp σ)
    (x : B.pt (via R)) (y : Tongue B m) :
    Kum.map i (key B m x y) =
      key B m (remap i x) (ntors.map m (remap σ) y) := by
  refine (bell_map B.poincare i (Subsingleton.elim _ (via S)) x (kon B y)).trans ?_
  change bell _ _ _ (remap _ (remap _ _)) = _
  rw [remap_remap, e, ← remap_remap]
  rfl

def gong (m : ℕ) (u : B.Hom B) : Tongue B m →+ Tongue B m :=
  ntors.map m ((AV.dualHom u).app (via ℂ))

lemma key_gong (u : B.Hom B) (x : B.pt (via R)) (y : Tongue B m) :
    key B m x (gong B m u y) = key B m (u.app _ x) y := by
  refine Eq.trans ?_ (bell_adj (AV.dualHom_isAdjoint u) x (kon B y)).symm
  exact congrArg (bell B.poincare m x) ((AV.dualHom u).naturality _ _ y.val).symm

open scoped LaurentSeries PowerSeries

lemma key_clean (x : B.pt (via R)) (y : Tongue B m) : (key B m x y).Clean ℂ := by
  intro f
  rw [key_map]
  let i : ℂ⟦X⟧ →ₐ[ℂ] ℂ⸨X⸩ :=
    { (HahnSeries.ofPowerSeries ℤ ℂ) with
      commutes' := fun z => by
        rw [LaurentSeries.algebraMap_apply]
        exact HahnSeries.ofPowerSeries_C z }
  have sur : Function.Surjective (remap (A := B.toGS) i.toRingHom) :=
    (B.map_bijective_valuation _).surjective
  obtain ⟨z, hz⟩ := sur (remap f.toRingHom x)
  rw [← hz, ← key_map]
  obtain ⟨a, ha⟩ := (key B m z y).rep_exists
  have he : (i a).order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
    · simpa [i, PowerSeries.coeff_coe] using
        (ha.isUnit.map PowerSeries.constantCoeff).ne_zero
    · by_contra! h
      apply ((ha.map i).isUnit.ne_zero)
      rw [← HahnSeries.coeff_order_eq_zero]
      exact (PowerSeries.coeff_coe a _).trans (_root_.ite_eq_left h)
  rw [(ha.map i).wind, he, Int.cast_zero]

open AlgebraicGeometry

/-- A point testing *all* dual torsion: use the function field. -/
theorem testing :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x : B.pt (via L)),
      ∀ (m : ℕ), 0 < m → ∀ (y : Tongue B m), key B m x y = 0 → y = 0 := by
  let G := (B.bc (algebraMap ℚ ℂ)).toGS
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left :=
    G.integral_of_smooth_conn
  let L := G.space.ff
  let x : B.pt (via L) := G.space.eta
  refine ⟨L, inferInstance, inferInstance, x, fun m hm y hy => Subtype.ext ?_⟩
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply B.weil_nondeg_right hn (ntors.smul_val y)
  intro a ha
  obtain ⟨d, hd⟩ : ∃ d : L →ₐ[ℂ] L, remap d.toRingHom x = m • x := by
    let u := m • 𝟙 G
    have : Surjective u.space.scheme.left := (G.nsmul_finiteIsogeny hn).surjective
    obtain ⟨d, hd⟩ := (G.space.generic_eta.app u.space).exists_mapPts_eta
    exact ⟨d, hd.trans (G.nsmul_app ..)⟩
  obtain ⟨t, ht⟩ : ∃ t : L →ₐ[ℂ] L, remap t.toRingHom x = konst L a + x := by
    obtain ⟨t, ht⟩ := (G.space.generic_eta.app (G.translate a)).exists_mapPts_eta
    rw [GS.translate_app] at ht
    refine ⟨t, ?_⟩
    rw [add_comm]
    exact ht
  have ka : m • konst L a = 0 := by rw [← map_nsmul, ha, map_zero]
  have e : t.comp d = d := by
    apply G.space.eta_inj'
    change remap (t.toRingHom.comp d.toRingHom) x = remap d.toRingHom x
    rw [← remap_remap, hd, map_nsmul, ht, smul_add, ka, zero_add]
  let i := algebraMap ℂ L
  apply Units.map_injective (f := i.toMonoidHom) i.injective
  rw [map_one, ← B.weil_map i (Subsingleton.elim _ (via L)) ha (ntors.smul_val y)]
  refine bell_detect (P := B.poincare) (x := x) (kon B y) hy ka d.toRingHom t.toRingHom
    (Subsingleton.elim ..) (Subsingleton.elim ..) (congrArg AlgHom.toRingHom e) ?_
    hd ht (remap_konst ..) (remap_konst ..)
  intro s hs
  have : s ∈ (⊥ : IntermediateField ℂ L) := by
    rw [← (algebraicClosure ℂ L).eq_bot_of_isAlgClosed_of_isAlgebraic]
    exact _root_.IsIntegral.of_pow hm (by rw [hs]; exact isIntegral_one)
  obtain ⟨c, rfl⟩ := this
  exact t.commutes c

end BSD.P8.Flute.Chimes

end OAI.NumberTheory.BirchSwinnertonDyer
