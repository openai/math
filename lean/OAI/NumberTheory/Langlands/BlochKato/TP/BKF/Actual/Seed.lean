module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Periods
public import OAI.ArithmeticGeometry.Langlands.Be

/-!
## Exponential columns: making the cocycle

Lift targets against `N` entrywise modulo the integral subring
to Frobenius-fixed periods (`Seed`). The negative coboundary
maps into the integral subring because it agrees with the
coboundary of the correction term. Thus it is scalar; continuity
follows using the period orbit property. Scaling gives columns
and lines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

namespace Actual

open ArithmeticGeometry.Langlands

open Polynomial (C X)
open scoped Polynomial
open Matrix (diagonal)
open Topology

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev beC := (beSub p).val
abbrev beF : Be p →ₐ[ℚ_[p]] BdR p :=
  (IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BdR p)).comp beC

lemma lift_be (x : BdR p) : ∃ a : Be p, ∃ d : O p, beF a + subo p d = x := by
  obtain ⟨y, hφ, hm⟩ := BdR.fundamental x
  have hb : y ∈ beSub p :=
    (mem_beSub (fun g x => (BCris.smul_phi g x).symm) y).mpr hφ
  exact ⟨⟨y, hb⟩, ⟨_, hm⟩, add_sub_cancel _ _⟩

omit [PeriodRingFacts] in
lemma j_be (x : Be p) (f : ℤ) : j p f (beC x) = beF x := by
  have h (i : ℤ) : (BCris.phi p ^ i) x.val = x.val := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => rw [zpow_zero];rfl
    | succ _ _ ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, Be.phi_val, ih]
    | pred i _ ih =>
      have e := ih
      rw [← sub_add_cancel i 1, zpow_add, zpow_one, AlgEquiv.mul_apply, Be.phi_val] at e
      exact e
  change algebraMap _ _ ((BCris.phi p ^ _) x.val)=_
  rw [h];rfl

lemma gg_be (g : Gp p) (x : Be p) : gg _ g (beF.toRingHom x) = beF.toRingHom (gg _ g x) := BdR.smul_cris g _

omit [PeriodRingFacts] in
lemma scal_be (x : ℤ_[p]) : beF.toRingHom (scal (Be p) x) = scal _ x := beF.commutes _

omit [PeriodRingFacts] in
lemma q_inj : Function.Injective (scal (Be p) : ℤ_[p] →+* Be p) :=
  (algebraMap ℚ_[p] (Be p)).injective.comp (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from by exact fun _ _ h => Subtype.ext h)

variable [FF.Theory] [FF.Theta] [PeriodRealization] [FF.WittData] [FF.Divisors]

variable (V : Packet (shape p) ι)

def matN : Sq ι (BdR p) := V.N

lemma matN_unit : IsUnit (matN V) := V.unit_N

lemma matN_gg (g) : (matN V).map (gg _ g) = matN V * (V.ρ g).map (scal _) := by
  rw [← zet_eq];exact V.gal g

structure Seed where
  lev : ℕ
  c : Matrix ι V.Pos (Be p)
  d : Matrix ι V.Pos (O p)
  aim : matN V * c.map beF.toRingHom + matN V * d.map (subo p) = V.tag lev

lemma exists_seed : Nonempty (Seed V) := by
  choose c d h using fun i j => lift_be ((back (matN V) * V.tag 0 (R := BdR p)) i j)
  refine ⟨0, Matrix.of c, Matrix.of d, ?_⟩
  rw [← Matrix.mul_add]
  rw [show (Matrix.of c).map beF.toRingHom + (Matrix.of d).map (subo p)= back (matN V) * V.tag 0 (R := BdR p) from Matrix.ext h,
    mul_back_mul (matN_unit V)]

namespace Seed
variable {V} (s : Seed V)

def scale (k : ℕ) : Seed V where
  lev := k + s.lev
  c := (p:Be p) ^ k • s.c
  d := (p:O p) ^ k • s.d
  aim := by
    rw [mmap_smul, mmap_smul, map_pow, map_pow, map_natCast, map_natCast,
      Matrix.mul_smul, Matrix.mul_smul, ← smul_add, s.aim]
    ext i j
    simp [Packet.tag, pow_add]

def diff (g) := s.c - (V.ρ g).map (scal _) * s.c.map (gg _ g)

lemma diff_one : s.diff 1 = 0 := by
  have e : s.c.map (gg _ (1:Gp p)) = s.c := Matrix.ext fun i j => one_smul (Gp p) (s.c i j)
  rw [diff, map_one, mmap_one, Matrix.one_mul, e, sub_self]

lemma diff_mul (g h) : s.diff (g * h) = (V.ρ g).map (scal _) * (s.diff h).map (gg _ g) + s.diff g := by
  have e : ∀ x : Be p, gg _ g (gg _ h x) = gg _ (g * h) x := fun _ => (mul_smul ..).symm
  rw [diff, diff, diff, map_mul, Matrix.map_mul, mmap_sub, Matrix.map_mul,
    mmap_flat (gg_scal _ _), mmap_flat e, Matrix.mul_sub, Matrix.mul_assoc]
  abel

lemma diff_scale (g k) : (s.scale k).diff g = (p:Be p) ^ k • s.diff g := by
  simp only [scale, diff, mmap_smul, map_pow, map_natCast, Matrix.mul_smul, smul_sub]

lemma law (g) : (V.ρ g).map (scal _) * (s.d.map (subo p)).map (gg _ g) =
    (s.diff g).map beF.toRingHom + s.d.map (subo p) := by
  have e := congrArg (fun A => Matrix.map A (gg _ g)) s.aim
  rw [mmap_add, Matrix.map_mul, Matrix.map_mul, matN_gg, Packet.tag_map,
    ← s.aim, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.mul_add (matN V)] at e
  have e' := unit_cancel (matN_unit V) e
  rw [mmap_exchange (gg_be _)] at e'
  rw [diff, mmap_sub, Matrix.map_mul, mmap_flat scal_be, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm, e']

lemma rational (g) : ∃ D : Matrix ι V.Pos ℚ_[p], D.map (algebraMap ℚ_[p] (Be p)) = s.diff g := by
  refine mmap_lift _ fun i j => ?_
  let x := (s.diff g) i j
  have h : beF.toRingHom x ∈ O p := by
    have e := sub_eq_iff_eq_add.mpr (s.law g)
    change ((s.diff g).map beF.toRingHom) i j ∈ O p
    rw [← e, Matrix.sub_apply, Matrix.mul_apply]
    refine sub_mem (sum_mem fun k _ => mul_mem ?_ ?_) (s.d i j).property
    · let y := algebraMap _ ℚ_[p] (V.ρ g i k)
      exact ⟨_, (IsScalarTower.algebraMap_apply _ (BdRPlus p) (BdR p) y).symm⟩
    · exact (shape p).gal_int g (s.d k j).property
  obtain ⟨a, ha⟩ := BCris.constants _ (Be.phi_val x) h
  exact ⟨a, Subtype.ext ha⟩

lemma continuous_rat (D : Gp p → Matrix ι V.Pos ℚ_[p])
    (hd : ∀ g, (D g).map (algebraMap ℚ_[p] (Be p)) = s.diff g) :
    Continuous D := by
  let A := s.d.map (subo p)
  refine orbit_cont (back (matN V)) (matN V * A) A D fun g => ?_
  have e := s.law g
  have h : ∀ x, beF.toRingHom (algebraMap ℚ_[p] (Be p) x) = algebraMap _ _ x :=
    beF.commutes
  rw [← hd, mmap_flat h] at e
  rw [Matrix.map_mul, matN_gg, Matrix.mul_assoc, back_mul_mul (matN_unit V)]
  exact e

def Integral := ∀ g, ∃ Z : Matrix ι V.Pos ℤ_[p], Z.map (scal _) = s.diff g

open Filter

lemma often : ∀ᶠ k : ℕ in atTop, (s.scale k).Integral := by
  choose D hd using s.rational
  have h : ∀ᶠ k : ℕ in atTop, ∀ i j g, ‖(p:ℚ_[p]) ^ k * D g i j‖ ≤ 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((s.continuous_rat D hd).matrix_elem i j).continuousOn
    have t : Tendsto (fun k : ℕ => ‖(p:ℚ_[p])‖^k * L) atTop (nhds 0) :=
      (zero_mul L) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).mul_const L
    refine (t.eventually (ge_mem_nhds zero_lt_one)).mono fun k hk g => ?_
    rw [norm_mul, norm_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (hL g trivial) (by positivity)) hk
  refine h.mono fun k hk g => ?_
  let Z := Matrix.of fun i j => (⟨_, hk i j g⟩ : ℤ_[p])
  refine ⟨Z, ?_⟩
  rw [diff_scale, ← hd]
  change ((p:ℚ_[p]) ^ k • D g).map (algebraMap ℚ_[p] (Be p))=_
  rw [mmap_smul, map_pow, map_natCast]

def extension (hs : s.Integral) : V.Column where
  lev := s.lev
  d := s.d
  c := s.c.map beC.toRingHom
  cocycle g := (hs g).choose
  continuous := by
    refine cont_int _ (s.continuous_rat _ fun g => ?_)
    exact (hs g).choose_spec
  cocycle_one := mmap_inj q_inj (by rw [(hs _).choose_spec, diff_one, mmap_zero])
  cocycle_mul g h := mmap_inj q_inj (by
    rw [(hs _).choose_spec, diff_mul, mmap_add, Matrix.map_mul,
      (hs h).choose_spec, (hs g).choose_spec]
    have e : (s.diff h).map (gg _ g) = s.diff h := by rw [← (hs h).choose_spec, mmap_flat (gg_scal _ _)]
    rw [e])
  gal g := by
    rw [zet_eq]
    have e := s.law g
    rw [← (hs _).choose_spec, mmap_flat scal_be] at e
    exact e
  direction f := by
    change matN V * (s.c.map beC.toRingHom).map (j p f) + matN V * s.d.map (subo p)= V.tag s.lev
    have h : ∀ x, j p f (beC.toRingHom x) = beF.toRingHom x := fun x => j_be x f
    rw [mmap_flat h]
    exact s.aim

end Seed

lemma lines : ∃ l : V.Lines, ∀ k, ∃ (s : Seed V) (hs : s.Integral), l.col k = s.extension hs := by
  obtain ⟨s⟩ := exists_seed V
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp s.often
  let col (k : ℕ) := (s.scale (k + n)).extension (hn _ (by omega))
  refine ⟨⟨col, ?_⟩, fun k => ⟨_, _, rfl⟩⟩
  intro k
  change ((p:Be p) ^ (k + n) • s.c).map beC.toRingHom =
    (p:BCris p) ^ k • ((p:Be p) ^ (0 + n) • s.c).map beC.toRingHom
  rw [zero_add, pow_add, mul_smul, mmap_smul, map_pow, map_natCast]

end Actual
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
