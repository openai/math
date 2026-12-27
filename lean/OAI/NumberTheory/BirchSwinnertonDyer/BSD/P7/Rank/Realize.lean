module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Diag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Rank.Incidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Cutoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Incompatibility
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

namespace BSD.P7.Rank
open SharedCat P2 H

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]

private abbrev Rect (u : ℝ) := T.obj u ⊗ T.obj 1

section Repetition
variable {a b c : ℝ}

private def rad (p : Nat.Primes) (a c : ℝ) (x : Cut (Rect T a)) : Cut (Rect T c) :=
  pushCut (T.radix p a c ▷ T.obj 1) x

omit [H.Good A] in
private lemma rad_size_join {p q : Nat.Primes} (ne : p ≠ q)
    (x : Cut (Rect T a)) (y : Cut (Rect T b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c = a + b) :
    size (rad T p a c x ⊔ rad T q b c y) = size x + size y := by
  have ac : a ≤ c := by linarith
  have bc : b ≤ c := by linarith
  have e : rad T p a c ⊤ ⊓ rad T q b c ⊤ = ⊥ := by
    let P := (c-a) • Pole.atBase (.finite p)
    let Q := (c-b) • Pole.atBase (.finite q)
    have pd : P.Drop a c := Pole.radix_drop p ac
    have qd : Q.Drop b c := Pole.radix_drop q bc
    have apart : P ⊓ Q = 0 := Pole.disjoint_smul_atBase (by linarith) (by linarith)
      (fun h ↦ ne (Place.finite.inj h))
    have w : c ≤ (P ⊔ Q).width := by
      have z := congrArg Pole.width (inf_add_sup P Q)
      rw [apart, zero_add, Pole.width_add, pd.width_eq, qd.width_eq] at z
      linarith
    rw [rad, rad, ← tensorCut_top_top, pushCut_whiskerRight]
    rw [← tensorCut_top_top (T.obj b) (T.obj 1), pushCut_whiskerRight]
    rw [← inf_tensorCut, T.push_radix_top p ac, T.push_radix_top q bc]
    rw [← T.cut_sup c pd.nonneg qd.nonneg, T.cut_eq_bot (pd.nonneg.trans le_sup_left) w]
    simp
  have bot : rad T p a c x ⊓ rad T q b c y = ⊥ :=
    bot_unique ((inf_le_inf (pushCut_mono _ le_top) (pushCut_mono _ le_top)).trans e.le)
  have := T.mono_radix p ac
  have := T.mono_radix q bc
  have h := size_inf_add_size_sup (rad T p a c x) (rad T q b c y)
  rw [bot, size_bot, zero_add, rad, rad, size_pushCut_mono, size_pushCut_mono] at h
  exact h

private lemma repeatWidth (ha : 0 ≤ a) (n : ℕ) (hc : c = n * a) :
    ∃ f : Cut (Rect T a) → Cut (Rect T c),
      (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x, size (f x) = n * size x) ∧
      (∀ p : Profile, 0 ≤ p → f (T.diag a 1 p) ≤ T.diag c 1 p) := by
  induction n generalizing c with
  | zero => exact ⟨fun _ ↦ ⊥, by simp⟩
  | succ n ih =>
    obtain ⟨f, sum, len, diag⟩ := ih rfl
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let q : Nat.Primes := ⟨3, Nat.prime_three⟩
    have ne : p ≠ q := by decide +revert
    rw [Nat.cast_succ, add_mul, one_mul] at hc
    refine ⟨fun x ↦ rad T p _ c (f x) ⊔ rad T q a c x, ?_, ?_, ?_⟩
    · intro x y
      simp only [sum, rad, pushCut_sup]
      rw [sup_sup_sup_comm]
    · intro x; dsimp only
      rw [rad_size_join T ne _ _ (by positivity) ha hc, len]; push_cast; ring
    · intro r hr
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      rw [sup_le_iff, rad, rad, pushCut_le_iff, pushCut_le_iff]
      rw [T.pull_radix_left_diag p (by linarith) _ hr,
        T.pull_radix_left_diag q (by linarith) _ hr]
      exact ⟨diag r hr, le_rfl⟩
end Repetition

omit [H.Good A] in
private lemma rect_top (u : ℝ) (hu : 0 < u) : size (⊤ : Cut (Rect T u)) = u := by
  rw [size_cut_top, mass_tensor, T.mass_obj, T.mass_obj, posPart_eq_self.mpr hu.le]
  simp

private abbrev Total (b : ℝ) := Rect T b ⊗ T.obj b⁻¹
private def normalize (b : ℝ) (x : Cut (Rect T b)) : Cut (Total T b) := x ⊗ₖ ⊤

private structure Chart (u b : ℝ) where
  present : Cut (Rect T u) → Cut (Total T b)
  sup (x y) : present (x ⊔ y) = present x ⊔ present y
  size (x) : SharedCat.size (present x) = SharedCat.size x / u

section
variable {u b : ℝ}
omit [H.Good A]

private def base (hb : 0 < b) : Chart T b b where
  present := normalize T b
  sup x y := sup_tensorCut ..
  size x := by
    rw [normalize, size_tensorCut, size_cut_top, T.mass_obj,
      posPart_eq_self.mpr (inv_nonneg.mpr hb.le), div_eq_mul_inv]

private lemma total_top (hb : 0 < b) : size (⊤ : Cut (Total T b)) = 1 := by
  rw [← tensorCut_top_top, size_tensorCut, rect_top T b hb,
    size_cut_top, T.mass_obj, posPart_eq_self.mpr (inv_nonneg.mpr hb.le), mul_inv_cancel₀ hb.ne']

variable {T} (c : Chart T u b)

private lemma Chart.top (hu : 0 < u) (hb : 0 < b) : c.present ⊤ = ⊤ :=
  eq_of_le_of_size_le le_top (by rw [c.size, total_top T hb, rect_top T _ hu, div_self hu.ne'])

omit [Shifts A] [T.Good] in
private lemma Chart.bot : c.present ⊥ = ⊥ :=
  size_eq_zero.mp (by rw [c.size, size_bot, zero_div])

omit [Shifts A] [T.Good] in
private lemma Chart.mono : Monotone c.present := fun _ _ h ↦ by
  rw [← sup_eq_right, ← c.sup, sup_eq_right.mpr h]

omit [Shifts A] [T.Good] in
private lemma Chart.inf (x y) : c.present (x ⊓ y) = c.present x ⊓ c.present y := by
  apply eq_of_le_of_size_le (le_inf (c.mono inf_le_left) (c.mono inf_le_right))
  have s := size_inf_add_size_sup (c.present x) (c.present y)
  rw [← c.sup, c.size, c.size, c.size, ← add_div, ← size_inf_add_size_sup, add_div] at s
  rw [c.size, add_right_cancel s]

private lemma Chart.inf_many {α : Type*} (hu : 0 < u) (hb : 0 < b) (s : Finset α) (f) :
    c.present (s.inf f) = s.inf fun x ↦ c.present (f x) := by
  classical
  induction s using Finset.induction_on <;> simp_all [c.top hu hb, c.inf]

private lemma Chart.codim (hb : 0 < b) x : BSD.P7.codim (c.present x) = 1 - SharedCat.size x / u := by
  rw [BSD.P7.codim, total_top T hb, c.size]
end

private lemma smaller {u b : ℝ} (hu : 0 < u) (hb : 0 < b) (n : ℕ) (e : b = n * u) :
    ∃ c : Chart T u b, ∀ p : Profile, 0 ≤ p →
      c.present (T.diag u 1 p) ≤ (base T hb).present (T.diag b 1 p) := by
  obtain ⟨f, sum, len, diag⟩ := repeatWidth T hu.le n e
  let B := base T hb
  let c : Chart T u b :=
    { present := fun x ↦ B.present (f x)
      sup := fun _ _ ↦ by rw [sum, B.sup]
      size := fun x ↦ by rw [B.size, len, div_eq_div_iff hb.ne' hu.ne', e]; ring }
  exact ⟨c, fun p h ↦ B.mono (diag p h)⟩

private lemma costDiag {F : Level} {p : Profile} (hp : p.Regular F)
    (h : p.mu < 1) (u : ℝ) :
    u - size (T.diag u 1 p) ≤ u * p.mu + p.nu + p.energy := by
  have e := (χK T hp h u).symm.trans_le (chi_le_H0 _ _)
  rw [diagK T hp] at e
  linarith only [e, mul_nonneg (Profile.mu_nonneg hp.nonneg) (Profile.nu_nonneg hp.nonneg)]

private lemma side {F : Level} {u : ℝ} (hu : 0 < u) {ι : Type} [Fintype ι]
    (p : ι → Profile) (hr : ∀ i, (p i).Regular F)
    (disj : Pairwise fun i j ↦ p i ⊓ p j = 0)
    (load : 1 ≤ ∑ i, (p i).mu ∨ u ≤ ∑ i, (p i).nu) :
    (Finset.univ.inf fun i ↦ T.diag u 1 (p i)) = ⊥ := by
  classical
  have reg (s : Finset ι) : (s.sum p).Regular F := .sum (fun i _ ↦ hr i)
  have e (s : Finset ι) : T.diag u 1 (s.sum p) = s.inf fun i ↦ T.diag u 1 (p i) := by
    induction s using Finset.induction_on with
    | empty =>
      apply eq_of_le_of_size_le le_top
      simpa [rect_top T _ hu] using costDiag T (Profile.Regular.zero (F := F)) (by simp) u
    | insert i s hi ih =>
      have sep : p i ⊓ s.sum p = 0 := by
        refine le_antisymm ?_ (le_inf (hr i).nonneg (reg s).nonneg)
        intro x
        rw [Profile.inf_apply, Profile.zero_apply, Profile.sum_apply]
        rcases le_or_gt (p i x) 0 with h | h
        · exact inf_le_of_left_le h
        refine inf_le_of_right_le (Finset.sum_nonpos fun j hj ↦ ?_)
        have ne : i ≠ j := by rintro rfl; contradiction
        have b := congrArg (fun q : Profile ↦ q x) (disj ne)
        exact (inf_le_iff.mp b.le).resolve_left h.not_ge
      rw [Finset.sum_insert hi, ← inf_add_sup, sep, zero_add,
        T.diag_sup _ _ (hr i).nonneg (reg s).nonneg, Finset.inf_insert, ih]
  rw [← e, ← size_eq_zero]
  have r := reg Finset.univ
  refine le_antisymm ((T.size_diag_upper r.nonneg r.compact r.bv).trans ?_) (size_nonneg _)
  rw [Profile.mu_sum, Profile.nu_sum]
  rcases load with m | n
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr m), mul_zero]
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr n), zero_mul]

variable [T.Detection]
    {I J Y Z : Type} [Fintype Y] [Fintype Z]
    {δ C : ℝ} {g : Bip I J Y Z δ}

private lemma make (cheap : Cheap T C)
    (d : ProfileData C g) {b : ℝ} (hb : 0 < b) (c : Chart T d.H b) :
    ∃ D : Diagram g (Cut (Total T b)), D.S = fun y ↦ c.present (T.diag d.H 1 (d.P y)) := by
  obtain ⟨E, h, len, -, -, er⟩ := incidence T d cheap
  have H := d.H_pos
  have write (x) : codim (c.present x) = (d.H - SharedCat.size x) / d.H := by
    rw [c.codim hb, sub_div, div_self H.ne']
  refine ⟨{
    S := fun y ↦ c.present (T.diag d.H 1 (d.P y))
    T := fun z ↦ c.present (T.diag d.H 1 (d.Q z))
    E := fun y z ↦ c.present (E y z)
    size_top := total_top T hb
    S_le_E := fun y z ↦ c.mono (le_sup_left.trans (h y z))
    T_le_E := fun y z ↦ c.mono (le_sup_right.trans (h y z))
    inf_S := ?_
    inf_T := ?_
    le_S := ?_
    S_le := ?_
    sum_T_le := ?_
    codim_E := ?_
    erasure := ?_ }, rfl⟩
  · intro i
    have e := side T H (fun y ↦ d.P (i, y)) (fun _ ↦ d.regular_P _) (d.apart_P i)
      (Or.inl (by simp [d.mu_P, g.μ_sum]))
    rw [← c.inf_many H hb, e, c.bot]
  · intro j
    have e := side T H (fun z ↦ d.Q (j, z)) (fun _ ↦ d.regular_Q _) (d.apart_Q j)
      (Or.inr (d.sum_nu_Q j))
    rw [← c.inf_many H hb, e, c.bot]
  · intro y
    have r := d.regular_P y
    rw [write, le_div_iff₀ H, ← d.mu_P]
    have m := sub_nonneg.mpr (d.mu_P_lt y).le
    have le : (d.H - (d.P y).nu)⁺ ≤ d.H :=
      max_le (sub_le_self _ (Profile.nu_nonneg r.nonneg)) H.le
    have k := T.size_diag_upper (a := d.H) (w := 1) r.nonneg r.compact r.bv
    rw [posPart_eq_self.mpr m] at k
    linarith only [k.trans (mul_le_mul_of_nonneg_right le m)]
  · intro y
    rw [write, div_le_iff₀ H]
    have r := d.regular_P y
    apply (costDiag T r (d.mu_P_lt y) _).trans
    rw [d.mu_P]
    obtain ⟨a, ha, -, cost⟩ := d.cost_P y
    have b0 := mul_nonneg (zero_le_one.trans cheap.1) ha
    have μ := (g.μ_pos y).le
    have ν := Profile.nu_nonneg r.nonneg
    linarith only [cost, mul_nonneg b0 ν, mul_nonneg b0 μ, μ, ν]
  · intro j
    simp_rw [write]
    rw [← Finset.sum_div, div_le_iff₀ H, mul_comm (1+δ)]
    exact (Finset.sum_le_sum fun z _ ↦ costDiag T (d.regular_Q _) (d.mu_Q_lt _) _).trans
      (d.cost_Q j)
  · intro y z
    rw [write, len, div_eq_iff H.ne'];ring
  · intro y s
    rw [← c.inf_many H hb, write, write, ← sub_div, div_le_iff₀ H]
    linarith only [er y s]

variable {J' Z' : Type} [Fintype Z'] {δ' : ℝ} {g' : Bip I J' Y Z' δ'}

include T in
/-- Display both diagrams in a common subobject lattice with
the required comparisons of sources. -/
public theorem both (cheap : Cheap T C)
    (d : ProfileData C g) (d' : ProfileData C g')
    (n : ℕ) (width : d'.H = n * d.H) (src : d.P = d'.P) :
    ∃ (V : A.G) (D : Diagram g (Subobject V)) (D' : Diagram g' (Subobject V)),
      D.S ≤ D'.S := by
  obtain ⟨c, hc⟩ := smaller T d.H_pos d'.H_pos n width
  obtain ⟨D, h⟩ := make T cheap d d'.H_pos c
  obtain ⟨D', h'⟩ := make T cheap d' d'.H_pos (base T d'.H_pos)
  refine ⟨_, D, D', ?_⟩
  rw [h, h', src]
  exact fun y ↦ hc _ (d'.regular_P y).nonneg

end BSD.P7.Rank

namespace BSD.P7.Rank
open SharedCat P2 H Filter Plan

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]

private lemma cheap_exists : ∃ C, Cheap T C := by
  obtain ⟨p, hp, nu, -, one, -⟩ := Seam.exists_null_plateau (1/2)
  refine ⟨max 1 (max p.mu p.nu), le_max_left .., p.toProfile, hp, one,
    le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..), ?_⟩
  intro r w hr hw
  have nn : 0 ≤ r • p := smul_nonneg hr hp
  have e := Seam.energy_eq_zero.mpr (Seam.smul_mem_nulls r nu)
  exact ⟨T.rational_kernel_seam nn w, T.null_H1 nn e hw le_rfl⟩

public theorem conclusion : NoGraph := by
  obtain ⟨A, _, _, _, T, _, _, _⟩ := tape_reference default (fun _ : Unit ↦ Pencil.line)
    (fun _ ↦ Pencil.line_isGeom.fit) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  obtain ⟨C, cheap⟩ := cheap_exists T
  refine ⟨C, cheap.1, fun p ↦ ?_⟩
  filter_upwards [incompatibility.{0} p] with n inc
  intro Y Z Z' _ _ _ s g g' near far d d' copies width src
  obtain ⟨_, D, D', hle⟩ := both T cheap d d' copies width src
  exact inc near far (H.Good.deck A) D D' hle

end BSD.P7.Rank

end OAI.NumberTheory.BirchSwinnertonDyer
