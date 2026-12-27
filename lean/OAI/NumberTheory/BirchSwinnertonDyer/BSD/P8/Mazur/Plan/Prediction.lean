module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan.Column

/-!
# Supersingular answer

For each branch and sign, `mark` reads the corresponding Coleman coordinate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

lemma reaches_principal {t : Λ p} (nt : t ≠ 0) : Reaches (Ideal.span {t}) t := by
  let e := LinearEquiv.coord (Λ p) (Λ p) t nt
  refine ⟨e.toLinearMap,fun x => ?_,?_⟩
  · rw [mul_comm]
    exact (LinearEquiv.coord_apply_smul (Λ p) (Λ p) t nt x).symm
  · have : Subsingleton (Λ p ⧸ e.toLinearMap.range) :=
      Submodule.Quotient.subsingleton_iff.mpr
        (LinearMap.range_eq_top.mpr e.surjective)
    exact inferInstanceAs (Finite (Λ p ⧸ e.toLinearMap.range))

variable (s : Plan p)

open PowerSeries

abbrev y (k : ℕ) := eta p k s.g - 1
abbrev exceptional (k : ℕ) := s.a = 0 ∧ ¬ (p.val - 1) ∣ k
abbrev fac (k : ℕ) (i : Fin 2) := factor (eta p) s.a s.g k i

lemma fac_eq (k : ℕ) (i : Fin 2) :
    s.fac k i = if i = 0 ∧ s.exceptional k then s.y k else 1 := rfl

lemma fac_ne (k : ℕ) (i : Fin 2) : s.fac k i ≠ 0 := by
  rw [fac_eq]
  split
  · exact s.y_ne k
  · exact one_ne_zero

abbrev lead := (s.a : Z p) - 2
abbrev secondCoeff (k : ℕ) := s.lead * s.a - bonus p k

lemma test_const (k : ℕ) (u : Row p) :
    s.Test k u ↔ s.lead * constantCoeff (u 0) = s.secondCoeff k * constantCoeff (u 1) := Iff.rfl


abbrev joint (k : ℕ) := Ideal.span ({(s.a : Λ p), s.y k} : Set (Λ p))

lemma joint_iff (k : ℕ) (x : Λ p) :
    x ∈ s.joint k ↔ (s.a : Z p) ∣ constantCoeff x := by
  rw [joint, Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,rfl⟩
    simp [y,s.const_label]
  · rintro ⟨c,hc⟩
    obtain ⟨z,hz⟩ := (s.y_dvd k (x - C c * s.a)).mpr (by simp [hc,mul_comm c])
    exact ⟨C c,z,by rw [mul_comm z, ← hz,add_sub_cancel]⟩

lemma joint_third (k : ℕ) (bound : s.a^2 ≤ 4 * (p.val : ℤ)) (ha : s.a ≠ 0) :
    p.val = 3 ∧ (s.a = 3 ∨ s.a = -3) ∧ Nonempty ((Λ p ⧸ s.joint k) ≃+* ZMod p) := by
  have low : 3 ≤ (p.val : ℤ) := by
    have := s.odd
    have := p.prop.two_le
    omega
  have high : (p.val : ℤ) ≤ 4 := by
    have : (p.val : ℤ) ≤ |s.a| :=
      Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs _ _).mpr s.dvd)
    nlinarith [sq_abs s.a]
  have ep : p.val = 3 := by
    have := p.prop.odd_of_ne_two s.odd
    rcases this with ⟨m,h⟩
    omega
  have ea : s.a = 3 ∨ s.a = -3 := by
    have d : (3 : ℤ) ∣ s.a := by simpa [ep] using s.dvd
    rw [ep] at bound
    norm_num at bound
    have lo : -4 < s.a := by linarith only [bound,sq_nonneg (s.a+4)]
    have hi : s.a < 4 := by linarith only [bound,sq_nonneg (s.a-4)]
    omega
  let f := (PadicInt.toZMod (p := p.val)).comp constantCoeff
  have surj : Function.Surjective f :=
    fun z => ⟨z.val, by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  have eq : s.joint k = RingHom.ker f := by
    ext x
    rw [joint_iff]
    change _ ↔ constantCoeff x ∈ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    have : (p.val : Z p) = 3 := by exact_mod_cast ep
    rcases ea with e | e <;> simp [e,this]
  exact ⟨ep,ea,⟨(Ideal.quotEquivOfEq eq).trans (RingHom.quotientKerEquivOfSurjective surj)⟩⟩

namespace Filled
variable {s} {t : Basin p} (h : s.Filled t) (k : ℕ) (i : Fin 2)

def mark : t.Ch →ₗ[Λ p] Λ p :=
  (cut k).toLinearMap ∘ₗ h.col i

lemma in_range (u : Row p) (hu : s.Test k u) : u i ∈ (h.mark k i).range := by
  obtain ⟨ℓ,rfl⟩ := h.exists_branch k hu
  exact ⟨ℓ,rfl⟩

/-- The Coleman image. On sharp in nontrivial tame character, (a,X).
Otherwise the whole power series ring. -/
lemma image :
    (h.mark k i).range =
      if i = 0 ∧ ¬ (p.val - 1) ∣ k then s.joint k else ⊤ := by
  split
  next ei =>
    obtain ⟨rfl,hk⟩ := ei
    have test (u) :
        s.Test k u ↔ constantCoeff (u 0) = s.a * constantCoeff (u 1) := by
      rw [test_const, secondCoeff, bonus, _root_.ite_eq_right hk, sub_zero,
        mul_assoc, mul_right_inj' s.unit_sub.ne_zero]
    ext x
    rw [s.joint_iff k]
    constructor
    · rintro ⟨ℓ,rfl⟩
      exact ⟨_, (test _).mp (h.branch_test k ℓ)⟩
    · rintro ⟨c,e⟩
      exact h.in_range k 0 ![x,C c] ((test _).mpr (by simpa using e))
  next ei =>
    have pair : s.Test k ![C (s.secondCoeff k), C s.lead] := by
      simpa [test_const] using mul_comm s.lead (s.secondCoeff k)
    apply Ideal.eq_top_of_isUnit_mem _ (h.in_range k i _ pair)
    fin_cases i
    · have hk : (p.val - 1) ∣ k := not_not.mp (fun hn => ei ⟨rfl,hn⟩)
      change IsUnit (C (s.secondCoeff k))
      apply IsUnit.map
      rw [← IsLocalRing.notMem_maximalIdeal,← PadicInt.ker_toZMod]
      rw [RingHom.mem_ker, secondCoeff, bonus, _root_.ite_eq_left hk]
      simp [s.residue_a]
    · exact s.unit_sub.map C

lemma reaches (bound : s.a^2 ≤ 4 * (p.val : ℤ)) :
    Reaches (h.mark k i).range (s.fac k i) := by
  have princ (J : Ideal (Λ p)) (hj : J = Ideal.span {s.fac k i}) :
      Reaches J (s.fac k i) := by
    rw [hj]
    exact reaches_principal (s.fac_ne k i)
  rw [image]
  split
  next hi =>
    by_cases ha : s.a = 0
    · apply princ
      rw [fac_eq, _root_.ite_eq_left ⟨hi.1,ha,hi.2⟩]
      ext x
      rw [joint_iff,ha, Int.cast_zero, zero_dvd_iff, Ideal.mem_span_singleton]
      exact (s.y_dvd k _).symm
    · obtain ⟨_,_,⟨e⟩⟩ := s.joint_third k bound ha
      rw [fac_eq, _root_.ite_eq_right (fun a => ha a.2.1)]
      exact reaches_one (Finite.of_equiv _ e.symm.toEquiv)
  next hi =>
    apply princ
    rw [fac_eq, _root_.ite_eq_right (fun a => hi ⟨a.1,a.2.2⟩),Ideal.span_singleton_one]

def measure (bound : s.a^2 ≤ 4 * (p.val : ℤ)) : Measure t k where
  U := h.allow i
  stable := h.stable i
  mark := h.mark k i
  winds a ℓ := by
    change cut k (h.col i _) = _ * cut k (h.col i ℓ)
    rw [col_winds,map_mul,cut_lab]
  seen ℓ he := by
    change cut k (h.col i _) = 0
    rw [h.seen i ℓ he, map_zero]
  detects := h.detects i k
  factor := s.fac k i
  reaches := h.reaches k i bound

end Filled

/-! ### From a successful challenge -/

open Comparator.Kato Filter

variable {W : WeierstrassCurve ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : Frame W p placesQ ι}

lemma highD (high : High F) (k : ℕ) (u : Row p)
    (pass : s.Pass k (goal F (dial p) (j p) k) u) :
    ∀ᶠ n in atTop, s.v (eta p k s.g) n u ≠ 0 := by
  filter_upwards [high k] with n hn
  obtain ⟨χ,ev,test,ne⟩ := hn (s.Dn (n+1)) 1 one_ne_zero
    (by rw [one_smul]; exact raw_sub_mem _ _ n)
  rw [pass_iff] at pass
  exact fun e => ne ((pass n χ ev test).1.symm.trans (by rw [e,map_zero]))

lemma nonzero (high : High F) (k : ℕ) (u : Row p)
    (pass : s.Pass k (goal F (dial p) (j p) k) u) :
    u ≠ 0 ∧ ∀ i, s.a = 0 → u i ≠ 0 := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (s.highD high k u pass)
  constructor
  · rintro rfl
    exact hn n le_rfl (map_zero _)
  · intro i ha e
    exact hn (2*n+1+i.val) (by omega) ((s.parity _ _ _ ha i e).1 (by omega))

namespace Filled
variable {s} {t : Basin p} (h : s.Filled t)
    {log : Log (W.baseChange ℚ) p}

include h in
lemma prediction (strong : Strong W p) (bound : s.a^2 ≤ 4 * (p.val : ℤ))
    (challenge : Challenge F log t) (k : ℕ) :
    let pass := s.Pass k (goal F (dial p) (j p) k)
    ∃ u, pass u ∧ (∀ u', pass u' → u' = u) ∧
      s.Test k u ∧ u ≠ 0 ∧
      ∀ i, (s.a = 0 → u i ≠ 0) ∧
        ∃ L, u i = s.fac k i * L ∧
          Predict placesQ log (Win (dial p) log (j p) (eta p) s.a s.g i) k L := by
  obtain ⟨b,chip,_,eq,idn,answer⟩ := challenge.play k
  obtain rfl := eq strong
  have pass : s.Pass k (goal F (dial p) (j p) k) (h.branch k chip) := by
    rw [pass_iff]
    intro n χ ev test
    obtain ⟨e,d⟩ := (pass_iff ..).mp (h.moment k chip) n χ ev test
    rw [idn _ _ _ test _ (s.Dn_mem _)] at e
    rw [idn _ _ _ test _ (level_mono p (Nat.le_succ _) (s.Dn_mem _))] at d
    rw [PadicInt.coe_one,map_one,one_mul] at e d
    exact ⟨e,d⟩
  obtain ⟨nz,nzi⟩ := s.nonzero challenge.high k _ pass
  refine ⟨_,pass,fun _ hp => s.pass_unique hp pass,h.branch_test k chip,nz,fun i => ⟨nzi i,?_⟩⟩
  obtain ⟨d,L,_,ed,e,pred⟩ := answer (h.measure k i bound)
  rw [ed s.odd,map_one,one_mul,one_mul] at e
  have : (fun y => t.ask y ∈ (h.measure k i bound).U) =
      Win (dial p) log (j p) (eta p) s.a s.g i :=
    funext fun y => propext (h.win_iff challenge.floor_eq i y).symm
  exact ⟨L,e.symm,by rwa [← this]⟩

end Filled

/-- In the odd supersingular case a solution of the challenge gives the
signed main conjecture. -/
theorem signed
    (odd : p.val ≠ 2) (dvd : (p.val : ℤ) ∣ ap W p)
    (bound : ap W p ^ 2 ≤ 4 * (p.val : ℤ))
    {t : Basin p} {log : Log (W.baseChange ℚ) p}
    (challenge : Challenge F log t)
    (exact_logs : pile (ap W p : K p) (-1) = t.floor) :
    Signed F (dial p) log (j p) (eta p) := by
  refine ⟨⟨_, generator_gamma odd⟩, fun g hg => ?_⟩
  let s : Plan p := ⟨ap W p,odd,dvd,g,hg⟩
  have h : s.Filled t := exact_logs
  exact ⟨h.coleman challenge.floor_eq,
    h.traces challenge.floor_eq,
    h.prediction ⟨dvd,odd⟩ bound challenge⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan
