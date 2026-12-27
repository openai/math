module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Mail.Mail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Supply.Release

/-! Inputs for the top assembly: log lattices, ordinary consequence of Challenge. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open Common Comparator.Kato
open Comparator.Kato.Compass (tide)
open scoped Classical LocalNorm

/-- Concrete log supplies Survey and the crucial relations between sample lattice
and log lattice (ordinary: finite index; supersingular: equality). -/
theorem release (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (m : IsMinimal W) (p : Primes) (good : (W.baseChange (ZMod p)).Δ ≠ 0) :
    ∃ (E : EC ℚ) (s : Survey E W p), IsLog s.logPoints ∧
      (∀ α : Z p, UnitRoot (ap W p) α → Earns (α : K p) 0 s.t) ∧
      ((p.val : ℤ) ∣ ap W p → pile (ap W p : K p) (-1) = s.t.floor) := by
  exact Supply.release W m p good

section

open Mail Filter

variable {W : WeierstrassCurve ℤ} {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι] {F : Frame W p placesQ ι}
    {t : Basin p} {α : Z p} {k : ℕ} {d d' : Z p} {L L' : Λ p}

private theorem av_level (n : ℕ) : av (dial p) α n ∈ level p n :=
  (level p n).smul_mem (raw_mem _ _ n)

private theorem mark_moment (h : Ready α t) (n : ℕ) (χ : Chars p (n+1)) (ev : Λ p →+* ℂ)
    (ht : Tests (j p) (eta p k) χ ev) (ℓ : t.Ch) :
    ev ((h.measure k).mark ℓ) =
      mom (dial p) (j p) (t.read ℓ) (n+1) χ (av (dial p) α (n+1)) := by
  change ev (cut k (h.post ℓ)) = _
  rw [tests_mass _ _ _ _ ht,mom]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [av,auto_smul,map_smul,← sample,h.link ℓ n b,smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ h.ne)]

private theorem av_unique (ha : AV F (dial p) (j p) (eta p) α k d L)
    (ha' : AV F (dial p) (j p) (eta p) α k d' L') :
    PowerSeries.C d * L' = PowerSeries.C d' * L := by
  refine tests_sep k (fun n χ ev ht => ?_)
  have hn := Nat.succ_pos n
  rw [map_mul,map_mul, ht.1, ht.1, ha _ hn _ _ ht, ha' _ hn _ _ ht, mul_left_comm]

private theorem av_ne (h : Ready α t) (hf : High F)
    (ha : AV F (dial p) (j p) (eta p) α k d L) (hd : d ≠ 0) : L ≠ 0 := by
  obtain ⟨n,hn⟩ := (hf k).exists
  obtain ⟨χ,ev,ht,hg⟩ := hn (av (dial p) α (n+1)) _ (inv_ne_zero (pow_ne_zero (n+1) h.ne)) (by
    rw [av,← smul_sub]
    exact (level p n).smul_mem (raw_sub_mem _ _ n))
  intro he
  have t := ha (n+1) (Nat.succ_pos n) χ ev ht
  rw [he,map_zero] at t
  exact mul_ne_zero ((map_ne_zero _).mpr (PadicInt.coe_ne_zero.mpr hd)) hg t.symm

private theorem ready (hu : UnitRoot (ap W p) α) (he : Earns (α : K p) 0 t) : Ready α t := by
  refine ⟨hu.1, ?_, ?_, he⟩
  · rw [← PadicInt.coe_one, ← PadicInt.coe_sub, PadicInt.coe_ne_zero]
    rw [sub_ne_zero]
    rintro rfl
    have hh : (p.val + 1 - ap W p : Z p) = 0 := by linear_combination hu.2
    exact (ap_pos W p).ne' (by exact_mod_cast hh)
  · rw [sub_zero, ← PadicInt.coe_natCast, ← PadicInt.coe_sub, PadicInt.coe_ne_zero]
    exact (Lot.ord_safe hu).ne_zero

end

/-- Challenge specializes to the ordinary conjecture. -/
theorem ordinary {W : WeierstrassCurve ℤ} {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι] {F : Frame W p placesQ ι}
    {log : Log (W.baseChange ℚ) p} {t : Basin p}
    (ch : Challenge F log t) (he : ∀ α : Z p, UnitRoot (ap W p) α → Earns (α : K p) 0 t)
    (ha : ¬ (p.val : ℤ) ∣ ap W p) :
    Ordinary F (dial p) log (j p) (eta p) := by
  obtain ⟨α,hα⟩ := Lot.unitRoot_exists ha
  have h := ready hα (he α hα)
  refine ⟨α,hα,fun k => ?_⟩
  obtain ⟨b,ℓ,hb,-,ident,ans⟩ := ch.play k
  obtain ⟨d,L,hd,hd1,eq,pred⟩ := ans (h.measure k)
  rw [show (h.measure k).factor = 1 from rfl, one_mul] at eq
  have av_eq : AV F (dial p) (j p) (eta p) α k d L := by
    rintro (_|n) hn χ ev ht
    · exact False.elim (lt_irrefl 0 hn)
    apply mul_left_cancel₀ (show scalar (j p) b ≠ 0 from
      (map_ne_zero _).mpr (PadicInt.coe_ne_zero.mpr hb))
    rw [← ht.1 b, ← map_mul, eq, map_mul, ht.1, ht.1, mark_moment h n χ ev ht ℓ,
      ident _ _ _ ht _ (av_level _), mul_left_comm]
  refine ⟨d,L,av_eq,fun _ _ => av_unique av_eq,hd,hd1,av_ne h ch.high av_eq hd,?_⟩
  exact pred

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
