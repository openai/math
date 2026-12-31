module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Prism
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Quietness in the Witt test

Copy formulation ↔ actual residue-band vanishing for p-adic
signals. No negative-spectrum assumption needed. Also finite
digit improvement of K:quiet.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

open DigitRing Zoom Film
variable {s : Raster V L} (G : Audience s)

/-- Actual evaluation of p-adic signal (used when held). -/
def digitValue (x : L → ℤ_[G.p]) : Witt G :=
  G.test.evalDigit 0 (Set.rangeFactorization x) (fun i => algebraMap _ _ i.val)

/-- Positive-band vanishing modulo the Witt residue kernel. -/
def Soundproof (o : Pole) (x : L → ℤ_[G.p]) :=
  ∀ l h : Bar, 0 < (l:ℝ) → (l:ℝ) < h →
    residue ((G.test.digitCuts 0 V.ap).proj (band o.axis l h) (digitValue G x)) = 0


variable {G} [ProfileAPI] [DigitLaws]

omit [DigitLaws] in
lemma digitValue_comp {X : Type} {z : L → X} (h : G.Home (info z)) (x : X → ℤ_[G.p]) :
    digitValue G (x ∘ z) =
      G.test.evalDigit 0 (Set.rangeFactorization z)
        (fun i => algebraMap _ _ (x i.val)) := by
  let f (i : Set.range z) : Set.range (x ∘ z) :=
    ⟨x i.val, by obtain ⟨_,j,rfl⟩ := i; exact ⟨j,rfl⟩⟩
  exact G.test.evalDigit_comp h.range.held f (fun i => algebraMap _ _ i.val)

omit [DigitLaws] in
lemma digitValue_int {z : L → ℤ} (h : G.Home (info z)) :
    digitValue G ((↑) ∘ z) = value G z := by
  simp [digitValue_comp h,value]

variable {o : Pole} {x : L → ℤ_[G.p]}

lemma soundproof (q : G.Quiet o (info x)) : Soundproof G o x := by
  obtain ⟨r,p,h⟩ := q.short
  intro l g pos _
  rw [residue_eq_zero]
  intro n
  refine (ENNReal.ofReal_pos.mpr (mul_pos p pos)).trans_le
    ((G.test.cutData 0 V.ap).le_depth_proj_of_forall fun f m => ?_)
  have k := Audience.record_depth (a := V.ap) (v := r • o.axis) (y := fun i => i.val)
    q.home.range (by rw [atZero]; exact h) (algebraMap _ _) n f
  rw [real_inner_smul_left,G.test.profile_digit] at k
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (mem_band.mp m).1.le p.le)).trans k

omit [VerticalSystem] [ProfileAPI] [DigitLaws] in
private lemma approx {p : ℕ} [Fact p.Prime] {I : Type} (y : I → ℤ_[p]) (n : ℕ)
    {A : Type*} [CommRing A] (f : (I → AinfC p) →+ A) :
    (p : A)^n ∣
      f (fun i => algebraMap _ _ (y i)) - f (fun i => (((y i).appr n : ℤ) : AinfC p)) := by
  choose z h using fun i => Ideal.mem_span_singleton.mp ((y i).appr_spec n)
  refine ⟨f (fun i => algebraMap _ _ (z i)),?_⟩
  rw [← Nat.cast_pow,← nsmul_eq_mul,← map_nsmul,← map_sub]
  congr 1
  ext i : 1
  simpa [nsmul_eq_mul] using congrArg (algebraMap _ (AinfC p)) (h i)

lemma quiet_digits (home : G.Home (info x)) {n}
    (k : ∀ l h : Bar, 0 < (l:ℝ) → (l:ℝ) < h →
      (G.p.val : Residue G.p (G.test.A 0))^n ∣
        residue ((G.test.digitCuts 0 V.ap).proj (band o.axis l h) (digitValue G x))) :
    G.Quiet o (info (PadicInt.toZModPow n ∘ x)) := by
  have hp : 1 < (G.p.val : ℝ) := by exact_mod_cast G.p.prop.one_lt

  have pp := zero_lt_one.trans hp
  let c := band o.axis ⟨1,one_ne_zero⟩ ⟨G.p,pp.ne'⟩
  let D := G.test.cutData 0 V.ap
  let f := (D.digitCuts.proj c).comp
    (G.test.evalDigit 0 (Set.rangeFactorization x)).toAddMonoidHom
  let y (i : Set.range x) : ℤ := i.val.appr n
  have pos : 0 < depth n (f (fun i => (y i : AinfC G.p))) := by
    rw [← depth_congr n (approx Subtype.val n f)]
    exact (dvd_residue ..).mp (k _ _ zero_lt_one hp)
  obtain ⟨d,_,hd,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  have hr := div_pos (ENNReal.ofReal_pos.mp hd) pp
  apply (home.mono (info_map_le ..)).quiet hr
  rw [Audience.On,G.sees_iff,← atZero]
  have a : PadicInt.toZModPow n ∘ x = fun l => (y (Set.rangeFactorization x l) : ZMod _) := by
    funext l
    have k := (x l).appr_spec n
    rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at k
    simpa [y] using k
  rw [a]
  have v : o.axis ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply G.copy_mod home.range.held v (zero_lt_one' ℝ)
  refine fun q hq => ?_
  rw [real_inner_smul_left, G.test.profile_digit]
  rcases le_total ⟪o.axis,q⟫ 0 with neg|nonneg
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le neg)]
    exact bot_le
  simp only [slab,Set.mem_ofPred_eq,abs_of_nonneg nonneg,mul_one] at hq
  have m : q ∈ c := mem_band.mpr hq
  exact (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hq.2.le hr.le).trans_eq (div_mul_cancel₀ _ pp.ne'))).trans
    (hi.le.trans (D.depth_le_digitProfile _ _ m))

theorem quiet_iff (home : G.Home (info x)) :
    G.Quiet o (info x) ↔ Soundproof G o x := by
  refine ⟨soundproof, fun k => ?_⟩
  have q n := quiet_digits (o := o) (n := n) home (fun _ _ a b => (k _ _ a b).symm ▸ dvd_zero _)
  choose n h using show ∀ i j : L, ∃ n, PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (x j) →
      x i = x j from fun _ _ => by
        by_contra! k
        exact (k 0).2 (PadicInt.ext_of_toZModPow.mp (fun i => (k i).1))
  refine (Audience.Quiet.iSup fun i : L × L => q (n i.1 i.2)).mono ?_
  exact (info_le_iSup ..).mpr fun i j k => h i j (k (i,j))


end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
