module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Combine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ambiguity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Blank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level

/-!
# An input of elliptic examples
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

def read (E : EC ℚ) : Target := fromAV E.toAV

@[simp] theorem read_av (E : EC ℚ) : (read E).av.av = E.toAV :=
  fromAV_av _

@[simp] theorem read_A (E : EC ℚ) : (read E).A = E.spec :=
  congrArg (·.spec) (read_av E)

@[simp] theorem read_g (E : EC ℚ) : (read E).g = 1 := by
  rw [Target.g_av, read_av, E.dim_eq_one]

structure Shows (E : EC ℚ) (B j : ℕ) (F : ℕ → EC ℚ) : Prop where
  factors (i : ℕ) : Through (read E) (read (F i)) B
  rank (i : ℕ) : (read (F i)).A.rank = j
  conductors : Function.Injective fun i => (F i).conductor
  volumes : j = 0 → Pairwise fun i k =>
    Irrational ((read (F i)).X.B / (read (F k)).X.B)

def Parades : Prop :=
  ∀ (E : EC ℚ) (B j : ℕ), j ≤ 1 → ∃ F, Shows E B j F

private theorem same_level (E : EC ℚ) : Sonar.HasLevel (read E).A E.conductor := by
  rw [read_A]
  exact ⟨_, BSD.Sonar.completion_page E⟩

theorem Parades.elliptic (h : Parades) (T : Target) (hg : T.g = 1) (B j : ℕ) (hj : j ≤ 1) :
    ∃ U : ℕ → Target,
      (∀ i, Through T (U i) B ∧ (U i).g = 1 ∧ (U i).A.rank = j) ∧
      Pairwise fun i k =>
        ¬ (U i).A.Isogenous (U k).A ∧
        (j = 0 → Irrational ((U i).X.B / (U k).X.B)) := by
  let E : EC ℚ := ⟨T.av.av, T.g_av.symm.trans hg⟩
  have he : T.P = (read E).P := T.P_congr _ (by
    rw [T.isogenous_iff, read_av]
    exact GS.Isogenous.refl _)
  obtain ⟨F,H⟩ := h E B j hj
  refine ⟨fun i => read (F i), fun i => ⟨?_,read_g _, H.rank i⟩, ?_⟩
  · intro p hp
    rw [he, H.factors i p hp]
  · intro i k ne
    refine ⟨fun g => ne (H.conductors ?_), fun e => H.volumes e ne⟩
    exact Nat.cast_injective (BSD.Sonar.level_unique (read (F i)).av
      (same_level _) (((read (F i)).level_congr _ g _).mpr (same_level _)))

def Blank (T : Target) (B : ℕ) : Prop := ∀ p : ℕ, p ≤ B → T.P p = 1

private theorem blank_start (B : ℕ) : ∃ E, Blank (read E) B := by
  obtain ⟨E,h⟩ := blank B
  refine ⟨E,fun p hp => ?_⟩
  by_cases q : p.Prime
  · have eq : ((read E).P p).natDegree = 0 :=
      ((read E).degree_av ⟨p,q⟩).trans (by rw [read_av]; exact h _ hp)
    rw [Polynomial.eq_C_of_natDegree_eq_zero eq, (read E).constant, map_one]
  · exact (read E).outside _ q

theorem Parades.silent (h : Parades) (B j : ℕ) (hj : j ≤ 1) :
    ∃ E F, Shows E B j F ∧ ∀ i, Blank (read (F i)) B := by
  obtain ⟨E,e⟩ := blank_start B
  obtain ⟨F,H⟩ := h E B j hj
  exact ⟨E,F,H,fun i p hp => (H.factors i p hp).symm.trans (e p hp)⟩

private theorem extend (T : Target) (B : ℕ) (E : EC ℚ) (j : ℕ)
    (be : Blank (read E) B) (r : (read E).A.rank = j) (n : ℕ) :
    ∃ U : Target, Through T U B ∧ U.g = T.g + n ∧
      U.A.rank = T.A.rank + n * j ∧
      Real.log U.X.B = Real.log T.X.B + n * Real.log (read E).X.B := by
  induction n with
  | zero => exact ⟨T, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨V,p,g,t,h⟩ := ih
    obtain ⟨U,P,G,R,-,L⟩ := combine V (read E)
    rw [h] at L
    rw [g, read_g] at G
    rw [t,r] at R
    refine ⟨U,?_, by simpa [add_assoc] using G,
      by simpa [add_mul,add_assoc] using R, ?_⟩
    · intro q hq; rw [p q hq,P,Pi.mul_apply,be q hq,mul_one]
    · simpa [add_mul,add_assoc] using L

theorem Parades.ambiguity (h : Parades) : Ambiguity where
  elliptic := h.elliptic
  rank T B n := by
    obtain ⟨E,F,H,hF⟩ := h.silent B 1 le_rfl
    obtain ⟨U,p,g,r,-⟩ := extend T B (F 0) 1 (hF _) (H.rank _) n
    exact ⟨U,p, by simpa using r,g⟩
  volume T B C := by
    obtain ⟨E,F,H,hF⟩ := h.silent B 0 (by decide)
    let x := read (F 0)
    let y := read (F 1)
    have irr : Irrational (x.X.B / y.X.B) := H.volumes rfl (by decide)
    have gap : 0 < |Real.log x.X.B - Real.log y.X.B| := by
      rw [abs_pos, sub_ne_zero]
      intro e
      exact irr.ne_one ((div_eq_one_iff_eq y.B_pos.ne').mpr
        (Real.log_injOn_pos x.B_pos y.B_pos e))
    obtain ⟨n,hn⟩ := exists_nat_gt (C / |Real.log x.X.B - Real.log y.X.B|)
    obtain ⟨U,p,g,r,L⟩ := extend T B (F 0) 0 (hF _) (H.rank _) n
    obtain ⟨V,q,d,t,K⟩ := extend T B (F 1) 0 (hF _) (H.rank _) n
    refine ⟨U,V,p,q, by simpa using r, by simpa using t,g.trans d.symm,?_⟩
    rw [L,K,add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Nat.abs_cast]
    exact (div_lt_iff₀ gap).mp hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
