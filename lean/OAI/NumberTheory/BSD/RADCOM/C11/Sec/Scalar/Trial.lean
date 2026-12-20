module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic

/-! A decreasing cofinal sequence of finite-test scores. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR Filter

variable {C : Sheet} [C.Linear KB] [C.Length] {V : C.Ob}
  {I Λ : Type} [Fintype I] (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

/-- Finite test, high degree, detecting. -/
structure Trial where
  H : Twist
  J : Finset Γ
  nonneg : 0 ≤ H.deg
  rich : A.Rich x H.deg
  ne : J.Nonempty
  large : ∀ i, H.deg + A.width i x < J.card

namespace Trial

def score {A : Atlas I Λ} {x} (T : Trial A x) : C.Cut → ℝ :=
  g.pay A x T.H T.J

variable [Fintype Λ] [C.Reg] [C.Complete] [CodeFacts]

lemma pair (d : ℤ) (H H' : Twist) (J J' : Finset Γ) :
    ∃ T : Trial A x, d ≤ T.H.deg ∧
      T.score g ≤ g.pay A x H J ∧
      T.score g ≤ g.pay A x H' J' := by
  classical
  obtain ⟨G,hd,h0,hp,h,h'⟩ :=
    ((Twist.high_ge d).and ((Twist.high_ge 0).and ((A.high_rich x).and
      ((Twist.high_ge (H.deg+2)).and (Twist.high_ge (H'.deg+2)))))).exists
  obtain ⟨K,l⟩ := g.pay_exists_le A x h J
  obtain ⟨K',l'⟩ := g.pay_exists_le A x h' J'
  obtain ⟨D, sub, large⟩ :=
    exists_superset_large (insert 0 (K ∪ K')) (fun i ↦ G.deg + A.width i x)
  rw [Finset.insert_subset_iff, Finset.union_subset_iff] at sub
  exact ⟨⟨G,D,h0,hp,⟨_,sub.1⟩,large⟩, hd,
    (g.pay_anti A x G (Finset.coe_subset.mpr sub.2.1)).trans l,
    (g.pay_anti A x G (Finset.coe_subset.mpr sub.2.2)).trans l'⟩

structure Seq (T : ℕ → Trial A x) : Prop where
  anti : Antitone (fun n ↦ (T n).score g)
  high : Tendsto (fun n ↦ (T n).H) atTop Twist.high
  cofinal (H) (J : Finset Γ) : ∃ n, (T n).score g ≤ g.pay A x H J

lemma exists_seq : ∃ T, Seq g A x T := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Twist × Finset Γ)
  obtain ⟨o,ho,-⟩ := pair g A x 0 0 0 ∅ ∅
  choose step big le don using fun (n : ℕ) (T : Trial A x) ↦
    pair g A x (n+1) T.H (e n).1 T.J (e n).2
  let T := Nat.rec (motive := fun _ ↦ Trial A x) o step
  refine ⟨T, antitone_nat_of_succ_le (fun n ↦ le n (T n)), ?_, ?_⟩
  · exact tendsto_comap_iff.mpr (tendsto_atTop_mono (fun
      | 0 => ho
      | n+1 => by exact_mod_cast big n (T n)) tendsto_natCast_atTop_atTop)
  · rintro H J
    obtain ⟨n,en⟩ := he (H,J)
    exact ⟨n+1, by simpa only [en] using! don n (T n)⟩

variable {A x}

lemma endpoint (T : Trial A x) :
    T.score g V.full = (g.delta A x).deg V.full := by
  rw [(g.delta_full A x).2, ← g.rate_full A x T.rich, score, pay,
    via_full, rate_def, through_full]

omit [C.Length] [C.Complete] in
lemma detects (T : Trial A x) : (g.sec A x T.H).Detects T.J :=
  g.curve_detects _ _ _ T.H.isTwist T.large

lemma bot (T : Trial A x) : T.score g ⊥ = 0 := by
  rw [score, pay, (T.detects g).via_bot]
  simp

variable {g}
omit [Fintype Λ] [C.Reg] [C.Complete] [CodeFacts] in
lemma Seq.lower {T} (h : Seq g A x T) {Y : C.Cut} {b} :
    g.Lower A x Y b ↔ ∀ n, b ≤ (T n).score g Y :=
  lower_iff_pay.trans ⟨fun h' _ ↦ h' _ _, fun h' H J ↦
    let ⟨n,l⟩ := h.cofinal H J; (h' n).trans (l Y)⟩

end Trial
end OAI.NumberTheory.BSD.RADCOM.C11.Grid
