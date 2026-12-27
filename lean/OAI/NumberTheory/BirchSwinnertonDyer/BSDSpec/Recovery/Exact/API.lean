module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Numerical.Numerical
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Operator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open Filter FP Model

namespace Selection

def k (n : ℕ) := n.log2

-- Extract size and log volume from decoder.
theorem estimates :
    ∃ s : List ℚ → ℤ × ℚ, F s ∧
      ∀ (T : Target) stream, Reads T stream →
        ∀ᶠ n in atTop, let z := s (prefixList stream n)
                       z.1 = ↑(T.g + T.A.rank) ∧ |z.2 - Real.log T.X.B| ≤ ulp (k n) := by
  obtain ⟨d,token,_,ht,_,hs⟩ := fromCounts.stabilization
  obtain ⟨peek,hp,hq⟩ := fromCounts.preview d
    ⟨0,0,le_rfl,isAlgebraic_zero,isAlgebraic_zero⟩
  refine ⟨fun x =>
    ((d.equations (token x)).g + (peek (token x, x.length)).rank,
      (peek (token x, x.length)).volume), ?_, ?_⟩
  · have hg : F Data.g := (F.copy Data.unpack).snd.fst
    have hr : F Forecast.rank := (F.copy Forecast.codec).fst
    have hv : F Forecast.volume := (F.copy Forecast.codec).snd.fst
    have he := d.fast_equations
    with_reducible_and_instances fun_prop
  · intro T x h
    obtain ⟨r,hr,hx,_⟩ := hs T
    obtain ⟨U,i,_,hg⟩ := hr.model
    filter_upwards [hx x h, (hq T r hr).2, eventually_gt_atTop 0] with n he hp hn
    have hw := hp (k n) (Nat.log2_self_le hn.ne')
    dsimp only
    rw [he, show (prefixList x n).length = n by simp [prefixList], hw.rank,
      hg, ← T.g_congr U i]
    exact ⟨(Nat.cast_add ..).symm, hw.volume⟩

lemma small (t : ℝ) (ht : 0 < t) : ∀ᶠ n in atTop, ulp (k n) < t := by
  obtain ⟨m,hm⟩ := exists_ulp_lt ht
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2^m)] with n hn hn'
  exact (antitone_ulp ((Nat.le_log2 hn.ne').mpr hn')).trans_lt hm

lemma close {r w : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, |logClip (k n) w - Real.log r| ≤ 4 * ulp (k n) → w = r := by
  rcases lt_trichotomy w r with h | e | h
  · obtain ⟨y,hwy,hyr⟩ := exists_between (max_lt h hr)
    obtain ⟨hw,hy⟩ := max_lt_iff.mp hwy
    have := Real.log_lt_log hy hyr
    filter_upwards [small y hy, small ((Real.log r - Real.log y)/4) (by linarith)]
      with n hu hu' h
    rw [abs_le,logClip] at h
    linarith [Real.log_lt_log (lt_max_of_lt_left (ulp_pos (k n))) (max_lt hu hw)]
  · exact .of_forall fun _ _ => e
  · have := Real.log_lt_log hr h
    filter_upwards [small ((Real.log w - Real.log r)/4) (by linarith)] with n hu h'
    rw [abs_le,logClip] at h'
    linarith [Real.log_le_log (hr.trans h) (le_max_right (ulp (k n)) _)]

def Correct (T : Target) (e : Expression) : Prop :=
  e.2.length = T.g + T.A.rank ∧ e.value = T.X.B

-- Each fixed expression is eventually recognized correctly.
theorem test :
    ∃ test : List ℚ × Expression → Prop, F test ∧
      ∀ T stream, Reads T stream → ∀ e,
        ∀ᶠ n in atTop, test (prefixList stream n, e) ↔ Correct T e := by
  obtain ⟨s,hs,H⟩ := estimates
  obtain ⟨g,hg,G⟩ := ((Numerical.value.comp F.first).clipLog F.second).approx
  refine ⟨fun x =>
    let m := k x.1.length
    x.2.2.length = (s x.1).1 ∧ |g ((x.2,m),m) - (s x.1).2| ≤ 2 * ulp m, ?_, ?_⟩
  · dsimp only [k]
    with_reducible_and_instances fun_prop
  intro T x hx e
  have pos := (period T).1
  filter_upwards [H T x hx, close (w := e.value) pos, small _ pos] with n hn hc hu
  dsimp only at hn ⊢
  obtain ⟨hd,hv⟩ := hn
  rw [hd, Int.ofNat_inj, show (prefixList x n).length = n by simp [prefixList]]
  apply and_congr_right
  intro _
  have ha := G (e,k n) (k n)
  dsimp only at ha
  rw [Real.norm_eq_abs,abs_le] at ha
  rw [abs_le] at hv ⊢
  constructor
  · intro h
    apply hc
    rw [abs_le]
    constructor <;> linarith
  · intro he
    rw [he, logClip_eq hu.le] at ha
    constructor <;> linarith

lemma settle {P : ℕ → Prop} (h : ∃ i, P i) {p : ℕ → ℕ → Prop}
    (hp : ∀ i, ∀ᶠ n in atTop, p n i ↔ P i) :
    ∃ i, P i ∧ ∀ᶠ n in atTop, firstLt n (p n) = i := by
  classical
  let i := Nat.find h
  have hi : P i := Nat.find_spec h
  refine ⟨i,hi,?_⟩
  have hall : ∀ᶠ n in atTop, ∀ j ∈ Set.Iic i, p n j ↔ P j :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun j _ => hp j
  filter_upwards [hall, eventually_gt_atTop i] with n hall hn
  have hle := firstLt_min n ((hall i (le_refl i)).mpr hi)
  exact le_antisymm hle (Nat.find_min' h ((hall _ hle).mp
    (firstLt_spec (hle.trans_lt hn))))

end Selection

public theorem recovery : RecoveryTheorem where
  scalar s := ⟨s.unique,s.algebraic⟩
  branches b := ⟨b.sound,b.fast⟩
  numerical := Numerical.approximation
  recover := by
    obtain ⟨p,hp,H⟩ := Selection.test
    refine ⟨fun x => enum _ (firstLt x.length fun i => p (x,enum _ i)), ?_, ?_⟩
    · with_reducible_and_instances fun_prop
    intro T x hx
    have hex : ∃ i, Selection.Correct T (enum _ i) :=
      (enum_surjective _).exists.mp (period T).2
    obtain ⟨i,⟨he,hv⟩,hs⟩ := Selection.settle hex (fun i => H T x hx (enum _ i))
    refine ⟨_,he,hv,?_⟩
    filter_upwards [hs] with n hn
    rw [show (prefixList x n).length = n by simp [prefixList], hn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
