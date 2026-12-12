module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.SynchronizedClass
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Stack

/-!
# Size array comparison on an orbit frame

Related: in *Arithmetic estimates* jet order work, OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ArchChart etc.
Here directly from wire and traffic rules of the Zilber–Pink manuscript setting.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open Nonstandard Availability Grid Band ValuedLattice Matrix
variable [M : World] [Arith M] [ExternalKit M]

open Filter

variable {ρ : ★ ℝ} {P I : Type} [FrameIx I] [Fintype I] {U : SynchronizedLattices.{1} ρ P}

theorem lineSmall (J : Band) (h : J.Bounded ρ) (Q : Type) [Finite Q] [FrameIx Q] :
    (J.line Q).Small ρ := by
  have := ixOf_finite Q
  exact h.small _

/-- Sum sizes from pinning each coordinate, in possibly different packets;
even with a different pin matrix per laurentComplex, congruent on shorter bands.
Eventually this bounds size from below in all packets at the same laurentComplex. -/
theorem etude {m : ★ ℤ} (hm : 0 < level ρ m) (p : I → P)
    (D : U.Desk → I → Matrix I Unit (★ ℤ_[2]))
    (hpin : ∀ J : Band, J.hi - J.lo ≤ m → ∀ d i, J.pMap (D d i) = J.send i)
    {J : Band} (hb : J.Bounded ρ) {X : ObjectFamily U.board (J.line I)} (hX : U.Sync X) :
    ∀ᶠ d in U.wind, ∀ p₀,
      (∑ i, size (pull (J.pMap (D d i)) (X (d,p i)))) ≤ size (X (d,p₀)) := by
  have hρ := U.traffic.nonneg
  obtain ⟨n,h⟩ : ∃ n : ℕ, J.hi - J.lo ≤ (n+1) • m := by
    have nt : ¬ Tiny (level ρ m) := by rw [← trim_zero_iff,trim_level]; exact hm.ne'
    obtain ⟨n,hn⟩ := (hb.2.sub hb.1).div nt
    refine ⟨n, le_of_not_gt fun g => ?_⟩
    have h := level_mono hρ g.le
    rw [map_nsmul,map_sub,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    have t := (div_le_iff₀ hm).mp ((le_abs_self _).trans hn)
    unfold Band.right Band.left at t
    linarith only [h,t,hm]
  have zero :
      ∀ {J : Band}, J.Bounded ρ → J.hi - J.lo ≤ m →
        ∀ {X : ObjectFamily U.board (J.line I)}, U.Sync X →
        ∀ᶠ d in U.wind, ∀ p₀,
        (∑ i, size (pull (J.pMap (D d i)) (X (d,p i)))) ≤ size (X (d,p₀)) := by
    intro J b h X s
    have br (i : I) := U.broadcast (s.pull (J.send i) (lineSmall J b Unit))
    filter_upwards [eventually_all.mpr br] with d e p₀
    simp_rw [hpin J h d, fun i => e i (p i) p₀]
    rw [← size_rack]
    apply size_mono
    exact (rack_le ..).mpr fun i => pull_arr ..
  induction n generalizing J with
  | zero => exact zero hb (by simpa using h) hX
  | succ n ih =>
    by_cases short : J.hi - J.lo ≤ m
    · exact zero hb short hX
    have mp : 0 ≤ m := le_of_not_gt fun g => hm.not_ge (by simpa using level_mono hρ g.le)
    let a := J.lo + m
    let K := J.low a
    let L := J.high a
    have split : J.Split K L := J.cut a
    have b : min J.hi a = a := min_eq_right (by unfold a; linarith only [short])
    have endp : max J.lo (min J.hi a) = a := by rw [b]; exact max_eq_right (le_add_of_nonneg_right mp)
    have wk : K.hi - K.lo ≤ m := by simp only [K,hi_low,lo_low,endp]; unfold a; linarith only
    have wl : L.hi - L.lo ≤ (n+1) • m := by
      rw [add_smul,one_smul] at h
      simp only [L,hi_high,lo_high,endp]; unfold a; linarith only [h]
    have sr {J'} (le : J' ≤ J) : U.Sync (fun s => restrict J' (X s)) :=
      hX.residue (.band _ le)
    filter_upwards [zero (hb.mono hρ split.left) wk (sr split.left),
      ih (hb.mono hρ split.right) (sr split.right) wl] with d e₁ e₂ p₀
    rw [← size_split split (X (d,p₀))]
    refine le_trans ?_ (add_le_add (e₁ p₀) (e₂ p₀))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (twines_pMap (D d i)).size_pull_split split _

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
