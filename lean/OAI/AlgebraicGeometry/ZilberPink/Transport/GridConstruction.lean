module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridFamily
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDisplacement
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt

/-!
Plugging in Grid. Credits also Availability and Grid.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds Protocol

private theorem pitch_cast : ∀ᵂ M, ∀ {i : ★ ℤ}, Standard (pitch i) → ∃ j : ℤ, i = j := by
  eventually M =>
  rintro i ⟨n,e⟩
  apply standard_int_of_abs_le (n:=n)
  transfer +merge [e]
  rw [←abs_eq_max_neg, ←Int.natCast_natAbs]; simp [←e]

private theorem chooseGrids :
    ∀ᵂ M, ∀ [BandRules M] {S : Scale} {c : ℕ}, Huge S.k → (c : ★ ℝ) + 1 ≤ S.C →
      GridConditions c → ∃ R : GridFamily S c, Timed R.W := by
  eventually M =>
  intro _ S c huge le gw
  obtain ⟨s₀⟩ : Nonempty (GridParameters S) := by
    obtain ⟨s,_⟩ : ∃ _ : GridParameters S, True := by
      have k : 2 ≤ S.k := by simpa using (huge 2).le
      transfer +merge [k]
      exact ⟨Classical.choice (ThermalData.nonempty k), trivial⟩
    exact ⟨s⟩
  obtain ⟨w,h⟩ := gw S.k huge
  choose f g using fun s : GridParameters S => h s.engine (by transfer +merge; rfl)
  let R : GridFamily S c := ⟨f,(f s₀).good⟩
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [GridFamily.W, GridFamily.P, R]
  · refine ⟨☆(fun s i => w s.engine (i, -i)), fun s => ?_⟩
    transfer +merge [g s]
    simp_all
  · intro s
    have v := ((f s).sound (0,0)).viable
    unfold cellAt at v
    transfer +merge [v]
    simpa using v.1
  · intro s i hi
    obtain ⟨j,rfl⟩ := ‡pitch_cast hi
    have v := ((f s).sound (j,-j)).viable
    simp only [cellAt, Int.cast_neg] at v
    transfer +merge [v]
    exact v.2
  · intro s i hi
    obtain ⟨j,rfl⟩ := ‡pitch_cast hi
    have e := (f s).stepH j (-j)
    simp only [cellAt, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_sub] at e
    convert e using 2
    transfer +merge
    simp only [edgeH, neg_add, sub_eq_add_neg]
  · intro s n p d hn hd hp
    have := n.finite_iff.mpr hn
    let x : Files s.arena rig n := ☆(fun i => (⬡((f s).W)) (p i, -p i))
    have e (i : n.E) : ∃ j, cellAt (f s).W j = x i := by
      obtain ⟨j,hj⟩ := ‡pitch_cast (i := ☆(p i)) (hd.of_le (by transfer +merge [hp]; exact hp i))
      refine ⟨(j,-j),?_⟩
      simp only [cellAt, Int.cast_neg]
      transfer +merge +zeta [hj]
      rw [←hj]
    have v := (f s).speed x e
    transfer +merge +zeta [v, le, huge.nonneg]
    apply Vec.OrbitBound_mono v
    exact Real.exp_le_exp.mpr (by gcongr; linarith)
  · intro s n J hn
    have := n.finite_iff.mpr hn
    have e := (f s).marker n J
    simp only [Near, cellAt, Int.cast_zero] at e
    convert e using 2
    transfer +merge
    simp [markerError]
    rfl

theorem receive [Tangent.Current] (sync : Synchronization) : GridSynchronization := by
  eventually M =>
  intro _ S c g le gw
  obtain ⟨R, t⟩ := ‡chooseGrids g.k le gw
  exact ⟨R, ‡(spreads sync) g t⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport
