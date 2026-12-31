module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Radius.RadiusVertex

/-! # The unit-motion sampling -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
open FundamentalCurve Filter Topology
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {L : T.Lock} {J : Type} [Finite J]
    {A : T.Atlas} {x : Option J} {y : J}

open Cyc

theorem canon [L.CanFold] (x : Option J) (y : J)
    {song : Audio L} (good : song.Good A) (l : Lantern M song.V) :
    ∃ I, ∃ U : UFrame I, ∃ s : Sampling L M J U,
      s.Good A x y ∧ s.a y = 1 := by
  classical
  let p := song.d.p
  obtain ⟨k,hk⟩ : ∃ k : ℕ → J → ℤ, Lags.Escapes UFrame.omega k := by
    obtain ⟨_,⟨e⟩⟩ := Finite.exists_equiv_fin J
    exact ⟨_, Lags.ray _ (Fin.val_injective.comp e.injective)⟩
  let a (_ : J) : T.Z := 1
  choose solo place using fun n => song.r.exists_solo a y (k n)
  let b n := base p (x.elim 0 (k n))
  have gb n : Good (b n) := good_base ..
  let Q n (m : ℕ) := v (b n) + (m + 1)
  have deep n m : v (b n) < Q n m := lt_add_of_pos_right _ (by positivity)
  let V n m := (vertex (gb n) (deep n m)).some
  let fog n m := Pt.fog (b n) (V n m).r
  let U := UFrame.omega.bind (fun n => UFrame.omega.bind (fog n))
  let s : Sampling L M J U :=
    { song := song
      a := a
      Λ := ℕ
      lag := UFrame.omega
      k := k
      solo := solo
      index := fun i => i.1
      Q := fun i => Q i.1 i.2.1
      pos := fun i => (gb _).vpos.trans (deep ..)
      z := fun i => i.2.2
      lamp := fun _ => l }
  have tie (j : Option J) : a y = j.elim 1 a := by cases j <;> rfl
  refine ⟨_, U, s, ⟨good, tie x, .of_escapes hk y, place, ?_⟩, rfl⟩
  intro P h
  change ∀ᶠ n in UFrame.omega.f, ∀ᶠ m in UFrame.omega.f,
    ∀ᶠ z in (fog n m).f, P n (Q n m) z
  filter_upwards [h] with n hn
  have ht : Tendsto (Q n) UFrame.omega.f atTop :=
    tendsto_atTop_mono (fun m => show (m : ℝ) ≤ Q n m from by unfold Q; linarith [(gb n).vpos])
      (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop)
  filter_upwards [ht.eventually hn] with m hm
  exact hm (V n m).r (by
    have eq : s.q y (Q n m) = Q n m := by simp [Sampling.q,s,a]
    rw [eq]
    exact Radius.of_vertex _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
