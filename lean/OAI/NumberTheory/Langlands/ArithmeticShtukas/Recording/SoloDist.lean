module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ListenUL
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Solo
public import OAI.NumberTheory.Langlands.WireSys.ULExist

/-! Lag and solo distances. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open Filter Topology FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
variable (r : Recording L D p)
variable {J I : Type} {U : UFrame I} {k : I → J → ℤ}
variable [Finite J] [RankQuotients.{0}] [T.SecantLaws] {X : B.R.N}

theorem dist_lags {a : J → T.Z} (hk : Lags.Escapes U k)
    {g : I → (L.prod (Option J)).Spec D}
    (hg : ∀ i, r.Lags a (k i) (g i))
    (x y : (L.prod (Option J)).pred X) :
    Tendsto (fun i => dist ((g i).sp x) ((g i).sp y)) U.f (𝓝 (dist x y)) := by
  obtain ⟨_,⟨Q⟩⟩ := exists_ul _ _ (bdd_const U D)
  obtain ⟨e,-,he⟩ := r.lags_UL a hk Q
  rw [← e.dist_app, he g hg, he g hg]
  exact Q.tendsto_dist ..

theorem dist_solo [L.CanFold] {y : J} (hk : Pulse.PartialEscape U k y)
    (x x' : (L.prod (Option J)).pred X) :
    Tendsto (fun i => dist ((r.solo y (k i)).sp x) ((r.solo y (k i)).sp x')) U.f
      (𝓝 (dist x x')) := by
  obtain ⟨_,⟨Q⟩⟩ := exists_ul _ _ (bdd_const U (L.prod Bool))
  obtain ⟨e,-,he⟩ := r.solo_UL 1 hk Q
  have he := he (fun i => r.solo y (k i)) (fun i => r.solo_ok y (k i)) (X := X)
  rw [← e.dist_app, he, he]
  exact Q.tendsto_dist ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
