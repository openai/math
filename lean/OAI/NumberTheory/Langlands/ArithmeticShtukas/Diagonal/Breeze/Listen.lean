module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.Trial

/-!
# Trial continuity on a reading net
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : K → Type}
  {P Q : I → WireSys K} {T : WireSys K}
  (u : WireSys.UL U Q T)
  (e : ∀ i, (P i).Emb (Q i))
  (x : ∀ i {Y}, V Y → (P i).pred Y)
  (a : ∀ i {Y : K}, J → (P i).pred Y)
  (y : ∀ {Y}, V Y → T.pred Y)
  (b : ∀ {Y : K}, J → T.pred Y)

theorem listen
    (hx : ∀ {Y} (w : V Y), u.cls (fun i => e i (x i w)) = y w)
    (ha : ∀ {Y} (w : J), u.cls (fun i => e i (a i w)) = b (Y := Y) w)
    {X} (t : PPTrial V J X) :
    Tendsto (fun i => rk (t.read (x i) (a i))) U.f (𝓝 (rk (t.read y b))) := by
  have h : u.cls (fun i => e i (t.read (x i) (a i))) = t.read y b := by
    induction t with
    | var z =>
      cases z with
      | inl w => exact hx w
      | inr w => exact ha w
    | top => simp
    | bot => simp
    | sup _ _ is it => simp [is, it]
    | inf _ _ is it => simp [is, it]
    | map _ _ it => simp [it]
    | pre _ _ it => simp [it]
  rw [← h]
  exact (u.tendsto_rk _).congr fun i => (e i).rk_app _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
