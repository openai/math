module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Raindrop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Players
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Measure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.BasisProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel.Prime.Certain
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure

/-!
# Readings preserved by movement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Fock Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S} [W.Sound]
  {Y : Type} {P : Plate K Y}
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {A T : DGCat.{0}} [Stable A] [Stable T] {J : Type}
  {p : J → Price A.triCat} {q : J → Price (Probe.cat ℚ d T).triCat}
  {v : P.graph.Rep A.Obj} {F : Enh A (Probe.cat ℚ d T)}
  {R : Tincture W T}
namespace Easel.Runs

variable {e : Easel R v F}
  {a : Stock.Tandem S → Reel W.wired A.triCat}
  (h : e.Runs p a)

omit [Fintype σ] in
include h in
lemma scaled {Q : Price A.triCat} (w : ∃ i k, 0 < k ∧ ∃ θ, Q = (p i).scale k θ) (s) :
    (a s).Projects Q (len _) := by
  obtain ⟨i,k,hk,θ,rfl⟩ := w
  have z := h.projects s i
  exact ⟨⟨fun X _ _ => z.high X, fun X _ _ => z.low X⟩, z.exact,
    fun X Y => by rw [(p i).scale_Z hk,(p i).scale_Z hk,z.charge]; ring,
    fun X Y => by rw [(p i).scale_mass hk,(p i).scale_mass hk,z.mass]; ring⟩

variable [Nonempty J] [DirectedStore S] (b : e.Prime p q)
include b

lemma shimmer (m) : Shimmer S.tails v (v.pre (e.staff.rename m)) :=
  e.frame.ofPost.inner b.certain b.staff m

include h

lemma plays (s) (t : Playbill (a s)) :
    Shimmer S.tails (v.post (t.showman (W.on (tUnit K))).h) (v.post A.eta.h) := by
  obtain ⟨u⟩ := e.frame.ofPost.unit b.certain b.staff b.chain s
  rw [A.eta_h]
  exact (Shimmer.ofIso (((h.spins s).bill t (tUnit K)).some ≪≫ u)).trans
    (shimmer b s.r).symm


lemma good [BUP.Law] (conn : ∀ j i, ∃ k, (p j).Close (p i) k)
    {Q : Price A.triCat} (w : ∃ i k, 0 < k ∧ ∃ θ, Q = (p i).scale k θ)
    {f : A.triCat → ℝ} {c : ℝ} (c0 : 0 ≤ c) (g : IsCharge f)
    (d : ∀ X, |f X| ≤ c * Q.mass X) :
    GoodReading (len _) a Q f c := by
  let x := W.on (tUnit K)
  have one : len _ x = 1 := (W.len_wired _).trans W.port.rank_unit
  refine legible W a Q (h.scaled w) g c0 d one ?_
  obtain ⟨i,k,hk,θ,rfl⟩ := w
  have d' (X) : |f X| ≤ c * k * (p i).mass X :=
    (d X).trans_eq (by rw [(p i).scale_mass hk, mul_assoc])
  have ba := b.cured.basis b.bright
  have c' (j) : (p j).Complete := ⟨(ba.rich j).direct trivial,(ba.rich j).inverse trivial⟩
  intro s X
  obtain ⟨t,_⟩ := Playbill.make (h.spins s).lifts
  have z := ba.dew c' conn (t.speed (h.projects s) x) (Speed.refl _) (h.plays b s t) g d' X
  exact (g.iso ((t.e x).symm.app X)).trans z

end Easel.Runs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
