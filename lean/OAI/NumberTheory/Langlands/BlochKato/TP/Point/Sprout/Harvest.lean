module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Flow
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Display.DisplayRules
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Trans
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Chain

/-!
# Germination
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Filter Set
open scoped ENNReal

private theorem valid (W : Field) : Pre.Valid (cost (W := W)) (stone W) where
  anti := cost_anti
  empty := cost_empty
  univ := cost_univ
  residual := residual
  trans := trans
  chain := chain
  pi h := Display.pi (fun i => (h i).some)
  sub h := Display.sub h.some
  quotient h := Display.quot h.some
  inter h := Display.inter h.some
  reflect h a b := Display.reflect h.some a b
  project h g f d a := Display.project h.some g.some f d a
  from_above h := Display.above h.some
  countable h a b := Display.hull h.some a b

private abbrev point (W : Field) : Point :=
  ⟨_,_,_,valid W⟩

variable {W : Field} {α β : Type}

private theorem adjust [Finite α] (A : ∀ i, Set (α → W.D i))
    (a : ∀ᶠ i in W.u, Pre.stable (W.S i).M (A i)) :
    ∃ P : Obs W α, (∀ᶠ i in W.u, P.test i = A i) ∧
      eval P = {x | ∀ᶠ ω in env W, (fun j => (x j).rep ω) ∈ A ω.1} := by
  classical
  let B (i) := if Pre.stable (W.S i).M (A i) then A i else univ
  let P := Obs.mkFinite (W := W) B (fun i => by
    unfold B; split
    · assumption
    · exact fun _ _ _ => trivial)
  have e : ∀ᶠ i in W.u, P.test i = A i := a.mono fun _ h => ite_eq_left h
  refine ⟨P,e,Set.ext fun _ => ?_⟩
  simp only [eval,mem_ofPred_eq]
  apply eventually_congr
  rw [← projection] at e
  filter_upwards [eventually_map.mp e] with ω h
  rw [h]

private theorem core (W : Field) : Nonempty (Flow W.S W.u W.s) := by
  refine ⟨{
    target := point W
    X := X W
    stone := Display.base
    Ω := World W
    idx := Sigma.fst
    env := env W
    projection := projection W
    rep := X.rep
    ext := ext
    compact := ?_
    cost := ?_
    solve := ?_
  }⟩
  · intro α _ A a
    obtain ⟨P,_,h⟩ := adjust A a
    rw [← h]; exact k_eval P
  · intro α _ A B a b
    obtain ⟨P,p,h⟩ := adjust A a
    obtain ⟨Q,q,g⟩ := adjust B b
    have e : (point W).h (eval P) (eval Q) = fee P Q :=
      (h_price _ (k_eval Q) (k_eval P)).trans (price_fee ..)
    rw [← h,← g,e]
    refine (fee_limit P Q).congr' ?_
    filter_upwards [p,q] with i r s
    rw [read_finite,r,s]
  · intro α β _ _ R r x hx
    obtain ⟨P,p,h⟩ := adjust (fun i => Seed.split ⁻¹' R i)
      (r.mono fun i g m _ h => g m h)
    have k : x ∈ eval P.left := by
      rw [← projection] at p
      simp only [eval,mem_ofPred_eq]
      filter_upwards [hx,eventually_map.mp p] with ω g e
      obtain ⟨y,t⟩ := g
      exact Obs.mem_left.mpr ⟨y,by rw [e]; exact t⟩
    obtain ⟨z,t,rfl⟩ := ((net_eval P).project _ Sum.inl_injective).exact (fun _ => k)
    rw [h] at t
    exact ⟨snd z,t⟩

public theorem harvest : Flowing := by
  intro I S u s pos _
  let v : Ultrafilter (I × ℕ) := Ultrafilter.of ((u : Filter I) ×ˢ atTop)
  have le : (v : Filter (I × ℕ)) ≤ (u : Filter I) ×ˢ atTop := Ultrafilter.of_le _
  have t : Tendsto Prod.fst (v : Filter (I × ℕ)) (u : Filter I) := tendsto_fst.mono_left le
  have e : map Prod.fst (v : Filter (I × ℕ)) = (u : Filter I) := u.unique t
  have rich : Tendsto Prod.snd (v : Filter (I × ℕ)) atTop := tendsto_snd.mono_left le
  obtain ⟨F⟩ : Nonempty (Flow (S ∘ Prod.fst) v (s ∘ Prod.fst)) :=
    core ⟨_,_,_,_,fun _ => pos _,Prod.snd,fun k => rich.eventually (eventually_ge_atTop k)⟩
  refine ⟨{
    target := F.target
    X := F.X
    stone := F.stone
    Ω := F.Ω
    idx := Prod.fst ∘ F.idx
    env := F.env
    projection := by rw [← map_map,F.projection,e]
    rep := F.rep
    ext := F.ext
    compact := fun A a => F.compact (fun i => A i.1) (t.eventually a)
    solve := fun R r => F.solve (fun i => R i.1) (t.eventually r)
    cost := ?_
  }⟩
  intro α _ A B a b
  rw [← e,tendsto_map'_iff]
  exact F.cost (fun i => A i.1) (fun i => B i.1) (t.eventually a) (t.eventually b)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
