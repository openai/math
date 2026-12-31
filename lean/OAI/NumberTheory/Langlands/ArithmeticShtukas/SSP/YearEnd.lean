module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Polished
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Journey.Route
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate.Sync

public section

noncomputable section

/-!
# Transport through the year end

Exchange annual polished medals for full slot prize offers.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

namespace Journey
open Race
open Filter
open scoped Ac

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  {B : Ac.{0}} [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  [Serre.Available.{0}]
  {Ω : Store.{0}} {V : Stock B Ω} {v : V.F.Scales 1}

variable {Λ : Type} {A : Ac.{0}} [Tensor A] {U : Stock A Ω}

variable (j : Journey E D V v)

private def ride (f : Shelf j.p.stock) :=
  j.go.send (entry j.h (fun _ => f))

private theorem rode_same {x y : Λ → Shelf j.p.stock} (h : (wrap x).Same (wrap y)) :
    (wrap (j.ride ∘ x)).Same (wrap (j.ride ∘ y)) := by
  let a := (Gate.diag j.h).seq j.go
  have e : j.ride = a.send :=
    funext fun f => (by rw [show a.send f = _ from Gate.seq_send _ _ _,Gate.diag_send]; rfl)
  rw [e]
  exact a.same h

private theorem served_order (x : Δ → Λ → E.Field → Shelf V) :
    served j.t x = j.ride ∘ order j.p x :=
  funext fun l => (j.send (fun _ d => x d l)).symm

private theorem plated (b : Δ → Λ → Shelf j.q.stock) :
    Plated j.t j.q b (j.ride ∘ fill j.p b) := by
  intro x h
  rw [j.served_order,order,show (fun d l => entry j.q (x d l)) = b from
    funext fun _ => funext fun _ => h _ _]

private theorem rode_fixed (core : Ω.Region) (x : Λ → Shelf j.p.stock)
    (h : ∀ n, Ω.Agree core n 1 → ∀ l,
      j.p.stock.stored.move (boxMove E D n) (x l) = x l) :
    Fixed core (j.ride ∘ x) := by
  intro n hn l
  change _ = j.go.send _
  rw [show (j.ride ∘ x) l = j.go.send (entry j.h (fun _ => x l)) from rfl,
    Gate.Moves.send (j.moves (fun _ => n)), j.h.entry_roll, j.h.move]
  simp only [h n hn]

variable [Abel A] [Measured A] [TensorMeasured A] {u : U.F.Scales 1} [U.Sound]
  (s : Session E.sF U u)
  [GenerationAPI]

private theorem rode_sync (g : Gate U j.p.stock) (x y : Λ → Shelf j.p.stock)
    (h : g.Paired x y) :
    ((g.step s j.h).seq j.go).Sync (j.ride ∘ x) (j.ride ∘ y) :=
  ((g.step_paired s j.h (fun _ => x) (fun _ => y) (fun _ => h)).post j.go).sync

theorem nominee [Stock.StepLaw]
    {core} {g : Gate U j.p.stock} {r : Race Λ E V}
    (h : r.Polished j.p core g) :
    ∃ m : Prize Λ ((g.step s j.h).seq j.go) (fun k => k.1.1) core,
      r.Nominee j.q m := by
  obtain ⟨p,x,y,hx,hy,h⟩ := h
  let z : Session E.sF p.Z (p.scales u) := Stock.step _ _ _
  let m := p.farm s j.h z j.go (fun k => k.1.1) j.moves
  refine ⟨m,x,y,hx,hy,fun σ => ?_⟩
  obtain ⟨a,b,hb,hf,hs,hfix,hpair⟩ := h σ
  refine ⟨j.ride ∘ fill j.p a, j.rode_fixed _ _ hfix, ?_⟩
  have e : m.color σ = j.ride ∘ p.color σ :=
    funext (p.color_farm s j.h z j.go _ j.moves σ)
  rw [e]
  refine ⟨j.rode_fixed core _ (p.color_fixed σ), j.rode_sync s _ _ _ hpair, ?_, ?_⟩
  · rw [← hb]
    exact ⟨a,b,j.plated _,j.plated _,hf⟩
  · rw [← apply_ite (served j.t),j.served_order]
    exact j.rode_same hs

end Journey

namespace Race

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  {K A B : Ac.{0}} [Tensor K]
  [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  [Serre.Available.{0}] {Ω : Store.{0}}
  {x : Case K A Ω} {y : Case K B Ω} {u : x.w.F.Scales 1} {v : y.w.F.Scales 1}
  [x.w.Sound]
  
variable [y.w.Sound] {Λ : Type} [Finite Λ]
  [Stock.StepLaw] [GenerationAPI] [BidAPI] [D.CI]
  {q : Session E.fieldF y.w v} {p : Session D q.stock q.scales}
  {g : Gate x.w q.stock} {c : Chart E.Field x y}
  {r : Race Λ E y.w} {core : Ω.Region}

theorem yearEnd (h : r.Polished p core (g.seq (Gate.diag p)))
    (moves : ∀ m, g.Moves m (E.fieldF.cls fun _ => m))
    (b : Bridge q g c) (src : r.Source) :
    r.Offers c core := by
  refine ⟨Δ,D,inferInstance,?_⟩
  intro _ _ s t
  let j : Journey E D y.w v :=
    ⟨q,p,Stock.step _ _ _,Stock.step _ _ _,t⟩
  obtain ⟨m,hm⟩ := j.nominee s h
  refine ⟨j.press s g, ?_, ⟨j.route s b⟩,m,BidAPI.wins src hm⟩
  intro n
  exact Gate.Moves.seq
    ((g.seq (Gate.diag p)).step_moves s j.h n
      (fun i => Journey.boxMove E D (n i))
      (fun i => Gate.Moves.seq (moves _) (Gate.diag_moves _ _)))
    (j.moves n)

end Race
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
