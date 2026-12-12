module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.CostBounds
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index

/-!
# Grouping requests for degree and height bounds
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

section
variable [M : World]

/-- Conditions ensured by taking d,h large, still within budget. -/
def Request (l : Tier) (p : ★ ℝ → ★ ℝ → Prop) : Prop :=
  ∃ d h, l.wide d ∧ l.high h ∧ ∀ e g, d ≤ e → h ≤ g → p e g

variable [Arith M]
variable {l : Tier}

theorem Sound.raise (gl : Sound l) {x : ★ ℝ} (hx : l.wide x) (hx0 : 0 ≤ x)
    {n : ★ ℕ} (hn : Standard n) : l.wide (x^n) := by
  obtain ⟨n,rfl⟩ := hn
  rw [← RealAPI.rpow_ncast, coeNR, map_natCast, RealAPI.rpow_natCast]
  exact gl.pow hx hx0 n

theorem HeightRange.standard {p : ★ ℝ → Prop} (gp : HeightRange p)
    {n : ★ ℕ} (hn : Standard n) : p n := by
  obtain ⟨n,rfl⟩ := hn
  rw [coeNR,map_natCast]
  exact gp.natCast n

theorem HeightRange.ofNat {p : ★ ℝ → Prop} (gp : HeightRange p)
    (n : ℕ) [n.AtLeastTwo] : p ofNat(n) := by
  rw [← Nat.cast_ofNat]
  exact gp.natCast _

namespace Request

variable {p q : ★ ℝ → ★ ℝ → Prop}

omit [Arith M] in
theorem mono (hp : Request l p) (f : ∀ d h, p d h → q d h) : Request l q :=
  let ⟨_,_,hd,hh,h⟩ := hp
  ⟨_,_,hd,hh,fun _ _ le le' => f _ _ (h _ _ le le')⟩

theorem and (hp : Request l p) (hq : Request l q) : Request l fun d h => p d h ∧ q d h := by
  obtain ⟨d,h,hd,hh,f⟩ := hp
  obtain ⟨e,k,he,hk,g⟩ := hq
  refine ⟨max d e, max h k, ?_, ?_, fun _ _ h h' =>
    ⟨f _ _ (max_le_iff.mp h).1 (max_le_iff.mp h').1,
     g _ _ (max_le_iff.mp h).2 (max_le_iff.mp h').2⟩⟩
  · rcases max_choice d e with h|h <;> rwa [h]
  · rcases max_choice h k with h|h <;> rwa [h]

theorem all {α : Type*} [Finite α] {s : α → ★ ℝ → ★ ℝ → Prop}
    (gl : Sound l) (hs : ∀ a, Request l (s a)) :
    Request l fun d h => ∀ a, s a d h := by
  suffices ∀ t : Finset α, Request l fun d h => ∀ a ∈ t, s a d h by
    cases nonempty_fintype α
    exact (this Finset.univ).mono fun _ _ ht a => ht _ (Finset.mem_univ a)
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨_,_,gl.wide.one,gl.high.one,by simp⟩
  | @insert a _ _ ih =>
    refine ((hs a).and ih).mono ?_
    rintro d h ⟨ha,ht⟩ b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ha
    · exact ht b hb

omit [Arith M] in
theorem degree (gl : Sound l) {d} (hd : l.wide d) : Request l fun e _ => d ≤ e :=
  ⟨_,_,hd,gl.high.one,fun _ _ le _ => le⟩

theorem obtain (hp : Request l p) : ∃ d h, l.wide d ∧ l.high h ∧ p d h :=
  let ⟨_,_,hd,hh,f⟩ := hp
  ⟨_,_,hd,hh,f _ _ le_rfl le_rfl⟩

theorem get (hp : Request l p) (gl : Strong l) :
    ∃ d h, l.wide d ∧ l.high h ∧ 1 ≤ d ∧ d ≤ h ∧ p d h := by
  obtain ⟨d,h,hd,hh,f⟩ := hp
  have he := gl.wide.max gl.wide.one hd
  exact ⟨_,_, he, gl.high.max (gl.lift he (by positivity)) hh,
    le_max_left .., le_max_left .., f _ _ (le_max_right ..) (le_max_right ..)⟩

theorem uniform {s : ★ ℝ → Prop} (hp : Request ⟨s,s⟩ p) (gs : HeightRange s) :
    ∃ d, s d ∧ p d d :=
  let ⟨_,_,hd,hh,f⟩ := hp
  ⟨_, gs.max hd hh, f _ _ (le_max_left ..) (le_max_right ..)⟩

end Request

theorem Paid.request [Book M] {x : ★ ℂ} (hx : Paid l x) :
    Request l fun d h => FitsCost d h x :=
  ⟨_,_,hx.deg,hx.height, fun _ _ => fits_mono hx.fits⟩

end

theorem RootPay.request :
    ∀ᵂ M, ∀ {l : Tier} {i : Ix} {r : Chart i}, RootPay l r →
      Request l fun d h => ☆(r.Size d h) := by
  eventually M =>
  rintro l i r ⟨_,_,hd,hh,h⟩
  refine ⟨_,_,hd,hh,?_⟩
  transfer [h]; exact fun _ _ => h.mono

theorem ZPay.request :
    ∀ᵂ M, ∀ {l : Tier} {i : Ix} {p : ZPoly i}, ZPay l p →
      Request l fun d h => ☆(OAI.NumberTheory.Transcendence.Arith.IntMvSize d h p) := by
  eventually M =>
  rintro l i r ⟨_,_,hd,hh,h⟩
  refine ⟨_,_,hd,hh,?_⟩
  transfer [h]; exact fun _ _ => h.mono

theorem Pays.request :
    ∀ᵂ M, ∀ {l : Tier}, Sound l → ∀ {i : Ix}, StdArity i → ∀ {x : Space i}, Pays l x →
      Request l fun d h => ☆(∀ j, ReturnEstimates.Cost d h (x j)) := by
  eventually M =>
  have := ‡indexWorld
  have := ‡book
  intro l gl i hi x hx
  have := Ix.finite hi
  have hall := Request.all gl (fun j : i.E => (hx j).request)
  refine hall.mono ?_
  transfer; exact fun _ _ h => h

theorem StdArity.smaller :
    ∀ᵂ M, ∀ {i k : Ix}, StdArity i →
      ∀ (π : ★(k.α → i.α)), ☆(Function.Injective π) → StdArity k := by
  eventually M =>
  intro i k hi π hπ
  apply hi.of_le
  transfer [hπ]; exact Fintype.card_le_of_injective _ hπ

theorem StdArity.params :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ r : Chart i, StdArity ☆(r.σ) := by
  eventually M =>
  intro i hi r
  apply hi.of_le
  transfer; exact Fintype.card_le_of_injective _ r.inj

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
