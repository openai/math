module
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import Mathlib.Data.Nat.Pairing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-- Budget for descriptions of internal data (Briefs). -/
structure Budget where
  /-- Auxiliary parameter shared among many descriptions. -/
  seed : ℕˢ
  /-- Description length scale. -/
  q : Scale

namespace Budget

def Small (b : Budget) (n : ℕˢ) : Prop := b.q.Mod (hlog (n+1 : ℝˢ))

/-- Standard function of idx, an early-fixed parameter and short description. -/
def Has (b : Budget) {α : Type u} (x : Hy α) : Prop :=
  ∃ n : ℕˢ, b.Small n ∧ ∃ f : ℕ → ℕ → ℕ → α, x = ★[i:=idx, s:=b.seed](f i s n)

end Budget

/-- Brief internal datum (including brief description of its type).
Use tactic `brief` (import Brief/Tactic), annotating particular closure
operations if needed. -/
def Brief (b : Budget) {X : Obj.{u}} (x : X) : Prop := b.Has (ibox x)

instance : LE Budget := ⟨fun b c => b.q ≤ c.q ∧ Brief c b.seed⟩

variable {b c : Budget}
variable {α : Type u} {β : Type v} {γ : Type w}
variable {X : Obj.{u}}

namespace Budget

theorem le_def : b ≤ c ↔ b.q ≤ c.q ∧ Brief c b.seed := .rfl

theorem small_lt {n k : ℕˢ} (hk : b.q.Mod (hlog k)) (h : n < k) : b.Small n := by
  unfold Small
  have L : 0 ≤ hlog (n+1 : ℝˢ) ∧ hlog (n+1 : ℝˢ) ≤ hlog k := by
    standardize with h
    exact ⟨Real.log_nonneg (by simp),Real.log_le_log (by positivity) (by exact_mod_cast h)⟩
  trop

theorem small_zero (b : Budget) : b.Small 0 := by
  unfold Small
  have : hlog ((0:ℕˢ)+1 : ℝˢ) = 0 := by standardize; simp
  rw [this]
  exact Scale.mod_zero _

theorem Small.pair {m n : ℕˢ} (hm : b.Small m) (hn : b.Small n) :
    b.Small ★(m.pair n) := by
  apply small_lt (k:=★((max m n + 1)^2)) _ (by standardize; exact Nat.pair_lt_max_add_one_sq ..)
  have ltMax : b.Small ★(max m n) := by
    rcases show (★(max m n) : ℕˢ) = m ∨ (★(max m n) : ℕˢ) = n by
      standardize
      omega with h | h <;> rwa [h]
  convert (show b.q.Mod 2 by trop).mul ltMax using 1
  standardize
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow,Nat.cast_ofNat]

theorem has_seed (b : Budget) : b.Has b.seed :=
  ⟨0, small_zero _, fun _ s _ => s, by standardize; rfl⟩

theorem Has.map (f : α → β) {x : Hy α} (hx : b.Has x) : b.Has ★(f x) := by
  obtain ⟨n,hn,d,rfl⟩ := hx
  exact ⟨n,hn,fun i s t => f (d i s t),by standardize; rfl⟩

theorem Has.map₂ (f : α → β → γ) {x : Hy α} {y : Hy β}
    (hx : b.Has x) (hy : b.Has y) : b.Has ★(f x y) := by
  obtain ⟨m,hm,d,rfl⟩ := hx
  obtain ⟨n,hn,e,rfl⟩ := hy
  exact ⟨_,hm.pair hn,fun i s t => f (d i s t.unpair.1) (e i s t.unpair.2),
    by standardize; simp⟩

open GermKit in
theorem Has.brief {x : Hy α} (h : b.Has x) : Brief b x := by
  unfold Brief
  convert h.map (D.mk α) using 1
  standardize; rfl

end Budget

namespace Brief
open Budget GermKit

theorem has {x : Hy α} (h : Brief b x) : b.Has x := by
  classical
  obtain ⟨z⟩ : Transfer.Use (Nonempty α) := by clear h; revert x; standardize; intro x; exact ⟨x⟩
  let f (a : D) : α := if h : a.type = α then cast h a.val else z
  unfold Brief at h
  convert h.map f using 1
  standardize; simp [f]

theorem type {x : X} (h : Brief b x) : Brief b X := by
  unfold Brief at h
  apply Has.brief
  convert h.map D.type using 1
  standardize; rfl

theorem standard (b : Budget) (x : α) : Brief b (std x) :=
  Has.brief ⟨0,small_zero _,fun _ _ _ => x,by standardize; rfl⟩

theorem of_small {n : ℕˢ} (h : b.Small n) : Brief b n :=
  Has.brief ⟨n,h,fun _ _ t => t,by standardize; rfl⟩

theorem idx (b : Budget) : Brief b idx :=
  Has.brief ⟨0,small_zero _,fun i _ _ => i,by standardize; rfl⟩

end Brief
namespace Budget

theorem brief_seed (b : Budget) : Brief b b.seed := b.has_seed.brief

theorem Has.mono {x : Hy α} (h : b ≤ c) (hx : b.Has x) : c.Has x := by
  obtain ⟨f,g⟩ := le_def.mp h
  obtain ⟨n,hn,d,rfl⟩ := hx
  obtain ⟨m,hm,e,E⟩ := g.has
  have hn' : c.Small n := Scale.Mod.mono hn f
  exact ⟨_,hm.pair hn',fun i s t => d i (e i s t.unpair.1) t.unpair.2,
    by standardize with E; simp [E]⟩

end Budget

theorem Brief.mono {x : X} (h : b ≤ c) (hx : Brief b x) : Brief c x :=
  Budget.Has.mono h hx

instance : Preorder Budget where
  le_refl b := ⟨le_rfl,b.brief_seed⟩
  le_trans _ _ _ f g := ⟨f.1.trans g.1,f.2.mono g⟩

theorem Budget.q_le (h : b ≤ c) : b.q ≤ c.q := (le_def.mp h).1

/-- A Brief arrow with brief types on both ends. -/
structure BriefArrow (b : Budget) {A : Obj.{u}} {B : Obj.{v}} (f : A ⟶ᵢ B) : Prop where
  dom : Brief b A
  cod : Brief b B
  plain : Brief b f

theorem BriefArrow.mono {A : Obj.{u}} {B : Obj.{v}} {f : A ⟶ᵢ B}
    (a : BriefArrow b f) (h : b ≤ c) : BriefArrow c f :=
  ⟨a.dom.mono h,a.cod.mono h,a.plain.mono h⟩
