module

public import OAI.NumberTheory.Langlands.NormalLimit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Mechanism
public import OAI.NumberTheory.Langlands.WireSys.UL.SprayUL
import OAI.NumberTheory.Langlands.WireSys.UL.ULFull
import OAI.NumberTheory.Langlands.WireSys.FlagLift
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Map

/-! Joint airy flag from packed cut recovery. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open ArithmeticGeometry.Langlands

open scoped Ac
open Pulse Filter WireSys

variable {C : Ac} [Tensor C] {S R : WireSys C}
variable {J G : Type} [DecidableEq J] {X : C}
variable (l : Filter G) (r : G → S.Emb S)

variable [S.Complete] [R.Attained]

structure Inscribed (x : (J → G) → S.Flag X) : Prop where
  law : ∀ s, (x s).NormalLaw
  bound : ∃ c, ∀ s, dist (x s) 0 ≤ c
  dial : ∀ (t : ℝ), t ≠ 0 → Dial l r (fun s => (x s).ge t)

variable (ax : Option J → S.Emb R)

instance (m : Sampler r ax) : m.Y.Complete := m.Q.complete_of_inputs
instance [S.Independent] (m : Sampler r ax) : m.Y.Independent := m.Q.independent

def Forecast (js : List J) (x : (J → G) → S.Flag X) (a : R.Flag X) : Prop :=
  ∀ m : Samplers l r ax js,
    m.1.Q.Rep (fun i => x (m.1.s i)) (m.1.e.flag a) ∧ (m.1.e.flag a).NormalLaw

variable {l r ax} {js : List J} (nd : js.Nodup) (all : ∀ j, j ∈ js)
variable [Nonempty G] (m₀ : Samplers l r ax js)
include nd all m₀

theorem predict {x : (J → G) → S.Flag X} (hx : Inscribed l r x) :
    ∃ a, Forecast l r ax js x a := by
  choose y hy hly using fun m : Samplers l r ax js =>
    (m.1.Q.rankLimit X).exists_normal (fun i => hx.law (m.1.s i)) (by
      obtain ⟨c,hc⟩ := hx.bound
      exact ⟨c, fun i => hc _⟩)
  have joint (t : ℝ) (ht : t ≠ 0) : ∃ v, ∀ m, m.1.e v = (y m).ge t := by
    obtain ⟨v,hv⟩ := (hx.dial t ht).interpolate nd all m₀
    refine ⟨v,fun m => ?_⟩
    rw [hv m]
    exact le_antisymm ((hy m).hasScore.upper t)
      (((hly m).ge_eq_gt ht).le.trans ((hy m).hasScore.lower t))
  obtain ⟨a,ha⟩ := m₀.1.e.exists_flag_eq (y m₀) (fun t ht => by
    obtain ⟨v,hv⟩ := joint t ht; exact ⟨_,hv m₀⟩)
  refine ⟨a,fun m => ?_⟩
  have he : m.1.e.flag a = y m := by
    apply flag_ext_ne
    intro t ht
    obtain ⟨v,hv⟩ := joint t ht
    have hv₀ := hv m₀
    rw [← ha, Emb.ge_flag, Emb.app_inj] at hv₀
    rw [Emb.ge_flag, ← hv₀, hv]
  rw [he]
  exact ⟨hy m,hly m⟩

variable [S.Independent] [R.Independent] [Abel C] [Measured C] [TensorMeasured C]
variable {Γ : SG} (F : FoamSpray Γ C) {A : Γ}

theorem predict_foam {x : ∀ n, (J → G) → S.Flag (F.rep n A)}
    (hx : ∀ n, Inscribed l r (x n))
    (hs : ∀ s, F.Split S (A := A) (x 0 s))
    (hq : ∀ s, F.Square S (A := A) (fun n => x n s)) :
    ∃ a, Forecast l r ax js (x 0) a ∧ F.Foam R (A := A) a := by
  choose a ha using fun n => predict nd all m₀ (hx n)
  have g n := (ha n m₀).1
  have q := m₀.1.Q.foam_square F g (fun i => hq _)
  have s := m₀.1.Q.foam_split F (g 0) (fun i => hs _)
  refine ⟨_,ha 0,FoamSpray.foam_back m₀.1.e q ?_⟩
  exact ⟨⟨_, rfl, q⟩, (ha 0 m₀).2, s⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
