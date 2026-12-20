module
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Return
public import OAI.NumberTheory.EllipticRank.Gate.Move.Pass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable {t : Theater} {r : Shard} (w : t.Motor r)
  {a : Shape (t.g r)} {f : t.Ω r → a.Label}

open Apex.Drum

abbrev earX (f : t.Ω r → a.Label) : t.Ω r → X (t.hopAct a) Unit Unit t.k :=
  fun u _ _ x => t.ear a x f u

/-- Translation including wrap. -/
abbrev loop (f : t.Ω r → a.Label) :=
  output (t.hopAct a) (earX f) w.sym

lemma loop_at (x) : (fun u => loop w f u () () x) =
    beam (t.air a x) (t.ear a (t.prevWire a x) f) (t.gas w x.1) := by
  rw [loop, output_paths]
  let : Unique (Paths (t.hopAct a) x) :=
    { default := ⟨(_, _),rfl,rfl⟩
      uniq := fun p => Subtype.ext (Prod.ext p.2.1 p.2.2) }
  rw [finsum_unique]
  rfl

lemma loop_high (s : Spirit (t.space r))
    (small : a.vol ≤ t.I.H^2) (tune : t.Tune a f)
    {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    τ.H G f ≤ (τ.enlarge {w.root}).H (G + tap w.sym) (loop w f) + a.vol/t.N := by
  have x : XTyped (earX f) := fun _ _ _ => tune _
  have e : τ.Live G (earX f) := l.map fun z (_ _ : Unit) => t.see a z
  refine (h.H_mono e (fun _ _ j => (t.see a).injective (congrFun (congrFun j ()) ()))).trans ?_
  have warm := t.warmHop a small
  have few : (Nat.card Unit : ℝ)*t.k ≤ t.hits := by
    rw [Nat.card_unique]
    gpay t [t.tall] unfold [Stage.hits]
  refine (liftH s warm.ready few w x h e n).trans (add_le_add le_rfl ?_)
  have i := warm.value (t.space r) Unit Unit
  rw [t.xCapHop] at i ⊢
  have j : (2*t.s^2 + 12*t.v)*a.vol ≤ a.vol/t.N := by
    gpay both t [a.vol_nonneg]
  linarith only [i,j]

lemma loop_fee (tune : t.Tune a f)
    {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (h : τ.Good G) (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.H G (loop w f) ≤ τ.H G (t.pass w a f) + a.vol/t.N := by
  have x : XTyped (earX f) := fun _ _ _ => tune _
  have e : τ.Live G (earX f) := l.map fun z (_ _ : Unit) => t.see a z
  have y : YTyped (A := t.hopAct a) w.sym := fuel_typed w
  have o := output_live x y e m
  let tail (u) (x : t.Wire a) := if x.1.2 = 0 then loop w f u () () x else 0
  have j : τ.Live G tail := o.map fun z (x : t.Wire a) =>
    if x.1.2 = 0 then z () () x else 0
  have cost : Cheap tail (a.vol/t.N) := by
    refine Cheap.mono (.pi fun z => ?_) (t.cap_row a 0)
    by_cases hz : z.1.2 = 0
    · simp only [tail,hz,ite_true]
      exact cheap_cap (output_typed x y () () z)
    · simp only [tail,hz,ite_false]
      exact ⟨fun τ _ _ _ => by rw [mul_zero]; exact .le (Test.exact_le.mpr fun _ _ _ => rfl)⟩
  have p := pass_live w tune l m
  refine (h.H_mono (p.pair j) ?_).trans ((h.H_pair p j).trans
    (add_le_add le_rfl (cost.H h j)))
  intro u v uv
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj uv
  funext _ _ z
  by_cases hz : z.1.2 = 0
  · simpa only [tail, hz, ite_true] using congrFun h₂ z
  · have eq : t.ear a z (t.pass w a f) u = t.ear a z (t.pass w a f) v :=
      congrArg (fun z' => t.see a z' z) h₁
    rwa [pass_ear,ite_eq_right hz,← loop_at] at eq

/-- Entropy transfer: activation and return on the loop; dropping
one row is cheap. -/
lemma pass_high (s : Spirit (t.space r))
    (small : a.vol ≤ t.I.H^2) (tune : t.Tune a f)
    {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    τ.H G f ≤ (τ.enlarge {w.root}).H (G + tap w.sym) (t.pass w a f) + 2*(a.vol/t.N) := by
  rw [two_mul,← add_assoc]
  exact (loop_high w s small tune h l n).trans
    (add_le_add (loop_fee w tune (w.add_good h n _) (l.enlarge_left _ _) (.le Test.snd_le)) le_rfl)
