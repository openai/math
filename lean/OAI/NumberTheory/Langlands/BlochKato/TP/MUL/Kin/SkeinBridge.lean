module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Skein
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Promote
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
A promoted operator intertwines Skein signals when its raw form does.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Studio.Fabric Scale

variable {Λ : Type} [Ring Λ] {C : ℕ → Type}

lemma onset {V : Type} [AddCommGroup V] [Module Λ V] {ball : Ball Λ V}
    {Y : Type} [AddCommGroup Y] [Module Λ Y] (W : Window ball Y)
    {σ : Zrows C →+ V} (s : Skein ball σ)
    (v : ball.b topCut) (e : σ 1 = v) : s.spin W 1 = W.π v := by
  have p := s.rep W (Round.self Den.one)
  have u := s.uniform 1 1
  rw [mul_one, map_one, Module.End.one_apply, e] at u
  rw [u] at p
  exact p.unique (W.rep_one v) Den.one

variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {F : Fabric Λ T} {a : Dust F} {L : Set T} {t r : T}

lemma melody {g : a.Good L} {σ : Zrows C →+ (F.slot L t)}
    (s : Skein (g.toOK.ball L t) σ)
    {d} {z : Zrows C} {wt} (round : Round d z wt)
    (w : a.X.Waive L r)
    {f : F.Op F L r} {b : a.X.Op a.X L 0}
    (p : Dust.Promotes g g d f (b.pay w.nonneg))
    (raw : ∀ v, (f.map le_rfl).f (σ v) =
      (F.up L (le_add_of_nonneg_right w.nonneg)).f (σ (z*v)))
    (x : Aqp C) :
    (b.diag t).f (s.spin (g.win t) x) = s.spin (g.win t) (wt*x) := by
  have m : t ≤ t+r := le_add_of_nonneg_right w.nonneg
  apply (w.bij_of m le_rfl).1
  have rx := Round.floor_round x
  have sx := s.rep (g.win t) rx
  have sy := s.rep (g.win t) (round.mul rx)
  have den := round.den.mul rx.den
  have u := p.rep le_rfl rx.den sx
  rw [Op.pay_map, raw] at u
  rw [Op.diag, b.post_apply]
  exact u.unique (g.win_up den sy m) den

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
