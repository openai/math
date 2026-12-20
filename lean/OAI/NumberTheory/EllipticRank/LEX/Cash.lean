module

public import OAI.NumberTheory.EllipticRank.LEX.Pairing
public import OAI.NumberTheory.EllipticRank.LEX.Entropy
public import OAI.NumberTheory.EllipticRank.LEX.Deploy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

/-- Final cashout. -/
theorem Good.mint (g : τ.Good X) (l : τ.Live X f) (o : Function.Surjective f) :
    ∀ᶠ d in E.charts, ∃ y, τ.Coin X f y ∧ d.Colors f y :=
  (g.mount l o).mono fun _ ⟨_,h⟩ => ⟨_,h.coin,h.colors⟩

lemma Live.wrap (l : τ.Live X f) : τ.Live X (Env.wrap f) :=
  l.of fun _ _ h => Subtype.ext h

lemma Good.mint_range (g : τ.Good X) (l : τ.Live X f) :
    ∀ᶠ d in E.charts, ∃ y, τ.Coin X (wrap f) y ∧ d.Colors (wrap f) y :=
  g.mint l.wrap (wrap_onto _)

lemma Good.H_wrap (g : τ.Good X) (l : τ.Live X f) :
    τ.H X (wrap f) = τ.H X f :=
  le_antisymm (g.H_mono l (fun _ _ e => Subtype.ext e))
    (g.H_mono l.wrap (fun _ _ e => congrArg Subtype.val e))

namespace Coin

variable {x : Station E.C α} (h : τ.Coin X f x)
include h

lemma H_le {F : Type} (k : α → F) :
    x.reel.H k * (E.D / E.Z) ≤ τ.H X (k ∘ f) := by
  rw [← tariff_tap x.ready.toStock]
  exact h.bound (.exact 1 k)

lemma Q_le (T : Exact α) :
    (E.single x).Q none 0 (T.dil E.D) / E.Z ≤ τ.p (X.stamp 0 + T.pull f) :=
  (div_le_div_of_nonneg_right (Kit.Q_single_cold _ _).le E.Z_pos.le).trans (h.bound _)

lemma H_roster {z : Ctx E.flow} (r : E.Roster z) (l : Disjoint τ.roots r.roots)
    {F : Type} (k : α × z.Ω → F) :
    (x.reel.prod (Kit.rig z 0)).H k * (E.D / E.Z) ≤
      (τ.enlarge r.roots).H (X + tap r.vec) (fun w => k (f w, r.vec w)) := by
  rw [← tariff_tap (x.ready.prod (Kit.rig_ready z)).toStock]
  rw [H,Test.add_stamp]
  exact h.joint z r l (.exact 1 k)

lemma H_ctx {z : Ctx E.flow} (r : E.Roster z) (l : Disjoint τ.roots r.roots)
    {F : Type} (k : α × z.Ω → F) :
    ((E.single x).prod z).ent k * (E.D / E.Z) ≤
      (τ.enlarge r.roots).H (X + tap r.vec) (fun w => k (f w, r.vec w)) := by
  have i := (Kit.prod_zero_iso (E.single x) z).trans
    ((Kit.single_iso (E.kit.box x)).prod (.refl _))
  have t := i.H (x.ready.prod (Kit.rig_ready z)).roll k
  rw [Kit.ent_eq]
  exact le_trans (mul_eq_mul_right_iff.mpr (.inl t)).le (h.H_roster r l k)

lemma H_seat {β : Type} {y : Station E.C β} (s : E.Seat y)
    (m : s.root ∉ τ.roots) {F : Type} (k : α × β → F) :
    (x.reel.prod y.reel).H k * (E.D / E.Z) ≤
      (τ.enlarge {s.root}).H (X + tap s.sym) (fun w => k (f w, s.sym w)) := by
  have i := (Reel.Iso.refl x.reel).prod (Kit.single_iso (E.kit.box y))
  rw [← i.H (x.ready.prod y.ready).roll k,← s.roots_roster]
  exact h.H_roster s.roster (by simpa [s.roots_roster]) k

end Coin
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
