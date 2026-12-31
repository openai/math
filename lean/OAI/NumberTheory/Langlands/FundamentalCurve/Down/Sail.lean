module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sounding
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shoal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Pitch
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish

/-! Pencil window transport for the flag condition. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var ED Pier
open scoped Ac

variable {M : ModeAlg} {w : Tree}
    {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {s : Studio M X}
    {G : Ac.{0}} [Abel G] [Measured G] {g : AF G C}
    [Division] {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A}

namespace Sail

variable {W : Width w.channel} {u : w.channel → GaussRat} {r : Mor (w.eval X) (w.eval X)}

/-- At the middle width of a square step, local presentation. -/
structure Ready (F : Cloth S A) (s : Studio M X)
    (W : Width w.channel) (u : w.channel → GaussRat)
    (r : Mor (w.eval X) (w.eval X))
    (i : Lens g (A (W + twice u)) (w.eval X)) : Prop where
  ill : S.Illustration (F.m _) s i
  mask (V) : (g.map (i₀ A V u)).IsIso
  slope : g.map (i₀ A W u) ≫ₐ i.i.hom ≫ₐ r = g.map (i₁ A W u) ≫ₐ i.i.hom

def side (W : Width w.channel) (u : w.channel → GaussRat) : Bool → Width w.channel
  | true => W + twice u + twice u
  | false => W

namespace Ready

variable {i : Lens g (A (W + twice u)) (w.eval X)} (h : Ready F s W u r i)
include h

theorem graph :
    (i.plus i).cut (pinc A W u).range = r.graph := by
  let z : Lens g (A W) (g (A W)) := ⟨.refl _⟩
  have ep : (g.map (i₀ A W u) ≫ₐ i.i.hom).Epic :=
    (h.mask _).epic.seq i.i.hom_epic
  rw [Lens.cut_range z _ h.ill.shell.exact,pinc,Lens.send_lift,
    ← bip.range_graph,← ep.range_seq (bip.lift (aid _) r),
    bip.seq_lift, Mor.seq_aid,Mor.seq_assoc,h.slope]
  simp [Lens.send,z]

theorem regular : s.reg w col r.graph :=
  (h.ill.shell.iff_range _ _).mpr ⟨_,h.graph⟩

theorem follow {K} (k : Invariant A K) (V) :
    (i₀ A V u).push (K V) = K (V + twice u) ∧
      (i₀ A V u).pull (K (V + twice u)) = K V := by
  have m := h.ill.shell.faithful.of_map_isIso (h.mask V)
  have a : (i₀ A V u).push (K V) = K (V + twice u) := by
    apply le_antisymm
    · exact Mor.sends_iff_push.mp (k.sec _)
    have c : m.iso.inv.push (K _) ≤ K V := Mor.sends_iff_push.mp (k.rev _ m)
    have b := (i₀ A V u).push_mono c
    rwa [← Mor.seq_push,show m.iso.inv ≫ₐ i₀ A V u = aid _ from m.iso.inv_hom,Mor.aid_push] at b
  refine ⟨a, ?_⟩
  rw [← a,Mor.pull_push,m.monic.ker,sup_bot_eq]

theorem transport {K} (k : Invariant A K) (b) {j : Ticket M w} {t : ℝ}
    (c : Crest (Set.Icc ⊥ ⊤) (F.val j (side W u b)) t (K _)) :
    ∃ P,
      Crest (bay s r b) (j.degree s col) t P ∧
      i.cut (K _) = reel b P := by
  cases b <;> dsimp [side] at c
  · have z := h.ill.crest col (c.sub ((F.sub W u).all j))
    rw [show i.col col = i.plus i from rfl,Lens.cut_bot,h.graph] at z
    refine ⟨_, z, ?_⟩
    rw [reel, ← Lens.send_fst i i, ← Lens.cut_push _ _ h.ill.shell.exact,
      ← Mor.seq_push,pinc,bip.lift_fst,(h.follow k _).1]
  have z := h.ill.crest col (c.qu ((F.qu (W+twice u) u).all j))
  rw [show i.col col = i.plus i from rfl,Lens.cut_top,
    ← (F.patch.short W u).exact.range,h.graph] at z
  refine ⟨_, z, ?_⟩
  rw [reel, ← Lens.send_inr i i, ← Lens.cut_pull _ _ h.ill.shell.exact,
    ← Mor.seq_pull,pquo,bip.inr_desc,(h.follow k _).2]

end Ready


variable {y : Yaw X} {i : Lens g (A 0) (w.eval X)}

private def shift {V V'} (e : V = V') (i : Lens g (A V') (w.eval X)) :
    Lens g (A V) (w.eval X) :=
  e.symm ▸ i

omit [Abel C] [Measured C] [LengthComplete C] [Abel G] [Measured G] in
private theorem shift_i {V V'} (e : V = V') (i : Lens g (A V') (w.eval X)) :
    (shift e i).i =
      (IsoA.ofEq (congrArg (fun w => g (A w)) e)).trans i.i := by
  subst V
  simp [shift]

def line (n : Channel w) : w.channel → GaussRat := fun j => n j

theorem start (ill : S.Illustration (F.m _) s i)
    (p : Pitch y (A.post g) i.i)
    {n : Channel w} (hn : n ≠ 0) (e : W + twice (line n) = 0) :
    ∃ j, Ready (g := g) F s W (line n) (y.y w n) j ∧
      ∀ K : ∀ V, Sb (A V), j.cut (K _) = i.cut (K _) := by
  refine ⟨shift e i, ⟨?_, fun V => p.mask n hn V, ?_⟩, ?_⟩
  · generalize W + twice (line n) = V at *
    subst V; exact ill
  · rw [shift_i]; exact p.slope n hn W e
  · generalize W + twice (line n) = V at *
    subst V; intro; rfl

end Sail
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
