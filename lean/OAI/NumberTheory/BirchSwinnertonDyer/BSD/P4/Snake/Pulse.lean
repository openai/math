module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Harmony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Still

/-!
# Nominal theta compatibility

To verify `Theta.Plays` for a physical wire with the expected nominal fee,
it suffices to do so for strike and phase. The nominal charges clear by
regular nominal cuts. Works at the primitive slot itself, so it needs
no cut hypotheses or compatibilities.

Also cabinet placement inputs: lifted cuts, still words, fixed matrices.
For fixed pairing of `lace` (in another file), HEq.rfl suffices
as its pairing does not depend on a row.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Perf

variable (X : Perf C T v u) (o : Voice)

lemma cut_nominal (s e) :
    X.cut s e = (X.scale s).cut ((TMap.ofHom (level v s)).cut (T.scene.cut e)) :=
  rfl

lemma cuts_nominal (s F) :
    X.cuts s F = ((T.scene.cuts F).map (TMap.ofHom (level v s)).cut).map (X.scale s).cut := by
  rw [cuts_eq, List.map_map]; rfl

/-- Clears by a nominal-cut pin supported on all axes. -/
def CanLift (d : NT v (o.axes T)) : Prop :=
  ∃ q : Cut (NT v (o.axes T)), (X.W o).Pins Set.univ ((X.scale _).cut q) ∧ d ≤ q.val

namespace CanLift

variable {X o} {d d' : NT v (o.axes T)}

lemma add (a : X.CanLift o d) (b : X.CanLift o d') : X.CanLift o (d+d') := by
  obtain ⟨p,hp,dp⟩ := a; obtain ⟨q,hq,dq⟩ := b
  exact ⟨p+q, by rw [map_add]; exact hp.add hq, add_le_add dp dq⟩

lemma of_stake (a b) : X.CanLift o (stake a b) := by
  let c := b ⊔ 0
  let p : Cut (NT v (o.axes T)) := ⟨stake a c, map_nonneg _ le_sup_right⟩
  have h : (X.scale _).cut p = (X.W o).poleCut a (X.S.sc c) := by
    apply Subtype.ext
    rw [WX.coe_poleCut, sup_eq_left.mpr (map_nonneg X.S.sc le_sup_right)]
    exact X.scale_stake a c
  exact ⟨p, by rw [h]; exact .poleCut (Set.mem_univ a) _, (stake _).monotone' le_sup_left⟩

lemma neg_stake (a b) : X.CanLift o (-(stake a b)) := by
  rw [← map_neg]; exact of_stake ..

lemma price (l : Live (o.axes T) e) : X.CanLift o (X.song.price l) := of_stake ..
lemma fuel (l : Live (o.axes T) e) : X.CanLift o (X.song.fuel l) := of_stake ..

lemma neg_step (l : Live (o.axes T) e) : X.CanLift o (-X.song.step l) := by
  rw [Song.step,neg_sub,sub_eq_add_neg]; exact add (of_stake ..) (neg_stake ..)

lemma clears (l : Live (o.axes T) e) :
    X.CanLift o ((X.song.price l + X.song.fuel l) - X.song.step l) := by
  rw [sub_eq_add_neg]
  exact add (add (price _) (fuel _)) (neg_step _)

end CanLift

namespace Player
variable {X o} (D : X.Player o) {B : Bimod.{0} D.P}
variable {σ τ : State T (o.axes T)} {F : List (Edge ℝ)}

abbrev panel (σ F) := (X.scale (o.axes T)).functor ⋙ D.stave σ F

/-- Nominal fee improvement using a payment which clears by pins. -/
lemma plays_clear (fr : Forest F) {d d' : NT v (o.axes T)}
    {θ : Theta B (D.panel σ F)} {φ : Theta B (D.panel τ F)} {a}
    {f : Sat (D.stave σ F) (D.stave τ F) a}
    (h : Theta.Plays (X.scale _) θ φ d f) (c : X.CanLift o (d-d'))
    (le : a ≤ (X.scale _).lin d') :
    Theta.Plays (X.scale _) θ φ d' f := by
  obtain ⟨q,p,i⟩ := c
  exact h.clear_of le q (Theta.Plays.reg_of_scaled ((D.floor τ).reg X o fr p))
    (sub_le_iff_le_add'.mp i)

/-- Criterion at one edge. -/
lemma plays (r : Run e σ τ)
    {θ : Theta B (D.panel σ [e])} {φ : Theta B (D.panel τ [e])}
    (strike : Theta.Plays (X.scale _) θ φ (X.song.price r.live) (D.push (X.strike o r)))
    (phase : Theta.Plays (X.scale _) φ φ (X.song.fuel r.live) (D.phase τ r.live)) :
    Theta.Plays (X.scale _) θ φ (X.song.step r.live) (D.play r) := by
  obtain ⟨p,s,u⟩ := (D.credit τ r.live).exists_regular
  obtain ⟨q,k,h⟩ := CanLift.clears (X := X) r.live
  have lead : Theta.Plays (X.scale _) θ φ _ (D.lead r) := strike.comp phase
  exact Theta.Plays.of_refines_clear (D.play_refines r u) s lead (X.scale_step o _).ge
    q (Theta.Plays.reg_of_scaled ((D.floor τ).reg X o (by simp) k))
    (sub_le_iff_le_add'.mp h)

end Player
end Perf

namespace Song

variable (Y : Song C T v) (c : ℝ)

/-- Cabinet performance. -/
abbrev chamber : Perf C T v (mag v c) :=
  ⟨Y,.cab v c⟩

lemma still_word (σ : State T s) : Still ((Y.chamber c).word σ) :=
  ⟨fun _ => Y.word σ, fun i d => (Y.chamber c).word_eq σ (i,d)⟩

lemma fixedMat_rod (o : Voice) {σ τ : State T (o.axes T)} (r : Run e σ τ) :
    FixedMat ((Y.chamber c).rod o r) := by
  intro i d e p g
  rw [((Y.chamber c).stroke_rod o r).mat, ((Y.chamber c).stroke_rod o r).mat]

end Song
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
