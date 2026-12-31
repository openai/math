module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Pavilion
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Crew.RaiseLace
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Forge

/-!
# Raising maps

Off p, on any cap at the owner towards a different place, raising is
bijective (backward map has fee invisible there). At p, it is an
inclusion, actually lace with slot.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio CMP Local ENV BKF
open Function Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

section Pair
variable {R : Type} [Ring R] {F G : Fabric R (Paint K)} {L : Set (Paint K)}
    {r s : Paint K} {p : ℕ} [Fact p.Prime]

private lemma diagCap {a b c} {f : F.Op G L r} {g : G.Op F L s}
    (m : (g.comp f).Matches (Op.id _ _)) (S)
    (i : a+r ≤ b) (j : b+s ≤ c) (k : a ≤ c)
    (h : Bijective (F.capUp S L k).f) :
    Bijective ((g.capMap S j).f ∘ (f.capMap S i).f) := by
  change Bijective ((g.capMap S j).comp (f.capMap S i)).f
  rw [←Op.capMap_comp, m.capMap_eq _ _ ((add_zero _).le.trans k), Op.capMap_id]
  exact h

private lemma off_timer (g : F.Covered) {x : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (u : Tuner) (hu : u.v ≠ (tuner p).v)
    {a b} (k : a ≤ b) (eq : a = b - timer p (tack K x) t) :
    Bijective (F.capUp [u.trig K x] L k).f := by
  change a = b - (tuner p).trig K x t at eq
  rw [tuner_drip] at eq
  refine off_place g u k ?_ ?_ eq
  · exact Finsupp.single_nonneg.mpr <| mul_nonneg ht (tuner p).pos.le
  · simp [Ne.symm hu]


private lemma matches_cut {f : F.Op G ∅ r} {g : G.Op F ∅ s}
    (m : (g.comp f).Matches (Op.id _ _)) :
    ((g.cut (Set.empty_subset L)).comp (f.cut (Set.empty_subset L))).Matches (Op.id _ _) := by
  have h := m.cut (Set.empty_subset L)
  rw [Op.cut_comp] at h
  simpa only [Op.cut,Op.restrict_id] using h

private lemma off_bij {x : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (f : F.Op G ∅ 0) (g : G.Op F ∅ s)
    (m : (g.comp f).Matches (Op.id _ _))
    (m' : (f.comp g).Matches (Op.id _ _))
    (e : s = timer p (tack K x) t)
    (cf : F.Covered) (cg : G.Covered)
    (u : Tuner) (hu : u.v ≠ (tuner p).v) (a) :
    Bijective ((f.cut (Set.empty_subset L)).capDiag [u.trig K x] a).f := by
  subst s
  have hs : 0 ≤ timer p (tack K x) t := map_nonneg _ ht
  exact ⟨(diagCap (matches_cut (L := L) m) _ (add_zero a).le le_rfl
      (le_add_of_nonneg_right hs)
      (off_timer cf ht u hu _ (add_sub_cancel_right ..).symm)).injective.of_comp,
    (diagCap (matches_cut (L := L) m') _ (sub_add_cancel a _).le (add_zero a).le
      (sub_le_self _ hs)
      (off_timer cg ht u hu _ rfl)).surjective.of_comp⟩

end Pair



namespace Beam
variable {R : Type} [Ring R] {N M O : Node K R} {d e f}

def Button (a : Beam N d M e) (u : Tuner) (x m : ℕ) : Prop :=
  DC.Lace (a.slot.f m) ((a.cap u x).f m) ((N.eval d u x).f m) ((M.eval e u x).f m)

variable {a : Beam N d M e} {b : Beam M e O f} {u x m}
lemma Button.comp (hb : b.Button u x m) (ha : a.Button u x m) :
    (b.comp a).Button u x m :=
  DC.Lace.comp ha hb

lemma Button.lift (h : a.Button u x m) (γ) :
    (M.load e u x).f m γ ∈ LinearMap.range ((a.tail u x).f m) →
      γ ∈ LinearMap.range (a.Γ.f m) :=
  (DC.Lace.range_cycles h γ).mpr

end Beam

lemma Bench.restore_jump {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (Q : Bench A p I) (x d) :
    Q.restore x d = Q.jump x Q.b.a Q.b.C ∅ d := by
  let a := Q.tier.raise x Q.b.a Q.b.C Q.b.C Q.b.C
  have e : a.cut (Set.empty_subset ∅) = a := by
    ext m : 1
    change (a.op m).cut (Set.empty_subset ∅) = _
    rw [Op.cut, Op.restrict_refl]
  exact congrArg (fun c => Beam.op c (add_zero _).le) e.symm

namespace Festival.Hyp

open scoped NNReal
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I} (h : F.Hyp)
  {b : Board} (D : ℝ≥0)
  {r r' : ℝ}

local notation "Q" => F.bench b D

include h

lemma off_jump (k : r ≤ r') (x L d) (u : Tuner) (hu : u.v ≠ (tuner p).v) (m) :
    Bijective ((((Q).jump x r r' L d).tail u x).f m) := by
  have s : (Shader.ofKit F.kit).Step r b.C r' b.C := ⟨fun _ => k,fun _ => le_rfl⟩

  have c := h.seated.toCrew
  have q := off_bij (L := L)
    (add_nonneg (F.coat.cost_nonneg c.pos.le _ _ m)
      (F.coat.cost_nonneg c.pos.le _ _ m))
    _ _ (c.back_raise_matches x s m) (c.raise_back_matches x s m)
    (F.coat.backDue_eq ..)
    ((h.patched x r b.C).loom m).covered
    ((h.patched x r' b.C).loom m).covered
    u hu (-drip K x d)
  exact cycles_bij q _

variable {D}

lemma keyhole {x L T} (k : r ≤ r')
    (a : ((Q).socket x r L).Handle p T) (a' : ((Q).socket x r' L).Handle p T)
    (d m) :
    ((Q).jump x r r' L d).Button (tuner p) x m := by
  have s : (Shader.ofKit F.kit).Step r b.C r' b.C := ⟨fun _ => k,fun _ => le_rfl⟩
  exact h.seated.toCrew.raise_lace x s m
    (a.rad m (tuner p) x) (a'.rad m (tuner p) x) (-drip K x d)

lemma air (g : (F.bench b D).Cool (F.pass b)) : Bench.ClearAway g := by
  intro v hv
  have hu : v.u.v ≠ (tuner p).v := fun e => hv (Mode.ext_v e)
  exact {
    restore x m := by
      rw [(Q).restore_jump]
      exact h.off_jump (b := b) D g.ready.a_lt_C.le x _ _ v.u hu m
    entry e d m := h.off_jump (b := b) D g.ready.c_lt_B.le e.x _ d v.u hu m
    tip e d m := h.off_jump (b := b) D g.ready.c_lt_B.le e.x _ d v.u hu m
  }


lemma east_button (g : (F.bench b D).Cool (F.pass b)) (e d m) :
    ((Q).east e d).Button (tuner p) e.x m := by
  have f := g.toRig.held
  exact (h.keyhole g.ready.c_lt_B.le (f.xx e) (f.y e) d m).comp
    (h.keyhole g.ready.a_lt_C.le (f.mx e) (f.xx e) d m)

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
