module

public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.NumberTheory.Langlands.Poles
public import OAI.NumberTheory.Langlands.EN.Screen
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.EN.Socket.View
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.BeamAc
import OAI.NumberTheory.Langlands.ScreenBasic

/-!
# Horizontal operators act by rays

Main passage from emitter categories to passive readings.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Socket

open Langlands

open Langlands.Arrows.Scene.Windows
variable {K : LabelKit} {G : Geo K} (S : Socket G) [Env] [Control G] [Split G]
variable {A : ALab K} (w : S.plan.Wire A)

@[expose] public section

/-- Positive poles are range rays; negative poles are kernel rays
translated by minus the width. -/
def poles : SplitRay (Mor (S.box w) (S.box w)) (State G A.lab) where
  pt
    | .pos, f, t => (S.view t w ((S.W.eval t).map f).range).state
    | .neg, f, t => warm (S.view t w ((S.W.eval t).map f).ker).state (-t)
  weight f := rk ((S.W.eval 1).map f).range

lemma poles_pos (f t) :
    (S.poles w).pt .pos f t = (S.view t w ((S.W.eval t).map f).range).state :=
  rfl

lemma poles_neg (f t) :
    (S.poles w).pt .neg f t = warm (S.view t w ((S.W.eval t).map f).ker).state (-t) :=
  rfl

lemma poles_weight (f) :
    (S.poles w).weight f = rk ((S.W.eval 1).map f).range :=
  rfl

end

def rail : SplitRay.Rail S.W.D (Mor (S.box w) (S.box w)) (Em G A) where
  obj t := S.W.eval t (S.box w)
  act t := ((S.W.eval t).endHom (S.box w)).toNonUnitalRingHom
  see t := S.view t w

lemma slants (P : ∀ t, Sb (S.W.eval t (S.box w)))
    (h : S.W.Coherent (X := w.row) P) : SplitRay.Slants fun t => S.view t w (P t) := by
  intro t u ht htu
  constructor
  · have q := (S.cross_iff_view w).mp (h (Step.rise htu))
    rwa [shift_zero] at q
  · have q := (S.cross_iff_view w).mp (h (Step.fall htu))
    rwa [max_eq_right ht, max_eq_right (ht.trans htu)] at q

lemma rail_sound : (S.rail w).Sound where
  seen_bot _ := S.view_bot ..
  seen_top {t} ht := show S.view t w ⊤ = _ by
    rw [S.view_top, max_eq_right ht, Em.shift_origin]
  seen_inf _ := S.view_inf _ w
  seen_sup _ := S.view_sup _ w
  seen_rank {t} _ x := by
    rw [Em.rk_zero, zero_add]
    exact S.rk_view t w x
  slants_im f := S.slants w (fun t => ((S.W.eval t).map f).range) fun _ _ _ s => by
    simpa only [Mor.push_top] using Cross.push s f (Cross.top S.W s _)
  slants_ker f := S.slants w (fun t => ((S.W.eval t).map f).ker) fun _ _ _ s => by
    simpa only [Mor.pull_bot] using Cross.pull s f (Cross.bot S.W s _)

lemma rail_ray :
    (S.rail w).ray.map Em.state = S.poles w := by
  unfold SplitRay.map poles
  congr 1
  funext a f t
  cases a <;> rfl

public section

lemma poles_valid : (S.poles w).Valid := by
  rw [← S.rail_ray w]
  exact (S.rail_sound w).valid.map Em.state (by intros; rfl) (by intros; rfl)

lemma poles_rank {f} (hf : VReg f) {t} (ht : 0 ≤ t) :
    rk ((S.W.eval t).map f).range = t * (S.poles w).weight f :=
  (S.rail_sound w).rank hf ht

lemma poles_capped (a f t) : Capped A ((S.poles w).pt a f t) := by
  rw [← S.rail_ray w]
  exact Em.capped _

variable {X : BTProb} {s : Screen G A.lab X}

lemma poles_tight (h : s.Guard A) (a f t) : s.Tight ((S.poles w).pt a f t) :=
  h.tight (S.poles_capped w ..)

lemma poles_view (h : s.Guard A) : ((S.poles w).map s.view).Valid :=
  (S.poles_valid w).map _
    (fun _ _ _ _ _ => S.poles_tight w h ..)
    (fun _ _ _ _ _ _ _ _ _ _ => (S.poles_tight w h ..).dist_eq (S.poles_tight w h ..))

variable {f : Mor (S.box w) (S.box w)}

lemma neg_eq_warm_pos (hf : IsIdempotentElem f) (t) :
    (S.poles w).pt .neg f t = warm ((S.poles w).pt .pos (1 - f) t) (-t) := by
  have : ((S.W.eval t).map f).Idem := hf.map ((S.W.eval t).endHom _)
  rw [poles_neg, poles_pos, AF.map_sub, AF.map_one, Mor.one_def, this.range_compl]

/-- A minimal-length criterion from a low cap at the approximate label. -/
lemma dist_pos_of_low (e : ALab.Approx S.plan.N A A) (he : S.boxDual w w e = f)
    (hf : VReg f) {t} (ht : 0 ≤ t)
    {x : State G A.lab} (h : Low A (.id _) x 0) (k : Low A e.toMap x t) :
    dist x ((S.poles w).pt .pos f t) ^ 2 + t ^ 2 * (S.poles w).weight f ≤ dist x 0 ^ 2 := by
  let y := S.view t w ((S.W.eval t).map f).range
  have hy : Em.c G A 0 ≤ y := by rw [Em.c_zero]; exact S.view_nonneg ..
  have hk : Emits A x y.state := by
    dsimp only [y]
    rw [← he, ← Mor.push_top, S.view_push, S.view_top, max_eq_right ht]
    exact (Em.emit_pull_iff ..).mpr ⟨h, k⟩
  have hs := EmErrorTheorem.saturation y hy x hk
  have hn : dist y (0 : Em G A) ^ 2 = t ^ 2 * (S.poles w).weight f :=
    ((S.poles_valid w).slice ht).norm .pos hf
  rw [anchor_zero, Em.c_zero, hn] at hs
  exact hs

lemma pos_of_low (e : ALab.Approx S.plan.N A A) (he : S.boxDual w w e = f)
    (hf : VReg f) {t} (ht : 0 ≤ t)
    {x : State G A.lab} (h : Low A (.id _) x 0) (k : Low A e.toMap x t)
    (hx : dist x 0 ^ 2 ≤ t ^ 2 * (S.poles w).weight f) :
    (S.poles w).pt .pos f t = x := by
  have hs := S.dist_pos_of_low w e he hf ht h k
  rw [eq_comm, ← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith only [hs, hx]) (sq_nonneg _)

lemma weight_compl (hf : IsIdempotentElem f) :
    (S.poles w).weight (1 - f) + (S.poles w).weight f = rate G A.lab := by
  have : ((S.W.eval 1).map f).Idem := hf.map ((S.W.eval 1).endHom _)
  rw [poles_weight, poles_weight, AF.map_sub, AF.map_one, Mor.one_def, this.range_compl]
  calc _ = len S.W.D _ := (len S.W.D).ker_add_rk _
       _ = _ := by rw [S.len_box, max_eq_right zero_le_one, one_mul]

/-- Rate-free criterion: complementary horizontal labels. -/
lemma pair_of_low (hf : IsIdempotentElem f) {t} (ht : 0 ≤ t)
    {e e' : ALab.Approx S.plan.N A A}
    (he : S.boxDual w w e = f) (he' : S.boxDual w w e' = 1 - f)
    {x x' : State G A.lab} (h : Low A (.id _) x 0) (k : Low A e.toMap x t)
    (h' : Low A (.id _) x' 0) (k' : Low A e'.toMap x' t)
    (hx : dist x 0 ^ 2 + dist x' 0 ^ 2 ≤ t ^ 2 * rate G A.lab) :
    (S.poles w).pt .pos f t = x ∧ (S.poles w).pt .pos (1 - f) t = x' := by
  rw [← S.weight_compl w hf, mul_add] at hx
  constructor
  · apply S.pos_of_low w e he hf.vreg ht h k
    have hl := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (S.dist_pos_of_low w e' he' hf.one_sub.vreg ht h' k')
    linarith only [hl, hx]
  · apply S.pos_of_low w e' he' hf.one_sub.vreg ht h' k'
    have hl := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (S.dist_pos_of_low w e he hf.vreg ht h k)
    linarith only [hl, hx]

open scoped Langlands.Ac
open Langlands.ALab

variable {B : ALab K} (v : S.plan.Wire B)
variable (e : ApproxGate S.plan.N A B)

lemma boxDual_fwd_symm :
    S.boxDual w v e.fwd ≫ₐ S.boxDual v w e.symm.fwd = aid _ := by
  rw [← S.boxDual_comp, ← S.boxDual_id]
  exact congrArg _ (Approx.ext fun x => e.gate.apply_symm_apply x)

lemma boxDual_fwd_isIso : (S.boxDual w v e.fwd).IsIso :=
  ⟨_, S.boxDual_fwd_symm w v e, S.boxDual_fwd_symm v w e.symm⟩

lemma push_poles {g : Mor (S.box v) (S.box v)}
    (h : S.boxDual w v e.fwd ≫ₐ f = g ≫ₐ S.boxDual w v e.fwd)
    (a t) : push e.gate ((S.poles w).pt a f t) = (S.poles v).pt a g t := by
  let E := S.W.eval t
  let i := E.map (S.boxDual w v e.fwd)
  have hi : i.IsIso := E.map_isIso (S.boxDual_fwd_isIso w v e)
  have k : i ≫ₐ E.map f = E.map g ≫ₐ i := by
    dsimp only [i]; rw [← E.map_seq, ← E.map_seq, h]
  cases a with
  | pos =>
    have r : i.pull (E.map f).range = (E.map g).range := by
      apply hi.monic.push_injective
      rw [hi.epic.push_pull, ← Mor.range_seq, ← k,
        Mor.range_seq, hi.epic.range, Mor.push_top]
    rw [poles_pos, poles_pos, ← r, S.view_pull_gate t w v e, Em.state_act]
  | neg =>
    have r : i.pull (E.map f).ker = (E.map g).ker := by
      rw [← Mor.ker_seq, k, Mor.ker_seq, hi.monic.ker, Mor.pull_bot]
    rw [poles_neg, poles_neg, push_warm, ← r, S.view_pull_gate t w v e, Em.state_act]

end
end OAI.NumberTheory.Langlands.EN.Socket
