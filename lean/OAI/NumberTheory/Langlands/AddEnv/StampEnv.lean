module

public import OAI.NumberTheory.Langlands.AddEnv.Stamp
public import OAI.NumberTheory.Langlands.ProtoAdd.Env
import OAI.NumberTheory.Langlands.Sq.SqLength

/-! # Passing structures to segments -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

open ProtoAdd

section
variable {G : Ac.{0}} [Abel G] [Measured G] {P : ProtoAdd G}

open Filter Topology

omit [Measured G] in
private lemma thresh {X : G} (s : P.env.Sym X) (U : Sb X) (r : ℝ) :
    P.env.d s U < r ↔ P.d s.sym (s.q.pull U) < ↑(r + (P.d s.sym s.q.lo).toReal) := by
  rw [← not_le, ← (P.cancellable _ s.lo).add_le_add_iff_right,
    EReal.coe_add, EReal.coe_toReal (P.d_ne_top _ _) s.lo, not_le, ← Seg.d_add]
  rfl

lemma Regular.env (r : Regular P) : Regular P.env where
  bdd s := by
    obtain ⟨c,h⟩ := r.bdd s.sym
    use c - (P.d s.sym s.q.lo).toReal
    intro U
    rw [P.env_d, EReal.coe_sub, EReal.coe_toReal (P.d_ne_top _ _) s.lo]
    exact add_le_add (h _) le_rfl
  usc s U a h := by
    simp only [thresh] at h ⊢
    have c : Continuous s.q.pull := (LipschitzWith.of_dist_le_mul (K := 1)
      fun U V => by rw [s.q.dist_pull]; simp).continuous
    exact c.continuousAt.eventually (r.usc _ _ _ h)

namespace Stamp

variable {I : Type} {n : I → ℝ} {X Y : G}
variable (S : Stamp n P) (x : P.env.Sym X) (y : P.env.Sym Y)

@[implicit_reducible]
def seg (a : I →₀ ℝ) : P.env.Sym X where
  X := x.X
  sym := S.t x.sym a
  q := x.q
  lo := by rw [S.d, EReal.add_ne_bot_iff]; exact ⟨x.lo,EReal.coe_ne_bot _⟩
  hi := by rw [S.d, EReal.add_ne_bot_iff]; exact ⟨x.hi,EReal.coe_ne_bot _⟩

lemma seg_d (a : I →₀ ℝ) (U : Sb X) :
    P.env.d (S.seg x a) U = P.env.d x U + (weight n a * rk U : ℝ) := by
  rw [← (P.cancellable _ (S.seg x a).lo).inj_left]
  change Seg.d _ _ + _ = Seg.d _ _ + _ + P.d (S.t _ a) x.q.lo
  rw [Seg.d_add]
  change P.d (S.t _ a) (x.q.pull U) = _
  rw [S.d, S.d, x.q.rk_pull, mul_add, EReal.coe_add, add_add_add_comm (Seg.d ..),
    Seg.d_add]

lemma seg_sort (a b : I →₀ ℝ) (U : Sb (bip X Y)) :
    P.env.d (P.env.plus x (S.seg y a)) U + P.env.d (P.env.plus x (S.seg y b)) U =
      P.env.d (P.env.plus x (S.seg y (a ⊓ b))) U +
      P.env.d (P.env.plus x (S.seg y (a ⊔ b))) U := by
  let z (c) := P.env.plus x (S.seg y c)
  let f (c V) := P.d (P.plus x.sym (S.t y.sym c)) V
  let q := x.q.prod y.q
  have cfg (c) : AddLECancellable (f c q.lo) := P.cancellable _ (z c).lo
  have eq (c d) : P.env.d (z c) U + P.env.d (z d) U + (f c q.lo + f d q.lo) =
      f c (q.pull U) + f d (q.pull U) := by
    rw [add_add_add_comm]
    exact congrArg₂ _ ((z c).d_add _) ((z d).d_add _)
  have lo : f a q.lo + f b q.lo = f (a ⊓ b) q.lo + f (a ⊔ b) q.lo := S.sort ..
  rw [← ((cfg a).add (cfg b)).inj_left, eq, lo, eq]
  exact S.sort ..

@[implicit_reducible]
def env : Stamp n P.env where
  t := S.seg
  zero s := by cases s; simp [seg, S.zero]
  add s a b := by simp [seg, S.add]
  plus s t a := by
    change S.seg (Seg.plus s t) _ = Seg.plus _ _
    simp [seg, Seg.plus, S.plus]
  d := S.seg_d
  grows s a b h := P.env_intg (S.seg s a) (S.seg s b) (S.grows _ h) s.q.square_aid
  sort := S.seg_sort

lemma env_whole (s : P.Sym X) (a : I →₀ ℝ) :
    S.env.t (P.whole s) a = P.whole (S.t s a) := rfl

end Stamp
end

variable {I : Type} {n : I → ℝ} {R : AR n}

/-- Pass a blueprint to segments. -/
@[implicit_reducible]
def Plan.env {S : R.Stationary} {P : ProtoAdd R.G} {A : Stamp n P}
    (L : Plan S A) : Plan S A.env where
  core X := P.whole (L.core X)
  draw v X a b z := P.whole (L.draw v z)
  arrow f := (P.intg_whole ..).mpr (L.arrow _)
  d_core X U := (P.d_whole ..).trans (L.d_core ..)
  draw_bot v X a b := by rw [A.env_whole, L.draw_bot]
  draw_top v X a b h := by rw [A.env_whole, L.draw_top v X h]
  move v t X a b z := by rw [A.env_whole, L.move]
  push v X Y f a b z w := by rw [P.intg_whole, L.push]
  change v X a b c d h k z w := by rw [P.intg_whole, L.change v h k]
  d_draw v X a b z U := by rw [P.d_whole, L.d_draw]
  vary v X Y a b y U := by
    let V := ((Sq.refl (R.gen X)).prod y.q).pull U
    have d (x : P.Sym (R.gen X)) :
        P.env.d (P.env.plus (P.whole x) y) U + P.d y.sym y.q.lo =
        P.d (P.plus x y.sym) V := by
      have e := (Seg.whole x).plus_d_add y U
      rw [show (Seg.whole x).q.lo = ⊥ from Sq.refl_lo _, P.d_bot, zero_add] at e
      exact e
    obtain ⟨w,h⟩ := L.vary v a b y.sym V
    refine ⟨w,fun z => ?_⟩
    rw [← (P.cancellable _ y.lo).inj_left, d, h z, add_right_comm (P.env.d ..), d]

end OAI.NumberTheory.Langlands.AddEnv
