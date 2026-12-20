module

public import OAI.NumberTheory.EllipticRank.LEX.Mirror
public import OAI.NumberTheory.EllipticRank.LEX.Multi

/-! The explicit script. -/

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

open Config

namespace Chart
variable (c : E.Chart)

lemma manifest_add (u) (X Y) :
    c.manifestAt u (X+Y) = c.manifestAt u X + c.manifestAt u Y := by simp [manifestAt]

lemma manifest_tap {A : Type} (u) (f : E.Ω → A) (a) :
    c.manifestAt u (tap f a) =
      send (E.D * a + -(E.D * u)) (f ∘ c.emb) := by simp [manifestAt,tap]

lemma manifest_from {A : Type} (u) (f : E.Ω → A) (X : Exact A) :
    c.manifestAt u (X.pull f) =
      pull (f ∘ c.emb) (shift (-(E.D * u)) (manifest E.S E.K (X.dil E.D))) := by
  rw [manifestAt,Test.pull_dil,Test.pull_pull,Test.pull_shift,manifest_pull,manifest_shift]

variable {n : ℕ} {u : Clock → ℝ} {X : Clock → Exact E.Ω}

lemma push (a : Linear n u) (h : Script n X) (s t) :
    Push (c.manifestAt (u s) (X s)) (c.manifestAt (u t) (X t))
      (c.manifestAt (u (s+t)) (X (s+t))) := by
  induction h with
  | zero => simpa [manifestAt] using (@Push.zero E.S E.K c.ctx.Ω inferInstance)
  | add _ _ l r =>
    simpa only [manifest_add] using l.add r
  | tap f d =>
    dsimp
    rw [manifest_tap,manifest_tap,manifest_tap,d.add_eq,a.add_eq,mul_add,mul_add,
      neg_add, add_add_add_comm]
    apply Push.core

lemma scaled (a : Linear n u) (h : Script n X) {r : ℝ} (hr : 0 ≤ r) (s) :
    c.manifestAt (u (r • s)) (X (r • s)) =
      scale r (c.manifestAt (u s) (X s)) := by
  induction h with
  | zero => simp [manifestAt]
  | add _ _ l d => simp only [manifest_add,l,d,map_add]
  | tap f d =>
    dsimp
    rw [manifest_tap,manifest_tap,d.smul_eq,a.smul_eq,scale_send hr]
    ring_nf

end Chart

namespace Trace
variable {α : Type}

def back (τ : E.Trace) (s) := -(E.D * τ.origin s)
lemma back_lin (τ : E.Trace) : Linear τ.n τ.back :=
  (τ.origin_lin.mul_left E.D).neg

/-- Script of a final cashout. The cue is in physical coordinates,
already aligned to the raw chart centered at zero. -/
def block (τ : E.Trace) (c : E.Chart) (X : Exact E.Ω) (f : E.Ω → α) :
    Reel.Multi E.C c.ctx.Ω α where
  n := τ.n
  cue s := ⟨c.manifestAt (τ.origin s) (τ.prolog c s + ((X + tap f).stamp 0)),
    τ.offset c s * E.Z⟩
  depth := τ.back
  out := f ∘ c.emb

/-- A mounting of this script, using input reel mirror c d. -/
structure Mount (τ : E.Trace) (c d : E.Chart) (X : Exact E.Ω) (f : E.Ω → α) : Prop where
  frame : τ.Good X
  live : τ.Live X f
  onto : Function.Surjective f
  holds : τ.Holds c
  within : c.Within τ.roots
  scoped_ : Scoped c X
  uses : Uses c f
  sub : c ⊆ d

variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {f : E.Ω → α}

lemma Good.mount (g : τ.Good X) (l : τ.Live X f) (o : Function.Surjective f) :
    ∀ᶠ d in E.charts, ∃ c, τ.Mount c d X f := by
  obtain ⟨c,h,⟨_,w⟩,p,u⟩ :=
    ((g.supported.canvas (Set.Subset.refl _)).and
      (eventually_canvas.and (g.based.canvas.and (l.on g.based).canvas))).exists
  exact h.sound.charts.mono fun _ sub => ⟨c,g,l,o,h,w,p,u,sub⟩

lemma cue_script (τ : E.Trace) (c : E.Chart) (X : Exact E.Ω) :
    Script τ.n (fun s => τ.prolog c s + X.stamp 0) := by
  simpa using (τ.prolog_lin c).add (Script.fixed X Linear.zero)

namespace Mount
variable (h : τ.Mount c d X f)
include h

lemma echo : (c.mirror d).Echo c.reel := Chart.echo h.sub

lemma good : τ.Good (X + tap f) := h.frame.add h.live
lemma small : Scoped c ((X + tap f).stamp 0) :=
  Scoped.stamp_iff.mpr (h.scoped_.add (Scoped.exact_iff.mpr h.uses))

lemma price_limit (v : E.Mode) (Y : Exact E.Ω) {r} (t : Scoped c Y)
    (l : τ.Limit v (widen Y) r) :
    Tendsto (fun s =>
      (c.mirror d).price (flavor v)
        (c.manifestAt (τ.origin s) (τ.prolog c s + Y)) - τ.offset c s * E.Z)
      τ.far (𝓝 ((r - τ.credit v) * E.Z + (c.mirror d).price (flavor v) 0)) := by
  have a := (h.holds.limit_iff (Scoped.widen_iff.mpr t)).mp l
  refine (((a.sub_const _).mul_const _).add_const _).congr fun s => ?_
  rw [bill_eq, ← map_add,c.up,
      ← h.echo.up _ (show (c.manifestAt _ _).Good from good_manifest _ _ _),Reel.up,add_sub_cancel_right,
      sub_mul,div_mul_cancel₀ _ E.Z_pos.ne']
  ring

lemma baseline (v : E.Mode) :
    Tendsto (fun s => (c.mirror d).price (flavor v) ((τ.block c X f).cue s).cfg -
        ((τ.block c X f).cue s).q) τ.far
      (𝓝 ((c.mirror d).price (flavor v) 0 - τ.credit v * E.Z)) := by
  have j := h.price_limit _ _ h.small (h.good.base v)
  rw [zero_sub,neg_mul,add_comm (-_), ← sub_eq_add_neg] at j
  exact j

lemma book : (τ.block c X f).Booked (c.mirror d) where
  stock := h.echo.left.toStock
  cue := by
    intro s t e
    ext1
    · dsimp [block]
      rw [τ.origin_lin.cyl e,(τ.prolog_lin c).cyl e]
    · dsimp [block]; rw [(τ.offset_lin c).cyl e]
  depth := τ.back_lin.cyl
  good _ := good_manifest _ _ _
  depth_pos {s} hs := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos E.D_pos.le
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (hs _))))
  depth_add := τ.back_lin.add_eq
  depth_smul := τ.back_lin.smul_eq
  adv s t := ⟨c.push τ.origin_lin (cue_script τ c (X + tap f)) _ _,
    ((τ.offset_lin c).mul E.Z).add_eq ..⟩
  hom hr s := Shot.ext (c.scaled τ.origin_lin (cue_script τ c (X + tap f)) hr s)
    (((τ.offset_lin c).mul E.Z).smul_eq ..)
  onto := by
    intro x
    obtain ⟨y,rfl⟩ := h.onto x
    exact ⟨_,h.uses.emb y⟩
  held s := by
    dsimp [block]
    rw [c.manifest_add,Test.add_stamp,c.manifest_add]
    apply Holds.add_left
    apply Holds.add_left
    change (c.manifestAt _ (tap f)).Holds _ _
    rw [c.manifest_tap,mul_zero,zero_add]
    exact holds_record
  capture a := by
    have b := h.baseline none
    simp only [flavor,h.echo.left.roll.cold_zero,credit_none,zero_mul,sub_self] at b
    exact (b.comp (τ.far_sub a)).mono_left (fast.horizon_le _)

end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
