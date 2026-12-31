module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tailor

/-!
# Tight outfits
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {K : LabelKit}
variable {p : Nat.Primes}

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
variable {o : Loom K} {c : Crown U o.proto} {σ : Script K} {E : Finset Nat.Primes}

variable {B : Base} [HaveSun] [Full B.R]
variable {d : Console U B} {T : PlaceTower} {sch : Story.Schedule}

namespace Console
omit [B.R.Full] in
lemma Live.tie {x y z : Stock U} {p : Nat.Primes} (h : d.Live T p)
    {α : Gleam p x} {β : Gleam p y} {γ : Gleam p z}
    {a b f} (ha : d.Recorded α a) (hb : d.Recorded β b) (hf : d.Recorded γ f)
    {g : GA (x ⋄₉ y) z}
    (hw : ∀ᶠ j in sky U p, ∃ g', Stack.Shows j.n g g' ∧
      j.wire g' (j.couple (α j) (β j)) = γ j) :
    (B.prime p).system.act ((d.rig.mulIso _ _).trans (d.rig.iso g))
      ((B.prime p).system.mul a b) = f := by
  rw [LMS.act_trans]
  exact h.eq (h.wire (h.couple ha hb) hw) hf (.of_forall fun _ => rfl)

lemma Broadcasting.tie [VerticalSystem] {x y z : Stock U}
    (h : d.Broadcasting E T sch)
    {α : Grant x} {β : Grant y} {γ : Grant z}
    {a b f} (ha : d.Projected E α a) (hb : d.Projected E β b) (hf : d.Projected E γ f)
    {g : GA (x ⋄₉ y) z}
    (hw : ∀ p ∈ E, ∀ t : ℝ, 0 ≤ t → ∀ᶠ j in sky U p,
      ∃ g', Stack.Shows j.n g g' ∧
      j.wire g' (j.couple (α.glimpse p t j) (β.glimpse p t j)) = γ.glimpse p t j) :
    B.R.generic.act ((d.rig.mulIso _ _).trans (d.rig.iso g))
      (B.R.generic.mul a b) = f := by
  obtain ⟨p,hp⟩ := h.nonempty
  apply (h.reflect p).reflect (d.rig.neutral _)
  intro t ht
  rw [← LMS.act_dilate, LMS.Solar.map_act, ← LMS.mul_dilate, LMS.Solar.map_mul]
  exact (h.live hp).tie (ha hp t ht) (hb hp t ht) (hf hp t ht) (hw p hp t ht)

variable (d E o c)

lemma stitch {X Y Z : Lab o.proto.kit} (g : Gate (X.prod Y) Z) :
    ((d.mount E o c).proto.mulIso X Y).trans ((d.mount E o c).proto.iso g) =
      (d.rig.mulIso _ _).trans (d.rig.iso (lace o c g)) := by
  erw [mount_mul,mount_gate, lace, SGFun.iso_seq]
  apply Row.Iso.ext; exact Mor.seq_assoc ..

lemma mount_join (s : Slice) (A) :
    o.grid.join (d.mount E o c).proto.toSGFun s A =
      (d.rig.mulIso _ _).trans (d.rig.iso (tie o c s A)) :=
  d.stitch o c E _

lemma mount_mix (t) (A X : Lab K) :
    ((d.mount E o c).regs t).mulIso A X =
      (d.rig.mulIso _ _).trans (d.rig.iso (mix o c t A X)) :=
  d.stitch o c E _

lemma mount_turn (t) {A X : Lab K} (g : Gate A X) :
    ((d.mount E o c).regs t).iso g = d.rig.iso (turn o c t g) := rfl

end Console

namespace Tailor.PaidUp
variable [VerticalSystem] {a : Tailor o c σ}
variable (g : a.PaidUp E sch) (b : d.Broadcasting E T sch)
include g b

lemma tight : (a.tape d E).Tight E where
  sample hp i s := by
    unfold Stage.Combines Grid.Combines
    rw [Console.mount_join]
    have r := g.sampled b hp i
    exact (b.live hp).tie (r _) (r _) (r _) (g.crop_sample hp i s)
  shot i s := by
    unfold Stage.Combines Grid.Combines
    rw [Console.mount_join]
    have r := g.filmed b i
    exact b.tie (r _) (r _) (r _) (fun _ hp h hn => g.crop_shot hp i h hn s)

lemma fired : (a.tape d E).Fired E where
  smooth t _ hp i := (g.sampled b hp i t).good
  sampleGaussian t _ hp e i := by
    rw [dist_comm]
    exact (b.channel hp e).snow ((b.channel hp e).base _)
      ((g.sampled b hp i t).seen e)
      ((b.channel hp e).sky (g.afford hp i t).snow)
  shotGaussian t i := by rw [dist_comm]; exact (b.speed_snow (g.filmed b i t) (g.sailed i t)).2
  sampleCoh hp i := Eventually.of_forall ((g.tight b).sample hp i)
  shotCoh i := Eventually.of_forall ((g.tight b).shot i)
  height t i r hr := b.cost (g.filmed b i t) (g.sailed i t) (g.paid i t r hr) (g.listed i t)

end Tailor.PaidUp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
