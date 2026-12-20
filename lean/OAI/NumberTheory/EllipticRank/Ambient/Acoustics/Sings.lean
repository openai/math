module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Product
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Copy
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.HouseQuiet
public import OAI.NumberTheory.RankCircuits.Rectangle.Tin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory DeskTheory.Proof ANG Real

namespace Scenery
variable (z : Scenery) {r : Shard}

abbrev StageDoor := Flow.Ctx z.theater.P.flow

/-- Angular typing at each seat (whole rod at once). -/
def Timbre (c : z.StageDoor) (f : c.Ω → z.Song r) :=
  ∀ v, Hue z.chart (rigSt c) (z.aperture v) (fun a => f a v)

/-- Crate of raw log bound w. -/
def Range (w : ℝ) (x : z.Song r) :=
  ∀ v i, |(z.encode (x v) i : ℝ)| ≤ exp w

variable {z} {c d : z.StageDoor} {f g : c.Ω → z.Song r} {x y : ℝ} {s t : z.Song r}

lemma Range.mono (h : z.Range x s) (le : x ≤ y) : z.Range y s :=
  fun v i => (h v i).trans (exp_le_exp.mpr le)

lemma Range.neg (h : z.Range x s) : z.Range x (-s) := by
  intro v i; simpa using h v i

lemma Range.add_same (h : z.Range x s) (k : z.Range x t) : z.Range (x+1) (s+t) := by
  intro v i
  rw [Pi.add_apply,map_add,Pi.add_apply,Int.cast_add,exp_add]
  apply (abs_add_le ..).trans
  exact (add_le_add (h v i) (k v i)).trans (by nlinarith [exp_pos x,add_one_le_exp 1])

lemma Range.add (h : z.Range x s) (k : z.Range y t) :
    z.Range (max x y + 1) (s+t) :=
  (h.mono (le_max_left ..)).add_same (k.mono (le_max_right ..))

lemma Range.zero (h : z.Range x s) (hx : x < 0) : s = 0 := by
  funext v
  apply z.encode.injective
  rw [Pi.zero_apply,map_zero]
  funext i
  have u := (h v i).trans_lt (exp_lt_one_iff.mpr hx)
  norm_cast at u
  rw [abs_lt] at u
  rw [Pi.zero_apply]; omega

lemma Timbre.add (h : z.Timbre c f) (k : z.Timbre c g) : z.Timbre c (f+g) :=
  fun v => (h v).add (k v)

lemma Timbre.neg (h : z.Timbre c f) : z.Timbre c (-f) :=
  fun v => (h v).by_eq fun _ _ => congrArg Neg.neg

lemma Timbre.left (h : z.Timbre c f) : z.Timbre (c.prod d) (f ∘ Prod.fst) :=
  fun v => (hue_prod ..).mpr ((hue_fst _ _ _ (fun a => f a v)).mpr (h v))

lemma Timbre.right (h : z.Timbre c f) : z.Timbre (d.prod c) (f ∘ Prod.snd) :=
  fun v => (hue_prod ..).mpr ((hue_snd _ _ _ (fun a => f a v)).mpr (h v))

lemma timbre_of {i} {f : z.theater.P.flow.Sym (c.desk i) → z.Song r}
    (h : ∀ v, Hue z.chart (Kit.item c i) (z.aperture v) (fun a => f a v)) :
    z.Timbre c (f ∘ c.sym i) :=
  fun v => (hue_sym _ _ _ (fun a => f a v)).mpr (h v)

variable [Laws z.theater.P]

lemma Timbre.cap (h : z.Timbre c f) (hx : 0 ≤ x) (l : ∀ a, z.Range x (f a)) :
    c.ent f / z.stage.E r ≤ (x+2) / z.n := by
  refine seating c f _ (fun v => ?_)
  rw [Kit.ent_eq,par,mul_assoc z.rods,mul_div_cancel₀ _ (show (z.n : ℝ) ≠ 0 from z.stage.n_pos.ne')]
  refine (h v).capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
  rw [← z.rows]
  apply Tin.log_card_le hx (z.encode.injective.comp Subtype.val_injective)
  rintro ⟨_,a,rfl⟩ i
  exact l a v i

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
