module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Paper
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Diamond
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Eigen

/-!
# The weak polynomial-rank cone
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac
namespace Paper
open Blot

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}

/-- Weak rank axioms; cut by old maps only. -/
structure Tint (r : Rank C) (q : ∀ {X Y : C}, Hom X Y → ℝ) : Prop where
  zero (X Y : C) : q (0 : Hom X Y) = 0
  add {X Y : C} (f g : Hom X Y) : q (f + g) ≤ q f + q g
  cut {X Y Z W : C} (a : Mor X Y) (f : Hom Y Z) (b : Mor Z W)
      (e : seq (old a) (seq f (old b)) = 0) :
    q (seq (old a) f) + q (seq f (old b)) ≤ q f
  scale {X Y : C} (c : Deg) (f : Hom X Y) : q (shift c f) = (c : ℝ) * q f
  left {X Y Z W : C} (a : Mor X Y) (f : Hom Z W) :
    q (ten (old a) f) = q f * cost r a

namespace Tint

variable {r : Rank C} {q : ∀ {X Y : C}, Hom X Y → ℝ} (t : Tint r q)
include t

lemma pre (a : Mor X Y) (f : Hom Y Z) : q (seq (old a) f) ≤ q f := by
  simpa [t.zero] using t.cut a f (0 : Mor Z Z) (by simp)

lemma post (f : Hom X Y) (b : Mor Y Z) : q (seq f (old b)) ≤ q f := by
  simpa [t.zero] using t.cut (0 : Mor X X) f b (by simp)

lemma nn (f : Hom X Y) : 0 ≤ q f := by
  simpa [t.zero] using t.pre (0 : Mor X X) f

lemma pre_iso (a : IsoA X Y) (f : Hom Y Z) : q (seq (old a.hom) f) = q f := by
  refine (t.pre ..).antisymm ?_
  simpa [← assoc] using t.pre a.inv (seq (old a.hom) f)

lemma post_iso (f : Hom X Y) (b : IsoA Y Z) : q (seq f (old b.hom)) = q f := by
  refine (t.post ..).antisymm ?_
  simpa [assoc] using t.post (seq f (old b.hom)) b.inv

lemma iso {f : Hom X Y} {g : Hom Z W} (a : IsoA X Z) (b : IsoA Y W)
    (h : seq f (old b.hom) = seq (old a.hom) g) : q f = q g := by
  rw [← t.post_iso f b, h, t.pre_iso]

lemma block_val (f : Hom X Y) (g : Hom Z W) : q (block f g) = q f + q g := by
  apply le_antisymm
  · exact (t.add ..).trans (add_le_add ((t.post ..).trans (t.pre ..))
      ((t.post ..).trans (t.pre ..)))
  · refine le_trans ?_ (t.cut bip.inl _ bip.snd (by ext; simp))
    apply add_le_add
    · simpa only [show seq (seq (old bip.inl) (block f g)) (old bip.fst) = f by ext; simp]
        using t.post (seq (old bip.inl) (block f g)) bip.fst
    · simpa only [show seq (old bip.inr) (seq (block f g) (old bip.snd)) = g by ext; simp]
        using t.pre bip.inr (seq (block f g) (old bip.snd))

lemma rotate (f : Hom X Y) (g : Hom Z W) :
    q (ten f g) = q (ten g f) := t.iso _ _ (braid f g)

lemma triple (f : Hom X Y) (g : Hom Z W) {U V} (h : Hom U V) :
    q (ten (ten f g) h) = q (ten f (ten g h)) :=
  t.iso _ _ (reassociate f g h)

lemma seed_left (f : Hom X Y) : q (ten (seed C) f) = q f :=
  t.iso _ _ (Paper.left f)

lemma old_eq (n : q (seed C) = 1) (a : Mor X Y) :
    q (old a) = cost r a := by
  rw [← t.iso _ _ (right (old a)), t.left, n, one_mul]

lemma move {U V} (g : Hom U V) : Tint r (fun f => q (ten f g)) where
  zero X Y := by simp [t.zero]
  add f k := by rw [add_ten]; exact t.add ..
  scale c f := by rw [shift_ten, t.scale]
  left a f := by rw [t.triple, t.left]
  cut a f b e := by
    have z := t.cut (a ▷ₐ U) (ten f g) (b ▷ₐ V)
    rw [←old_ten_old, ←old_ten_old, ←interchange, ←interchange, ←interchange,
      e, zero_ten, id_seq, seq_id] at z
    exact z rfl

lemma swap (f : Hom X Y) (g : Hom Z W) {U V} (h : Hom U V) :
    q (ten (ten f g) h) = q (ten (ten f h) g) := by
  rw [t.rotate, ←t.triple]
  exact (t.move g).rotate h f

lemma expand (f : Hom X Y) (L : Hom X Y → Hom Z W)
    (add : ∀ f g, L (f + g) = L f + L g) :
    q (L f) ≤ f.sum (fun c x => q (L (shift c (old x)))) := by
  let F := AddMonoidHom.mk' L add
  have e : L f = f.sum (fun c x => L (shift c (old x))) := by
    change F f = f.sum (fun c x => F (shift c (old x)))
    simp only [shift_old, Finsupp.sum, ←map_sum]
    rw [← Finsupp.sum, Finsupp.sum_single]
  rw [e]
  unfold Finsupp.sum
  generalize f.support = s
  induction s using Finset.induction_on with
  | empty => simp [t.zero]
  | @insert c s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (t.add ..).trans (add_le_add le_rfl ih)

lemma bound (f : Hom X Y) (n : q (seed C) = 1) :
    q f ≤ Blot.gauge (cost r) f := by
  simpa [t.scale, t.old_eq n, Blot.gauge] using t.expand f (fun g => g) (fun _ _ => rfl)

lemma plus {q' : ∀ {X Y : C}, Hom X Y → ℝ} (t' : Tint r q') :
    Tint r (fun f => q f + q' f) where
  zero X Y := by rw [t.zero, t'.zero, add_zero]
  add f g := by
    exact (add_le_add (t.add f g) (t'.add f g)).trans_eq (add_add_add_comm ..)
  scale c f := by rw [t.scale, t'.scale, mul_add]
  left a f := by rw [t.left, t'.left, add_mul]
  cut a f b e := by
    rw [add_add_add_comm]
    exact add_le_add (t.cut a f b e) (t'.cut a f b e)

lemma stretch (s : ℝ) (hs : 0 ≤ s) : Tint r (fun f => s * q f) where
  zero X Y := by rw [t.zero, mul_zero]
  add f g := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left (t.add ..) hs
  scale c f := by rw [t.scale, mul_left_comm]
  left a f := by rw [t.left, mul_assoc]
  cut a f b e := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left (t.cut a f b e) hs

end Tint

structure Full (r : Rank C) (q : ∀ {X Y : C}, Hom X Y → ℝ)
    : Prop extends Tint r q where
  unit : q (seed C) = 1
  mul {X Y Z W : C} (f : Hom X Y) (g : Hom Z W) :
    q (ten f g) = q f * q g

private lemma gblock (r : Rank C) (f : Hom X Y) (g : Hom Z W) :
    Blot.gauge (cost r) (block f g) = Blot.gauge (cost r) f + Blot.gauge (cost r) g :=
  gauge_add (cost_zero ..) (cost_zero ..) (cost_zero ..) (fun _ => by
    rw [block_apply, (diamond r).block])

private lemma gvalid (r : Rank C) : Tint r (fun f => Blot.gauge (cost r) f) where
  zero _ _ := Blot.gauge_zero _
  add f g := by
    rw [← gblock]
    refine gauge_le (cost_zero ..) (cost_zero ..) ?_
    intro c
    rw [block_apply, (diamond r).block]
    exact (diamond r).add ..
  cut a f b e := by
    rw [← gblock]
    refine gauge_le (cost_zero ..) (cost_zero ..) ?_
    intro c
    rw [block_apply, (diamond r).block, old_seq, seq_old]
    have z := DFunLike.congr_fun e c
    simp at z
    simpa [z, cost_zero] using (diamond r).frobenius a (f c) b
  scale c f := Blot.gauge_shift _ _ _
  left a f := by
    refine Blot.gauge_mul (cost_zero ..) (cost_zero ..) ?_
    intro c
    rw [old_ten, cost_tensor, mul_comm]

private structure Arrow (C : Ac.{0}) where
  src : C
  dst : C
  hom : Hom src dst

private def box (f : Hom X Y) : Arrow C := ⟨X, Y, f⟩

private def cone (r : Rank C) :=
  {q : Arrow C → ℝ | Tint r (fun f => q (box f))}

private lemma closed (r : Rank C) : IsClosed (cone r) := by
  apply isClosed_of_closure_subset
  intro q hq
  have pass {S : Set (Arrow C → ℝ)} (cl : IsClosed S)
      (h : ∀ p : Arrow C → ℝ, Tint r (fun f => p (box f)) → p ∈ S) : q ∈ S :=
    closure_minimal (fun p hp => h p hp) cl hq
  constructor
  · intro X Y
    exact pass (isClosed_eq (continuous_apply _) continuous_const) (fun _ t => t.zero X Y)
  · intro X Y f g
    exact pass (isClosed_le (continuous_apply _) ((continuous_apply _).add (continuous_apply _)))
      (fun _ t => t.add f g)
  · intro X Y Z W a f b e
    exact pass (isClosed_le ((continuous_apply _).add (continuous_apply _)) (continuous_apply _))
      (fun _ t => t.cut a f b e)
  · intro X Y c f
    exact pass (isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _)))
      (fun _ t => t.scale c f)
  · intro X Y Z W a f
    exact pass (isClosed_eq (continuous_apply _) ((continuous_apply _).mul continuous_const))
      (fun _ t => t.left a f)

private lemma compact (r : Rank C) :
    IsCompact {q ∈ cone r | q (box (seed C)) = 1} := by
  have cp : IsCompact (Set.Icc (0 : Arrow C → ℝ) (fun a => Blot.gauge (cost r) a.hom)) :=
    isCompact_Icc
  refine cp.of_isClosed_subset
    ((closed r).inter (isClosed_eq (continuous_apply _) continuous_const)) ?_
  rintro q ⟨(t : Tint _ _), h⟩
  exact ⟨fun a => t.nn a.hom, fun a => t.bound a.hom h⟩

theorem find_full (r : Rank C) :
    ∃ q : ∀ {X Y : C}, Hom X Y → ℝ, Full r q := by
  have ne : {q ∈ cone r | q (box (seed C)) = 1}.Nonempty :=
    ⟨fun a => Blot.gauge (cost r) a.hom, gvalid r,
      (gauge_old (cost_zero ..) _).trans (cost_unit r)⟩
  obtain ⟨q, (t : Tint r _), n, h⟩ := commonEigen _ (cone r)
    (fun tx ty => Tint.plus tx ty)
    (fun tx => Tint.stretch tx)
    (fun tx => Tint.nn tx (seed C)) ne (compact r)
    (fun (b : Arrow C) a => box (ten a.hom b.hom))
    (fun b x tx => Tint.move tx b.hom)
    (fun b c x tx a => Tint.swap tx a.hom c.hom b.hom)
  refine ⟨_, t, n, fun f g => ?_⟩
  refine (h (box g) (box f)).trans ?_
  rw [mul_comm]
  exact congrArg (q (box f) * ·) (t.seed_left g)

end Paper

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
