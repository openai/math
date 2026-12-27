module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit


/-!
## Stabilization by increasing precision

For maps on echoed objects fixed by advancing one tick, descent follows by
completion on a faster subsequence. We work in rank and use ordinary
geometric tail estimates (no completeness of the full rank metric assumed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter BSD.Bound
open scoped ENNReal

namespace BSD.Log

variable {I : Type}

namespace Budget

variable (b : Budget I)

lemma radius_mono (i : I) : Monotone (fun j => b.radius (i,j)) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (scale_pos _).le

lemma radius_succ (i : I) (j : ℕ) :
    b.radius (i,j+1) = b.radius (i,j) + scale (b.T i) := by simp [radius, mul_add]

lemma error_advance (a : I → ℕ → ℕ) (ha : ∀ i j, j ≤ a i j) :
    b.error.pull (fun t => (t.1, a t.1 t.2)) ≤ b.error := by
  refine ErrorRate.pull_le fun f hf => ?_
  obtain ⟨δ,C,hδ,hC,h⟩ := (b.error_small_iff f).mp hf
  refine (b.error_small_iff _).mpr ⟨δ,C,hδ,hC,?_⟩
  rintro ⟨i,j⟩ hr
  have hle := b.radius_mono i (ha i j)
  refine (h (i,a i j) (hr.trans hle)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hδ.le)

lemma error_tick : b.error.pull tick ≤ b.error :=
  b.error_advance _ (fun _ j => j.le_succ)

/-- Speed up to use the completion assumption at full rate. -/
lemma error_faster {f : I × ℕ → ℝ≥0∞} (hf : b.error.Small f) :
    ∃ a : I → ℕ → ℕ, (∀ i, Monotone (a i)) ∧ (∀ i j, j ≤ a i j) ∧
    (b.bump.comp (fun t => (t.1, a t.1 t.2))).Le b.bump ∧
    ∀ i j, f (i,a i j) ≤ ENNReal.ofReal (Real.exp (-b.radius (i,j))) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := (b.error_small_iff f).mp hf
  let K := max 1 δ⁻¹
  have hK : 1 ≤ K := le_max_left ..
  have hK' : 0 ≤ K := zero_le_one.trans hK
  let a (i : I) (j : ℕ) := ⌈C * (1+|b.v i|) + K*j⌉₊
  have hC₁ (i) : 0 ≤ C * (1+|b.v i|) := by positivity
  have ha (i) (j : ℕ) : C * (1+|b.v i|) + K*j ≤ (a i j : ℝ) := Nat.le_ceil _
  have hKj (i) (j : ℕ) : K*j ≤ (a i j : ℝ) :=
    (le_add_of_nonneg_left (hC₁ i)).trans (ha i j)
  refine ⟨a, fun i j k hj => Nat.ceil_mono (by gcongr), fun i j =>
    Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) hK).trans (hKj i j)),
    bump_le b.le_bump ?_, fun i j => ?_⟩
  · refine ((((Poly.const _ C).mul ((Poly.const _ 1).add b.le_bump.rel.abs)).add
      ((Poly.const _ K).mul b.bump_bound.poly)).add (Poly.const _ 1)).of_le' ?_
    rintro ⟨i,j⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.ceil_lt_add_one (add_nonneg (hC₁ i) (by positivity))).le
  · apply (h (i,a i j) _).trans
    · apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
      simp only [radius]
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (scale_pos _).le
      rw [← inv_mul_le_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg _)).trans (hKj i j)
    · simp only [u,radius]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (mul_nonneg hK' (Nat.cast_nonneg j))).trans (ha i j))
        (scale_pos _).le

/-- Uniform geometric tail estimate. We index distance with the later value on
the left. -/
lemma error_tail (d : I → ℕ → ℕ → ℝ)
    (hd : ∀ i j, d i j j = 0)
    (htri : ∀ i x y z, d i x z ≤ d i x y + d i y z)
    (h : b.error.Small (fun t => ENNReal.ofReal (d t.1 (t.2+1) t.2))) :
    ∃ f, b.error.Small f ∧ ∀ i j k, j ≤ k → ENNReal.ofReal (d i k j) ≤ f (i,j) := by
  obtain ⟨δ,C,hδ,hC,hh⟩ := (b.error_small_iff _).mp h
  let q := Real.exp (-δ)
  have hq : 0 < 1 - q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  let M := 1 / (1 - q)
  have hM : 0 < M := div_pos one_pos hq
  have he : M * q + 1 = M := by
    linarith [show M * (1 - q) = 1 from div_mul_cancel₀ _ hq.ne']
  let w (t : I × ℕ) := Real.exp (-δ * b.radius t)
  have h₀ (t) : 0 ≤ w t := Real.exp_nonneg _
  have hw (i j) : w (i,j+1) ≤ q * w (i,j) := by
    unfold q w
    rw [← Real.exp_add, radius_succ, mul_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (one_le_scale (b.T i)) hδ.le]

  have bound (i j k) (hj : j ≤ k) : C * b.u i ≤ b.radius (i,j) → d i k j ≤ M * w (i,j) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro _
      rw [hd]
      exact mul_nonneg hM.le (h₀ _)
    | of_succ j _ ih =>
      intro hr
      calc
        _ ≤ d i k (j+1) + d i (j+1) j := htri ..
        _ ≤ M * w (i,j+1) + w (i,j) :=
          add_le_add (ih (hr.trans (b.radius_mono i j.le_succ)))
            ((ENNReal.ofReal_le_ofReal_iff (h₀ _)).mp (hh (i,j) hr))
        _ ≤ M * (q * w (i,j)) + w (i,j) :=
          add_le_add (mul_le_mul_of_nonneg_left (hw i j) hM.le) le_rfl
        _ = _ := by rw [← mul_assoc, ← add_one_mul, he]
  let g (t : I × ℕ) :=
    if C * b.u t.1 ≤ b.radius t then ENNReal.ofReal (w t) else ⊤
  have hg : b.error.Small g :=
    (b.error_small_iff g).mpr ⟨δ,C,hδ,hC,fun t ht => by unfold g; rw [_root_.ite_eq_left ht]⟩
  refine ⟨_,ErrorRate.decay_absorbs (ExpLin.const _ M) hg,fun i j k hj => ?_⟩
  unfold g
  split
  · next hr =>
    rw [← ENNReal.ofReal_mul hM.le]
    exact ENNReal.ofReal_le_ofReal (bound i j k hj hr)
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM).ne']
    exact le_top

end Budget

variable {R : Type*} [Ring R] {L : Plot R} {r : Rank R} {b : Budget I}
    {S : I → Subring R}

namespace Complete

lemma stable_vp (hc : Complete L r) (hs : ∀ i, r.Closed (S i))
    {X Y : VP L b S} (f : (VP.expand b).obj X ⟶ (VP.expand b).obj Y)
    (hf : r.Tiny b.error ((VP.tick b).map f - f)) :
    ∃ x : X ⟶ Y, r.Tiny b.error ((VP.expand b).map x - f) := by
  let y (i j) : X.raw i ⟶ Y.raw i := f.raw (i,j)
  let d i j k := r.raw (y i j - y i k)
  obtain ⟨e,he,h⟩ := b.error_tail d
    (fun i j => by simp [d]) (fun _ _ _ _ => r.raw_triangle ..) hf
  obtain ⟨a,ma,ha,le,k⟩ := b.error_faster he
  let g : (VP.expand b).obj X ⟶ (VP.expand b).obj Y :=
    (VP.reparam _ le).map f
  obtain ⟨x,hx⟩ := hc.vp hs (X := X) (Y := Y) g (fun i j => by
    have h₁ := (h i _ _ (ma i j.le_succ)).trans (k i j)
    rw [neg_mul]
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp h₁)
  refine ⟨x,he.of_le ?_⟩
  rintro ⟨i,j⟩
  change ENNReal.ofReal (r.raw (x.raw i - y i j)) ≤ e (i,j)
  apply le_of_tendsto (ENNReal.tendsto_ofReal ((hx i).sub (.const (y i j))).rank)
  filter_upwards [eventually_ge_atTop j] with m hm
  exact h i j _ (hm.trans (ha i m))

end Complete

namespace Rank

variable (r b)

/-- Advancing one tick on the near-rank quotient. -/
abbrev tick :
    r.Near b.error L b.bump (fun t => S t.1) ⥤ r.Near b.error L b.bump (fun t => S t.1) :=
  r.pull b.error Budget.tick b.tick_le (fun _ => le_rfl) b.error_tick

lemma tick_map {X Y : VP L b.bump (fun t => S t.1)} (f : X ⟶ Y) :
    (r.tick b).map ((r.Q b.error).map f) = (r.Q b.error).map ((VP.tick b).map f) :=
  r.pull_map ..

lemma tick_affine {X Y : r.Near b.error L b.bump (fun t => S t.1)}
    (c : (r.tick b).obj X ⟶ (r.tick b).obj Y)
    (a : (r.tick b).obj X ⟶ X) (d : Y ⟶ (r.tick b).obj Y) :
    ∃ g : X ⟶ Y, (r.tick b).map g = c + a ≫ g ≫ d := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨c⟩ := c
  obtain ⟨a⟩ := a
  obtain ⟨d⟩ := d
  obtain ⟨g,h,-⟩ := VP.tick_affine (X := X) (Y := Y) c a d
  refine ⟨(r.Q b.error).map g, (r.tick_map b g).trans ?_⟩
  rw [h,Functor.map_add,Functor.map_comp,Functor.map_comp]
  rfl

lemma tick_echo {X Y : VP L b S} (f : X ⟶ Y) :
    (r.tick b).map ((r.echo b).map f) = (r.echo b).map f := rfl

end Rank

/-- A map near between echoed objects descends if invariant
on advancing one tick. -/
lemma Complete.descend (hc : Complete L r) (hs : ∀ i, r.Closed (S i))
    {X Y : VP L b S} (q : (r.echo b).obj X ⟶ (r.echo b).obj Y)
    (h : (r.tick b).map q = q) :
    ∃ f : X ⟶ Y, (r.echo b).map f = q := by
  obtain ⟨f,rfl⟩ := (r.Q b.error).map_surjective
    (X := (VP.expand b).obj X) (Y := (VP.expand b).obj Y) q
  obtain ⟨x,hx⟩ := hc.stable_vp hs f
    ((r.map_eq_iff b.error _ _).mp ((r.tick_map b f).symm.trans h))
  exact ⟨x, (r.echo_map b x).trans ((r.map_eq_iff b.error _ _).mpr hx)⟩

end BSD.Log

namespace BSD.Log

/-!
## Abstract cursor

Think of the target arrows between repeated objects as sequences of arrows.
They have an advancing tick operation, acting by identity on repeated arrows.
In our case we've just proved the converse, and moreover we can always
solve certain affine recurrences. We isolate this structure in order to
do the calculations abstractly without Lean having to check many
definitional equalities with our concrete reindexings.
-/

open Category Preadditive Limits

section cursor

variable {A B : Type*} [Category* A] [Category* B] [Preadditive B]

structure Cursor (F : A ⥤ B) where
  tick {X Y : A} : (F.obj X ⟶ F.obj Y) → (F.obj X ⟶ F.obj Y)
  tick_map {X Y : A} (f : X ⟶ Y) : tick (F.map f) = F.map f
  tick_comp {X Y Z : A} (f : F.obj X ⟶ F.obj Y) (g : F.obj Y ⟶ F.obj Z) :
    tick (f ≫ g) = tick f ≫ tick g
  tick_add {X Y : A} (f g : F.obj X ⟶ F.obj Y) : tick (f + g) = tick f + tick g

namespace Cursor

variable {F : A ⥤ B} (S : Cursor F) {X Y : A}

lemma tick_id : S.tick (𝟙 (F.obj X)) = 𝟙 (F.obj X) := by rw [← F.map_id,S.tick_map]

lemma tick_sub (f g : F.obj X ⟶ F.obj Y) : S.tick (f-g) = S.tick f - S.tick g := by
  rw [eq_sub_iff_add_eq, ← S.tick_add, sub_add_cancel]

structure Solves : Prop where
  affine {X Y : A} (c : F.obj X ⟶ F.obj Y) (a : F.obj X ⟶ F.obj X) (b : F.obj Y ⟶ F.obj Y) :
    ∃ g, S.tick g = c + a ≫ g ≫ b
  descend {X Y : A} (q : F.obj X ⟶ F.obj Y) : S.tick q = q → ∃ f, F.map f = q

namespace Solves

variable {S} (h : S.Solves)
include h

lemma stable_image (q : F.obj X ⟶ F.obj X) (hq : q ≫ q = q)
    (h₁ : q ≫ S.tick q = q) (h₂ : S.tick q ≫ q = S.tick q) :
    ∃ t, S.tick t = t ∧ q ≫ t = q ∧ t ≫ q = t := by
  obtain ⟨s,hs⟩ := h.affine q (𝟙 _ - q) q
  have ha : q ≫ S.tick s = q := by
    rw [hs,comp_add,hq,← assoc,comp_sub,comp_id,hq,sub_self,zero_comp,add_zero]
  have hb : S.tick s ≫ q = S.tick s := by rw [hs,add_comp,hq,assoc,assoc,hq]
  refine ⟨S.tick s, ?_,ha,hb⟩
  have hc : S.tick q ≫ S.tick s = S.tick q :=
    (by rw [← h₂,assoc,ha])

  have hd : S.tick s ≫ S.tick q = S.tick s := by rw [← hb,assoc,h₁]
  apply (congrArg S.tick hs).trans
  rw [S.tick_add,S.tick_comp,S.tick_sub,S.tick_id,S.tick_comp,hd,
    sub_comp,id_comp,hc,add_sub_cancel]

/-- If `s ≫ f = q` is solvable, f admits a generalized inverse,
and f, q are stable, then there's a stable solution. -/
lemma stable_factor {Z : A} (f : F.obj X ⟶ F.obj Y)
    (q : F.obj Z ⟶ F.obj Y) (t : F.obj Y ⟶ F.obj X)
    (hf : S.tick f = f) (hq : S.tick q = q)
    (hf' : f ≫ t ≫ f = f) (hq' : q ≫ t ≫ f = q) :
    ∃ s, S.tick s = s ∧ s ≫ f = q := by
  obtain ⟨s,hs⟩ := h.affine (q ≫ t) (𝟙 _) (𝟙 _ - f ≫ t)
  rw [id_comp] at hs
  have h₁ : S.tick s ≫ f = q := by
    rw [hs,add_comp,assoc,hq',assoc,sub_comp,id_comp,assoc,hf',sub_self,comp_zero,add_zero]
  refine ⟨_, ?_, h₁⟩
  apply (congrArg S.tick hs).trans
  rw [S.tick_add,S.tick_comp,hq,S.tick_comp,S.tick_sub,S.tick_id,S.tick_comp,hf,
      comp_sub,comp_id,← assoc,h₁,add_sub_cancel]

lemma reflects [F.Faithful] : SharedCat.ReflectsGInv F := by
  rintro X Y f ⟨t,ht⟩
  have ht' := congrArg S.tick ht
  rw [S.tick_comp, S.tick_comp, S.tick_map] at ht'
  obtain ⟨q,hq,h₁,h₂⟩ := h.stable_image (t ≫ F.map f) (by rw [assoc,ht])
    (by rw [S.tick_comp,S.tick_map,assoc,ht'])
    (by rw [S.tick_comp,S.tick_map,assoc,ht])
  obtain ⟨s,hs,hf⟩ := h.stable_factor (F.map f) q t (S.tick_map _) hq ht h₂
  obtain ⟨g,hg⟩ := h.descend s hs
  refine ⟨g,F.map_injective ?_⟩
  rw [F.map_comp,F.map_comp,hg,hf]
  conv_lhs => lhs; rw [← ht]
  rw [assoc,h₁,ht]

end Solves
end Cursor
end cursor

variable {R : Type*} [Ring R] {I : Type} {L : Plot R} {r : Rank R}
    {S : I → Subring R}

def Rank.cursor (r : Rank R) (b : Budget I) : Cursor (r.echo (L := L) (S := S) b) where
  tick f := (r.tick b).map f
  tick_map f := r.tick_echo b f
  tick_comp f g := (r.tick b).map_comp f g
  tick_add _ _ := (r.tick b).map_add

lemma Complete.solves (h : Complete L r) (hc : ∀ i, r.Closed (S i)) (b : Budget I) :
    (r.cursor (L := L) (S := S) b).Solves where
  affine {X Y} := r.tick_affine b (X := (r.echo b).obj X) (Y := (r.echo b).obj Y)
  descend q := h.descend hc q

/-- Reflection of existence of generalized inverses. -/
theorem Complete.reflectsGInv (h : Complete L r) (hc : ∀ i, r.Closed (S i))
    (b : Budget I) :
    SharedCat.ReflectsGInv (r.echo (L := L) (S := S) b) :=
  (h.solves hc b).reflects

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
