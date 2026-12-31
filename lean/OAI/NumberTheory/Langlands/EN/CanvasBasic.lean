module

public import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Canvas: comparison and filling cold letters

Further canvas calculus. Even though not all canvases represent states on a
fixed label we can already have a notion of distance bounds and of lower
caps there, and invariances like shear moves.

Especially useful is ignoring the cold letters of a product: if two states
are products including a common subproduct, with all differences coming from
how the remaining (cold) coordinates are named, and the common part is above
the cold temperature, then they are equal. In this situation we say each
canvas **fills** a smaller common canvas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K} {I J : Type*}

lemma tile_gate (e : Gate A B) (x : State G B) :
    tile id (push e.symm x) = tile e x :=
  tile_push ..

lemma tile_iff_push (e : Gate A B) (x : State G A) (y : State G B) :
    tile id x = tile e y ↔ push e x = y := by
  rw [← tile_gate, tile_id_eq, ← (push_injective e).eq_iff, push_push_symm]

lemma tile_anchor_pair (f : I → A) (g : I → B) (t : ℝ) :
    tile (fun i => (f i, g i)) (anchor G (A.prod B) t) =
      tile f (anchor G A t) * tile g (anchor G B t) := by
  rw [anchor_prod]
  rfl

lemma tile_zero_pair (f : I → A) (g : I → B) :
    tile (fun i => (f i, g i)) (0 : State G (A.prod B)) =
      tile f (0 : State G A) * tile g (0 : State G B) := by
  simpa only [anchor_zero] using tile_anchor_pair (G := G) f g 0

lemma tile_unit (f : I → K.unit) (x : State G K.unit) : tile f x = 1 := by
  rw [Subsingleton.elim x 0]
  rfl

lemma tile_anchor_congr {f : I → A} {g : I → B}
    (e : Gate A B) (he : ∀ i, e (f i) = g i) (t : ℝ) :
    tile f (anchor G A t) = tile g (anchor G B t) :=
  tile_eq_tile.mpr ⟨e, he, push_anchor ..⟩

lemma Low.tile_shift {D : ALab K} {S : Shift B D} {t : ℝ} {x : State G A} {y : State G B}
    {f : Map A D.lab} (h : Low D f x t) (high : High S y t) (a : I → A)
    {b b' : I → B} (he : ∀ i, S (b i) (f (a i)) = b' i) :
    tile a x * tile b y = tile a x * tile b' y :=
  tile_eq_tile.mpr ⟨(S.fiberGate.pull f).gate, fun i => Prod.ext rfl (he i), h.shift_fresh high⟩

lemma High.tile_shift {D : ALab K} {S : Shift B D} {t : ℝ} {y : State G B}
    (h : High S y t) (a : I → A) {b b' : I → B}
    (f : Map A D.lab) (he : ∀ i, S (b i) (f (a i)) = b' i) :
    tile a (anchor G A t) * tile b y = tile a (anchor G A t) * tile b' y :=
  (low_anchor G D f le_rfl).tile_shift h a he

namespace Canvas

variable {a b c d : Canvas G I} {s t : ℝ}

/-- Metric bound in some common coordinates. Requires the same shape. -/
def Close (r : ℝ) (a b : Canvas G I) : Prop :=
  ∃ (A : Lab K) (f : I → A) (x y : State G A), a = tile f x ∧ b = tile f y ∧ dist x y ≤ r

lemma close_tile {x y : State G A} (f : I → A) (h : dist x y ≤ s) :
    Close s (tile f x) (tile f y) :=
  ⟨_,_,_,_,rfl,rfl,h⟩

lemma close_refl (a : Canvas G I) : Close 0 a a := by cases a; exact close_tile _ (by simp)

namespace Close

lemma symm (h : Close s a b) : Close s b a := by
  obtain ⟨A,f,x,y,rfl,rfl,h⟩ := h
  exact close_tile _ (by rwa [dist_comm])

lemma at_tile {f : I → A} {x : State G A} (h : Close s (tile f x) a) :
    ∃ y, a = tile f y ∧ dist x y ≤ s := by
  obtain ⟨B,g,y,z,hg,rfl,h⟩ := h
  obtain ⟨e,he,rfl⟩ := tile_eq_tile.mp hg.symm
  exact ⟨push e z, tile_eq_tile.mpr ⟨e, he, rfl⟩, by rwa [dist_push]⟩

lemma trans (h : Close s a b) (k : Close t b c) : Close (s+t) a c := by
  obtain ⟨A,f,x,y,rfl,rfl,h⟩ := h
  obtain ⟨z,rfl,kz⟩ := k.at_tile
  exact close_tile _ ((dist_triangle _ y _).trans (add_le_add h kz))

lemma shape_eq (h : Close s a b) : shape a = shape b := by
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := h
  rfl

lemma mono (h : Close s a b) (le : s ≤ t) : Close t a b := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  exact close_tile _ (h.trans le)

lemma pre (h : Close s a b) (f : J → I) : Close s (pre f a) (pre f b) := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  exact close_tile _ h

lemma mul_right (h : Close s a b) (c : Canvas G I) : Close s (a*c) (b*c) := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  cases c
  rw [tile_mul, tile_mul]
  exact close_tile _ (by simpa)

lemma mul_left (h : Close s a b) (c : Canvas G I) : Close s (c*a) (c*b) := by
  rw [mul_comm c, mul_comm c]
  exact h.mul_right c

lemma mul (h : Close s a b) (k : Close t c d) : Close (s+t) (a*c) (b*d) :=
  (h.mul_right c).trans (k.mul_left b)

lemma dist {x y} (h : Close s (tile id x) (tile id y)) : dist (x : State G A) y ≤ s := by
  obtain ⟨z,hz,k⟩ := h.at_tile
  rwa [tile_id_eq.mp hz]

end Close

lemma close_id_iff {x y : State G A} : Close s (tile id x) (tile id y) ↔ dist x y ≤ s :=
  ⟨Close.dist, close_tile _⟩

@[simp] lemma close_zero_iff : Close 0 a b ↔ a = b := by
  refine ⟨?_, by rintro rfl; exact close_refl _⟩
  rintro ⟨_,_,_,_,rfl,rfl,h⟩
  rw [dist_le_zero.mp h]

/-- Total lower cap on a canvas. -/
def Above : Canvas G I → ℝ → Prop :=
  Quotient.lift (fun u => LowAll u.x) (by
    rintro u v ⟨e, _, h⟩
    funext t
    rw [← h]
    exact propext (lowAll_push_iff e).symm)

@[simp] lemma above_tile {f : I → A} {x : State G A} :
    Above (tile f x) t ↔ LowAll x t := Iff.rfl

lemma Above.left (h : Above (a*b) t) : Above a t := by
  cases a; cases b
  exact LowAll.left h

lemma Above.right (h : Above (a*b) t) : Above b t :=
  (mul_comm a b ▸ h : Above (b*a) t).left

lemma Above.mul [K.Addable] [Control G] (ha : Above a t) (hb : Above b t) :
    Above (a*b) t := by
  cases a; cases b
  exact LowAll.tens ha hb

lemma Above.pre (h : Above a t) (f : J → I) : Above (pre f a) t := by
  cases a
  exact h

/-- `Fills a b` if `a` adds cold coordinates to `b`. -/
def Fills (a b : Canvas G I) (t : ℝ := 0) : Prop :=
  ∃ (A : Lab K) (f : I → A), a = b * tile f (anchor G A t)

lemma fills_anchor (A : Lab K) (f : I → A) (t : ℝ) :
    Fills (tile f (anchor G A t)) 1 t :=
  ⟨A,f,(one_mul _).symm⟩

lemma fills_zero (A : Lab K) (f : I → A) :
    Fills (tile f (0 : State G A)) 1 := by
  simpa only [anchor_zero] using fills_anchor (G := G) A f 0

lemma fills_refl (a : Canvas G I) : Fills a a t :=
  ⟨K.unit, fun _ => (), by rw [tile_unit,mul_one]⟩

namespace Fills

lemma mul (h : Fills a b t) (k : Fills c d t) : Fills (a*c) (b*d) t := by
  obtain ⟨A,f,rfl⟩ := h
  obtain ⟨B,g,rfl⟩ := k
  exact ⟨A.prod B, fun i => (f i,g i), by rw [tile_anchor_pair]; ac_rfl⟩

lemma mul_right (h : Fills a b t) (c : Canvas G I) : Fills (a*c) (b*c) t :=
  h.mul (fills_refl _)

lemma mul_left (h : Fills a b t) (c : Canvas G I) : Fills (c*a) (c*b) t :=
  (fills_refl _).mul h

lemma plus_right (h : Fills a b t) (k : Fills c 1 t) : Fills (a*c) b t :=
  mul_one b ▸ h.mul k

lemma plus_left (h : Fills a b t) (k : Fills c 1 t) : Fills (c*a) b t :=
  one_mul b ▸ k.mul h

lemma trans (h : Fills a b t) (k : Fills b c t) : Fills a c t := by
  obtain ⟨A,f,rfl⟩ := h
  exact k.plus_right (fills_anchor ..)

lemma pre (h : Fills a b t) (f : J → I) : Fills (pre f a) (pre f b) t := by
  obtain ⟨A,g,rfl⟩ := h
  exact ⟨A,fun j => g (f j),map_mul ..⟩

variable [K.Addable] [Control G]

lemma above_iff (h : Fills a b t) : Above a t ↔ Above b t := by
  obtain ⟨A,f,rfl⟩ := h
  exact ⟨Above.left, fun k => k.mul (lowAll_anchor G A t)⟩

variable {L : Lab K} {a b c d : Canvas G L}

/-- If two canvases fill a common one and either is above the cold
temperature, then they agree. -/
lemma eq (h : Fills a c t) (k : Fills b c t) (va : Valid L a) (vb : Valid L b)
    (low : Above a t) :
    a = b := by
  have lc := h.above_iff.mp low
  cases c with | tile C f x =>
  obtain ⟨A,g,rfl⟩ := h
  obtain ⟨B,j,rfl⟩ := k
  rw [tile_mul] at va vb
  rw [tile_mul, tile_mul, tile_eq_tile]
  obtain ⟨e,he⟩ := valid_tile_iff.mp va
  obtain ⟨d,hd⟩ := valid_tile_iff.mp vb

  refine ⟨e.symm.trans d, fun i => ?_, LowAll.control lc _ ?_⟩
  · rw [← he, Gate.trans_apply, Gate.symm_apply_apply, hd]
  · intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    rw [Gate.trans_apply, Gate.symm_apply_apply, hd, he]

lemma ext {x y : State G L}
    (h : Fills (tile id x) c t) (k : Fills (tile id y) c t) (low : LowAll x t) :
    x = y :=
  tile_id_eq.mp (h.eq k rfl rfl low)

lemma close (h : Fills a c t) (k : Fills b d t) (va : Valid L a) (vb : Valid L b)
    (low : Above a t) (hd : Close s c d) :
    Close s a b := by
  obtain ⟨B,g,rfl⟩ := k
  let z := tile g (anchor G B t)
  have hz := hd.mul_right z
  rw [h.eq (b := c*z) ⟨B,g,rfl⟩ va (hz.shape_eq.trans vb) low]
  exact hz

end Fills

end Canvas

section Finite

open Function

variable {G : Geo finiteKit} {A B : Lab finiteKit} {D : ALab finiteKit} {t : ℝ}

lemma tile_anchor_fibers {f : I → A} {g : I → B}
    (hf : Surjective f) (hg : Surjective g)
    (iff : ∀ i j, f i = f j ↔ g i = g j) :
    tile f (anchor G A t) = tile g (anchor G B t) := by
  have h : FactorsThrough g f := fun _ _ => (iff ..).mp
  rw [factorsThrough_iff] at h
  obtain ⟨e,rfl⟩ := h
  have he : Injective e := by
    rintro a b
    obtain ⟨_,rfl⟩ := hf a
    obtain ⟨_,rfl⟩ := hf b
    exact (iff ..).mpr
  exact tile_anchor_congr
    ⟨Equiv.ofBijective e ⟨he, hg.of_comp⟩, True.intro⟩ (fun _ => rfl) _

lemma High.tile_shift_sub {x : State G D.lab} (h : High (.reg D) x t)
    {a : I → A} {d d' : I → D}
    (sub : ∀ i j, a i = a j → d i - d j = d' i - d' j) :
    tile a (anchor G A t) * tile d x = tile a (anchor G A t) * tile d' x := by
  have he : FactorsThrough (fun i => d' i - d i) a :=
    fun i j hij => sub_eq_sub_iff_sub_eq_sub.mpr (sub i j hij).symm
  rw [factorsThrough_iff] at he
  obtain ⟨e,he⟩ := he
  refine h.tile_shift a ⟨e,True.intro⟩ fun i => ?_
  change d i + (e ∘ a) i = _
  rw [← he, add_sub_cancel]

lemma High.tile_fibers {x : State G D.lab} (h : High (.reg D) x t)
    {a : I → A} {b : I → B} {d d' : I → D}
    (ha : Surjective a) (hb : Surjective b)
    (iff : ∀ i j, a i = a j ↔ b i = b j)
    (sub : ∀ i j, a i = a j → d i - d j = d' i - d' j) :
    tile a (anchor G A t) * tile d x = tile b (anchor G B t) * tile d' x := by
  rw [h.tile_shift_sub sub, tile_anchor_fibers ha hb iff]

end Finite
end OAI.NumberTheory.Langlands.EN
