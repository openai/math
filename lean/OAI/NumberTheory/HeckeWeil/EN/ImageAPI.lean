module
public import OAI.NumberTheory.HeckeWeil.EN.PromotionAPI
public import OAI.NumberTheory.HeckeWeil.EN.Tiny
public import OAI.NumberTheory.HeckeWeil.EN.Image

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Image laws for quasi-additive label maps. -/
class ImageResults (G : Geo s) {A B : Reg s} (f : Value A B) : Prop where
  -- On the state geometry, in particular for nonlinear probes.
  emit_comp [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {x : G C} {a} (hx : Lower x a) {g : Value C A}
      {u : Em G A} {v : Em G B} (h : Emit x g u.val) (k : Emit u.val f v.val) :
    Emit x (f ∘ₑ g) v.val
  emit_pull [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {x : G C} {a} (hx : Lower x a)
      (g : Value C A) (y : Em G B) :
    Emit x g (pull a f y).val ↔ Emit x (f ∘ₑ g) y.val

  -- Adjoint rules
  pull_le [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (x : Em G A) (y : Em G B) :
    pull a f y ≤ x ↔ anchor a ≤ x ∧ Emit x.val f y.val
  pull_le_iff [EmAPI] [ProjLaw G] (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    pull a f y ≤ x ↔ Emit x.val f y.val
  le_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) (y : Em G B) :
    y ≤ push b f x ↔ y ≤ anchor b ∧ Emit x.val f y.val
  le_push_iff [EmAPI] [ProjLaw G] (hf : Quasi f) {b} {y : Em G B} (hy : y ≤ anchor b) (x : Em G A) :
    y ≤ push b f x ↔ Emit x.val f y.val
  pull_emit [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    Emit (pull a f y).val f y.val
  emit_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) :
    Emit x.val f (push b f x).val

  -- Interactions with anchors and translations
  pull_lower [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    anchor a ≤ pull a f y
  push_upper [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) :
    push b f x ≤ anchor b
  pull_upper [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {y : Em G B} (hy : y ≤ anchor b) :
    pull a f y ≤ anchor b
  push_lower [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {x : Em G A} (hx : anchor a ≤ x) :
    anchor a ≤ push b f x
  pull_cap [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {y : Em G B} (hy : InCap a b y) :
    InCap a b (pull a f y)
  push_cap [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b)
      {x : Em G A} (hx : InCap a b x) :
    InCap a b (push b f x)
  pull_anchor [EmAPI] [ProjLaw G] (hf : Quasi f) (a) :
    pull a f (anchor a : Em G B) = anchor a
  push_anchor [EmAPI] [ProjLaw G] (hf : Quasi f) (b) :
    push b f (anchor b : Em G A) = anchor b
  pull_raise [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b) (y : Em G B) :
    pull a f y ⊔ anchor b = pull b f y
  push_lowering [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} (h : a ≤ b) (x : Em G A) :
    push b f x ⊓ anchor a = push a f x
  pull_shift [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) (t) :
    pull a f (shift y t) = shift (pull (a - t) f y) t
  push_shift [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) (t) :
    push b f (shift x t) = shift (push (b - t) f x) t
  shift_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) (t) :
    shift (pull a f y) t = pull (a + t) f (shift y t)
  shift_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x : Em G A) (t) :
    shift (push b f x) t = push (b + t) f (shift x t)
  pull_clip [EmAPI] [ProjLaw G] (hf : Quasi f) {a c d} (h : a ≤ c) (h' : c ≤ d)
      (y : Em G B) :
    pull c f (clip y c d) ≤ clip (pull a f y) c d

  -- Functoriality
  pull_mono [EmAPI] [ProjLaw G] (hf : Quasi f) (a) :
    Monotone (pull (G := G) a f)
  push_mono [EmAPI] [ProjLaw G] (hf : Quasi f) (b) :
    Monotone (push (G := G) b f)
  pull_sup [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y z : Em G B) :
    pull a f (y ⊔ z) = pull a f y ⊔ pull a f z
  push_inf [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x z : Em G A) :
    push b f (x ⊓ z) = push b f x ⊓ push b f z
  pull_comp [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value C A} (hg : Quasi g)
      (a) (y : Em G B) :
    pull a (f ∘ₑ g) y = pull a g (pull a f y)
  push_comp [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value C A} (hg : Quasi g)
      (b) (x : Em G C) :
    push b (f ∘ₑ g) x = push b f (push b g x)
  pull_pull [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value B C} (hg : Quasi g)
      (a) (z : Em G C) :
    pull a f (pull a g z) = pull a (g ∘ₑ f) z
  pull_pair [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value A C} (hg : Quasi g)
      (a) (y : Em G B) (z : Em G C) :
    pull a (f.pair g) (y ⊞ₑ z) = pull a f y ⊔ pull a g z
  pull_prod [EmAPI] [ProjLaw G] (hf : Quasi f) {C D} {g : Value C D} (hg : Quasi g)
      (a) (y : Em G B) (z : Em G D) :
    pull a (f.prod g) (y ⊞ₑ z) = pull a f y ⊞ₑ pull a g z
  push_row [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {g : Value C B} (hg : Quasi g)
      (b) (x : Em G A) (z : Em G C) :
    push b (f.row g) (x ⊞ₑ z) = push b f x ⊓ push b g z
  push_prod [EmAPI] [ProjLaw G] (hf : Quasi f) {C D} {g : Value C D} (hg : Quasi g)
      (b) (x : Em G A) (z : Em G C) :
    push b (f.prod g) (x ⊞ₑ z) = push b f x ⊞ₑ push b g z

  -- Fusion/projection formulas and interval-surjectivity
  pull_inf_push [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
      (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    pull a f (y ⊓ push b f x) = pull a f y ⊓ x
  push_sup_pull [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
      (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    push b f (x ⊔ pull a f y) = push b f x ⊔ y
  pull_push [EmAPI] [ProjLaw G] (hf : Quasi f) {a} (b) {x : Em G A} (hx : anchor a ≤ x) :
    pull a f (push b f x) = x ⊓ pull a f (anchor b)
  push_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) {b} {y : Em G B} (hy : y ≤ anchor b) :
    push b f (pull a f y) = y ⊔ push b f (anchor a)
  pull_interval [EmAPI] [ProjLaw G] (hf : Quasi f) (a) {y z : Em G B} (h : y ≤ z) :
    (pull a f) '' Set.Icc y z = Set.Icc (pull a f y) (pull a f z)
  push_interval [EmAPI] [ProjLaw G] (hf : Quasi f) (b) {x z : Em G A} (h : x ≤ z) :
    (push b f) '' Set.Icc x z = Set.Icc (push b f x) (push b f z)

  -- Additive structure; tiny values
  pull_neg [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    pull a (-f) y = pull a f y
  pull_add [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (hg : Quasi g)
      (a) (y : Em G B) :
    pull a (f + g) y ≤ pull a f y ⊔ pull a g y
  pull_sub [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (hg : Quasi g)
      (a) (y : Em G B) :
    pull a (f - g) y ≤ pull a f y ⊔ pull a g y
  pull_eq [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (hg : Quasi g)
      {a} {y : Em G B} (h : pull a (f - g) y = anchor a) :
    pull a f y = pull a g y
  pull_tiny [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (h : Tiny (f - g))
      (a) (y : Em G B) :
    pull a f y = pull a g y
  push_tiny [EmAPI] [ProjLaw G] (hf : Quasi f) {g : Value A B} (h : Tiny (f - g))
      (b) (x : Em G A) :
    push b f x = push b g x

  -- Length and metric
  len_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) {b} {y : Em G B} (hy : y ≤ anchor b) :
    len (pull a f y) - len (anchor a : Em G A) = gap y (push b f (anchor a))
  gap_pull_push [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
      (hx : anchor a ≤ x) (hy : y ≤ anchor b) :
    gap (pull a f y) x = gap y (push b f x)
  gap_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y z : Em G B) :
    gap (pull a f y) (pull a f z) ≤ gap y z
  gap_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x z : Em G A) :
    gap (push b f x) (push b f z) ≤ gap x z
  len_pull_le [EmAPI] [ProjLaw G] (hf : Quasi f) {a} {y : Em G B} (hy : anchor a ≤ y) :
    len (pull a f y) - len (anchor a : Em G A) ≤ len y - len (anchor a : Em G B)
  len_pull_zero [EmAPI] [ProjLaw G] (hf : Quasi f) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 f y) ≤ len y
  dist_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y z : Em G B) :
    dist (pull a f y) (pull a f z) ≤ dist y z
  dist_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) (x z : Em G A) :
    dist (push b f x) (push b f z) ≤ dist x z
  continuous_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) :
    Continuous (pull (G := G) a f)
  continuous_push [EmAPI] [ProjLaw G] (hf : Quasi f) (b) :
    Continuous (push (G := G) b f)

  -- Twist, universal properties
  val_twist [EmAPI] [ProjLaw G] (hf : Quasi f) (x : Em G A) (y : Em G B) :
    (twist f x y).val = (Gate.difference f).act (x.val ⊗ₑ y.val)
  twist_cap [EmAPI] [ProjLaw G] (hf : Quasi f) {a b} {x : Em G A} {y : Em G B}
      (hx : InCap a b x) (hy : InCap a b y) :
    InCap a b (twist f x y)
  emit_twist [EmAPI] [ProjLaw G] (hf : Quasi f) {C} {z : G C} {a} (hz : Lower z a)
      (g : Value C (B ×ₑ A)) (x : Em G A) (y : Em G B) :
    Emit z g (twist f x y).val ↔
      Emit z (Value.snd _ _ ∘ₑ g) x.val ∧
      Emit z ((Value.fst _ _ + f ∘ₑ Value.snd _ _) ∘ₑ g) y.val
  ker_twist [EmAPI] [ProjLaw G] (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x) (y : Em G B) :
    (twist f x y).ker = x ⊔ pull a f y
  port_twist [EmAPI] [ProjLaw G] (hf : Quasi f) (x : Em G A) {b} {y : Em G B} (hy : y ≤ anchor b) :
    (twist f x y).port = y ⊓ push b f x
  val_pull [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    (pull a f y).val = promote (anchor a) f y.val
  sup_twist [EmAPI] [ProjLaw G] (hf : Quasi f) {a} {x : Em G A} (hx : anchor a ≤ x)
      (y : Em G B) :
    twist f x y ⊔ (y ⊞ₑ x) = y ⊞ₑ (x ⊔ pull a f y)
  gap_twist [EmAPI] [ProjLaw G] (hf : Quasi f) (a) (y : Em G B) :
    gap (twist f (anchor a) y) (y ⊞ₑ anchor a) =
      len (pull a f y) - len (anchor a : Em G A)

  -- Logical combinations
  emit_inf [EmAPI] [ProjLaw G] (hf : Quasi f) (x x' : Em G A) (y : Em G B) :
    Emit (x ⊓ x').val f y.val ↔ Emit x.val f y.val ∧ Emit x'.val f y.val
  emit_inf_inf [EmAPI] [ProjLaw G] (hf : Quasi f) {x x' : Em G A} {y y' : Em G B}
      (h : Emit x.val f y.val) (h' : Emit x'.val f y'.val) :
    Emit (x ⊓ x').val f (y ⊓ y').val
  emit_sup_sup [EmAPI] [ProjLaw G] (hf : Quasi f) {x x' : Em G A} {y y' : Em G B}
      (h : Emit x.val f y.val) (h' : Emit x'.val f y'.val) :
    Emit (x ⊔ x').val f (y ⊔ y').val

namespace Quasi
export ImageResults (
  emit_comp emit_pull pull_le pull_le_iff le_push le_push_iff pull_emit emit_push pull_lower
  push_upper pull_upper push_lower pull_cap push_cap pull_anchor push_anchor pull_raise
  push_lowering pull_shift push_shift shift_pull shift_push pull_clip pull_mono push_mono
  pull_sup push_inf pull_comp push_comp pull_pull pull_pair pull_prod push_row push_prod
  pull_inf_push push_sup_pull pull_push push_pull pull_interval push_interval pull_neg pull_add
  pull_sub pull_eq pull_tiny push_tiny len_pull gap_pull_push gap_pull gap_push len_pull_le
  len_pull_zero dist_pull dist_push continuous_pull continuous_push val_twist twist_cap
  emit_twist ker_twist port_twist val_pull sup_twist gap_twist emit_inf emit_inf_inf emit_sup_sup)
end Quasi

/-- Further image laws (e.g. for tiny maps). -/
class ImageMiscResults (G : Geo s) : Prop where
  emit_tiny [EmAPI] [ProjLaw G] {A B} {f : Value A B} (hf : Tiny f)
      {x : G A} {a} (hx : Lower x a) (y : Em G B) :
    Emit x f y.val
  pull_eq_anchor [EmAPI] [ProjLaw G] {A B} {f : Value A B} (hf : Tiny f)
      (a) (y : Em G B) :
    pull a f y = anchor a
  pull_id [EmAPI] [ProjLaw G] {A} (a) (y : Em G A) :
    pull a (Value.id _) y = y ⊔ anchor a
  push_id [EmAPI] [ProjLaw G] {A} (b) (x : Em G A) :
    push b (Value.id _) x = x ⊓ anchor b
  pull_zero [EmAPI] [ProjLaw G] {A B} (a) (y : Em G B) :
    pull a (0 : Value A B) y = anchor a
  push_zero [EmAPI] [ProjLaw G] {A B} (b) (x : Em G A) :
    push b (0 : Value A B) x = anchor b
  pull_act [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (a) (x : Em G A) :
    pull a g.hom.val (g.act x) = x ⊔ anchor a
  push_apply [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (b) (x : Em G A) :
    push b g.hom.val x = g.act x ⊓ anchor b
  pull_fst [EmAPI] [ProjLaw G] {A B} (a) (x : Em G A) :
    pull a (Value.fst A B) x = (x ⊔ anchor a) ⊞ₑ anchor a
  pull_snd [EmAPI] [ProjLaw G] {A B} (a) (x : Em G B) :
    pull a (Value.snd A B) x = anchor a ⊞ₑ (x ⊔ anchor a)

  fresh_balanced [EmAPI] [ProjLaw G] {A B} {x : G A} (hx : Lower x 0)
      {f : Value A B} (hf : Balanced f) {y : Em G B} (hy : 0 ≤ y) (h : Emit x f y.val) :
    len y ≤ len x ∧ size y ≤ size x
  fresh_chord [EmAPI] [ProjLaw G] {A B C} {x : G A} (hx : Lower x 0)
      {f : Value A B} {g : Value B C} (hg : Quasi g) (hf : Balanced (g ∘ₑ f))
      {y : G B} (h : Emit x f y)
      {r : unitInterval} (hr : 0 < r) {z : Em G C} (hz : 0 ≤ z)
      (hc : chord 0 y r = (pull 0 g z).val) :
    len y ≤ len x ∧ size y ≤ size x

namespace Tiny
export ImageMiscResults (
  emit_tiny pull_eq_anchor)
end Tiny

export ImageMiscResults (
  pull_id push_id pull_zero push_zero pull_fst pull_snd)

namespace RIso
export ImageMiscResults (
  pull_act push_apply)
end RIso

namespace Lower
export ImageMiscResults (
  fresh_balanced fresh_chord)
end Lower

attribute [simp]
  ImageMiscResults.pull_id ImageMiscResults.push_id ImageMiscResults.pull_zero
  ImageMiscResults.push_zero

/-- Upper bound for defect in terms of entropy and displacement. -/
class DefectResults (G : Geo s) : Prop where
  defect_le_entropy {A D B K} (x : G A) (g : Value A D) (t : G D) (y : G B)
      (e : Gate B (D ×ₑ K)) (f : Value (A ×ₑ D) B)
      (h : ∀ i a d b, (e i (b + f i (a, d))).1 = (e i b).1 + (g i a - d)) :
    defect x g t ≤ len t + entropy (e.act y) + Real.sqrt D.rate * disp (x ⊗ₑ t) f y

export DefectResults (
  defect_le_entropy)

/-- Pull, push, probe API. Extends the grading, promotion etc. API. -/
class ImageAPI : Prop extends PromotionAPI where
  image : ∀ {s : Scale} (G : Geo s) {A B : Reg s} (f : Value A B) [ProjLaw G] [EA G],
      ImageResults G f
  imageMisc : ∀ {s : Scale} (G : Geo s) [ProjLaw G] [EA G], ImageMiscResults G
  defect : ∀ {s : Scale} (G : Geo s) [ProjLaw G] [EA G], DefectResults G

attribute [instance] ImageAPI.image ImageAPI.imageMisc ImageAPI.defect

end OAI.NumberTheory.HeckeWeil.Ent
