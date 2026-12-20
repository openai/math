module
public import OAI.NumberTheory.HeckeWeil.AR.TitsLat
public import OAI.NumberTheory.HeckeWeil.G.Copies
import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Directions web

Pass from a web `W` to its Tits cone `W.sky`, whose points are geodesic
rays from the origin. This transports the lattice, tensor and blocks
structures and yields in addition a conic structure.

Every web/block operation (act, ten, mix, stack) is strictly pointwise
on the rays. They are also operations on asymptotic classes of arbitrary
curves with sublinear tracking error (`Heads`). Lattice operations only
need to work in this latter sense (inf/sup are not pointwise). All
transfer arguments for universal identities can proceed via heading
uniqueness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G
open HeckeWeil.AR Web Blocks Filter
open scoped Topology

variable {F : Frame} {W : Web F} {A B : F}

section

variable [CompleteCat W]

def Sky.action (g : A ⟶ᵍ B) (x : Tits (W A)) : Tits (W B) where
  path t := g ▷ᵍ x t
  isRay := by
    intro s t hs ht
    rw [dist_act, dist_act]
    exact x.isRay hs ht
  nonpos _ ht := by rw [x.nonpos ht, act_zero]

def Sky.tensor (x : Tits (W A)) (y : Tits (W B)) : Tits (W (A ▣ B)) where
  path t := x t ⊗ᵍ y t
  isRay := isRay_of_radial fun _ _ _ hs hst => by
    rw [← ten_chord, x.isRay.chord_fraction hs hst, y.isRay.chord_fraction hs hst]
  nonpos _ ht := by rw [x.nonpos ht, y.nonpos ht, ten_zero]

variable (W) in
/-- The web of Tits directions of a complete CAT web. -/
@[implicit_reducible] def Web.sky : Web F where
  Pt A := Tits (W A)
  act := Sky.action
  ten := Sky.tensor
  act_id x := by ext t; exact W.act_id (x t)
  act_seq g h x := by ext t; exact W.act_seq g h (x t)
  act_par g h x y := by ext t; exact W.act_par g h (x t) (y t)
  act_swap x y := by ext t; exact W.act_swap (x t) (y t)
  act_assoc x y z := by ext t; exact W.act_assoc (x t) (y t) (z t)
  act_unitor x := by ext t; exact W.act_unitor (x t)
  act_zero g := by ext; exact W.act_zero g
  dist_act g x y := tendsto_nhds_unique_of_eventuallyEq (Tits.tends ..) (Tits.tends ..)
    (.of_forall fun t => congrArg (· / t) (W.dist_act g (x t) (y t)))
  ten_zero A B := by ext; exact W.ten_zero A B
  dist_ten_r x x' y := tendsto_nhds_unique_of_eventuallyEq (Tits.tends ..) (Tits.tends ..)
    (.of_forall fun t => congrArg (· / t) (W.dist_ten_r (x t) (x' t) (y t)))

instance : CompleteCat W.sky where
  comparison A := inferInstanceAs (Transcendence.Schanuel.CAT.Space (Tits (W A)))
  complete A := inferInstanceAs (CompleteSpace (Tits (W A)))

instance : CoeFun (W.sky A) (fun _ => ℝ → W A) := ⟨Tits.path⟩

@[simp] lemma Sky.zero_apply (t : ℝ) : (0 : W.sky A) t = 0 := rfl

@[simp] lemma Sky.act_apply (g : A ⟶ᵍ B) (x : W.sky A) (t : ℝ) :
    (g ▷ᵍ x) t = g ▷ᵍ x t := rfl

@[simp] lemma Sky.ten_apply (x : W.sky A) (y : W.sky B) (t : ℝ) :
    (x ⊗ᵍ y) t = x t ⊗ᵍ y t := rfl

@[ext] lemma Sky.ext {x y : W.sky A} (h : ∀ t, x t = y t) : x = y :=
  Tits.ext (funext h)

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Heads.gact {x : ℝ → W A} {a : W.sky A} (hx : Heads x a)
    (g : A ⟶ᵍ B) : Heads (fun t => g ▷ᵍ x t) (g ▷ᵍ a) := by
  simp only [Heads, Sky.act_apply, dist_act]; exact hx

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Heads.gten {x : ℝ → W A} {a : W.sky A} {y : ℝ → W B}
    {b : W.sky B} (hx : Heads x a) (hy : Heads y b) :
    Heads (fun t => x t ⊗ᵍ y t) (a ⊗ᵍ b) :=
  Heads.map₂ dist_ten_le hx hy (Tits.heads (a ⊗ᵍ b))

end

variable [Lat W]

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Heads.tie {X : Type*} [Cat X] {x y : ℝ → X} {a b : Tits X}
    (hx : Heads x a) (hy : Heads y b) (h : ∀ t, x t = y t) : a = b :=
  (hx.congr' (.of_forall h)).unique hy

instance : Lat W.sky where
  kit A := LatKit.of (Tits (W A))
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := ((Tits.heads_inf x y).gact g).tie
    (Tits.heads_inf (g ▷ᵍ x) (g ▷ᵍ y)) (fun _ => Lat.act_inf ..)
  act_shift g x s := Sky.ext fun t => Lat.act_shift g (x t) (max t 0 * s)
  inf_ten x y z := ((Tits.heads_inf x y).gten (Tits.heads z)).tie
    (Tits.heads_inf (x ⊗ᵍ z) (y ⊗ᵍ z)) (fun _ => Lat.inf_ten ..)
  sup_ten x y z := ((Tits.heads_sup x y).gten (Tits.heads z)).tie
    (Tits.heads_sup (x ⊗ᵍ z) (y ⊗ᵍ z)) (fun _ => Lat.sup_ten ..)
  shift_ten x s y := Sky.ext fun t => Lat.shift_ten (x t) (max t 0 * s) (y t)

instance : Conic W.sky where
  cone A := ConeKit.of (Tits (W A))

instance [AllTight W] : AllTight W.sky where
  tight {A} x := bt_tight (X := Tits (W A)) x

namespace Sky
lemma size_eq (x : W.sky A) : size x = size (x 1) := Tits.size_eq x
lemma len_eq (x : W.sky A) : len x = len (x 1) := rfl
lemma le_iff {x y : W.sky A} : x ≤ y ↔ ∀ t, x t ≤ y t := .rfl
lemma tight_iff (x : W.sky A) : Tight x ↔ Tight (x 1) := Tits.tight_iff x
lemma shift_apply (x : W.sky A) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (shift x r) t = shift (x t) (t * r) := Tits.shift_apply x r ht
lemma anchor_apply (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (anchor r : W.sky A) t = anchor (t * r) := shift_apply 0 r ht
lemma dil_apply {r : ℝ} (hr : 0 ≤ r) (x : W.sky A) (t : ℝ) :
    (dil r x) t = x (r * t) := Tits.dil_apply hr x t
lemma center_iff (x : W.sky A) : Center x ↔ Center (x 1) := by
  unfold Center
  rw [size_eq, size_eq x, ten_apply]
end Sky

instance [TrivialCenter W] : TrivialCenter W.sky where
  center x hx := (Sky.center_iff x).mpr (TrivialCenter.center _ hx)

variable [Copies F] [Blocks W]

instance : BlockData W.sky where
  stack I _ x :=
    { path := fun t => stack I (fun i => x i t)
      isRay := isRay_of_radial fun _ _ _ hs hst => by
        rw [← stack_chord]
        exact stack_congr I fun i => (Tits.isRay (x i)).chord_fraction hs hst
      nonpos := fun _ ht => by
        exact (stack_congr I fun i => Tits.nonpos (x i) ht).trans (stack_zero I) }
  mix I _ g x :=
    { path := fun t => mix I g (x t)
      isRay := by
        intro s t hs ht
        rw [dist_mix, dist_mix]
        exact Tits.isRay x hs ht
      nonpos := fun _ ht => by rw [Tits.nonpos x ht, mix_zero] }

@[simp] lemma Sky.stack_apply (I : Slots) (x : I → W.sky A) (t : ℝ) :
    (stack I x) t = stack I (fun i => x i t) := rfl

@[simp] lemma Sky.mix_apply (I : Slots) (g : I.GLQ) (x : W.sky (F.copy I ▣ A)) (t : ℝ) :
    (mix I g x) t = mix I g (x t) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Heads.gmix (I : Slots) {x : ℝ → W (F.copy I ▣ A)}
    {a : W.sky (F.copy I ▣ A)} (hx : Heads x a) (g : I.GLQ) :
    Heads (fun t => mix I g (x t)) (mix I g a) := by
  simp only [Heads, Sky.mix_apply, dist_mix]; exact hx

private lemma dist_stack_scale_tends (I : Slots) {x y : I → ℝ → W A} {d : I → ℝ}
    (h : ∀ i, Tendsto (fun t => dist (x i t) (y i t) / t) atTop (𝓝 (d i))) :
    Tendsto (fun t =>
      (dist (stack I (fun i => x i t)) (stack I (fun i => y i t)) / t)^2) atTop
      (𝓝 ((∑ i, d i ^ 2) / Fintype.card I)) := by
  refine ((tendsto_finsetSum _ fun i _ => (h i).pow 2).div_const _).congr fun t => ?_
  simp only [div_pow, dist_stack]
  rw [← Finset.sum_div, div_right_comm]

lemma Sky.heads_stack (I : Slots) {x : I → ℝ → W A} {a : I → W.sky A}
    (hx : ∀ i, Heads (x i) (a i)) :
    Heads (fun t => stack I (fun i => x i t)) (stack I a) := by
  have h := (dist_stack_scale_tends I hx).sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_div, Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Real.sqrt_sq (div_nonneg dist_nonneg ht)

lemma Sky.heads_pair {x y : ℝ → W A} {a b : W.sky A}
    (hx : Heads x a) (hy : Heads y b) :
    Heads (fun t => x t ⊕ᵍ y t) (a ⊕ᵍ b) := by
  refine (heads_stack Slots.two (x := fun | false => x | true => y)
    (a := fun | false => a | true => b) ?_).congr' (.of_forall fun t => ?_)
  · rintro (_|_) <;> assumption
  · apply stack_congr
    rintro (_|_) <;> rfl

@[simp] lemma Sky.pair_apply (x y : W.sky A) (t : ℝ) :
    (x ⊕ᵍ y) t = x t ⊕ᵍ y t := by
  rw [pairStack, stack_apply]
  apply stack_congr
  rintro (_|_) <;> rfl

@[simp] lemma Sky.shear_apply (x y : W.sky A) (t : ℝ) :
    (shear x y) t = shear (x t) (y t) := by
  simp only [shear, mix_apply, pair_apply]

lemma Sky.stack_only_apply (I : Slots) (i : I) (x u : W.sky A) (t : ℝ) :
    (stack I (I.only i x u)) t = stack I (I.only i (x t) (u t)) := by
  rw [stack_apply]
  apply stack_congr
  intro j
  by_cases h : j = i <;> simp [Slots.only, h]

instance : Blocks W.sky where
  stack_inf I _ x y :=
    (Sky.heads_stack I fun i => Tits.heads_inf (x i) (y i)).tie
      (Tits.heads_inf (stack I x) (stack I y)) fun _ => Blocks.stack_inf ..
  stack_sup I _ x y :=
    (Sky.heads_stack I fun i => Tits.heads_sup (x i) (y i)).tie
      (Tits.heads_sup (stack I x) (stack I y)) fun _ => Blocks.stack_sup ..
  stack_shift I _ x s := Sky.ext fun t =>
    Blocks.stack_shift I (fun i => x i t) (max t 0 * s)
  dist_stack I _ x y := by
    apply tendsto_nhds_unique ((Tits.tends (stack I x) (stack I y)).pow 2)
    exact dist_stack_scale_tends I (fun i => Tits.tends (x i) (y i))
  stack_const I _ x := Sky.ext fun t => Blocks.stack_const I (x t)
  stack_ten I _ _ x y := Sky.ext fun t => Blocks.stack_ten I (fun i => x i t) (y t)
  ctrl_stack I _ _ g x := Sky.ext fun t => Blocks.ctrl_stack I g (fun i => x i t)
  perm_stack I J _ g x := Sky.ext fun t => Blocks.perm_stack I J g (fun i => x i t)
  fuse_stack I J _ x := Sky.ext fun t => Blocks.fuse_stack I J (fun i j => x i j t)
  mix_id I _ x := Sky.ext fun t => Blocks.mix_id I (x t)
  mix_trans I _ g h x := Sky.ext fun t => Blocks.mix_trans I g h (x t)
  mix_inf I _ g x y :=
    ((Tits.heads_inf x y).gmix I g).tie
      (Tits.heads_inf (mix I g x) (mix I g y)) fun _ => Blocks.mix_inf ..
  mix_shift I _ g x s := Sky.ext fun t =>
    Blocks.mix_shift I g (x t) (max t 0 * s)
  dist_mix I _ g x y :=
    tendsto_nhds_unique_of_eventuallyEq (Tits.tends ..) (Tits.tends ..)
      (.of_forall fun t => congrArg (· / t) (Blocks.dist_mix I g (x t) (y t)))
  mix_act I _ _ g e x := Sky.ext fun t => Blocks.mix_act I g e (x t)
  mix_ten I _ _ g x y := Sky.ext fun t => Blocks.mix_ten I g (x t) (y t)
  mix_const I _ g x := Sky.ext fun t => Blocks.mix_const I g (x t)
  mix_only I _ g i j hg x u h := Sky.ext fun t => by
    rw [Sky.mix_apply, Sky.stack_only_apply, Sky.stack_only_apply]
    exact Blocks.mix_only I g i j hg (x t) (u t) (Sky.le_iff.mp h t)
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    have hm (t : ℝ) := Blocks.shear_elim (x t) (y t) (u t) (v t)
      (Sky.le_iff.mp h₁ t) (Sky.le_iff.mp h₂ t) (Sky.le_iff.mp h₃ t) (Sky.le_iff.mp h₄ t)
    constructor
    · refine (Tits.heads_inf (shear x y) (v ⊕ᵍ u)).tie
        (Sky.heads_pair (Tits.heads_inf x y) (Tits.heads u)) fun t => ?_
      rw [Sky.shear_apply, Sky.pair_apply]
      exact (hm t).1
    · refine (Tits.heads_sup (shear x y) (v ⊕ᵍ u)).tie
        (Sky.heads_pair (Tits.heads v) (Tits.heads_sup x y)) fun t => ?_
      rw [Sky.shear_apply, Sky.pair_apply]
      exact (hm t).2

end OAI.NumberTheory.HeckeWeil.G
