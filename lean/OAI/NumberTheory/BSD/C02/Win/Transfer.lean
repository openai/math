module
public import OAI.NumberTheory.BSD.C02.Win.Window
public import OAI.NumberTheory.BSD.C02.Win.Laws

/-!
# Transfer across limiting constructions

`WindowTransfer` is a criterion for a new web to inherit window properties
from a family of webs (at fixed base registers). `WebTransfer` is for use
when the frame is constant.

Think of a point of the new web as represented by a sequence, write
`lim u x` if `u` represents `x`. Requirements as follows:

* every point is represented, a sequence represents at most one point
* compatibility with all lattice and copy operations
* stack reflection: if stacked sequences jointly represent a point, the
  sequences individually represent points (the given point is then their
  stack)

For different frames we ask only about one base register and its copies.
In this setting apply separately at every base register, and add the mix
coherence requirement separately.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win

variable {ι : Type*}

/-- Points as limits of sequences. -/
structure LatTransfer (X : Type*) [Lattice X] (Y : ι → Type*) [∀ i, Lattice (Y i)] where
  lim : (∀ i, Y i) → X → Prop
  lift (x) : ∃ u, lim u x
  unique {u x y} : lim u x → lim u y → x = y
  inf {u v x y} : lim u x → lim v y → lim (fun i => u i ⊓ v i) (x ⊓ y)
  sup {u v x y} : lim u x → lim v y → lim (fun i => u i ⊔ v i) (x ⊔ y)

namespace LatTransfer

variable {X : Type*} [Lattice X] {Y : ι → Type*} [∀ i, Lattice (Y i)]
variable (T : LatTransfer X Y)

lemma mono {u v x y} (hx : T.lim u x) (hy : T.lim v y) (h : u ≤ v) : x ≤ y := by
  have e := T.inf hx hy
  change T.lim (u ⊓ v) _ at e
  rw [inf_eq_left.mpr h] at e
  exact inf_eq_left.mp (T.unique e hx)

lemma lift_pair {x y : X} (h : x ≤ y) :
    ∃ u v, u ≤ v ∧ T.lim u x ∧ T.lim v y := by
  obtain ⟨u, hu⟩ := T.lift x
  obtain ⟨v, hv⟩ := T.lift y
  exact ⟨u ⊓ v, v, inf_le_right, inf_eq_left.mpr h ▸ T.inf hu hv, hv⟩

lemma lift_between {u v x y} (hx : T.lim u x) (hy : T.lim v y) (h : u ≤ v)
    {z : X} (hxz : x ≤ z) (hzy : z ≤ y) :
    ∃ w, u ≤ w ∧ w ≤ v ∧ T.lim w z := by
  obtain ⟨w, hw⟩ := T.lift z
  have e := T.inf (T.sup hx hw) hy
  rw [sup_eq_right.mpr hxz, inf_eq_left.mpr hzy] at e
  exact ⟨(u ⊔ w) ⊓ v, le_inf le_sup_left h, inf_le_right, e⟩

end LatTransfer

variable {F : Frame} [Copies F] {G : ι → Frame} [∀ i, Copies (G i)]

section

variable (W : Web F) [Lat W] [Blocks W]
variable (V : ∀ i, Web (G i)) [∀ i, Lat (V i)] [∀ i, Blocks (V i)]

structure WindowTransfer (A : F) (D : ∀ i, G i) where
  t : LatTransfer (W A) (fun i => V i (D i))
  c (I : Slots) : LatTransfer (W (F.copy I ▣ A)) (fun i => V i ((G i).copy I ▣ D i))
  lim_mix (I g) {u x} (h : (c I).lim u x) :
    (c I).lim (fun i => mix I g (u i)) (mix I g x)
  lim_perm (I J e) {u x} (h : (c I).lim u x) :
    (c J).lim (fun i => ((G i).perm I J e ⊠ᵍ (G i).id _) ▷ᵍ u i)
      ((F.perm I J e ⊠ᵍ F.id _) ▷ᵍ x)
  lim_stack (I : Slots) {u : ∀ i, I → V i (D i)} {x : I → W A}
    (h : ∀ a, t.lim (fun i => u i a) (x a)) :
    (c I).lim (fun i => stack I (u i)) (stack I x)
  stack_reflect (I : Slots) {u : ∀ i, I → V i (D i)} {x}
    (h : (c I).lim (fun i => stack I (u i)) x) :
    ∀ a, ∃ y, t.lim (fun i => u i a) y
  lim_block (I J : Slots) {u : ∀ i, I → V i ((G i).copy J ▣ D i)}
      {x : I → W (F.copy J ▣ A)}
    (h : ∀ a, (c J).lim (fun i => u i a) (x a)) :
    (c (I.prod J)).lim (fun i => block I J (u i)) (block I J x)
  block_reflect (I J : Slots) {u : ∀ i, I → V i ((G i).copy J ▣ D i)} {x}
    (h : (c (I.prod J)).lim (fun i => block I J (u i)) x) :
    ∀ a, ∃ y, (c J).lim (fun i => u i a) y

end

variable {W : Web F} [Lat W] [Blocks W]

namespace WindowTransfer

variable {V : ∀ i, Web (G i)} [∀ i, Lat (V i)] [∀ i, Blocks (V i)]
variable {A : F} {D : ∀ i, G i}
variable (T : WindowTransfer W V A D)

lemma diag_lim (I : Slots) {u x} (h : T.t.lim u x) :
    (T.c I).lim (fun i => diag I (u i)) (diag I x) :=
  T.lim_stack I (fun _ => h)

lemma only_lim (I : Slots) (a : I) {u v x y} (hx : T.t.lim u x) (hy : T.t.lim v y) :
    (T.c I).lim (fun i => stack I (I.only a (u i) (v i))) (stack I (I.only a x y)) := by
  refine T.lim_stack I fun b => ?_
  by_cases e : b = a
  · simpa [Slots.only, e] using hx
  · simpa [Slots.only, e] using hy

variable [∀ i, Windows (V i)]

include T in
lemma axis (I : Slots) (a : I) {x y : W A} {z : W (F.copy I ▣ A)}
    (lo : diag I x ≤ z) (hi : z ≤ stack I (I.only a y x)) :
    ∃ r, stack I (I.only a r x) = z := by
  have hxy : x ≤ y := by simpa [Slots.only] using (stack_le_iff ..).mp (lo.trans hi) a
  obtain ⟨u, v, h, hx, hy⟩ := T.t.lift_pair hxy
  have hd (i) : diag I (u i) ≤ stack I (I.only a (v i) (u i)) := by
    apply stack_mono
    intro b
    unfold Slots.only
    split
    · exact h i
    · exact le_rfl
  obtain ⟨w, lo', hi', hw⟩ :=
    (T.c I).lift_between (T.diag_lim I hx) (T.only_lim I a hy hx) hd lo hi
  choose r hr using fun i => Windows.axis I a (lo' i) (hi' i)
  rw [← funext hr] at hw
  obtain ⟨p, hp⟩ := T.stack_reflect I hw a
  have hp' : T.t.lim r p := by simpa [Slots.only] using hp
  exact ⟨_, (T.c I).unique (T.only_lim I a hp' hx) hw⟩

section intervals

variable {x y : W A} (h : x ≤ y)
variable {u v : ∀ i, V i (D i)} (k : u ≤ v)
variable (hx : T.t.lim u x) (hy : T.t.lim v y)
include hx hy

omit hy [∀ i, Windows (V i)] in
lemma axis_lim (I J : Slots) (a : I)
    {z : box h J} {w : ∀ i, box (k i) J}
    (hz : (T.c J).lim (fun i => (w i).val) z.val) :
    (T.c (I.prod J)).lim
      (fun i => ((box (k i)).axis I J a (w i)).val)
      ((box h).axis I J a z).val := by
  simp only [val_axis]
  refine T.lim_block I J fun b => ?_
  by_cases e : b = a
  · simpa [Slots.only, e] using hz
  · simpa [Slots.only, e] using T.diag_lim J hx

lemma slice_lim (I J : Slots) (a : I)
    {z : box h (I.prod J)} {w : ∀ i, box (k i) (I.prod J)}
    (hz : (T.c (I.prod J)).lim (fun i => (w i).val) z.val) :
    (T.c J).lim
      (fun i => ((box (k i)).slice I J a (w i)).val)
      ((box h).slice I J a z).val := by
  let p (i) := (box (k i)).slice I J a (w i)
  let z' := z ⊓ (box h).axis I J a ⊤
  have hz' : (T.c (I.prod J)).lim
      (fun i => ((box (k i)).axis I J a (p i)).val) z'.val := by
    have e (i) := (box_linear (k i)).full.axis_slice I J a (w i)
    simp_rw [p, e]
    exact (T.c _).inf hz (T.axis_lim h k hx I J a (z := ⊤) (w := fun _ => ⊤) (T.diag_lim J hy))
  obtain ⟨r, hr⟩ : ∃ r, (T.c J).lim (fun i => (p i).val) r := by
    simp only [val_axis] at hz'
    simpa [Slots.only] using T.block_reflect I J hz' a
  let q : box h J :=
    ⟨r, (T.c J).mono (T.diag_lim J hx) hr (fun i => (p i).prop.1),
      (T.c J).mono hr (T.diag_lim J hy) (fun i => (p i).prop.2)⟩
  have he : (box h).axis I J a q = z' :=
    Subtype.ext ((T.c _).unique (T.axis_lim h k hx I J a (z := q) (w := p) hr) hz')
  rw [← (box_axisInj h).eq_slice he]
  exact hr

def intervalRel : Box.Rel (box h) (Box.pi (fun i => box (k i))) where
  r {I} z w := (T.c I).lim (fun i => (w i).val) z.val
  bot I := T.diag_lim I hx
  top I := T.diag_lim I hy
  inf h₁ h₂ := (T.c _).inf h₁ h₂
  sup h₁ h₂ := (T.c _).sup h₁ h₂
  mix I g _ _ h₁ := T.lim_mix I g h₁
  perm I J e _ _ h₁ := T.lim_perm I J e h₁
  block I J _ _ h₁ := T.lim_block I J h₁
  slice I J a z w hz := by
    simp_rw [Box.slice_pi _ (fun i => box_linear (k i))]
    exact T.slice_lim h k hx hy I J a hz

lemma covers : (T.intervalRel h k hx hy).Covers where
  eq h₁ h₂ := Subtype.ext ((T.c _).unique h₁ h₂)
  lift {I} z := by
    obtain ⟨w, lo, hi, hw⟩ :=
      (T.c I).lift_between (T.diag_lim I hx) (T.diag_lim I hy) (fun i => diag_mono I (k i))
        z.prop.1 z.prop.2
    exact ⟨fun i => ⟨w i, lo i, hi i⟩, hw⟩

end intervals

include T in
lemma linear [Box.HSP] {x y : W A} (h : x ≤ y) : (box h).Linear := by
  obtain ⟨u, v, k, hx, hy⟩ := T.t.lift_pair h
  exact (T.covers h k hx hy).linear (fun i => box_linear (k i))

end WindowTransfer

section fixed

/-- Transfer data on a fixed frame. -/
structure WebTransfer (W : Web F) [Lat W] [Blocks W] (V : ι → Web F)
    [∀ i, Lat (V i)] [∀ i, Blocks (V i)] where
  t (A : F) : LatTransfer (W A) (fun i => V i A)
  lim_act {A B} (g : A ⟶ᵍ B) {u x} (h : (t A).lim u x) :
    (t B).lim (fun i => g ▷ᵍ u i) (g ▷ᵍ x)
  lim_mix {A} (I g) {u x} (h : (t (F.copy I ▣ A)).lim u x) :
    (t _).lim (fun i => mix I g (u i)) (mix I g x)
  lim_stack {A} (I : Slots) {u : ∀ i, I → V i A} {x : I → W A}
    (h : ∀ a, (t A).lim (fun i => u i a) (x a)) :
    (t _).lim (fun i => stack I (u i)) (stack I x)
  stack_reflect {A} (I : Slots) {u : ∀ i, I → V i A} {x}
    (h : (t _).lim (fun i => stack I (u i)) x) :
    ∀ a, ∃ y, (t A).lim (fun i => u i a) y

namespace WebTransfer

variable {V : ι → Web F} [∀ i, Lat (V i)] [∀ i, Blocks (V i)]
variable (T : WebTransfer W V)

def window (A : F) : WindowTransfer W V A (fun _ => A) where
  t := T.t A
  c _ := T.t _
  lim_mix := T.lim_mix
  lim_perm _ _ _ := T.lim_act _
  lim_stack := T.lim_stack
  stack_reflect := T.stack_reflect
  lim_block I J _ _ h := T.lim_act (fuse I J A) (T.lim_stack I h)
  block_reflect I J _ _ h := by
    have h' := T.lim_act (fuse I J A)⁻¹ᵍ h
    simp [block] at h'
    exact T.stack_reflect I h'

include T in
theorem windows [Box.HSP] [∀ i, Windows (V i)] : Windows W where
  axis {A} := (T.window A).axis
  rep {A} _ _ h := ((T.window A).linear h).rep
  mix_fuse {A} I J g x := by
    obtain ⟨u, h⟩ := (T.t _).lift x
    have h' := T.lim_act (fuse I J A) (T.lim_mix I g h)
    simp_rw [Windows.mix_fuse I J g (u _)] at h'
    exact (T.t _).unique h' (T.lim_mix _ _ (T.lim_act _ h))

end WebTransfer
end fixed

end OAI.NumberTheory.BSD.C02.Win
