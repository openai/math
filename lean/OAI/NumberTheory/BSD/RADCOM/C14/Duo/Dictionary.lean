module
public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Link
public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Split
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect

/-!
# Duo ↔ Loom dictionary

Every rectangle perpendicular factors as the vertical rectangle raised
from its subbox times the horizontal rectangle. Then perpendicular of
a cone = cone by reindexing depth tuples.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C14.Duo
open Sheet Coh Cones Arr Ob Cut
open Finset (univ)

section
variable {W : Coh} [W.Here] {d : ℕ} {Λ : Type}
  {V : Vt W d Λ} {H : Hz W d Λ} [BackAPI]

omit [W.Here] [BackAPI] in
lemma fjoin_cross (X Y : W.G.Ob) (s : Finset (Fin d)) (U : W.G.Cut)
    (f g : Fin d → W.G.Cut) :
    fjoin (U * Y.full) s (fun i => f i * Y.full ⊔ X.full * g i) =
    X.cross Y (U ⊔ fjoin ⊥ s f) (fjoin ⊥ s g) := by
  rw [← fjoin_sup_left, sup_bot_eq]
  induction s using Finset.induction_on with
  | empty => rw [fjoin_empty, fjoin_empty, fjoin_empty, cross_bot_right]
  | insert _ _ _ ih =>
    rw [fjoin_insert, fjoin_insert, fjoin_insert, ih, cross_sup_sup]
    rfl

variable (hv : V.Good)
include hv

variable {l : Loom W Λ} {y z : Fin d → ℕ} (link : Link V H l y z)

include link

lemma flexible {A B : Box} (ab : A ≤ B) (w) (r : Sites d Λ) (x : Depth d)
    (P : Fin d → W.G.Cut) (hP : ∀ i, P i ≤ (W.η.ob H.E).full) :
    (W.η.ob (l.obj B w)).perp
      (fjoin ((l.net B w).box A) univ fun i =>
        (l.net B w).y (y i) (r i) (x i) ⊔ (W.η.ob (l.R.S B w)).full * P i) =
    V.raised r x A B w * (W.η.ob H.E).perp (fjoin ⊥ univ P) := by
  let R := W.η.arr (V.D.Y.res B A w)
  have eq : R.back = V.D.up A B w := (W.Harr_back _).symm
  have ty : R :ₒ W.η.ob (V.D.S B w) ⟶ W.η.ob (V.D.S A w) :=
    by
    have := hv.drum.rf.valid.res B A w
    unfold R Drum.S
    wt
  dsimp only [Loom.obj, Loom.net]
  rw [← link.rf, ← link.hz]
  change (W.η.ob (V.D.S B w * H.E)).perp (fjoin (R.ker * _) _ (fun i =>
    _ ⊔ (W.η.ob (V.D.S B w)).full * P i)) = _
  rw [W.η.ob_mul (W.η.dom_all _) (W.η.dom_all _), fjoin_cross, perp_cross_mul]
  · rw [perp_sup, ty.perp_ker, eq, perp_fjoin, perp_bot, hv.raised_inf ab,
      (link.vert B w).rect r x]
    rfl
  · exact sup_le (by wt) (fjoin_le bot_le (fun i _ => (link.vert B w).le ..))
  · exact fjoin_le bot_le (fun i _ => hP i)

public lemma rect_dictionary
    (B : Box) (w : ℝ) (p : Pairing Λ) (s : Finset ℕ)
    (hs : s = univ.image y) (hp : ∀ i, p.j (y i) = z i)
    (r : Grant Λ) (hr : r.b ≤ B) :
    (W.η.ob (l.obj B w)).perp ((l.net B w).rect p s r) =
      V.raised (r.g ∘ y) (r.y ∘ y) r.b B w *
      H.rect (fun i => p.tag (y i) (r.g (y i))) (r.z ∘ y) := by
  rw [Net.rect, hs, fjoin_image]
  simp only [hp]
  refine (flexible hv link hr w (r.g ∘ y) (r.y ∘ y) (fun i =>
    l.packZ (z i) (p.tag (y i) (r.g (y i))) (r.z (y i))) (fun _ => link.horiz.le ..)).trans ?_
  rw [perp_fjoin, perp_bot, link.horiz.rect]
  rfl

public lemma vertical_dictionary
    (B : Box) (w : ℝ) (s : Finset ℕ) (hs : s = univ.image y)
    (r : ℕ → Λ) (x : ℕ → ℝ) :
    (W.η.ob (l.obj B w)).perp (fjoin ((l.net B w).box B) s (fun i =>
      (l.net B w).y i (r i) (x i))) =
      V.rect (r ∘ y) (x ∘ y) B w * (W.H H.E).full := by
  rw [hs, fjoin_image]
  have f := flexible hv link (A := B) le_rfl w (r ∘ y) (x ∘ y) (fun _ => ⊥) (fun _ => bot_le)
  have bot : fjoin (⊥ : W.G.Cut) (univ : Finset (Fin d)) (fun _ => ⊥) = ⊥ :=
    le_bot_iff.mp (fjoin_le le_rfl (fun _ _ => le_rfl))
  rw [hv.raised_self, bot, perp_bot] at f
  simp only [mul_bot_cut, sup_bot_eq] at f
  exact f

omit hv link

variable [AddCommGroup Λ] {s : Finset ℕ} (hs : s = univ.image y)
include hs

section
omit [BackAPI]

public lemma axes_forall {P : ℕ → Prop} :
    (∀ j ∈ s, P j) ↔ ∀ i, P (y i) := by simp [hs]

public lemma axes_sum (hinj : Function.Injective y) (f : ℕ → ℝ) :
    ∑ j ∈ s, f j = ∑ i, f (y i) := by rw [hs, Finset.sum_image hinj.injOn]

omit [AddCommGroup Λ] in
public lemma valid (B) (r : Grant Λ) :
    r.Valid B s ↔ r.b ≤ B ∧ 0 ≤ r.y ∘ y ∧ 0 ≤ r.z ∘ y := by
  constructor
  · rintro ⟨a,h,k⟩
    rw [axes_forall hs] at h k
    exact ⟨a,h,k⟩
  · rintro ⟨a,h,k⟩
    exact ⟨a, by rw [axes_forall hs]; exact h, by rw [axes_forall hs]; exact k⟩

omit hs in
public lemma grant (hinj : Function.Injective y)
    (A : Box) (g : Sites d Λ) (x z : Depth d) :
    ∃ r : Grant Λ, r.b = A ∧ r.g ∘ y = g ∧ r.y ∘ y = x ∧ r.z ∘ y = z :=
  ⟨⟨A, Function.extend y g (fun _ => 0), Function.extend y x (fun _ => 0),
    Function.extend y z (fun _ => 0)⟩, rfl, funext (hinj.extend_apply g (fun _ => 0)),
    funext (hinj.extend_apply x (fun _ => 0)), funext (hinj.extend_apply z (fun _ => 0))⟩

omit [AddCommGroup Λ] in
lemma allows (hinj : Function.Injective y) (B) (r : Grant Λ) (e k) :
    (r.Valid B s ∧ (Test.const s e k).Allows r) ↔
    r.b ≤ B ∧ Allows e k r.b (r.y ∘ y) (r.z ∘ y) := by
  simp only [valid hs, Test.Allows, Grant.cost, Test.s_const, axes_sum hs hinj,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact ⟨fun ⟨⟨a,x,z⟩,h⟩ => ⟨a,x,z,h⟩, fun ⟨a,x,z,h⟩ => ⟨⟨a,x,z⟩,h⟩⟩

end

include hv link

variable {p : Pairing Λ} {g : Sites d Λ}
    (hp : ∀ i, p.j (y i) = z i)
    (hg : ∀ i r, p.tag (y i) r = r + g i)
include hp hg

public lemma rect_tag
    {B : Box} (w) (r : Grant Λ) (hr : r.b ≤ B) :
    (W.η.ob (l.obj B w)).perp ((l.net B w).rect p s r) =
      V.raised (r.g ∘ y) (r.y ∘ y) r.b B w *
      H.rect (r.g ∘ y + g) (r.z ∘ y) := by
  rw [rect_dictionary hv link B w p s hs hp r hr]
  simp only [hg]
  rfl

omit hv link hs hp hg [AddCommGroup Λ] in
public lemma perp_span (l : Loom W Λ) (B : Box) (w) (p : Pairing Λ) (s)
    (ok : Grant Λ → Prop) :
    Spans ((W.η.ob (l.obj B w)).perp ((l.net B w).span p s ok))
      (fun P => ∀ r, ok r → P ((W.η.ob (l.obj B w)).perp ((l.net B w).rect p s r))) :=
  perp_infimum _ {r | ok r} _

public lemma cone_dictionary (hh : H.Good) (B w e k) :
    (W.η.ob (l.obj B w)).perp ((l.net B w).cone B p (.const s e k)) =
      Duo.cone V H g e k B w := by
  apply eq_of_forall_ge_iff
  intro Y
  rw [Net.cone, Test.s_const, (perp_span ..).le_iff, (cone_spans hv hh ..).le_iff]
  simp only [allows hs link.y_inj]
  constructor
  · intro h A r x z sub a
    obtain ⟨t,rfl,rfl,rfl,rfl⟩ := grant link.y_inj A r x z
    rw [← rect_tag hv link hs hp hg w t sub]
    exact h t ⟨sub,a⟩
  · rintro h r ⟨sub,a⟩
    rw [rect_tag hv link hs hp hg w r sub]
    exact h _ _ _ _ sub a

end

public theorem api [BackAPI] [DrumAPI] : API where
  rect hv _ link := rect_dictionary hv link
  cone hv hh link _ _ _ _ hs hp _ hg _ _ := cone_dictionary hv link hs hp hg hh ..
  sheetwise hv hh := sheetwise hv hh

end OAI.NumberTheory.BSD.RADCOM.C14.Duo
