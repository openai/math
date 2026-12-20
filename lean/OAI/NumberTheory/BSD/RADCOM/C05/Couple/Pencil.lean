module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Mark
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Rigidity
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Two-pencil estimate for pieces

Condition by an x-marker pencil, in the first slot.
By considering the quotient by this subgrid, either
of the following passes down through a y-marker pencil
(in the second slot):

* membership in the piece (both y multiples belong at target),
* containment of high-grade images via this membership test.

Thus codimension of the piece is controlled by contributions
of any y pencil, modulo that piece at the target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G P Q : Face} {A B H : HMat ℕ}

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ} {D : Duo T} {s : Shape k}

namespace Couple.Duo

/-- A marker pencil. -/
structure Sharp (D : Duo T) (s : Shape k) : Prop where
  allows : s.Allows D.grade
  step : D.grade.Step
  pen : T.Pencil D.grade D.x D.y

theorem Sharp.valid (d : D.Sharp s) : D.Valid s :=
  ⟨d.allows,d.pen.left,d.pen.right⟩

theorem Sharp.mono (d : D.Sharp s) {s' : Shape k} (f : s.Fits s') :
    D.Sharp s' :=
  ⟨d.allows.mono f,d.step,d.pen⟩

theorem exists_sharp (T : Tower) [T.Laws] (h : s.Allows H) (step : H.Step) :
    ∃ D : Duo T, D.Sharp s ∧ D.grade = H := by
  obtain ⟨x,y,p⟩ := T.exists_pencil step
  exact ⟨⟨H,x,y⟩,⟨h,step,p⟩,rfl⟩

end Couple.Duo

namespace Grid

private theorem rk_pb [C.Length] {f g h k : C.Arr} (p : IsPullback f g h k) :
    len (k.im ⊔ h.im) = f.tgt.rk + g.tgt.rk - f.src.rk := by
  have r := p.exact.rk_eq
  rw [p.mono.len_eq, Arr.src_pair, Arr.tgt_pair, Ob.rk_plus] at r
  rw [r, add_sub_cancel_left, ← Arr.len_im,
    Arr.im_copair (by rw [Arr.tgt_neg, p.right]), Arr.im_neg, sup_comm]

private theorem two_le [C.Length] {X : C.Ob} {f g : C.Arr} {P U Z : C.Cut}
    (hf : f.src = X) (hg : g.src = X)
    (ranges : f.im ⊔ g.im ≤ Z) (uz : U ≤ Z)
    (joint : ∀ x ∈ X.full, f x ∈ U → g x ∈ U → x ∈ P) :
    X.rk - len P ≤ 2 * (len Z - len U) := by
  have le : f.comap U ⊓ g.comap U ≤ P := by
    intro x h
    rw [Cut.mem_inf,Arr.mem_comap,Arr.mem_comap,hf] at h
    exact joint x h.1.1 h.1.2 h.2.2
  refine (sub_le_gap X.full P).trans ((gap_anti_right _ le).trans ?_)
  have t := gap_inf_le f.src.full g.src.full (f.comap U) (g.comap U)
  rw [← f.gap_map le_rfl, ← g.gap_map le_rfl, ← Arr.im, ← Arr.im, hf,hg,inf_idem] at t
  conv_rhs => rw [two_mul, ← inf_eq_right.mpr uz, ← gap_eq]
  exact t.trans (add_le_add (gap_mono_left (le_sup_left.trans ranges) _)
    (gap_mono_left (le_sup_right.trans ranges) _))

variable [Ambient C] [T.Laws] [SectionsTheory]

namespace IsGrid

local notation "V" => W.sections s
variable (g : W.IsGrid s false m) (a : s.Valid false A)
include g a

theorem len_marked (d : D.Sharp s) :
    len (W.marked s A D) =
      2 * W.vol s ∅ (A-D.grade) - W.vol s ∅ (A-D.grade-D.grade) := by
  have b := (a.sub_mark d.allows).sub_mark d.allows
  have p := g.sections_regular.markLex s.face_empty b d.allows d.step d.pen
  rw [sub_add_cancel] at p
  have f := g.mark_on (a.sub_mark d.allows) d.allows d.pen.left
  have g' := g.mark_on (a.sub_mark d.allows) d.allows d.pen.right
  rw [marked, rk_pb p, f.src, f.tgt, g'.tgt, two_mul, vol, vol]

theorem high_mem (d : D.Sharp s) (h : s.Allows H)
    (high : ∃ r : ℝ, 2 < r ∧ r • D.grade ≤ H)
    {z} (hz : z ∈ T.H H) (x) :
    (V).mark ∅ H A z x ∈ W.marked s (A+H) D := by
  obtain ⟨u,hu,v,hv,rfl⟩ := T.pencil_lift d.pen d.step hz high
  have hvld := h.sub d.allows
  have ml := g.sections_regular.mark s.face_empty
  have xu := T.mul_mem hu d.pen.left
  have yv := T.mul_mem hv d.pen.right
  rw [mul_comm, sub_add_cancel] at xu yv
  rw [ml.add a h xu yv, Arr.add_apply ((ml.on a h xu).par (ml.on a h yv))]
  have e := ml.mul a hvld d.allows hu d.pen.left
  have f := ml.mul a hvld d.allows hv d.pen.right
  rw [sub_add_cancel, ← add_sub_assoc] at e f
  rw [e, f, Arr.comp_apply, Arr.comp_apply]
  exact Cut.add_mem_sup (Arr.apply_mem_im ..) (Arr.apply_mem_im ..)

theorem marked_high (d : D.Sharp s) {Z : Duo T} (z : Z.Valid s)
    (h : s.Allows H) (high : ∃ r : ℝ, 2 < r ∧ r • D.grade ≤ Z.grade + H)
    {u} (hu : u ∈ T.H H) :
    ((V).mark ∅ H A u).map (W.marked s A Z) ≤ W.marked s (A+H) D := by
  have b := a.sub_mark z.allows
  have step {v} (hv : v ∈ T.H Z.grade) :
      ((V).mark ∅ H A u ⊚ (V).mark ∅ Z.grade (A-Z.grade) v).im ≤ W.marked s (A+H) D := by
    rintro _ ⟨x,-,rfl⟩
    have e := (g.sections_regular.mark s.face_empty).mul b z.allows h hv hu
    rw [sub_add_cancel] at e
    have uv : u*v ∈ T.H (Z.grade + H) := mul_comm v u ▸ T.mul_mem hv hu
    simpa only [e, ← add_assoc, sub_add_cancel] using
      g.high_mem b d (z.allows.add h) high uv x
  rw [marked, Arr.map_sup, ← Arr.im_comp, ← Arr.im_comp]
  exact sup_le (step z.left) (step z.right)

end IsGrid

variable [HMat.RegionTheory]

omit [SectionsTheory] in
private theorem IsGrid.joint_test (g : W.IsGrid s false m)
    {n U} (u : W.StableGrid s false n U)
    (p : s.Node Q) (a : s.Valid false A) (d : D.Sharp s)
    (hx : x ∈ (W.X Q A).full)
    (h₁ : W.mark Q D.grade A D.x x ∈ U Q (A+D.grade))
    (h₂ : W.mark Q D.grade A D.y x ∈ U Q (A+D.grade)) :
    x ∈ U Q A := by
  have k {B} (b : s.Valid false B) : (W.proj U Q B).ker = U Q B :=
    Ob.ker_proj (u.le p b)
  have hom := u.proj g.typed
  have z := u.quot g
  rw [← k a,Arr.mem_ker,(hom.on p a).src]
  refine ⟨hx,?_⟩
  rw [← Cut.mem_bot, ← (z.markLex p a d.allows d.step d.pen).ker]
  have t {v} (hv : v ∈ T.H D.grade) (h : W.mark Q D.grade A v x ∈ U Q (A+D.grade)) :
      W.proj U Q A x ∈ ((W.quot U).mark Q D.grade A v).ker := by
    rw [Arr.mem_ker, ((z.mark p).on a d.allows hv).src,
      ← Arr.comp_apply, ← hom.mark p a d.allows hv]
    rw [← k (a.add_mark d.allows), Arr.mem_ker] at h
    exact ⟨(hom.on p a).apply_mem _,h.2⟩
  exact ⟨t d.pen.left h₁, t d.pen.right h₂⟩

namespace Sound

local notation "V" => W.sections (Slot.shape (L+R))

variable (g : W.Sound (L+R)) (q : R.shape.Point Q)
    (b : R.shape.Valid false B)
    (d : D.Fits L) {J : Duo T} (j : J.Sharp R.shape)

include g q b d j

theorem piece_test
    (hx : x ∈ ((V).X ∅ (L.width+B)).full)
    (h₁ : (V).mark ∅ J.grade (L.width+B) J.x x ∈ W.piece L R.shape (B+J.grade) Q D)
    (h₂ : (V).mark ∅ J.grade (L.width+B) J.y x ∈ W.piece L R.shape (B+J.grade) Q D) :
    x ∈ W.piece L R.shape B Q D := by
  obtain ⟨_,U,u,e⟩ := g.exists_reads d
  rw [g.mem_piece q b, ← e.point q b]
  have tgt := b.add_mark j.allows
  have p := (g.ind.apart.point g.ind.left.point q).node
  have a := L.valid_width.add_add b
  have t {v} (hv : v ∈ T.H J.grade)
      (h : (V).mark ∅ J.grade (L.width+B) v x ∈ W.piece L R.shape (B+J.grade) Q D) :
      W.mark (L.anchor ∪ Q) J.grade (L.width+B) v
        ((V).res ∅ (L.anchor ∪ Q) (L.width+B) x) ∈ U Q (B+J.grade) := by
    have r := g.eval_mark p (L.valid_width.add_add tgt)
      (j.allows.mono (Shape.fits_add_right ..)) hv
    rw [add_sub_assoc, add_sub_cancel_right] at r
    rw [← Arr.comp_apply, ← r, e.point q tgt]
    exact ((g.mem_piece q tgt).mp h).2
  exact ⟨hx, g.after.joint_test u q.node b j
    ((g.res_node (L+R).shape.face_empty p (Face.refines_empty _) a).apply_mem _)
    (t j.pen.left h₁) (t j.pen.right h₂)⟩

omit j in
/-- Any high-enough duo has both images contained in the piece. -/
theorem piece_high (ds : D.Sharp L.shape)
    {Z : Duo T} (z : Z.Valid (L+R).shape)
    (h : R.shape.Allows H) (step : H.Step)
    (high : ∃ r : ℝ, 2 < r ∧ r • D.grade ≤ Z.grade + H) :
    W.marked (L+R).shape (L.width+B) Z ≤ W.piece L R.shape B Q D := by
  obtain ⟨J,j,rfl⟩ := Duo.exists_sharp T h step
  intro x hx
  have a := L.valid_width.add_add b
  have t {v} (hv : v ∈ T.H J.grade) :
      (V).mark ∅ J.grade (L.width+B) v x ∈ W.piece L R.shape (B+J.grade) Q D := by
    apply g.marked_le_piece q (b.add_mark h) d.toValid
    rw [← add_assoc]
    exact g.marked_high a (ds.mono (Shape.fits_add_left ..)) z
      (h.mono (Shape.fits_add_right ..)) high hv ⟨x,hx,rfl⟩
  exact g.piece_test q b d j (g.marked_le a z hx) (t j.pen.left) (t j.pen.right)

/-- Two-pencil estimate: suppose that at target width, the ranges of the
y pencil are contained in cut Z, and its sub-cut U is contained in the
x pencil's piece. Then the piece at source has codimension ≤ 2 |Z/U|. -/
theorem two_pencil {U Z : C.Cut}
    (ranges : W.marked (L+R).shape (L.width+(B+J.grade)) J ≤ Z)
    (uz : U ≤ Z)
    (u : U ≤ W.piece L R.shape (B+J.grade) Q D) :
    W.vol (L+R).shape ∅ (L.width+B) - len (W.piece L R.shape B Q D)
      ≤ 2 * (len Z - len U) := by
  have on {v} := (g.sections_regular.mark (L+R).shape.face_empty).on (L.valid_width.add_add b)
    (j.allows.mono (Shape.fits_add_right ..)) (s := v)
  rw [marked, add_sub_assoc, add_sub_cancel_right] at ranges
  exact two_le (on j.pen.left).src (on j.pen.right).src ranges uz
    (fun _ hx h₁ h₂ => g.piece_test q b d j hx (u h₁) (u h₂))

end Sound
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
