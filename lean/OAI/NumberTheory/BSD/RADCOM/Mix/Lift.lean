module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Interpolate
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointOps
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist

/-!
# Producing an interpolated action

Extend the costed horizontal action, integral with a twist on
the target, by the homomorphism-extension principle.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult Pen

variable {T : Tower} {W : Coh} {a : ℕ}

namespace Lift

variable (T W) [W.Coords] {d : HMat ℕ} {m : LitMult T.E} {c : ℝ}

/-- Costed marker arrow. -/
def front (d) (m : LitMult T.E) (c) (A) :=
  W.lift (W.horiz T.E (A + -d)) ((W.place none).shift c (W.horiz T.E A))
    (W.act T.E (A + -d) A m)

lemma front_on (d m c A) :
    front T W d m c A :ₒ W.horiz T.E (A + -d) ⟶
      (W.place none).shift c (W.horiz T.E A) := W.lift_on ..

variable {s : Finset ℕ} {A : HMat ℕ} [Coh.MarkerAPI]

lemma eta_front (h : Good d m c) (ha : A.PD s) (ha' : (A + -d).PD s) :
    W.η.arr (front T W d m c A) = W.act T.E (A + -d) A m :=
  (W.integral_act ha' ha (by simpa)).eta_lift

variable [T.Laws] [T.Levels] [T.Bridge] [Tower.BaseMultAPI]

lemma front_hom (h : Good d m c) (s) :
    ((W.marker T s).shift (-d)).Hom
      ((W.marker T s).tensL ((W.place none).line c)) (front T W d m c) where
  on _ := front_on ..
  natural {A B x} ha hb hx := by
    have hA : A.PD s := ha.2
    have hB : B.PD s := hb.2
    have hA' : (A + -d).PD s := ha.1.2
    have hB' : (B + -d).PD s := hb.1.2

    change (W.place none).shiftArr c (W.mark T A B x) ⊚ _ =
      _ ⊚ W.mark T (A + -d) (B + -d) x
    have := front_on T W d m c A
    have := front_on T W d m c B
    apply ((W.neutral_horiz T.E hB).bundle.shift (W.place none) c).ext
      (A := W.horiz T.E (A + -d)) (by wt) (by wt)
    rwₒ [W.η.arr_compT, W.η.arr_compT, Coh.Place.eta_shiftArr, W.eta_mark T hA hB hx,
      W.eta_mark T hA' hB' (by simpa), eta_front T W h hA hA', eta_front T W h hB hB',
      add_sub_add_right_eq_sub]
    exact W.act_central hA' hA hB' hB (by simp) ⟨c, by simpa⟩
      (by simpa using T.adm_baseMult (hB.allowed.sub hA.allowed) hx)

variable {T W} (M : Mix T W a) [M.Preliminary]
    [Pen.Laws] {b : Frame a} {Q : HMat ℕ}

lemma lift_hom (hq : b.Fits Q d) (h : Good d m c) :
    ∃ f, ((M.pen b).shift (-d)).Hom
      ((M.pen b).tensL ((W.place none).line c)) f ∧
      ∀ ⦃A B⦄, b.FitBox A B d →
        f (A+B) = front T W d m c A * (M.obj b.rear B).id := by
  let L := (W.place none).line c
  let F := W.marker T b.mark
  let R := M.pen b.rear
  have hf := W.marker_pd T b.mark
  have hr := M.ex hq.valid.apart.right
  have j := (M.product_marker hq.valid).toJoint
  have js : ((M.pen b).shift (-d)).Joint (F.shift (-d)) R := by
    rw [shift,j.supp]
    exact j.slice_fst hr.toWidths Finset.Subset.rfl _
  have box {A B} (k : b.FitBox A B d) :
      A ∈ (F.shift (-d)).dom ∩ (F.tensL L).dom ∧ B ∈ R.dom ∩ R.dom := by
    have : (A + -d).PD b.mark := by simpa [← sub_eq_add_neg] using k.src
    exact ⟨⟨⟨k.tgt.toWidth, this⟩, k.tgt⟩, k.rear.mem M, k.rear.mem M⟩
  obtain ⟨_,_,k,_⟩ := hq.above_box
  have loc : (F.shift (-d)).Located (F.tensL L) :=
    (hf.toEx.shift _).toDomain.located hf.toDomain
      ⟨_, (box k).1.1⟩ ⟨_, (box k).1.2⟩ rfl

  have loc' : R.Located R :=
    hr.toDomain.located hr.toDomain ⟨_, (box k).2.1⟩ ⟨_, (box k).2.2⟩ rfl
  obtain ⟨hom,eq⟩ := js.prodHom (j.tensL L)
    ((M.ex hq.valid).shift _).toAct
    ((M.ex hq.valid).toLex.tensL ((W.place none).bundle_line c).flat)
    loc loc' (front_hom T W h _) (Hom.refl _)
  exact ⟨_, hom, fun _ _ k => eq (box k).1 (box k).2⟩

lemma lift_piece (hq : b.Fits Q d) (h : Good d m c) :
    ∃ f, M.Piece b d m f ∧
      ∀ ⦃A⦄, b.Fits A d →
        W.Integral (M.obj b (A-d)) ((W.place none).shift c (M.obj b A)) (f A) := by
  obtain ⟨f,hom,box⟩ := lift_hom M hq h
  have mem {A} (k : b.Fits A d) :
      A ∈ ((M.pen b).shift (-d)).dom ∩
        ((M.pen b).tensL ((W.place none).line c)).dom :=
    ⟨⟨by rw [M.supp k.valid]; exact k.ok.width, by
      rw [← sub_eq_add_neg]; exact k.sub.mem M⟩, k.ok.mem M⟩
  have typed {A} (k : b.Fits A d) :
      f A :ₒ M.obj b (A + -d) ⟶ (W.place none).shift c (M.obj b A) :=
    hom.on (mem k)
  refine ⟨fun A => W.η.arr (f A), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A k
    have := typed k
    unfold go
    rw [sub_eq_add_neg]
    wt
  · intro A B x k l hx
    have := typed k
    have := typed l
    have nat :
        (W.place none).shiftArr c ((M.pen b).map A B x) ⊚ f A =
        f B ⊚ (M.pen b).map (A + -d) (B + -d) x :=
      hom.natural (mem k) (mem l) hx
    have g := congrArg W.η.arr nat
    rwₒ [W.η.arr_compT, W.η.arr_compT, Coh.Place.eta_shiftArr] at g
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact g

  · intro A B k
    have : (A + -d).PD b.mark := by simpa [← sub_eq_add_neg] using k.src
    unfold go
    rwₒ [box k, W.η.arr_mul, eta_front T W h k.tgt this, W.η.arr_idT, sub_eq_add_neg]
  · exact fun A k => W.integral_eta (M.bundle k.sub) ((M.bundle k.ok).shift _ _)
      (by rw [sub_eq_add_neg]; exact typed k)

omit [Coh.MarkerAPI] [T.Levels] [Tower.BaseMultAPI] in
/-- Total choice at one width, without picking a cost coherently. -/
lemma lift_at (b : Frame a) (d m Q) :
    ∃ g, (g :ₒ M.go b (Q-d) ⟶ M.go b Q) ∧
      ∀ f, M.Piece b d m f → b.Fits Q d → g = f Q := by
  by_cases h : ∃ f, M.Piece b d m f ∧ b.Fits Q d
  · obtain ⟨_, k, hq⟩ := h
    exact ⟨_, k.on hq, fun _ l => k.unique l⟩
  · exact ⟨(M.go b (Q-d)).zero (M.go b Q), by wt,
      fun f k hq => (h ⟨f,k,hq⟩).elim⟩

public theorem interpolate :
    ∃ N : Mix T W a, N.pen = M.pen ∧ N.Interpolated := by
  choose g typed eq using lift_at M
  let N : Mix T W a :=
    { pen := M.pen
      act := fun b P Q m => g b (Q-P) m Q
      act_typed := fun b P Q m => by simpa using typed b (Q-P) m Q }
  have p : N.Preliminary := by
    let l : N.Laws := { (inferInstance : M.Laws) with }
    let n : N.Linear := { (inferInstance : M.Linear) with }
    exact ⟨fun _ => M.pen_front⟩
  have val {b Q d m f} (k : M.Piece b d m f) (h : b.Fits Q d) :
      N.mult b Q d m = f Q := by
    change g b (Q - (Q-d)) m Q = _
    rw [sub_sub_cancel]
    exact eq _ _ _ _ _ k h
  refine ⟨N, rfl, ?_, ?_⟩
  · rintro b d m ⟨c,h⟩
    refine ⟨fun _ => N.mult_on .., ?_, ?_⟩
    · intro Q R x hq hr hx
      obtain ⟨f,k,-⟩ := lift_piece M hq h
      rw [val k hq, val k hr]
      exact k.natural hq hr hx
    · intro A B hf
      obtain ⟨f,k,-⟩ := lift_piece M hf.fits h
      exact (val k hf.fits).trans (k.box hf)
  · intro b Q d m c hq h
    obtain ⟨f,k,u⟩ := lift_piece M hq h
    rw [val k hq]; exact u hq

end Lift
end OAI.NumberTheory.BSD.RADCOM.Mix
