module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Left

/-!
# Raw base change

Left adjoint to étale pull has base change in every cartesian
square. By adjunction, right adjoint has base change against étale pull.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {A A' : Box X} {B B' : Box Y} {i : ℤ}
  (h : a ≫ f = g ≫ b)

-- Raw analogues of the operations in `DerivedBaseChange.lean`.
def shiftRawCart : ((pull f A).raw B).Hom ((pull g (pull b A)).raw (pull a B)) :=
  (closed_reqTo (congrArg (fun k ↦ pull k A) h.symm)).pre.comp (rp a)

def shiftRawCocart : (B.raw (pull f A)).Hom ((pull a B).raw (pull g (pull b A))) :=
  (closed_reqTo (congrArg (fun k ↦ pull k A) h)).post.comp (rp a)

theorem shiftRawCart_apply (u : (pull f A).raw B) :
    shiftRawCart h u = (rp a u).comp (rebase h.symm A) := rfl

theorem shiftRawCocart_apply (u : B.raw (pull f A)) :
    shiftRawCocart h u = (rebase h A).comp (rp a u) := rfl

theorem RawMap.Closed.shiftRawCart {u : (pull f A).raw B} (d : u.Closed i) :
    (shiftRawCart h u).Closed i :=
  (d.rp a).comp_right (closed_reqTo _)

theorem RawMap.Closed.shiftRawCocart {u : B.raw (pull f A)} (d : u.Closed i) :
    (shiftRawCocart h u).Closed i :=
  (closed_reqTo _).comp_left (d.rp a)

theorem shiftRawCart_comp (u : (pull f A).raw B) (v : B.raw B') :
    shiftRawCart h (v.comp u) = (rp a v).comp (shiftRawCart h u) := rfl

theorem shiftRawCocart_comp (u : B.raw B') (v : B'.raw (pull f A)) :
    shiftRawCocart h (v.comp u) = (shiftRawCocart h v).comp (rp a u) := rfl

theorem shiftRawCart_rp (u : A.raw A') (v : (pull f A').raw B) :
    shiftRawCart h (v.comp (rp f u)) = (shiftRawCart h v).comp (rp g (rp b u)) :=
  congrArg (fun r ↦ (rp a v).comp r) (rebase_natural h.symm u).symm

theorem shiftRawCocart_rp (u : B.raw (pull f A)) (v : A.raw A') :
    shiftRawCocart h ((rp f v).comp u) = (rp g (rp b v)).comp (shiftRawCocart h u) :=
  congrArg (fun r ↦ r.comp (rp a u)) (rebase_natural h v)

/-- Interchange across opposing sides. -/
theorem cross_raw (u : (pull f A).raw B) {C : Box V}
    (v : C.raw (pull b A)) :
    (shiftRawCart h u).comp (rp g v) =
      (rp a u).comp (shiftRawCocart h.symm v) := rfl

section

variable (hf : Et f) (hg : Et g)

/-- Raw left base change. -/
def bcLeft (B : Box Y) : (left hg (pull a B)).raw (pull b (left hf B)) :=
  (rawCocartLeft hg (pull a B)).desc (shiftRawCocart h (toLeft hf B))

theorem closed_bcLeft (B : Box Y) : (bcLeft h hf hg B).Closed 0 :=
  (rawCocartLeft hg _).closed_desc ((closed_toLeft hf B).shiftRawCocart h)

theorem bcLeft_to (B : Box Y) :
    (rp g (bcLeft h hf hg B)).comp (toLeft hg (pull a B)) =
      shiftRawCocart h (toLeft hf B) :=
  (rawCocartLeft hg _).fac _

theorem bcLeft_to_apply (B : Box Y) (w s) :
    bcLeft h hf hg B (g w) (toLeft hg (pull a B) w s) =
      (left hf B).castStalk (atPt h w) (toLeft hf B (a w) s) := by
  have e := DFunLike.congr_fun (DFunLike.congr_fun (bcLeft_to h hf hg B) w) s
  rw [shiftRawCocart_apply] at e
  exact e.trans (rebase_apply ..)

theorem bcLeft_natural (u : B.raw B') :
    (bcLeft h hf hg B').comp (leftMap hg (rp a u)) =
      (rp b (leftMap hf u)).comp (bcLeft h hf hg B) :=
  (rawCocartLeft hg _).cancel (by
    rw [raw.rp_comp, raw.rp_comp, raw.comp_assoc, raw.comp_assoc, bcLeft_to,
      leftMap_to, ← raw.comp_assoc, bcLeft_to, ← shiftRawCocart_comp, ← leftMap_to hf,
      shiftRawCocart_rp])

end

section

variable (pb : PB a g f b) (hf : Et f) (hg : Et g)
variable (B)

theorem leftCoord_base :
    ∀ v t w (e : g w = v) (p : f (a w) = b v),
      leftCoord hf B (a w) p (bcLeft pb.w hf hg B v t) =
        leftCoord hg (pull a B) w e t := by
  refine left_ind hg _ (by simp) (by intros; simp [*]) ?_
  intro z s w e p
  erw [bcLeft_to_apply, leftCoord_cast]
  by_cases ez : w = z
  · subst w; erw [leftCoord_to_same, leftCoord_to_same]
  · have ne : a w ≠ a z := fun q ↦ ez (pb.pt_ext q e)
    erw [leftCoord_to_ne hf ne, leftCoord_to_ne hg ez]

theorem bij_bcLeft : (bcLeft pb.w hf hg B).Bij := by
  intro v
  have eq w (e : g w = v) : f (a w) = b v := e ▸ pb.apply w
  constructor
  · intro t t' p
    refine leftCoord_ext hg (fun w e ↦ ?_)
    rw [← leftCoord_base B pb hf hg _ _ _ e (eq w e),
      ← leftCoord_base B pb hf hg _ _ _ e (eq w e), p]
  · intro s
    obtain ⟨t,j⟩ := exists_leftCoord (A := pull a B) hg
      (fun w e ↦ leftCoord hf B (a w) (eq w e) s)
    refine ⟨t, leftCoord_ext hf (fun y e ↦ ?_)⟩
    obtain ⟨w,rfl,h⟩ := pb.exists_pt y v e
    exact (leftCoord_base B pb hf hg v t w h e).trans (j w h)

end

theorem rawCocart_shift_to (pb : PB a g f b) (hf : Et f) (B : Box Y) :
    RawCocart g (shiftRawCocart pb.w (toLeft hf B)) :=
  (rawCocart_iff (hf.bc pb) ((closed_toLeft ..).shiftRawCocart _)).mpr
    (bij_bcLeft B pb hf _)

theorem RawCocart.bc {u : B.raw (pull f A)} (k : RawCocart f u)
    (pb : PB a g f b) (hf : Et f) :
    RawCocart g (shiftRawCocart pb.w u) := by
  have l := rawCocartLeft hf B
  rw [← l.fac u, shiftRawCocart_rp]
  exact (rawCocart_shift_to pb hf B).post
    ((l.closed_desc k.closed).rp b) ((l.desc_bij k).rp b)

theorem RawCart.bc {u : (pull f A).raw B} (k : RawCart f u)
    (pb : PB a g f b) (hb : Et b) :
    RawCart g (shiftRawCart pb.w u) := by
  refine ⟨k.closed.shiftRawCart _, fun C ↦ ?_⟩
  refine (((rawCocartLeft hb C).bij A).of_comp_iff _).mp ?_
  rw [Function.comp_def]
  have e (v : (left hb C).raw A) :
      (shiftRawCart pb.w u).comp (rp g ((rp b v).comp (toLeft hb C))) =
        (rp a (u.comp (rp f v))).comp (shiftRawCocart pb.flip.w (toLeft hb C)) := by
    rw [cross_raw, shiftRawCocart_rp, raw.rp_comp, raw.comp_assoc]
  rw [funext e]
  exact ((rawCocart_shift_to pb.flip hb C).bij B).comp (k.bij _)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
