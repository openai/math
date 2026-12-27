module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ThinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Project
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Separation.Separate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.ZMT

/-!
# Hitting all tuples for thin maps

1. Masking. Any tuple hit by the push counit can be restricted to
   each geometric fiber coordinate. Use étale base change and
   clopen fiber separation. Thus if the counit is epic it hits all
   tuples. In particular this covers inverse images.
2. Hitting all tuples descends through subobjects (left exactness
   and injectivity on quotient). And through pushes: e.g., if it
   holds for B along fg it holds for the g-push of B along f.
3. If U → Y is separated étale, compactify it by W finite over
   Y. Thus its left of a constant is the push from W of the
   U → W open extension by zero, by Project. Hence it has the
   hitting property by 1 & 2. Conclude by generation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Plate

variable {X Y Z : Land} {f : Y ⟶ X} {A : Box X} {B : Box Y}
  {e : (pull f A).raw B} {x : X.Pt}

namespace Mask

open Classical in
theorem clopen_end {U : Set X.scm} (h : IsClopen U) (A : Box X) :
    ∃ w : A.raw A, ∀ x a, w x a = if x.top ∈ U then a else 0 := by
  let m (x) : (A.stalk x).Hom (A.stalk x) := if x.top ∈ U then DG.id _ else 0
  have eq x a : m x a = if x.top ∈ U then a else 0 := by
    dsimp only [m]; split <;> rfl
  refine ⟨raw.ofHom m ?_, eq⟩
  intro Y f s hs
  let S := f.scm ⁻¹' U
  have cl : IsClopen S := h.preimage f.scm.continuous
  have mem (V : Y.scm.Opens) (y) : y.top ∈ V ↔ y ∈ Set.range (Y.ι V) := by
    rw [Y.range_ι]
    rfl
  refine gl_of_cover (fun y ↦ ?_)
  by_cases p : y.top ∈ S
  · let V : Y.scm.Opens := ⟨S,cl.isOpen⟩
    refine ⟨_, _, (Y.op_ι V).et, (hs.res _).congr fun z ↦ ?_, (mem V y).mp p⟩
    dsimp only
    rw [eq, _root_.ite_eq_left (by rw [Land.apply_top]; exact (mem V _).mpr ⟨z,rfl⟩)]
  · let V : Y.scm.Opens := ⟨Sᶜ,cl.isClosed.isOpen_compl⟩
    refine ⟨_, _, (Y.op_ι V).et, (A.gl_zero _).congr fun z ↦ ?_, (mem V y).mp p⟩
    dsimp only
    rw [eq, _root_.ite_eq_right (by rw [Land.apply_top]; exact (mem V _).mpr ⟨z,rfl⟩)]

variable (k : RawCart f e)

open Classical in
theorem clopen {U : Set Y.scm} (h : IsClopen U) (t : A.stalk x) :
    ∃ s, ∀ y p, k.closed.coord y p s =
      if y.top ∈ U then k.closed.coord y p t else 0 := by
  obtain ⟨w,q⟩ := clopen_end h B
  exact ⟨k.lift (w.comp e) x t, fun y p ↦
    (k.closed.coord_sq k.closed (k.fac _) y p t).trans (q y _)⟩

theorem two (hf : IntMap f) (t : A.stalk x) (y z) (py : f y = x) (pz : f z = x)
    (ne : y ≠ z) :
    ∃ s, k.closed.coord y py s = k.closed.coord y py t ∧
      k.closed.coord z pz s = 0 ∧
      ∀ w p, k.closed.coord w p t = 0 → k.closed.coord w p s = 0 := by
  obtain ⟨V,W,a,g,b,pb,hb,U,u,v,rfl,rfl,q,hu,m,n⟩ :=
    Separation.split hf y z ne (py.trans pz.symm)
  obtain rfl : x = b (g u) := py.symm.trans (pb.apply u)
  obtain ⟨s,r⟩ := clopen (k.bc pb hb) (x := g u) hu t
  classical
  have eq (w : W.Pt) (p : g w = g u) (e : f (a w) = b (g u)) :
      k.closed.coord (a w) e s =
        if w.top ∈ U then k.closed.coord (a w) e t else 0 := by
    rw [← k.coord_bc pb hb w p e, ← k.coord_bc pb hb w p e]
    exact r w p
  refine ⟨s, (eq u rfl py).trans (_root_.ite_eq_left m), (eq v q.symm pz).trans (_root_.ite_eq_right n), ?_⟩
  intro y p h
  obtain ⟨w,rfl,c⟩ := pb.exists_pt y _ p
  rw [eq w c p,h,ite_self]

theorem one (hf : Thin f) (y) (t : A.stalk (f y)) :
    fan.ins f B.stalk y (e y t) ∈ Set.range (k.closed.peek (f y)) := by
  have step := Set.Finite.induction_on_subset {z | f z = f y ∧ z ≠ y}
    ((hf.fin _).subset fun _ h ↦ h.1)
    (motive := fun S _ ↦ ∃ s, k.closed.coord y rfl s = e y t ∧
      ∀ z ∈ S, ∀ p, k.closed.coord z p s = 0)
    ⟨t,rfl,by simp⟩ (by
      rintro z _ ⟨pz,ne⟩ _ _ ⟨s,eq,h⟩
      obtain ⟨w,r,hz,pres⟩ := two k hf.intMap s y z rfl pz ne.symm
      exact ⟨w,r.trans eq,by
        rintro a (rfl|m) p
        · exact hz
        · exact pres a p (h a m p)⟩)
  obtain ⟨s,g,z⟩ := step
  refine ⟨s,fan.ext (fun w p ↦ ?_)⟩
  by_cases q : w = y
  · subst w; rw [fan.coord_ins_same]; exact g
  · rw [fan.coord_ins_ne q]; exact z w ⟨p,q⟩ p

theorem surj (hf : Thin f) (epi : e.Epic) :
    ∀ x, Function.Surjective (k.closed.peek x) := by
  refine fan.single_ind hf.fin _ (fun _ ↦ ⟨0,map_zero _⟩) ?_ ?_
  · rintro x _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,map_add ..⟩
  · intro y b
    obtain ⟨t,rfl⟩ := epi y b
    exact one k hf y t

end Mask

/-- Tuple lifting property. -/
def Hits (f : Y ⟶ X) (B : Box Y) : Prop :=
  ∀ x (b : ∀ y, f y = x → B.stalk y), ∃ t, ∀ y p, pushCoord f B y p t = b y p

namespace Hits

theorem cart (h : Hits f B) (k : RawCart f e) (b : ∀ y, f y = x → B.stalk y) :
    ∃ t, ∀ y p, k.closed.coord y p t = b y p :=
  let ⟨t,r⟩ := h x b
  ⟨k.lift (revPush f B) x t,
    fun y p ↦ (k.coord_lift (closed_revPush f B) y p t).trans (r y p)⟩

theorem epic (h : Hits f B) : (revPush f B).Epic := by
  intro y b
  obtain ⟨t,r⟩ := h (f y) (fun z p ↦ fan.coord z p (fan.ins f B.stalk y b))
  exact ⟨t,(r y rfl).trans (fan.coord_ins_same ..)⟩

theorem of_epic (hf : Thin f) (h : (revPush f B).Epic) : Hits f B := by
  intro x b
  obtain ⟨s,r⟩ := fan.exists_coords hf.fin b
  obtain ⟨t,rfl⟩ := Mask.surj (cartPush f B) hf h x s
  exact ⟨t,r⟩

theorem pulled (hf : Thin f) (A : Box X) : Hits f (pull f A) :=
  of_epic hf (fun y a ↦ ⟨pushUnit f A (f y) a, pushCoord_unit f A y rfl a⟩)

theorem of_comp {g : Z ⟶ Y} (c : UC g) {C : Box Z} {v : (pull g B).raw C}
    (h : Hits (g ≫ f) C) (k : RawCart g v) : Hits f B := by
  intro x b
  obtain ⟨t,r⟩ := h.cart (k.comp (cartPush f B)) (x := x) (fun z p ↦ v z (b (g z) p))
  refine ⟨t,fun y p ↦ k.uc_injective c y (fan.ext ?_)⟩
  intro z q
  subst y
  subst x
  exact r z rfl

theorem sub (c : UC f) {B' : Box Y} {u : B.raw B'} (h : Hits f B')
    (d : u.Closed 0) (m : u.Monic) : Hits f B := by
  intro x b
  obtain ⟨t,r⟩ := h x (fun y p ↦ u y (b y p))
  have z : pushMap f d.range.π x t = 0 := by
    refine pushCoord_zero c _ (fun y p ↦ ?_)
    rw [pushCoord_map,r]
    exact (d.exact_range y).apply_apply_eq_zero _
  obtain ⟨s,rfl⟩ := (d.exact_range.pushMap f m x t).mp z
  exact ⟨s,fun y p ↦ m y (by rw [← pushCoord_map,r])⟩

theorem left_pull (hf : Thin f) {u : Z ⟶ Y} (hu : Et u) (su : SepMap u)
    (A : Box X) : Hits f (left hu (pull (u ≫ f) A)) := by
  obtain ⟨W,j,g,hj,hg,rfl⟩ := Land.open_finite su hu.ft hu.lqf
  have tg := hg.thin
  let B := pull (g ≫ f) A
  have h : Hits (g ≫ f) (left hj.et (pull j B)) :=
    (pulled (tg.comp hf) A).sub (tg.comp hf).uc (closed_fromLeft hj.et B)
      (monic_fromLeft hj.et hj.injective B)
  exact h.of_comp tg.uc (rawCart_project rfl hg.sepMap hj.et hu _ tg.uc)

theorem image {B' : Box Y} (h : Hits f B') (u : B'.raw B)
    (y) (b : B'.stalk y) : u y b ∈ Set.range (revPush f B y) := by
  obtain ⟨s,rfl⟩ := h.epic y b
  exact ⟨pushMap f u (f y) s, rev_pushMap_apply f u y s⟩

theorem section_value (hf : Thin f) {v : Z ⟶ Y} (hv : Et v) (sv : SepMap v)
    (s : (pull v B).sec) (z) :
    s z ∈ Set.range (revPush f B (v z)) := by
  let A := const X (pull v B).sec (pull v B).sec_bdd
  let C := pull (v ≫ f) A
  let u : C.raw (pull v B) := fromSec _
  let k := rawCocartLeft hv C
  have h : Hits f (left hv C) := left_pull hf hv sv A
  change u z s ∈ _
  rw [← k.fac u]
  exact h.image _ _ _

open AlgebraicGeometry in
theorem all (hf : Thin f) (B : Box Y) : Hits f B := by
  refine of_epic hf (B.display.germ_ind _ ?_)
  intro Z v hv s z
  obtain ⟨R,_,_,_,g,hg,w,rfl⟩ := Separation.spec_nbhd z
  have : IsAffine (spec R).scm := inferInstanceAs (IsAffine (Spec _))
  exact section_value hf (hg.et.comp hv) (by unfold SepMap; infer_instance)
    ((pull v B).res g s) w

end Hits

public theorem exists_coords_impl (hf : Thin f) (k : RawCart f e)
    (b : ∀ y, f y = x → B.stalk y) :
    ∃ t, ∀ y p, k.closed.coord y p t = b y p :=
  (Hits.all hf B).cart k b

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
