module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Intake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Pointwise band consequences

The band functor gives an intake: altitude bound irrelevant,
shed fees away from that band. We extract MV for a single
fenced ribbon.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory Wide SharedCat Log

variable {I : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ}
  {lo hi : I → ℝ}

namespace Basecamp

variable (i : I) (v : Place ℚ) (k l : ℝ)

abbrev stk {X : Caster C I} (h : Range u s lo hi X) : RawOver (C.inBlock (s i)) :=
  RawOver.lift (((X.wide i).band v).B k l) (((h.over i).obj.band v).B k l)

abbrev vein {X Y : Caster C I} (x : Range u s lo hi X) (y : Range u s lo hi Y)
    {f : ∀ i, X.wide i ⟶ Y.wide i} (hf : Travels C u s f) :
    stk i v k l x ⟶ stk i v k l y :=
  RawOver.liftHom (((f i).localMap v).app ((hf.fits i v).refl k) ((hf.fits i v).refl l))
    (((hf.over i).localMap v).app _ _)

lemma bondBand {X Y Z : Caster C I}
    (x : Range u s lo hi X) (y : Range u s lo hi Y) (w : Range u s lo hi Z)
    {f : ∀ i, X.wide i ⟶ Y.wide i} {g : ∀ i, Y.wide i ⟶ Z.wide i}
    (hf : Travels C u s f) (hg : Travels C u s g)
    (b : Bond C u s f g) :
    AbsSES (vein i v k l x y hf) (vein i v k l y w hg) :=
  let z := (b.ses i).band (X.frame i) (Y.frame i) (Z.frame i) v k l
  let r := (b.over i).tame.band (h := fun _ => 0) (v := fun _ => v) (u := (0 : Unit → ℝ))
    (x.over i).tame (y.over i).tame (w.over i).tame (hg.over i).tame
    (.const _ 0) (.const _ k) (.const _ l)
  AbsSES.of_split (RawOver.liftHom z.r (r.r ())) (RawOver.liftHom z.s (r.s ()))
    (Proj.Hom.raw_ext z.zero) (Proj.Hom.raw_ext z.i_r)
    (Proj.Hom.raw_ext z.s_p) (Proj.Hom.raw_ext z.total)

/-- Intake of a single band at a single index. -/
abbrev drain : Intake C u s lo hi (RawOver (C.inBlock (s i))) where
  obj := stk i v k l
  map := vein i v k l
  id {X} _ _ := Proj.Hom.raw_ext (Band.Hom.app_id_self ((X.wide i).band v) k l)
  comp {_ _ _} _ _ _ _ _ hf hg := Proj.Hom.raw_ext
    (Band.Hom.app_app ((hf.fits i v).refl k) ((hf.fits i v).refl l)
      ((hg.fits i v).refl k) ((hg.fits i v).refl l))
  bond := bondBand i v k l

lemma drain_sheds (g : I → Pole (Place ℚ)) (e : g i v = 0) :
    (drain (C:=C) (u:=u) (s:=s) (lo:=lo) (hi:=hi) i v k l).Sheds g := by
  intro _ _ _ _ j h r
  have t : ((j i).inv.localMap v).Fits 1 := by simpa [e] using r.fits i v
  refine ⟨RawOver.liftHom (((j i).inv.localMap v).app (t.refl k) (t.refl l))
    (((r.over i).localMap v).app _ _),?_,?_⟩ <;>
    apply Proj.Hom.raw_ext
  · refine (Band.Hom.app_app ((h.fits i v).refl k) ((h.fits i v).refl l)
      (t.refl k) (t.refl l)).trans (Eq.trans ?_ (Band.Hom.app_id_self _ k l))
    exact Band.Hom.congr_app (show _ = 𝟙 _ by rw [← Wide.Hom.localMap_comp, Iso.hom_inv_id]; rfl) ..
  · refine (Band.Hom.app_app (t.refl k) (t.refl l) ((h.fits i v).refl k)
      ((h.fits i v).refl l)).trans (Eq.trans ?_ (Band.Hom.app_id_self _ k l))
    exact Band.Hom.congr_app (show _ = 𝟙 _ by rw [← Wide.Hom.localMap_comp, Iso.inv_hom_id]; rfl) ..

end Basecamp

open Basecamp

/-- A common site for finitely many ribbons at a point. -/
lemma site_set (C : Context) {F : Set Ribbon} (fin : F.Finite) (s : Set ℝ) :
    ∃ lo hi, ∀ X ∈ F, X.Valid C → X.axes C ⊆ s →
      Site C (0 : Unit → ℝ) (fun _ => s) lo hi (fun _ => X) := by
  obtain ⟨a,ha⟩ := (fin.image (fun X => X.floor C)).bddBelow
  obtain ⟨b,hb⟩ := (fin.image (fun X => X.ceil C)).bddAbove
  exact ⟨fun _ => a,fun _ => b,fun _ m hx sub => ⟨⟨.const _ hx,fun _ => sub⟩,
    fun _ => ha (Set.mem_image_of_mem _ m),fun _ => hb (Set.mem_image_of_mem _ m)⟩⟩

variable {X Y L R M : Ribbon} {x : ℝ} {g : Pole (Place ℚ)}

@[expose] public section

/-- Restrict on a band. -/
abbrev Restrict.drain (e : X.Restrict Y) (hx : X.Valid C) (hy : Y.Valid C)
    (v : Place ℚ) (k l : ℝ) :=
  ((res C X Y).localMap v).app ((e.fits hx hy v).refl k) ((e.fits hx hy v).refl l)

lemma Fenced.splitB (e : Fenced X L R M x g) (hx : X.Valid C) (hl : L.Valid C)
    (hr : R.Valid C) (hm : M.Valid C) {v : Place ℚ} (gap : g v = 0) (k l : ℝ)
    {s : Set ℝ} (fin : s.Finite) (xs : X.axes C ⊆ s) (ls : L.axes C ⊆ s)
    (rs : R.axes C ⊆ s) (ms : M.axes C ⊆ s) :
    ∃ j : SplitSquare (e.xl.toRestrict.drain hx hl v k l) (e.xr.toRestrict.drain hx hr v k l)
      (e.lm.toRestrict.drain hl hm v k l) (e.rm.toRestrict.drain hr hm v k l),
      j.a.over (C.inBlock s) ∧ j.b.over (C.inBlock s) ∧ j.s.over (C.inBlock s) := by
  obtain ⟨lo,hi,h⟩ := site_set C (F := {X,L,R,M}) (by simp) s
  have hx' := h X (by simp) hx xs
  have hl' := h L (by simp) hl ls
  have hr' := h R (by simp) hr rs
  have hm' := h M (by simp) hm ms
  have b : Basecamp (fun _ : Unit => s) := ⟨_, fun _ => fin.cast_ncard_eq.symm.le⟩
  have q : Valley C 0 (fun _ : Unit => s) _ _ _ _ (fun _ => x) (fun _ => g) :=
    ⟨b,hx'.toCamp,hl'.toCamp,hr'.toCamp,hm'.toCamp,fun _ => e,.const ..⟩
  obtain ⟨j⟩ := q.split (drain () v k l) (drain_sheds () v k l _ gap) hx' hl' hr' hm'
  exact ⟨j.map (RawOver.forget _), j.a.raw_over,j.b.raw_over,j.s.raw_over⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
