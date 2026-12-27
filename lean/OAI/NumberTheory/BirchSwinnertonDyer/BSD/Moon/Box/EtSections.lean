module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush

/-!
# Sections and left exactness of raw pushforward
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y V W : Land} {A A' A'' : Box X}

namespace RawMap

variable {u : A.raw A'} {v : A'.raw A''}

theorem monic_of_et
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → Function.Injective (rs (rp f u))) :
    u.Monic := by
  intro x
  refine (injective_iff_map_eq_zero _).mpr
    (A.germ_ind (fun x a ↦ u x a = 0 → a = 0) ?_ x)
  intro Y f hf s hs
  refine (u.gl hs).sep _ ?_
  intro Z g hg e z
  let t : (pull (g ≫ f) A).sec := ⟨_,hs.res g⟩
  have a : t = 0 := h _ (hg.comp hf) ((sec.ext e).trans (map_zero _).symm)
  exact DFunLike.congr_fun a z

theorem epic_of_et
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → Function.Surjective (rs (rp f u))) :
    u.Epic := by
  refine A'.display.germ_ind _ ?_
  intro Y f hf s y
  obtain ⟨t,e⟩ := h f hf s
  exact ⟨t y, DFunLike.congr_fun e y⟩

theorem exact_of_et
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → Function.Exact (rs (rp f u)) (rs (rp f v))) :
    u.Exact v := by
  intro x a
  constructor
  · refine A'.germ_ind (fun x a ↦ v x a = 0 → a ∈ Set.range (u x)) ?_ x a
    intro Y f hf s hs
    refine (v.gl hs).sep _ ?_
    intro Z g hg e z
    let t : (pull (g ≫ f) A').sec := ⟨_,hs.res g⟩
    obtain ⟨p,k⟩ := (h _ (hg.comp hf) t).mp (sec.ext e)
    exact ⟨p z, DFunLike.congr_fun k z⟩
  · rintro ⟨c,rfl⟩
    exact A.display.germ_ind (fun x a ↦ v x (u x a) = 0)
      (fun _ f hf s y ↦ DFunLike.congr_fun ((h f hf).apply_apply_eq_zero s) y) x c

end RawMap

variable {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {B B' : Box Y} {e : (pull f A).raw B}

theorem shiftRawCart_at (h : a ≫ f = g ≫ b) (w t) :
    shiftRawCart h e w t =
      e (a w) (A.castStalk (atPt h.symm w) t) :=
  congrArg (e (a w)) (rebase_apply h.symm w t)

theorem RawCart.sec_res (k : RawCart f e)
    (pb : PB a g f b) (hb : Et b) (s : A.sec) :
    (k.bc pb hb).sec (A.res b s) = B.res a (k.sec s) := by
  ext w
  rw [RawCart.sec_apply, shiftRawCart_at]
  exact congrArg (e (a w)) (castStalk_sec (atPt pb.w.symm w) s)

section

variable (pb : PB a g f b) (hb : Et b)

/-- Section bijection on étale tests. -/
def pushSections (B : Box Y) : (pull b (push f B)).sec.Hom (pull a B).sec :=
  ((cartPush f B).bc pb hb).sec

theorem bijective_pushSections (B : Box Y) : Function.Bijective (pushSections pb hb B) :=
  ((cartPush f B).bc pb hb).bijective_sec

theorem pushSections_apply (s w) :
    pushSections pb hb B s w =
      revPush f B (a w) ((push f B).castStalk (atPt pb.w.symm w) (s (g w))) :=
  shiftRawCart_at ..

theorem pushSections_natural (u : B.raw B') (s) :
    pushSections pb hb B' (rs (rp b (pushMap f u)) s) =
      rs (rp a u) (pushSections pb hb B s) :=
  RawCart.sec_natural _ _ (by rw [← shiftRawCart_rp, rev_pushMap, shiftRawCart_comp]) s

end

variable (f)

namespace RawMap

variable {u : B.raw B'}

theorem Monic.pushMap (h : u.Monic) : (pushMap f u).Monic := by
  refine monic_of_et (fun V b hb s t e ↦ ?_)
  obtain ⟨W,g,a,pb⟩ := hb.ft.pb f
  exact (bijective_pushSections pb.flip hb _).1 ((h.rp a).sec_injective
    (by rw [← pushSections_natural, ← pushSections_natural, e]))

theorem Exact.pushMap {B'' : Box Y} {v : B'.raw B''}
    (h : u.Exact v) (m : u.Monic) : (pushMap f u).Exact (pushMap f v) := by
  refine exact_of_et (fun V b hb s ↦ ?_)
  obtain ⟨W,g,a,pb⟩ := hb.ft.pb f
  rw [← (bijective_pushSections pb.flip hb _).1.eq_iff,
    pushSections_natural, map_zero, (h.rp a).sec (m.rp a)]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨r,rfl⟩ := (bijective_pushSections pb.flip hb _).2 t
    exact ⟨r,(bijective_pushSections pb.flip hb _).1 (by rw [pushSections_natural,e])⟩
  · rintro ⟨_,rfl⟩
    rw [pushSections_natural]
    exact Set.mem_range_self _

theorem epic_pushMap_of_et
    (h : ∀ ⦃Z⦄ (a : Z ⟶ Y), Et a → Function.Surjective (rs (rp a u))) :
    (pushMap f u).Epic := by
  refine epic_of_et (fun V b hb s ↦ ?_)
  obtain ⟨W,g,a,pb⟩ := hb.ft.pb f
  obtain ⟨t,e⟩ := h a (hb.bc pb) (pushSections pb.flip hb _ s)
  obtain ⟨r,rfl⟩ := (bijective_pushSections pb.flip hb _).2 t
  exact ⟨r,(bijective_pushSections pb.flip hb _).1 (by rw [pushSections_natural,e])⟩

end RawMap

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K] {D E : Box (spec K)}

theorem RawMap.Epic.rp_sec_ac {u : D.raw E} (h : u.Epic) (a : Y ⟶ spec K) :
    Function.Surjective (rs (Box.rp a u)) := by
  intro s
  have ex (p : E.sec) : ∃ t : D.sec, ∀ x, u x (t x) = p x := by
    cases isEmpty_or_nonempty (spec K).Pt with
    | inl _ => exact ⟨0, fun x ↦ isEmptyElim x⟩
    | inr e =>
      obtain ⟨x⟩ := e
      obtain ⟨c,g⟩ := h x (p x)
      obtain ⟨t,rfl⟩ := (D.ac_eval x).2 c
      exact ⟨t, DFunLike.congr_fun (show rs u t = p from (E.ac_eval x).1 g)⟩
  choose t ht using ex
  choose p hp using fun y ↦ (E.ac_eval (a y)).2 (s y)
  change ∀ y, p y (a y) = s y at hp
  refine ⟨⟨fun y ↦ t (p y) (a y), ?_⟩, sec.ext fun y ↦ (ht _ _).trans (hp y)⟩
  refine gl_of_here (A := D) (f := a) fun R k y ↦
    ((p y).gl.res a).sep_eq (show E.Gl a _ from s.gl) R ?_ y (hp y)
  intro Z b hb eq
  refine k b hb (((t (p y)).gl.res (b ≫ a)).congr fun z ↦ ?_)
  have l : p y = p (b z) := (E.ac_eval (a (b z))).1 ((eq z).trans (hp (b z)).symm)
  rw [l]; rfl

theorem RawMap.Epic.pushMap_ac {u : D.raw E} (h : u.Epic) (g : spec K ⟶ X) :
    (pushMap g u).Epic :=
  epic_pushMap_of_et g (fun _ a _ ↦ h.rp_sec_ac a)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
