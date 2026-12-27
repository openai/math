module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Airstrip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw

/-!

# Splittings transferred from the prototype

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
open _root_.CategoryTheory CategoryTheory Log Limits Wide

variable {C : Context} {D E G : Backdrop C} {Y Z W : Primary} {p q r : Packet}
variable {S : Set ℝ}

lemma rise_iso (b : D ≤ E) (Y : Primary) (p : Packet) (e : D.SameOff E p.face) :
    IsIso (rise b Y p) := by
  by_cases hp : Here C p.face
  · obtain ⟨_,d,g⟩ := Dock.pair D E hp hp
    rw [rise,d.fly_eq g Y b (.refl p)]
    choose v h k m using fun j => plumb_rise j b e hp
    refine ⟨g.castLink d Y v, ?_, ?_⟩
    · rw [d.pair_cast g d Y (d.breeze_over g Y b (.refl p)),← d.id Y]
      exact d.same d Y _ _ (fun j _ _ => h j)
    · rw [g.pair_cast d g Y (fun j _ _ => m j),← g.id Y]
      exact g.same g Y _ _ (fun j _ _ => k j)
  · exact ⟨0,(D.K_out Y p hp).eq_of_tgt ..,(E.K_out Y p hp).eq_of_tgt ..⟩

variable (D)

lemma designated_over (p) (mem : C.halo (D.foot p.face) ⊆ S)
    {i : Y ⟶ Z} {j : Z ⟶ W} (h : Coeff.Designated i.hom j.hom) :
    ∃ w : Splitting (D.send i p) (D.send j p), w.Over (C.inBlockQ S) := by
  by_cases hp : Here C p.face
  · have d := Dock.one D hp
    rw [d.send_eq i,d.send_eq j]
    obtain ⟨t,r,s⟩ := d.zone.hand_splits d.alive i j h
    exact ⟨{
      r := d.move d t.r, s := d.move d t.s
      zero := by rw [d.move_move,t.zero,d.move_zero]
      i_r := by rw [d.move_move,t.i_r,d.move_id]
      s_p := by rw [d.move_move,t.s_p,d.move_id]
      total := by rw [d.move_move,d.move_move,← d.move_add,t.total,d.move_id]
    }, Stem.widen mem (d.move_over d r), Stem.widen mem (d.move_over d s)⟩
  · exact ⟨{
      r := 0, s := 0
      zero := (D.K_out Y p hp).eq_of_src ..
      i_r := (D.K_out Y p hp).eq_of_src ..
      s_p := (D.K_out W p hp).eq_of_src ..
      total := (D.K_out Z p hp).eq_of_src ..
    },.zero,.zero⟩

lemma designated (p : Packet) {i : Y ⟶ Z} {j : Z ⟶ W} (h : Coeff.Designated i.hom j.hom) :
    Wide.Splits (D.send i p) (D.send j p) :=
  ⟨(designated_over D p le_rfl h).choose⟩

variable (Y)

lemma section_of_face (h : Contact Y.height p q) (l : p.face = q.face)
    (mem : C.halo (D.foot q.face) ⊆ S) :
    ∃ f, f ≫ D.go Y h = 𝟙 _ ∧ f.over (C.inBlockQ S) := by
  by_cases hq : Here C q.face
  · have e := Dock.one D hq
    have d := e.smaller h.face
    choose! v k m using fun j (le : j ≤ Y.height) => D.plumb_face (h.weaken le).spanway l hq
    rw [go,d.fly_eq e Y (le_refl D) h]
    refine ⟨e.castLink d Y v, ?_, Stem.widen mem (e.over d Y (fun j _ le => m j le))⟩
    rw [e.pair_cast d e Y (fun j _ le => m j le), ← e.id Y]
    exact e.same e Y _ _ (fun j _ le => k j le)
  · exact ⟨0,(D.K_out Y q hq).eq_of_src ..,.zero⟩

lemma show_splitEpi_over {s B} (b : Thick Y.height s B)
    (mem : C.halo (D.foot B.face) ⊆ S) :
    ∃ f, f ≫ D.showCell Y b = 𝟙 _ ∧ f.over (C.inBlockQ S) :=
  section_of_face D Y (.showCell b) b.face mem

lemma show_splitEpi {s B} (b : Thick Y.height s B) : IsSplitEpi (D.showCell Y b) := by
  obtain ⟨f,h,_⟩ := show_splitEpi_over D Y b le_rfl
  exact ⟨⟨⟨f,h⟩⟩⟩

private lemma bisect
    (b : Contact Y.height p q) (c : Contact Y.height p r)
    (u : q.face = p.face) (v : r.face = p.face)
    (mem : C.halo (D.foot p.face) ⊆ S)
    (F : Here C p.face → ∀ j, BisectOver
      (breeze D p D q j) (breeze D p D r j) (C.inBlockQ (D.foot p.face))) :
    BisectOver (D.go Y b) (D.go Y c) (C.inBlockQ S) := by
  by_cases hp : Here C p.face
  · have d := Dock.one D hp
    have e := d.smaller u.le
    have g := d.smaller v.le
    choose l r i k ll lr rl rr t using F hp
    rw [go,go,d.fly_eq e Y le_rfl b,d.fly_eq g Y le_rfl c]
    refine ⟨e.castLink d Y l, g.castLink d Y r,
      Stem.widen mem (e.over d Y (fun j _ _ => i j)),
      Stem.widen mem (g.over d Y (fun j _ _ => k j)), ?_,?_,?_,?_,?_⟩
    · rw [e.pair_cast d e Y (fun j _ _ => i j),funext ll,e.id]
    · rw [e.pair_cast d g Y (fun j _ _ => i j),funext lr,e.zero]
    · rw [g.pair_cast d e Y (fun j _ _ => k j),funext rl,g.zero]
    · rw [g.pair_cast d g Y (fun j _ _ => k j),funext rr,g.id]
    · rw [d.pair_cast e d Y (d.breeze_over e Y le_rfl b),
        d.pair_cast g d Y (d.breeze_over g Y le_rfl c), ← d.add, funext t, d.id]
  · have e := D.K_out Y q (by rwa [u])
    have g := D.K_out Y r (by rwa [v])
    exact ⟨0,0,.zero,.zero,e.eq_of_src ..,e.eq_of_src ..,g.eq_of_src ..,g.eq_of_src ..,
      (D.K_out Y p hp).eq_of_src ..⟩

lemma cell_split_over
    (A : Plate) (mem : C.halo (D.foot A.face) ⊆ S) (i) (hi : i ∈ A.face) (c) :
    BisectOver (D.act Y (A.le_left i c)) (D.act Y (A.le_right i c)) (C.inBlockQ S) :=
  bisect D Y (.act (A.le_left i c)) (.act (A.le_right i c)) rfl rfl mem
    fun hp j => D.plumb_cell_split j A hp i hi c

lemma step_split_over
    (s : Scene) (mem : C.halo (D.foot s.face) ⊆ S) (I : Slab) (c) :
    BisectOver (D.turn Y (.self s (I.le_left c))) (D.turn Y (.self s (I.le_right c)))
      (C.inBlockQ S) :=
  bisect D Y (.turn (.self s (I.le_left c))) (.turn (.self s (I.le_right c))) rfl rfl mem
    fun hp j => D.plumb_step_split j s hp I c

private lemma forget {A B E : QA C} {i : A ⟶ B} {j : A ⟶ E}
    (h : BisectOver i j (C.inBlockQ S)) : Bisect i j := by
  obtain ⟨l,r,_,_,e,v,w,u,t⟩ := h
  constructor
  · intro Z x y a b
    rw [← Category.comp_id x, ← Category.comp_id y, ← t]
    simp only [Preadditive.comp_add, ← Category.assoc,a,b]
  · intro Z x y
    exact ⟨x ≫ l + y ≫ r, by simp [e,w], by simp [v,u]⟩

lemma cell_split (A : Plate) (i) (hi : i ∈ A.face) (c) :
    Bisect (D.act Y (A.le_left i c)) (D.act Y (A.le_right i c)) :=
  forget (cell_split_over D Y A le_rfl i hi c)

lemma step_split (s) (I : Slab) (c) :
    Bisect (D.turn Y (.self s (I.le_left c))) (D.turn Y (.self s (I.le_right c))) :=
  forget (step_split_over D Y s le_rfl I c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
