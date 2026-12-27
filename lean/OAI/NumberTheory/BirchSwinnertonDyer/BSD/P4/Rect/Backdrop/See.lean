module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Peg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pulse

/-!
# Reading from sections

Compatibility with all basic switches, as long as both readings are
followed by flights into a common packet. Schema `see_switch`: steers by the same
coefficient through both routes; for a coefficient change also use `see_send`.

For the switch reading the `Allows` condition is on the actual section
poles. Discharge via `Ribbon.primary_fits`, e.g. when switching with
the same root at common pole. Similarly `mu_see`: discharge via
`mu_fits`.
-/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory
open Packet

variable {C : Context} (D : Backdrop C) (Y : Primary)

@[reassoc] theorem inc_see (s I c) {a b}
    (ha : (D.wide Y s c).High a) (hab : a ≤ b) :
    (payQ C).map ((D.wide Y s c).inc ha hab) ≫ D.see Y s I c (ha.mono hab)
    = D.see Y s I c ha := by
  by_cases h : Here C s.face
  · exact D.peg_inc Y h I c ha hab
  · exact (D.K_out Y (.step s I) h).eq_of_tgt ..

theorem see_zero (s : Scene) (I : Slab) {c} (hc : c ≤ I.lo) {a}
    (ha : (D.wide Y s c).High a) :
    D.see Y s I c ha = 0 := by
  by_cases h : Here C s.face
  · exact D.peg_zero Y h I hc ha
  · exact (D.K_out Y (.step s I) h).eq_of_tgt ..


theorem see_splits {s : Scene} (hs : Here C s.face) {q r} (le : q ≤ r) {a}
    (ha : (D.wide Y s q).High a) (hb : (D.wide Y s r).High a) :
    Wide.Splits ((payQ C).map ((Ribbon.res C (D.deed Y s q) (D.deed Y s r)).onE ha hb
      ((Ribbon.primary_le_fits (D.ribbon_valid hs) le Y).refl _)))
      (D.see Y s ⟨q,r⟩ r hb) := by
  exact ⟨(D.peg_splits Y hs le ha hb).choose⟩

variable {D}
variable {E G : Backdrop C} {s t : Scene} {c d : ℝ} {I J : Slab} {p : Packet}

@[reassoc]
theorem see_switch (base : D ≤ E) (st : s ≤ t)
    (can : s.uniform.CanSwitch t.uniform c d) {a b}
    (ha : (D.wide Y s c).High a) (hb : (E.wide Y t d).High b)
    (allow : (Ribbon.res C (D.deed Y s c) (E.deed Y t d)).Allows a b)
    (e : E ≤ G)
    (h : Contact Y.height (.step s I) p) (j : Contact Y.height (.step t J) p) :
    D.see Y s I c ha ≫ fly (base.trans e) Y h =
      (payQ C).map ((Ribbon.res C (D.deed Y s c) (E.deed Y t d)).onE ha hb allow) ≫
      E.see Y t J d hb ≫ fly e Y j := by
  exact beat_switch Y base st can ha hb allow e h j


variable (D)

@[reassoc]
theorem see_turn (pass : Pass s t I J) (can : s.uniform.CanSwitch t.uniform c d) {a b}
    (ha : (D.wide Y s c).High a) (hb : (D.wide Y t d).High b)
    (allow : (Ribbon.res C (D.deed Y s c) (D.deed Y t d)).Allows a b) :
    D.see Y s I c ha ≫ D.turn Y pass =
      (payQ C).map ((Ribbon.res C (D.deed Y s c) (D.deed Y t d)).onE ha hb allow) ≫
      D.see Y t J d hb := by
  unfold turn go
  rw [see_switch Y (le_refl D) pass.le can ha hb allow le_rfl (.turn pass)
    (.refl (.step t J)), fly_id, Category.comp_id]

variable {Y}

@[reassoc] theorem see_send {Z : Primary} (j : Y ⟶ Z) (s I c) {a b}
    (ha : (D.wide Y s c).High a) (hb : (D.wide Z s c).High b)
    (allow : (Ribbon.arrow C (D.deed Y s c) (D.deed Z s c) j.hom.matrix).Allows a b) :
    D.see Y s I c ha ≫ D.send j (.step s I) =
      (payQ C).map ((Ribbon.arrow C (D.deed Y s c) (D.deed Z s c) j.hom.matrix).onE ha hb allow) ≫
      D.see Z s I c hb := by
  exact D.beat_send j s I c ha hb allow


variable (Y)

@[reassoc]
theorem mu_see (s) {q r} (le : q ≤ r) (c) {a b}
    (ha : (((D.deed Y s c).minus q r Y.height).wide C).High a)
    (hb : (D.wide Y s c).High b)
    (allow : ((D.deed Y s c).mu C q r Y.height).Allows a b) :
    (payQ C).map (((D.deed Y s c).mu C q r Y.height).onE ha hb allow) ≫
    D.see Y s ⟨q,r⟩ c hb = 0 := by
  by_cases h : Here C s.face
  · exact D.peg_mu Y h ⟨q,r⟩ (min_eq_left le).symm c ha hb allow
  · exact (D.K_out Y (.step s ⟨q,r⟩) h).eq_of_tgt ..


open P3.Stars Wide

@[reassoc]
theorem see_narrow {s : Scene} {I J : Slab} (le : I ≤ J) (c) {a}
    (ha : (D.wide Y s c).High a) :
    D.see Y s I c ha ≫ D.turn Y (.self s le) = D.see Y s J c ha := by
  by_cases h : Here C s.face
  · rw [D.see_turn Y (.self s le) (Aster.canSwitch_same rfl le_rfl) ha ha
      ((Ribbon.primary_le_fits (D.ribbon_valid h) le_rfl Y).refl _),
      Hom.congr_onE (Ribbon.res_self (D.deed_valid Y h _)), Hom.onE_id_self, (payQ C).map_id,
      Category.id_comp]
  exact (D.K_out Y (.step s J) h).eq_of_tgt ..

@[reassoc]
theorem cutoff_see {s : Scene} (h : Here C s.face) (I) {c d} (le : c ≤ d) {a}
    (ha : (D.wide Y s c).High a) (hb : (D.wide Y s d).High a) :
    (payQ C).map ((Ribbon.res C (D.deed Y s c) (D.deed Y s d)).onE ha hb
      ((Ribbon.primary_le_fits (D.ribbon_valid h) le Y).refl _)) ≫
    D.see Y s I d hb = D.see Y s I c ha :=
  (D.see_turn Y (.self s (le_refl I)) (Aster.canSwitch_same rfl le) ha hb _).symm.trans
    (D.see_narrow Y le_rfl c ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
