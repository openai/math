module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Primitives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stream

/-!
# Naturality by tones

See and Mobility backing. By the horizontal tests, the identification
of warm movement and compatibility of warm switch readings descend to
the packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log

namespace Backdrop

variable {C : Context} {D E G : Backdrop C} (Y : Primary) {p q : Packet}

section
variable {l : Nat.Primes} {n : ℕ} {u : Module.Dual ℚ_[l] (Y.dR l)}

theorem marker_fly_tone (base : D ≤ E) (h : Contact Y.height p q)
    (hp : Here C p.face) (hq : Here C q.face) (pos : 0 < n) (le : n ≤ Y.height)
    (hu : Y.Silent l (n-1) u) :
    (fwd C l).map (D.marker Y hp ≫ fly base Y h) ≫ E.tone Y hq l n u =
      flick Y base (h.weaken le) l u := by
  rw [Functor.map_comp, Category.assoc, fly_tone base Y h hp hq pos le hu,
    marker_tone_assoc _ _ _ pos hu, flick_plumb _ _ _ hq]

end

@[reassoc]
theorem marker_fly (base : D ≤ E) (h : Contact Y.height p q)
    (hp : Here C p.face) (hq : Here C q.face) {P : Pool C}
    (e : Free P (D.foot p.face ∪ E.foot q.face)) :
    D.marker Y hp ≫ fly base Y h = haul P base Y h ≫ E.marker Y hq := by
  apply E.tone_extQ Y hq default
  intro n pos le u hu
  rw [Proj.Hom.toFinite, Proj.Hom.toFinite, marker_fly_tone _ _ _ _ _ pos le hu,
    Functor.map_comp, Category.assoc, marker_tone _ _ _ pos hu, haul_flick _ _ _ hq e le]

variable {s t : Scene} {c d : ℝ} {I J : Slab}


theorem beat_switch (base : D ≤ E) (st : s ≤ t)
    (can : s.uniform.CanSwitch t.uniform c d) {a b}
    (ha : (D.wide Y s c).High a) (hb : (E.wide Y t d).High b)
    (allow : (Ribbon.res C (D.deed Y s c) (E.deed Y t d)).Allows a b)
    (e : E ≤ G)
    (h : Contact Y.height (.step s I) p) (j : Contact Y.height (.step t J) p) :
    D.see Y s I c ha ≫ fly (base.trans e) Y h =
      (payQ C).map ((Ribbon.res C (D.deed Y s c) (E.deed Y t d)).onE ha hb allow) ≫
      E.see Y t J d hb ≫ fly e Y j := by
  by_cases hp : Here C p.face
  swap; · exact (G.K_out Y p hp).eq_of_tgt ..
  have hs : Here C s.face := here_of_spanway h.spanway hp
  have ht : Here C t.face := here_of_spanway j.spanway hp
  apply G.tone_extQ Y hp default
  intro n pos le u hu
  rw [← D.spark_marker Y hs, ← E.spark_marker Y ht, Category.assoc, Category.assoc (E.spark ..),
    ← Category.assoc ((payQ C).map _),
    Proj.Hom.toFinite, Functor.map_comp, Category.assoc, marker_fly_tone _ _ _ _ _ pos le hu,
    Proj.Hom.toFinite, Functor.map_comp, Category.assoc, marker_fly_tone _ _ _ _ _ pos le hu]
  exact (heat_switch base ((Aster.uniform_le ..).mpr st) can ha hb allow e (h.weaken le) (j.weaken le)
    hp hs ht _ u (fun ne => (ne le).elim)).symm

variable (D) {Y}
theorem beat_send {Z : Primary} (j : Y ⟶ Z) (s I c) {a b}
    (ha : (D.wide Y s c).High a) (hb : (D.wide Z s c).High b)
    (allow : (Ribbon.arrow C (D.deed Y s c) (D.deed Z s c) j.hom.matrix).Allows a b) :
    D.see Y s I c ha ≫ D.send j (.step s I) =
      (payQ C).map ((Ribbon.arrow C (D.deed Y s c) (D.deed Z s c) j.hom.matrix).onE ha hb allow) ≫
      D.see Z s I c hb := by
  by_cases hs : Here C s.face
  swap; · exact (D.K_out Z (.step s I) hs).eq_of_tgt ..
  apply D.tone_extQ Z (p := .step s I) hs default
  intro n pos le u hu
  have hu' : Y.Silent default (n-1) ((Primary.dRMap default j).dualMap u) := hu.comp j
  rw [Proj.Hom.toFinite, Functor.map_comp, Category.assoc, D.send_tone j _ pos hu,
    see_tone _ _ _ _ _ pos hu',
    Proj.Hom.toFinite, ← D.spark_marker Z hs, ← Category.assoc,
    Functor.map_comp, Category.assoc, marker_tone _ _ _ pos hu]
  exact (heat_amp j ha hb allow le_rfl (n := n) (.refl (.step s I))
    hs hs _ u (fun ne => (ne le).elim) (fun ne => hu'.eq_zero (by omega))).symm

end Backdrop
end BSD.P4.Rect

namespace BSD.P4.WX.Anchor
open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat
variable {C : Context} (Y : Primary)

variable {W : WX C} {i : W.α} {x y : W.I} {ps qs : List (Cut W.T)}
variable {D E : Backdrop C} {p q : Packet}
variable (h : W.Anchor i D Y.height p ps x) (k : W.Anchor i E Y.height q qs y)
variable {c d : ℝ} {s t : W.T} {w : Spoke}

theorem nozzle_fly (e : Leap Y.height p q c d w) (α : Contact Y.height p q) (base : D ≤ E)
    (hs : W.Deck i D p 0 s) (ht : W.Deck i E q (w.cost Y) t)
    (g : p.slab.hi ≤ c) (g' : q.slab.hi ≤ d) :
    D.nozzle Y p c 0 ≫ Backdrop.fly base Y α =
      h.courierSlot Y k e α base hs ht ≫ E.nozzle Y q d (w.cost Y) := by
  obtain ⟨P,u⟩ := Pool.exists_disjoint C ((D.foot_finite p.face).union (E.foot_finite q.face)).countable
  have free := u.mono_left P.active_subset_supp
  rw [D.nozzle_def Y h.here,E.nozzle_def Y k.here, Category.assoc, Backdrop.marker_fly _ _ _ _ k.here free,
    ← Category.assoc, ← h.steer Y k e α base hs ht g g' free, Category.assoc]

end BSD.P4.WX.Anchor

end OAI.NumberTheory.BirchSwinnertonDyer
