module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends

/-!
# Critical vanishing tests on boxes

For a box `b`, consider the image on sections of the restriction
`b ⤳ b.cut p`, also modulo a mist. We give criteria by vanishing
for

* this arrow to become invertible;
* generation by two such images;
* comparing membership in such an image across a zigzag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Log Critical

namespace WX.Box

variable {C : Context} {W : WX C}
variable (m : W.Mist)
variable {a b c : W.Box} {p q : Cut W.T}

abbrev Refines.ray (r : a.Refines b) := m.change.map r.hom

@[reassoc]
lemma Refines.ray_comp (r : a.Refines b) (s : b.Refines c) :
    r.ray m ≫ s.ray m = (r.trans s).ray m := by rw [ray,ray,← Functor.map_comp,hom_comp]

lemma Refines.ray_id (r : a.Refines a) : r.ray m = 𝟙 _ := by rw [ray,hom_id,CategoryTheory.Functor.map_id]

lemma shoot (a : W.Box) (p) : a.Refines (a.cut p) :=
  (.refl a : a.Refines a).cut_right p

open QSlot
attribute [local instance_reducible] QSlot

variable (a p)

private lemma shoot_comp :
    a.π ≫ π a.slot [p] = (a.cut p).π := by
  rw [show π a.slot [p] = singleπ _ _ from Category.id_comp _]
  exact (π_cons ..).symm

lemma shoot_hom :
    (a.shoot p).hom = (Γmap (π a.slot [p])).app a.d := by
  refine (a.shoot p).sends.hom_eq_res_same.trans (congrArg (fun f => (Γmap f).app a.d) ?_)
  rw [← cancel_epi a.π, shoot_comp]
  exact π_res ..

abbrev plain := RΓ (W.XG (.clear _) a.w)
abbrev vapor := cpost m.change a.plain

variable {m a p}

/-- Cut restriction invertible after mist. -/
theorem shoot_iso (h : (a.cut p).Blank)
    (hv : Vanish (a.vapor m) a.ps (a.d-p)) :
    IsIso ((a.shoot p).ray m) := by
  rw [Refines.ray,shoot_hom]
  exact hv.iso_proj h.regular

attribute [local irreducible] Γ Γmap

variable (a p)

private lemma shoot_double (q) :
    ∃ v : (a.cut p).slot ⟶ ((a.cut q).cut p).slot,
      ((a.shoot q).cut p).hom = (Γmap v).app a.d ∧
      π a.slot [q] ≫ π (a.cut q).slot [p] = π a.slot [p] ≫ v := by
  refine ⟨_,((a.shoot q).cut p).sends.hom_eq_res_same,?_⟩
  rw [← cancel_epi a.π,← Category.assoc,← Category.assoc,
    shoot_comp,shoot_comp,shoot_comp]
  exact (π_res ..).symm

variable {a p}

theorem shoot_back (h : ((a.cut q).cut p).Blank)
    (hv : Vanish (a.vapor m) a.ps (a.d-p-q)) :
    Backward ((a.shoot p).ray m) (((a.cut q).shoot p).ray m)
      (((a.shoot q).cut p).ray m) := by
  obtain ⟨v,e,z⟩ := a.shoot_double p q
  unfold Refines.ray
  rw [shoot_hom,shoot_hom,e]
  exact fun _ _ => hv.reflect_proj h.regular v z

theorem shoot_span (h : ((a.cut q).cut p).Blank)
    (hv : Vanish a.plain a.ps (a.d-p-q))
    (hc : a.Sound) (hp : Projective ((a.cut q).cut p).sec) :
    Span₂ ((a.cut q).shoot p).hom ((a.shoot q).cut p).hom := by
  obtain ⟨v,e,z⟩ := a.shoot_double p q
  rw [shoot_hom,e]
  exact hv.span h.regular v z hc.conc hp

lemma sun_back {t : W.Tray} {d e : W.T} (r : (t.box d).Refines (t.box e))
    (h : (t.cut p).Blank) (he : e = d + q.val)
    (hv : Vanish ((t.box e).vapor m) (q :: t.ps) (e-p)) :
    Backward (((t.box d).shoot p).ray m) (((t.box e).shoot p).ray m)
      ((r.cut p).ray m) := by
  unfold Refines.ray
  rw [shoot_hom,shoot_hom,(r.cut p).hom_map]
  exact fun _ _ => hv.reflect_inc h.regular _ he


namespace Refines

lemma ray_trans (r : a.Refines b) (s : b.Refines c)
    (hr : IsIso (r.ray m)) (hs : IsIso (s.ray m)) :
    IsIso ((r.trans s).ray m) := by
  rw [← ray_comp m r s]
  infer_instance

lemma ray_iso (r : a.Refines b) (s : b.Refines a) :
    IsIso (r.ray m) :=
  have := r.isIso s
  inferInstanceAs (IsIso (m.change.map r.hom))

lemma ray_cut (r : a.Refines b)
    (h : b.Blank) (e : b.Same (a.cut p))
    (hv : Vanish (a.vapor m) a.ps (a.d-p)) :
    IsIso (r.ray m) :=
  (a.shoot p).ray_trans e.symm.refines
    (shoot_iso (h.same e.toSame) hv)
    (e.symm.refines.ray_iso e.refines)

/-- Cut generation with permutations. -/
lemma span_same {a' b' c' : W.Box} (r : a.Refines c) (s : b.Refines c)
    (hr : a.Same a') (hs : b.Same b') (hc : c.Same c')
    (r' : a'.Refines c') (s' : b'.Refines c') (h : Span₂ r'.hom s'.hom) :
    Span₂ r.hom s.hom := by
  obtain ⟨f,g,k⟩ := h
  let u := hc.refines
  refine ⟨u.hom ≫ f ≫ hr.symm.refines.hom, u.hom ≫ g ≫ hs.symm.refines.hom, ?_⟩
  have := u.isIso hc.symm.refines
  rw [← cancel_mono u.hom]
  simp only [Preadditive.add_comp,Category.assoc, hom_comp]
  rw [← Preadditive.comp_add,k,Category.comp_id,Category.id_comp]

end Refines


variable {A B D : W.α → Dress C} {ha : a.Captures A} {hb : b.Captures B}
variable {hc : c.Captures D}

lemma CapturesG.projective (hc : c.Captures D) : Projective c.sec :=
  Projective.of_iso hc.rep.iso.symm inferInstance

lemma span_send {f : a.sec ⟶ c.sec} {g : b.sec ⟶ c.sec} {u v}
    (hf : ha.Lifts hc f u) (hg : hb.Lifts hc g v)
    (h : Span₂ f g) (i) : Span₂ (u i) (v i) := by
  obtain ⟨l,r,e⟩ := h
  have k := congrArg (hc.rep.send hc.rep) e
  rw [RepBy.send_add,RepBy.send_comp _ ha.rep,RepBy.send_comp _ hb.rep,RepBy.send_id] at k
  have q := congrArg (VP.eval i).map k
  rw [Functor.map_add,Functor.map_comp,Functor.map_comp,CategoryTheory.Functor.map_id] at q
  rw [← hf.eq i, ← hg.eq i]
  exact ⟨_,_,q⟩


lemma Refines.span (r : b.Refines c) (s : a.Refines c) {d : W.Box}
    (h : c.Same ((d.cut q).cut p)) (hb : b.Same (d.cut q)) (ha : a.Same (d.cut p))
    (hv : Vanish d.plain d.ps (d.d-p-q))
    (hd : d.Sound) (hc : c.Captures D) :
    Span₂ r.hom s.hom :=
  r.span_same s hb ha h _ _
    (shoot_span (hc.sound.blank.same h.toSame) hv hd (Projective.of_iso h.iso hc.projective))

end WX.Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
