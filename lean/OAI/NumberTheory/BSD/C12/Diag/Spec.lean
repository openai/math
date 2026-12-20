module

public import OAI.NumberTheory.BSD.C12.Diag.Tensor
public import OAI.NumberTheory.BSD.C12.Diag.Ops
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.Interchange

/-!
# Interval diagram interface II

Gap `OAI.NumberTheory.BSD.DiagramAPI` gives Rules and tensor laws. Tensor coherence,
compatibility of rotation and tensor on decorations.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD

open Deck Screen AC

class DiagramAPI : Prop where
  rules {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Screen I) (f : Facet) : s.Rules f
  tens_witnesses {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
      {X Y} {r : s.Rep f X} {t : s.Rep f Y} {U V c d} :
    r.Witnesses U c → t.Witnesses V d →
    (r.tens t).Witnesses (U ⊗ₛ V) (fun i z => c i z ⊗ₛ d i z)
  tens_good {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
      {X X' Y Y'} {r : s.Rep f X} {r' : s.Rep f X'}
      {t : s.Rep f Y} {t' : s.Rep f Y'} {g k} :
    r.Good t g → r'.Good t' k → (r.tens r').Good (t.tens t') (g ⊗ₕ k)
  /-- Neutral spectator of specified rank (by plain diagram on
  constant neutral scaler). -/
  exists_spec {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Screen I) (f : Facet)
      (p : ℝ) (hp : 0 < p) :
    ∃ (X : s.B.G.Obj) (m : (s.decor f 0).Mark X), X.vol = p ∧
      ∀ z, ((s.push f 0 z).map m).form.bundle.Neutral

attribute [instance] DiagramAPI.rules

namespace Deck.Screen

export DiagramAPI (exists_spec)

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y Z W : s.B.G.Obj} [DiagramAPI]
variable {r : s.Rep f X} {t : s.Rep f Y} {v : s.Rep f Z} {u : s.Rep f W}

namespace Rep

theorem Witnesses.tens {U V c d} (h : r.Witnesses U c) (k : t.Witnesses V d) :
    (r.tens t).Witnesses (U ⊗ₛ V) (fun i z => c i z ⊗ₛ d i z) :=
  DiagramAPI.tens_witnesses h k

theorem Witness.tens {U V} (h : r.Witness U) (k : t.Witness V) :
    (r.tens t).Witness (U ⊗ₛ V) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact (h.tens k).witness

theorem Good.tens {g k} (hg : r.Good v g) (hk : t.Good u k) :
    (r.tens t).Good (v.tens u) (g ⊗ₕ k) :=
  DiagramAPI.tens_good hg hk

/-! ### Tensor coherence -/

namespace GoodIso

theorem tens {e d} (he : r.GoodIso v e) (hd : t.GoodIso u d) :
    (r.tens t).GoodIso (v.tens u) (e.tens d) where
  hom := he.hom.tens hd.hom
  inv := by rw [Iso.tens_symm]; exact he.inv.tens hd.inv

variable (r t v u)

theorem assoc : ((r.tens t).tens v).GoodIso (r.tens (t.tens v)) (X.assoc Y Z) :=
  obvious
    (fun i => Bundle.assoc (r.amb i) (t.amb i) (v.amb i))
    (fun i z => Bundle.assoc (r.val i z) (t.val i z) (v.val i z))
    (fun i z => Pose.DescIso.assoc (r.pose i z).fiber (t.pose i z).fiber (v.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_assoc (t.link z).fiber (v.link z).fiber)

theorem braid : (r.tens t).GoodIso (t.tens r) (X.braid Y) :=
  obvious
    (fun i => Bundle.braid (r.amb i) (t.amb i))
    (fun i z => Bundle.braid (r.val i z) (t.val i z))
    (fun i z => Pose.DescIso.braid (r.pose i z).fiber (t.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_braid (t.link z).fiber)

theorem unitLeft : ((s.unit f).tens r).GoodIso r X.unitLeft :=
  obvious
    (fun i => Bundle.unitLeft (r.amb i))
    (fun i z => Bundle.unitLeft (r.val i z))
    (fun i z => Pose.DescIso.unitLeft (r.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_unitLeft)

theorem unitRight : (r.tens (s.unit f)).GoodIso r X.unitRight :=
  obvious
    (fun i => Bundle.unitRight (r.amb i))
    (fun i z => Bundle.unitRight (r.val i z))
    (fun i z => Pose.DescIso.unitRight (r.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_unitRight)

theorem interchange :
    ((r.tens t).tens (v.tens u)).GoodIso ((r.tens v).tens (t.tens u))
      (X.interchange Y Z W) :=
  have h := (assoc t v u).symm.trans (((braid t v).tens (refl u)).trans (assoc v t u))
  (assoc r t (v.tens u)).trans (((refl r).tens h).trans (assoc r v (t.tens u)).symm)

variable {α : Type} [Finite α] {A : α → s.B.G.Obj}

theorem piTens (m : ∀ j, s.Rep f (A j)) (t : s.Rep f Y) :
    ((Rep.pi m).tens t).GoodIso (Rep.pi fun j => (m j).tens t) (piTens A Y) where
  hom := Good.of_eval (fun j => (Good.eval m j).tens (Good.id t))
  inv := by
    classical
    apply Good.of_single
    intro j
    rw [piTens_symm_single]
    exact (Good.single m j).tens (Good.id t)

theorem tensPi (m : ∀ j, s.Rep f (A j)) :
    (r.tens (Rep.pi m)).GoodIso (Rep.pi fun j => r.tens (m j)) (tensPi X A) where
  hom := Good.of_eval (fun j => (Good.id r).tens (Good.eval m j))
  inv := by
    classical
    apply Good.of_single
    intro j
    rw [tensPi_symm_single]
    exact (Good.id r).tens (Good.single m j)

end GoodIso

/-- Goodness out of a binary product can be checked on the inclusions. -/
theorem Good.of_inl_inr {g : X ×ₒ Y ⟶ₒ Z}
    (hl : r.Good v (g.comp (X.inl Y))) (hr : t.Good v (g.comp (X.inr Y))) :
    (r.prod t).Good v g := by
  have eq : (g.comp (X.inl Y)).desc (g.comp (X.inr Y)) = g :=
    Hom.ext fun x => (map_add g _ _).symm.trans
      (congrArg g (Prod.ext (add_zero _) (zero_add _)))
  exact eq ▸ hl.desc hr

namespace GoodIso

variable (r t v)

theorem prodTens :
    ((r.prod t).tens v).GoodIso ((r.tens v).prod (t.tens v)) (prodTens X Y Z) where
  hom := ((Good.fst r t).tens (Good.id v)).prod ((Good.snd r t).tens (Good.id v))
  inv := by
    apply Good.of_inl_inr
    · rw [prodTens_symm_inl]
      exact (Good.inl r t).tens (Good.id v)
    · rw [prodTens_symm_inr]
      exact (Good.inr r t).tens (Good.id v)

theorem tensProd :
    (r.tens (t.prod v)).GoodIso ((r.tens t).prod (r.tens v)) (tensProd X Y Z) where
  hom := ((Good.id r).tens (Good.fst t v)).prod ((Good.id r).tens (Good.snd t v))
  inv := by
    apply Good.of_inl_inr
    · rw [tensProd_symm_inl]
      exact (Good.id r).tens (Good.inl t v)
    · rw [tensProd_symm_inr]
      exact (Good.id r).tens (Good.inr t v)

end GoodIso
end Rep

/-! ### Decor tensor -/

open Rep
variable {a b c : I → ℝ} {z : f.Zs I G}

private theorem tensorRaw_good (e : a + b = c)
    {x : (s.decor f a).Raw X} {w : (s.decor f a).Raw W}
    {y : (s.decor f b).Raw Y} {v : (s.decor f b).Raw Z} {g k}
    (h : (s.decor f a).Good x w g) (h' : (s.decor f b).Good y v k) :
    (s.decor f c).Good (tensorRaw e x y) (tensorRaw e w v) (g ⊗ₕ k) :=
  (repGood h).tens (repGood h')

instance tensorAs_lawful (e : a + b = c) : (s.tensorAs f e).Lawful :=
  Decor.Tensor.lawful_ofRaw _ (tensorRaw_good e) (fun d r => d.val.tens_form r.val 1)

theorem tensorAs_mark (e : a + b = c) (hr : r.Valid a) (ht : t.Valid b) :
    (s.tensorAs f e).map hr.mark ht.mark = (hr.tensAs ht e).mark :=
  Decor.Tensor.ofRaw_mark _ (tensorRaw_good e) hr.raw ht.raw

theorem tensor_mark (hr : r.Valid a) (ht : t.Valid b) :
    (s.tensor f a b).map hr.mark ht.mark = (hr.tens ht).mark :=
  tensorAs_mark rfl ..

theorem tensorAs_rep_goodIso (e : a + b = c)
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) :
    (x.rep.tens y.rep).GoodIso ((s.tensorAs f e).map x y).rep (.refl _) :=
  (x.rep_valid.tensAs y.rep_valid e).goodIso_rep

theorem tensorAs_rep_form (e : a + b = c)
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) (z) :
    ((s.tensorAs f e).map x y).rep.form z = (x.rep.form z).tens (y.rep.form z) := by
  rw [tensorAs_eq, Valid.form_rep_mark, tens_form]

/-- The form on the tensor after rotation. -/
theorem push_tensorAs_form (e : a + b = c)
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) (z) :
    ((s.push f c z).map ((s.tensorAs f e).map x y)).form =
      ((s.push f a z).map x).form.tens ((s.push f b z).map y).form := by
  rw [push_form, tensorAs_rep_form, push_form, push_form]

theorem pushAs_tensorAs {a' b' c' : I → ℝ}
    (e : a + b = c) (e' : a' + b' = c')
    (ea : z.scale a = a') (eb : z.scale b = b') (ec : z.scale c = c')
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) :
    (s.pushAs ec).map ((s.tensorAs f e).map x y) =
      (s.tensorAs f e').map ((s.pushAs ea).map x) ((s.pushAs eb).map y) := by
  rewrite [tensorAs_eq e, pushAs_mark, pushAs_eq ea, pushAs_eq eb, tensorAs_mark]
  exact Valid.mark_congr _ _ (x.rep.rotate_tens y.rep z)

theorem push_tensor (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y)
    (z : f.Zs I G) :
    (s.push f _ z).map ((s.tensor f a b).map x y) =
      (s.tensorAs f (z.scale_add a b).symm).map ((s.push f a z).map x) ((s.push f b z).map y) :=
  pushAs_tensorAs rfl _ rfl rfl rfl x y

theorem pushAs_unitMark (z : f.Zs I G) :
    (s.pushAs z.scale_zero).map (s.unitMark f) = s.unitMark f := by
  unfold unitMark
  rewrite [pushAs_mark]
  exact Valid.mark_congr _ _ (s.rotate_unit ..)

theorem unitMark_form :
    (s.unitMark f).form = s.B.unit.form :=
  ((s.valid_unit f).form_mark).trans (s.unit_form ..)

theorem unitMark_rep_form (z) :
    (s.unitMark f).rep.form z = s.B.unit.form :=
  ((s.valid_unit f).form_rep_mark z).trans (s.unit_form ..)

theorem Rep.Valid.transport_mark_iff {e : X ≅ₒ Y}
    (hr : r.Valid a) (ht : t.Valid a) :
    hr.mark.transport e = ht.mark ↔ r.GoodIso t e := by
  rw [Decor.Mark.transport_eq_iff, allows_mark, allows_mark]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.hom, h.inv⟩⟩

theorem tensorAs_braid (e : a + b = c) (e' : b + a = c)
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) :
    ((s.tensorAs f e).map x y).transport (X.braid Y) = (s.tensorAs f e').map y x := by
  rw [tensorAs_eq, tensorAs_eq, Valid.transport_mark_iff]
  exact GoodIso.braid ..

theorem tensorAs_assoc {p q d : I → ℝ}
    (e : a + b = p) (e' : p + c = d) (g : b + c = q) (g' : a + q = d)
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) (z : (s.decor f c).Mark Z) :
    ((s.tensorAs f e').map ((s.tensorAs f e).map x y) z).transport (X.assoc Y Z) =
      (s.tensorAs f g').map x ((s.tensorAs f g).map y z) := by
  rw [← x.mark_rep, ← y.mark_rep, ← z.mark_rep]
  simp only [tensorAs_mark, Valid.transport_mark_iff]
  exact GoodIso.assoc ..

theorem tensorAs_unitLeft (x : (s.decor f a).Mark X) :
    ((s.tensorAs f (zero_add a)).map (s.unitMark f) x).transport X.unitLeft = x := by
  rw [← x.mark_rep, unitMark, tensorAs_mark, Valid.transport_mark_iff]
  exact GoodIso.unitLeft ..

theorem tensorAs_unitRight (x : (s.decor f a).Mark X) :
    ((s.tensorAs f (add_zero a)).map x (s.unitMark f)).transport X.unitRight = x := by
  rw [← x.mark_rep, unitMark, tensorAs_mark, Valid.transport_mark_iff]
  exact GoodIso.unitRight ..

end Deck.Screen
end OAI.NumberTheory.BSD
