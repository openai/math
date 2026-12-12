import OAI.CategoryTheory.DG.StableAbelian

/-!
A suspension pushout constructs the connecting map of a short exact sequence in the homotopy
category.
-/

/-! ## Exact pairs on the homotopy category -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

open CofiberCalculus

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]

variable {x y z : C} {X Y Z : Ho C}

def DerivedExactPair (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (x y z : C) (i : x ⟶ y) (q : y ⟶ z), ShortExact i q ∧
    ∃ (a : Ho.of x ≅ X) (b : Ho.of y ≅ Y) (c : Ho.of z ≅ Z),
      ho i ≫ b.hom = a.hom ≫ f ∧ ho q ≫ c.hom = b.hom ≫ g

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem ShortExact.derivedExactPair {i : x ⟶ y} {q : y ⟶ z} (s : ShortExact i q) :
    DerivedExactPair (ho i) (ho q) :=
  ⟨_, _, _, _, _, s, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp⟩

theorem DerivedExactPair.iso {X' Y' Z' : Ho C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (p : DerivedExactPair f g)
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = b.hom ≫ g') :
    DerivedExactPair f' g' := by
  obtain ⟨_, _, _, _, _, s, a', b', c', hi, hq⟩ := p
  refine ⟨_, _, _, _, _, s, a' ≪≫ a, b' ≪≫ b, c' ≪≫ c, ?_, ?_⟩
  · rw [Iso.trans_hom, ← assoc, hi, assoc, hf, Iso.trans_hom, assoc]
  · rw [Iso.trans_hom, ← assoc, hq, assoc, hg, Iso.trans_hom, assoc]

variable [HasCoproducts.{0} C] [StableAbelian C]

theorem DerivedExactPair.zero (p : DerivedExactPair f g) : f ≫ g = 0 := by
  obtain ⟨_, _, _, _, _, s, a, b, c, hi, hq⟩ := p
  rw [← cancel_epi a.hom, ← assoc, ← hi, assoc, ← hq, ← assoc,
    ← ho_comp, s.zero, ho_zero, zero_comp, comp_zero]

theorem derivedExactPair_cone (f : X ⟶ Y) : ∃ (Z : Ho C) (g : Y ⟶ Z), DerivedExactPair f g := by
  obtain ⟨x⟩ := X
  obtain ⟨y⟩ := Y
  obtain ⟨_, s, k, ws, h⟩ := post f
  obtain ⟨_, i, r, _, m, rfl, wr, _⟩ := cyl k
  let e := wr.isoHo ≪≫ ws.isoHo.symm
  refine ⟨_, e.inv ≫ ho (cokernel.π i),
    (ShortExact.coker i).derivedExactPair.iso (Iso.refl _) e (Iso.refl _) ?_ ?_⟩
  · rw [Iso.refl_hom, id_comp]
    simp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [← assoc, WeakEq.isoHo_hom, ← ho_comp, ← h, ← WeakEq.isoHo_hom ws, assoc,
      Iso.hom_inv_id, comp_id]
  · rw [Iso.refl_hom, comp_id, Iso.hom_inv_id_assoc]

variable {i : x ⟶ y} {q : y ⟶ z} {T : Ho C}

theorem ShortExact.ho_desc (s : ShortExact i q)
    (t : Ho.of y ⟶ T) (h : ho i ≫ t = 0) : ∃ u, ho q ≫ u = t := by
  obtain ⟨T⟩ := T
  obtain ⟨_, r, k, wr, e⟩ := post t
  have nk : Null (i ≫ k) := by
    rw [null_iff, ho_comp, ← e, ← assoc, h, zero_comp]
  obtain ⟨v, a, b, hv, eq⟩ := nk
  obtain ⟨p, hp, fac⟩ := s.push (IsPushout.of_hasPushout i a)
  have wp := hp.weakEq_g.mpr hv
  refine ⟨wp.isoHo.inv ≫ ho (pushout.desc k b eq.symm) ≫ wr.isoHo.inv, ?_⟩
  rw [← fac, ho_comp, assoc, ← WeakEq.isoHo_hom wp, Iso.hom_inv_id_assoc, ← assoc,
    ← ho_comp, pushout.inl_desc, ← e, ← WeakEq.isoHo_hom wr, assoc, Iso.hom_inv_id, comp_id]

theorem DerivedExactPair.right (p : DerivedExactPair f g)
    (t : Y ⟶ T) (h : f ≫ t = 0) : ∃ u, g ≫ u = t := by
  obtain ⟨_, _, _, i, q, s, a, b, c, hi, hq⟩ := p
  obtain ⟨u, e⟩ := s.ho_desc (b.hom ≫ t)
    (by rw [← assoc, hi, assoc, h, comp_zero])
  exact ⟨c.inv ≫ u, by
    rw [← cancel_epi b.hom, ← assoc, ← hq, assoc, Iso.hom_inv_id_assoc, e]⟩

theorem ShortExact.ho_lift (s : ShortExact i q)
    (t : T ⟶ Ho.of y) (h : t ≫ ho q = 0) : ∃ u, u ≫ ho i = t := by
  obtain ⟨T⟩ := T
  obtain ⟨_, r, k, wr, _, e⟩ := roof t
  have nk : Null (k ≫ q) := by
    rw [null_iff, ho_comp, ← e, assoc, h, comp_zero]
  obtain ⟨v, a, b, hv, eq⟩ := nk
  obtain ⟨j, sj, fac⟩ := s.pull (IsPullback.of_hasPullback q b)
  have wj := sj.weakEq_f.mpr hv
  refine ⟨wr.isoHo.inv ≫ ho (pullback.lift k a eq.symm) ≫ wj.isoHo.inv, ?_⟩
  rw [← fac, ho_comp, assoc, assoc, ← WeakEq.isoHo_hom wj, Iso.inv_hom_id_assoc,
    ← ho_comp, pullback.lift_fst, ← e, ← WeakEq.isoHo_hom wr, Iso.inv_hom_id_assoc]

theorem DerivedExactPair.left (p : DerivedExactPair f g)
    (t : T ⟶ Y) (h : t ≫ g = 0) : ∃ u, u ≫ f = t := by
  obtain ⟨_, _, _, i, q, s, a, b, c, hi, hq⟩ := p
  obtain ⟨u, e⟩ := s.ho_lift (t ≫ b.inv) (by
    rw [← cancel_mono c.hom, assoc, hq, assoc, Iso.inv_hom_id_assoc, h, zero_comp])
  exact ⟨u ≫ a.hom, by rw [assoc, ← hi, ← assoc, e, assoc, Iso.inv_hom_id, comp_id]⟩

variable {x' y' z' : C}

theorem rectify (j : x ⟶ y) (j' : x' ⟶ y')
    (α : DerivedHom x x') (β : DerivedHom y y') (sq : ho j ≫ β = α ≫ ho j') :
    ∃ (u v : C) (k : u ⟶ v)
      (a : u ⟶ x) (a' : u ⟶ x') (b : v ⟶ y) (b' : v ⟶ y'),
      Mono k ∧ WeakEq a ∧ WeakEq b ∧
      k ≫ b = a ≫ j ∧ k ≫ b' = a' ≫ j' ∧
      ho a ≫ α = ho a' ∧ ho b ≫ β = ho b' := by
  -- First arrange strict commutation on the left by pullback.
  obtain ⟨v, b, b', wb, ep, eqb⟩ := roof β
  have : ∃ (u : C) (a : u ⟶ x) (a' : u ⟶ x') (k : u ⟶ v),
      WeakEq a ∧ k ≫ b = a ≫ j ∧ ho a ≫ α = ho a' := by
    obtain ⟨_, a, a', wa, _, e⟩ := roof α
    let p := IsPullback.of_hasPullback b (a ≫ j)
    exact ⟨_, pullback.snd b (a ≫ j) ≫ a, pullback.snd b (a ≫ j) ≫ a',
      pullback.fst b (a ≫ j), (pull_weakEq p wb).comp wa, by rw [p.w, assoc],
      by rw [ho_comp, assoc, e, ← ho_comp]⟩
  obtain ⟨u, a, a', k, wa, hk, eqa⟩ := this
  have d : Null (a' ≫ j' - k ≫ b') := by
    rw [← ho_eq_iff, ho_comp, ho_comp, ← eqa, ← eqb, assoc, ← sq, ← assoc,
      ← assoc, ← ho_comp, ← ho_comp, hk]
  obtain ⟨t, l, r, ht, e⟩ := d

  obtain ⟨_, K, p, _, m, fac, wp, _⟩ := cyl (biprod.lift k l)
  let fst : v ⊞ t ⟶ v := biprod.fst
  have hb : ho (fst ≫ b) ≫ β = ho (biprod.desc b' r) := by
    have wi := ht.inl (x := v)
    have := wi.isIso
    rw [← cancel_epi (ho (biprod.inl : v ⟶ v ⊞ t)),
      ← assoc, ← ho_comp, ← assoc, show biprod.inl ≫ fst = 𝟙 _ from biprod.inl_fst,
      id_comp, eqb, ← ho_comp, biprod.inl_desc]
  refine ⟨_, _, K, a, a', p ≫ fst ≫ b, p ≫ biprod.desc b' r, m, wa,
    wp.comp (ht.fst.comp wb), ?_, ?_, eqa, ?_⟩
  · rw [← assoc, fac, ← assoc]
    exact (congrArg (· ≫ b) (biprod.lift_fst k l)).trans hk
  · rw [← assoc, fac, biprod.lift_desc, e, add_sub_cancel]
  · rw [ho_comp, assoc, hb, ← ho_comp]

theorem ShortExact.unique {i' : x' ⟶ y'} {q' : y' ⟶ z'}
    (s : ShortExact i q) (s' : ShortExact i' q')
    (α : Ho.of x ≅ Ho.of x') (β : Ho.of y ≅ Ho.of y')
    (sq : ho i ≫ β.hom = α.hom ≫ ho i') :
    ∃ γ : Ho.of z ≅ Ho.of z', ho q ≫ γ.hom = β.hom ≫ ho q' := by
  obtain ⟨u, v, k, a, a', b, b', m, wa, wb, h, h', ea, eb⟩ :=
    rectify i i' α.hom β.hom sq
  have := wa.isIso
  have := wb.isIso
  have wa' : WeakEq a' := by rw [← iso_iff, ← ea]; infer_instance
  have wb' : WeakEq b' := by rw [← iso_iff, ← eb]; infer_instance
  have t := ShortExact.coker k
  obtain ⟨c, hc⟩ := t.desc (b ≫ q) (by rw [← assoc, h, assoc, s.zero, comp_zero])
  obtain ⟨c', hc'⟩ := t.desc (b' ≫ q') (by rw [← assoc, h', assoc, s'.zero, comp_zero])
  have wc := (three t s a b c h hc).right wa wb
  have wc' := (three t s' a' b' c' h' hc').right wa' wb'
  refine ⟨wc.isoHo.symm ≪≫ wc'.isoHo, ?_⟩
  rw [← cancel_epi (ho b), ← assoc, ← ho_comp, ← hc, ho_comp, assoc,
    Iso.trans_hom, Iso.symm_hom, ← WeakEq.isoHo_hom wc, Iso.hom_inv_id_assoc,
    WeakEq.isoHo_hom, ← ho_comp, hc', ← assoc, eb, ← ho_comp]

/-- Uniqueness up to isomorphism of the third object. -/
theorem DerivedExactPair.unique {Z' : Ho C} {g' : Y ⟶ Z'}
    (p : DerivedExactPair f g) (p' : DerivedExactPair f g') : ∃ e : Z ≅ Z', g ≫ e.hom = g' := by
  obtain ⟨_, _, _, _, _, s, a, b, c, hi, hq⟩ := p
  obtain ⟨_, _, _, _, _, s', a', b', c', hi', hq'⟩ := p'
  obtain ⟨d, h⟩ := s.unique s' (a ≪≫ a'.symm) (b ≪≫ b'.symm) (by
    rw [← cancel_mono b'.hom]
    simp only [Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id,
      hi, hi', Iso.inv_hom_id_assoc])
  refine ⟨c.symm ≪≫ d ≪≫ c', ?_⟩
  rw [← cancel_epi b.hom, ← assoc, ← hq, assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc, Iso.trans_hom, ← assoc, h, assoc, hq',
    Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id_assoc]

end StableAbelian

end

end OAI.CategoryTheory.DG

/-! ## Connecting map of a short exact sequence -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

open CofiberCalculus

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
  [HasCoproducts.{0} C] [StableAbelian C]

variable {x y z x' y' z' : C}

structure SuspensionPushout (i : x ⟶ y) (q : y ⟶ z) where
  w : C
  j : y ⟶ w
  k : contractibleMiddle.obj x ⟶ w
  sq : IsPushout i (incl.app x) j k
  p : w ⟶ z
  r : w ⟶ suspension.obj x
  kp : ShortExact k p
  jr : ShortExact j r
  jp : j ≫ p = q
  kr : k ≫ r = proj.app x

variable {i : x ⟶ y} {q : y ⟶ z} {i' : x' ⟶ y'} {q' : y' ⟶ z'}

theorem ShortExact.hasSuspensionPushout (s : ShortExact i q) :
    Nonempty (SuspensionPushout i q) := by
  let sq := IsPushout.of_hasPushout i (incl.app x)
  obtain ⟨p, kp, jp⟩ := s.push sq
  obtain ⟨r, jr, kr⟩ := (seq x).push sq.flip
  exact ⟨_, _, _, sq, p, r, kp, jr, jp, kr⟩

namespace SuspensionPushout

variable (b : SuspensionPushout i q)

theorem weakEq_p : WeakEq b.p := b.kp.weakEq_g.mpr (acyclic x)

def delta : DerivedHom z (suspension.obj x) :=
  b.weakEq_p.isoHo.inv ≫ ho b.r

theorem fac : ho b.p ≫ b.delta = ho b.r :=
  Iso.hom_inv_id_assoc b.weakEq_p.isoHo _

theorem isIso_delta (h : Acyclic y) : IsIso b.delta := by
  have := (b.jr.weakEq_g.mpr h).isIso
  unfold delta
  infer_instance

/-- Naturality, including independence of bridge. -/
theorem natural (b' : SuspensionPushout i' q')
    (u : x ⟶ x') (v : y ⟶ y') (d : z ⟶ z')
    (hi : i ≫ v = u ≫ i') (hq : q ≫ d = v ≫ q') :
    b.delta ≫ ho (suspension.map u) = ho d ≫ b'.delta := by
  have sq : i ≫ v ≫ b'.j = incl.app x ≫ contractibleMiddle.map u ≫ b'.k := by
    rw [← assoc, hi, assoc, b'.sq.w, ← assoc,
      show u ≫ incl.app x' = incl.app x ≫ contractibleMiddle.map u from incl.naturality u, assoc]
  let f := b.sq.desc _ _ sq
  have fj : b.j ≫ f = v ≫ b'.j := b.sq.inl_desc ..
  have fk : b.k ≫ f = contractibleMiddle.map u ≫ b'.k := b.sq.inr_desc ..
  have fp : b.p ≫ d = f ≫ b'.p := b.sq.hom_ext
    (by rw [← assoc, b.jp, hq, ← assoc _ f, fj, assoc, b'.jp])
    (by rw [← assoc, b.kp.zero, zero_comp, ← assoc, fk, assoc, b'.kp.zero, comp_zero])
  have fr : b.r ≫ suspension.map u = f ≫ b'.r := b.sq.hom_ext
    (by rw [← assoc, b.jr.zero, zero_comp, ← assoc, fj, assoc, b'.jr.zero, comp_zero])
    (by rw [← assoc, b.kr, ← assoc _ f, fk, assoc, b'.kr, proj.naturality])
  have := b.weakEq_p.isIso
  rw [← cancel_epi (ho b.p), ← assoc, b.fac, ← ho_comp, fr,
    ← assoc, ← ho_comp, fp, ho_comp, ho_comp, assoc, b'.fac]

theorem derivedExactPair : DerivedExactPair (ho q) b.delta :=
  b.jr.derivedExactPair.iso (Iso.refl _) b.weakEq_p.isoHo (Iso.refl _)
    (by rw [WeakEq.isoHo_hom, ← ho_comp, b.jp, Iso.refl_hom, id_comp])
    (by rw [WeakEq.isoHo_hom, b.fac, Iso.refl_hom, comp_id])

/-- Second bridge and naturality identify the next connecting pair. -/
theorem derivedExactPair_next : DerivedExactPair b.delta (ho (suspension.map i)) := by
  obtain ⟨b'⟩ := b.jr.hasSuspensionPushout
  obtain ⟨t⟩ := (seq y).hasSuspensionPushout
  have := t.isIso_delta (acyclic y)
  -- Morphism of short exact sequences from (j,r) to the suspension sequence on y, identity on the
  -- left.
  let f := b.sq.desc _ _ (show i ≫ incl.app y = _ from incl.naturality i)
  have fj : b.j ≫ f = incl.app y := b.sq.inl_desc ..
  have fk : b.k ≫ f = contractibleMiddle.map i := b.sq.inr_desc ..
  have fr : b.r ≫ suspension.map i = f ≫ proj.app y := b.sq.hom_ext
    (by rw [← assoc, b.jr.zero, zero_comp, ← assoc, fj, (seq y).zero])
    (by rw [← assoc, b.kr, ← assoc _ f, fk, proj.naturality])
  have e := b'.natural t (𝟙 y) f (suspension.map i) (by rw [fj, id_comp]) fr
  rw [suspension.map_id, ho_id, comp_id] at e
  refine b'.derivedExactPair.iso b.weakEq_p.isoHo (Iso.refl _) (asIso t.delta).symm
    (by rw [Iso.refl_hom, comp_id, WeakEq.isoHo_hom, b.fac]) ?_
  rw [e, Iso.symm_hom, Iso.refl_hom, id_comp, assoc]
  change _ ≫ (asIso t.delta).hom ≫ _ = _
  rw [Iso.hom_inv_id, comp_id]

end SuspensionPushout

def isoFromHo
    {C : Type u} [Category.{v} C] [Relative C]
    {D : Type u'} [Category.{v'} D]
    (F G : Ho C ⥤ D)
    (e : ∀ x, F.obj (.of x) ≅ G.obj (.of x))
    (h : ∀ ⦃x y : C⦄ (f : x ⟶ y),
      F.map (ho f) ≫ (e y).hom = (e x).hom ≫ G.map (ho f)) : F ≅ G :=
  NatIso.ofComponents (fun x => e x.obj)
    (fun f => Ho.naturality F G (fun x => (e x).hom) (fun g => h g) f)

def shiftHo : Ho C ⥤ Ho C := suspension_homotopical.lift

theorem shift_map (i : x ⟶ y) :
    shiftHo.map (ho i) = ho (suspension.map i) :=
  suspension_homotopical.map_ho _

instance : (shiftHo (C := C)).IsEquivalence := by
  let E := (suspension (C := C)).asEquivalence
  let η := E.unitIso
  let ε := E.counitIso
  have d : Homotopical E.inverse := by
    intro x y f h
    rw [← suspension_weakEq, ← WeakEq.left (WeakEq.iso (ε.hom.app y))]
    have e : suspension.map (E.inverse.map f) ≫ ε.hom.app y = ε.hom.app x ≫ f :=
      ε.hom.naturality f
    rw [e]
    exact (WeakEq.iso _).comp h
  refine .mk' d.lift
    (isoFromHo _ _ (fun x => (localizationFunctor C).mapIso (η.app x)) ?_)
    (isoFromHo _ _ (fun x => (localizationFunctor C).mapIso (ε.app x)) ?_)
  · intro x y f
    change ho f ≫ ho (η.hom.app y) = ho (η.hom.app x) ≫ d.map (shiftHo.map (ho f))
    rw [shift_map, d.map_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (η.hom.naturality f)
  · intro x y f
    change shiftHo.map (d.map (ho f)) ≫ ho (ε.hom.app y) = ho (ε.hom.app x) ≫ ho f
    rw [d.map_ho, shift_map, ← ho_comp, ← ho_comp]
    exact congrArg ho (ε.hom.naturality f)

variable {X Y Z : Ho C} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem DerivedExactPair.shift (p : DerivedExactPair f g) :
    DerivedExactPair (shiftHo.map f) (shiftHo.map g) := by
  obtain ⟨_, _, _, i, q, s, a, b, c, hi, hq⟩ := p
  refine (s.map suspension).derivedExactPair.iso (shiftHo.mapIso a) (shiftHo.mapIso b)
    (shiftHo.mapIso c) ?_ ?_
  · simp only [Functor.mapIso_hom, ← shift_map, ← shiftHo.map_comp, hi]
  · simp only [Functor.mapIso_hom, ← shift_map, ← shiftHo.map_comp, hq]

theorem derivedExactPair_of_shift (p : DerivedExactPair (shiftHo.map f) (shiftHo.map g)) :
    DerivedExactPair f g := by
  obtain ⟨_, g', p'⟩ := derivedExactPair_cone f
  obtain ⟨e, h⟩ := p'.shift.unique p
  refine p'.iso (Iso.refl _) (Iso.refl _) (shiftHo.preimageIso e) (by simp) ?_
  apply shiftHo.map_injective
  simpa using h

theorem DerivedExactPair.rotate (p : DerivedExactPair f g) :
    ∃ t, DerivedExactPair g t ∧ DerivedExactPair t (shiftHo.map f) := by
  obtain ⟨_, _, _, i, q, s, a, b, c, hi, hq⟩ := p
  obtain ⟨u⟩ := s.hasSuspensionPushout
  let t := c.inv ≫ u.delta ≫ (shiftHo.mapIso a).hom
  have h : u.delta ≫ (shiftHo.mapIso a).hom = c.hom ≫ t :=
    (c.hom_inv_id_assoc _).symm
  exact ⟨t, u.derivedExactPair.iso b c _ hq h,
    u.derivedExactPair_next.iso c _ (shiftHo.mapIso b) h
      (by simp only [Functor.mapIso_hom, ← shift_map, ← shiftHo.map_comp, hi])⟩

/-- Exact-pair calculus on the homotopy category. -/
instance : CofiberCalculus (Ho C) where
  ExactPair := DerivedExactPair
  susp := shiftHo
  additive := (sums_of_preserves shiftHo).additive
  zero := DerivedExactPair.zero
  left h _ t := h.left t
  right h _ t := h.right t
  cone := derivedExactPair_cone
  iso h := h.iso
  shift _ _ := ⟨DerivedExactPair.shift, derivedExactPair_of_shift⟩
  rotate := DerivedExactPair.rotate

instance : UniqueCofibers (Ho C) := ⟨DerivedExactPair.unique⟩

theorem ShortExact.ex (s : ShortExact i q) : ExactPair (ho i) (ho q) :=
  s.derivedExactPair

theorem ex_iff : ExactPair f g ↔ DerivedExactPair f g := .rfl

theorem susp_ho (i : x ⟶ y) : susp.map (ho i) = ho (suspension.map i) :=
  shift_map i

end StableAbelian

end

end OAI.CategoryTheory.DG

/-! ## Exactness of lifted functors and stable properties of objects -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

open CofiberCalculus

universe v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]

variable {F : C ⥤ D}

theorem PreservesSES.comp {G : D ⥤ E} (f : PreservesSES F) (g : PreservesSES G) :
    PreservesSES (F ⋙ G) := fun _ _ _ _ _ h => g (f h)

theorem PreservesSES.zero (h : PreservesSES F) : F.PreservesZeroMorphisms := by
  have z : F.map (𝟙 (0 : C)) = 0 := by
    have e := (h (ShortExact.idL 0)).zero
    rwa [← F.map_comp, show (𝟙 (0 : C) ≫ 0) = 𝟙 (0 : C) from Subsingleton.elim ..] at e
  constructor
  intro x y
  have : (0 : x ⟶ y) = 0 ≫ 𝟙 (0 : C) ≫ 0 := zero_comp.symm
  rw [this, F.map_comp, F.map_comp, z, zero_comp, comp_zero]

variable [Relative C] [Relative D] [Relative E]

theorem PreservesSES.acyclic (h : PreservesSES F) (d : Homotopical F)
    {x : C} (hx : Acyclic x) : Acyclic (F.obj x) := by
  have := h.zero
  apply (acyclic_iff (d hx)).mpr
  have : IsZero (F.obj 0) :=
    F.map_isZero (isZero_zero C)
  unfold Acyclic
  rw [this.eq_of_src (0 : F.obj 0 ⟶ 0) (this.iso (isZero_zero D)).hom]
  exact WeakEq.iso _

/-- We-equivalent strict models of operations here preserve short exact sequences and sums in
addition to weak equivalences. -/
structure ExactCocontinuous (F : C ⥤ D) : Prop where
  homotopical : Homotopical F
  preservesSES : PreservesSES F
  sums : Sums F

theorem ExactCocontinuous.comp {G : D ⥤ E} (f : ExactCocontinuous F) (g : ExactCocontinuous G) :
    ExactCocontinuous (F ⋙ G) :=
  ⟨fun _ _ _ h => g.homotopical (f.homotopical h), f.preservesSES.comp g.preservesSES,
      f.sums.comp g.sums⟩

theorem ExactCocontinuous.id : ExactCocontinuous (𝟭 C) :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ s => s, Sums.id⟩

theorem ExactCocontinuous.iso {G : C ⥤ D} (h : ExactCocontinuous F) (e : F ≅ G) :
    ExactCocontinuous G := by
  refine ⟨?_, h.preservesSES.iso e, h.sums.iso e⟩
  intro x y f hf
  rw [← WeakEq.right (WeakEq.iso (e.hom.app x)), ← e.hom.naturality]
  exact (h.homotopical hf).comp (WeakEq.iso _)

/-- Localizing property of strict objects. -/
structure Localizing (P : ObjectProperty C) : Prop where
  weakEq : ∀ {x y : C} (f : x ⟶ y), WeakEq f → (P x ↔ P y)
  shortExact : ∀ {x y z : C} {i : x ⟶ y} {q : y ⟶ z}, ShortExact i q → TwoOutOfThree (P x) (P y) (P z)
  sums : ∀ {J : Type} {x : J → C} {y : C} {a : ∀ j, x j ⟶ y},
      IsSum a → (∀ j, P (x j)) → P y

variable {P : ObjectProperty C}

theorem Localizing.all {J : Sort*} {P : J → ObjectProperty C}
    (h : ∀ j, StableAbelian.Localizing (P j)) :
    StableAbelian.Localizing (fun x => ∀ j, P j x) where
  weakEq f hf := forall_congr' fun j => (h j).weakEq f hf
  shortExact s :=
    ⟨fun y z j => ((h j).shortExact s).left (y j) (z j),
     fun x z j => ((h j).shortExact s).middle (x j) (z j),
     fun x y j => ((h j).shortExact s).right (x j) (y j)⟩
  sums s hx j := (h j).sums s fun i => hx i j

theorem Localizing.zero (h : StableAbelian.Localizing P) : P 0 :=
  h.sums (a := fun _ : Empty => (0 : (0 : C) ⟶ 0)) (IsSum.mk
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => ⟨0, fun j => j.elim⟩))
    (fun j => j.elim)

theorem Localizing.acyclic (h : StableAbelian.Localizing P) {x : C} (h' : Acyclic x) : P x :=
  (h.weakEq _ h').mpr h.zero

variable [HasCoproducts.{0} D] [StableAbelian D]

theorem Localizing.naturality {G : C ⥤ D} (f : ExactCocontinuous F) (g : ExactCocontinuous G)
    (t : F ⟶ G) :
    StableAbelian.Localizing (fun x => WeakEq (t.app x)) where
  weakEq u hu := by
    rw [← WeakEq.left (g.homotopical hu), ← t.naturality, WeakEq.right (f.homotopical hu)]
  shortExact s := three (f.preservesSES s) (g.preservesSES s)
    (t.app _) (t.app _) (t.app _) (t.naturality _) (t.naturality _)
  sums s hx := StableAbelian.sums (f.sums s) (g.sums s)
    (fun _ => t.app _) (fun _ => t.naturality _) hx

variable [HasCoproducts.{0} C] [StableAbelian C]

theorem Localizing.ho (h : StableAbelian.Localizing P) {x y : C} (e : Ho.of x ≅ Ho.of y) :
    P x ↔ P y := by
  obtain ⟨_, s, k, ws, eq⟩ := post e.hom
  have := ws.isIso
  have wk : WeakEq k := by rw [← iso_iff, ← eq]; infer_instance
  exact (h.weakEq k wk).trans (h.weakEq s ws).symm

theorem Localizing.isLocal (h : StableAbelian.Localizing P) :
    CofiberCalculus.Localizing (fun X : Ho C => P X.obj) where
  iso _ _ e := (h.ho e).mp
  sums _ x _ _ s hx :=
    (h.ho ((ho_sum (IsSum.sigma (fun i => (x i).obj))).iso s)).mp
      (h.sums (IsSum.sigma _) hx)
  cone _ _ _ _ _ e hx hy := by
    obtain ⟨_, _, _, _, _, s, a, b, c, _, _⟩ := ex_iff.mp e
    exact (h.ho c).mp ((h.shortExact s).right ((h.ho a).mpr hx) ((h.ho b).mpr hy))
  suspend X :=
    ⟨fun hx => (h.shortExact (seq X.obj)).right hx (h.acyclic (StableAbelian.acyclic _)),
     (h.shortExact (seq X.obj)).left (h.acyclic (StableAbelian.acyclic _))⟩

/-- To prove exactness of a functor from the homotopy category, test on strict short exact rows. -/
theorem exact_of_preservesSES {K : Type u'} [Category.{v'} K] [Preadditive K] [CofiberCalculus K]
    (G : Ho C ⥤ K)
    (h : ∀ ⦃x y z : C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄,
      ShortExact f g → ExactPair (G.map (ho f)) (G.map (ho g))) : Exact G := by
  intro _ _ _ _ _ e
  obtain ⟨_, _, _, _, _, s, a, b, c, hf, hg⟩ := ex_iff.mp e
  exact CofiberCalculus.iso (h s) (G.mapIso a) (G.mapIso b) (G.mapIso c)
    (by simpa using congrArg G.map hf)
    (by simpa using congrArg G.map hg)

theorem exact_lift (d : Homotopical F) (h : PreservesSES F) : Exact d.lift :=
  exact_of_preservesSES _ fun _ _ _ _ _ s => by
    simpa using (h s).ex

theorem comm_lift (d : Homotopical F) (h : PreservesSES F) : CommutesSuspension d.lift := by
  let b := fun x => (h (seq x)).hasSuspensionPushout.some
  have inst (x) := (b x).isIso_delta (h.acyclic d (acyclic x))
  refine ⟨isoFromHo _ _ (fun x => asIso (b x).delta) ?_⟩
  intro x y f
  change d.map (susp.map (ho f)) ≫ (b y).delta =
    (b x).delta ≫ susp.map (d.map (ho f))
  rw [susp_ho, d.map_ho, d.map_ho, susp_ho]
  exact ((b x).natural (b y) (F.map f) (F.map (contractibleMiddle.map f)) (F.map (suspension.map f))
    (by simpa only [F.map_comp] using! congrArg F.map (incl.naturality f).symm)
    (by simpa only [F.map_comp] using congrArg F.map (proj.naturality f).symm)).symm

theorem ExactCocontinuous.exact (h : ExactCocontinuous F) : Exact h.homotopical.lift :=
  exact_lift _ h.preservesSES

theorem ExactCocontinuous.comm (h : ExactCocontinuous F) : CommutesSuspension h.homotopical.lift :=
  comm_lift _ h.preservesSES

theorem ExactCocontinuous.lift_sums (h : ExactCocontinuous F) : Sums h.homotopical.lift :=
  sums_lift _ h.sums

end StableAbelian

end

end OAI.CategoryTheory.DG

/-! ## Exactness and sums detected at the point-set level -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

open CofiberCalculus

universe v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]

variable [Relative C] [Relative D] [Relative E]
variable {J : Type*}

/-- Family of tests for objects of the localizing subcategory. -/
structure LocalizingTests (P : ObjectProperty C) (test : J → C ⥤ D) : Prop where
  localizing : StableAbelian.Localizing P
  exactCocontinuous (j : J) : ExactCocontinuous (test j)
  check {x y : C} (f : x ⟶ y) :
    P x → P y → (∀ j, WeakEq ((test j).map f)) → WeakEq f

variable [HasCoproducts.{0} C] [StableAbelian C]
variable [HasCoproducts.{0} D] [StableAbelian D]

namespace LocalizingTests

variable {P : ObjectProperty C} {test : J → C ⥤ D} (s : LocalizingTests P test)
variable {x y z : C}

theorem isIso (f : DerivedHom x y) (hx : P x) (hy : P y)
    (h : ∀ j, IsIso ((s.exactCocontinuous j).homotopical.lift.map f)) : IsIso f :=
  detect _ P (fun g hg => (s.localizing.weakEq g hg).mp) s.check f hx hy h

theorem sum {I : Type} {x : I → Ho C} {y : Ho C} {a : ∀ i, x i ⟶ y}
    (hx : ∀ i, P (x i).obj) (hy : P y.obj)
    (h : ∀ j, IsSum (fun i => (s.exactCocontinuous j).homotopical.lift.map (a i))) :
    IsSum a := by
  have loc := s.localizing.isLocal
  exact IsSum.detect fun f hf =>
    s.isIso f (loc.sums (IsSum.sigma x) hx) hy fun j =>
      IsSum.map_detect _ (s.exactCocontinuous j).lift_sums (h j) _ hf

include s

omit [HasCoproducts.{0} C] [StableAbelian C] [HasCoproducts.{0} D] [StableAbelian D] in
theorem acyclic (hx : P x) (h : ∀ j, Acyclic ((test j).obj x)) : Acyclic x :=
  s.check _ hx s.localizing.zero (fun j =>
    (h j).weakEq ((s.exactCocontinuous j).preservesSES.acyclic (s.exactCocontinuous j).homotopical acyclic_zero) _)

theorem ex {f : x ⟶ y} {g : y ⟶ z}
    (hx : P x) (hy : P y) (hz : P z) (zero : f ≫ g = 0)
    (h : ∀ j, ShortExact ((test j).map f) ((test j).map g)) :
    ExactPair (ho f) (ho g) := by
  obtain ⟨t, i, r, _, m, fac, wr, _⟩ := cyl f
  have u := ShortExact.coker i
  obtain ⟨k, eq⟩ := u.desc (r ≫ g) (by rw [← assoc, fac, zero])
  have w : WeakEq k := by
    refine s.check k ((s.localizing.shortExact u).right hx ((s.localizing.weakEq r wr).mpr hy)) hz
      ?_
    intro j
    exact (three ((s.exactCocontinuous j).preservesSES u) (h j) (𝟙 _) ((test j).map r)
        ((test j).map k)
      (by rw [id_comp, ← Functor.map_comp, fac])
      (by rw [← Functor.map_comp, ← Functor.map_comp, eq])).right
      (WeakEq.id _) ((s.exactCocontinuous j).homotopical wr)
  exact CofiberCalculus.iso u.ex (Iso.refl _) wr.isoHo w.isoHo
    (by rw [WeakEq.isoHo_hom, ← ho_comp, fac, Iso.refl_hom, id_comp])
    (by rw [WeakEq.isoHo_hom, WeakEq.isoHo_hom, ← ho_comp, ← ho_comp, eq])

variable [HasCoproducts.{0} E] [StableAbelian E]
variable {F : E ⥤ C}

theorem exact (d : Homotopical F) (image : ∀ x, P (F.obj x))
    (h : ∀ j, PreservesSES (F ⋙ test j)) : Exact d.lift := by
  have zero : Acyclic (F.obj 0) := s.acyclic (image _) fun j => by
    have d' : Homotopical (F ⋙ test j) :=
      fun _ _ _ w => (s.exactCocontinuous j).homotopical (d w)
    exact (h j).acyclic d' acyclic_zero
  apply exact_of_preservesSES
  intro x y z f g p
  rw [Homotopical.lift_map, d.map_ho, Homotopical.lift_map, d.map_ho]

  -- The functor need not preserve zero strictly.
  have eq : ho (F.map g - F.map 0) = ho (F.map g) := by
    have n : Null (F.map (0 : y ⟶ z)) :=
      ⟨_, F.map 0, F.map 0, zero, by rw [← F.map_comp, comp_zero]⟩
    rw [ho_sub, (null_iff _).mp n, sub_zero]
  rw [← eq]
  refine s.ex (image _) (image _) (image _) ?_ ?_
  · rw [comp_sub, ← F.map_comp, ← F.map_comp, p.zero, comp_zero, sub_self]
  · intro j
    have := (s.exactCocontinuous j).sums.additive
    have := (h j).zero
    rw [(test j).map_sub, ← Functor.comp_map (f := (0 : y ⟶ z)), Functor.map_zero, sub_zero]
    exact h j p

theorem sums (d : Homotopical F) (image : ∀ x, P (F.obj x))
    (h : ∀ j, Sums (F ⋙ test j)) : Sums d.lift := by
  apply sums_of_down
  intro I x y a u
  change IsSum (fun i => d.map (ho (a i)))
  simp only [d.map_ho]
  refine s.sum (fun i => image (x i)) (image y) ?_
  intro j
  simp only [Homotopical.lift_map, Homotopical.map_ho]
  exact ho_sum (h j u)

end LocalizingTests

end StableAbelian

end

end OAI.CategoryTheory.DG
