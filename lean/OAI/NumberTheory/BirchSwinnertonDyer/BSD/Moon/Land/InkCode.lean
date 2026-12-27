module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe

/-!
Identification of Ink with Common's cocycles on contexts for a single-arrow étale cover.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Land
open Common

variable {X Y Z V X' Y' : Land} {f : X ⟶ Y} {g : X' ⟶ Y'}
variable {p q : Y.absolute.Arg}
variable {A B : Type} [CommRing A] [CommRing B]

def stain (X : Land) (x : Spec (.of A) ⟶ X.scm) : X.Secˣ →* Aˣ :=
  Units.map (X.inspect x).toMonoidHom

lemma stain_ext {u v : X.Secˣ}
    (h : ∀ x : X.absolute.Arg, X.stain x.x u = X.stain x.x v) : u = v :=
  Units.ext (inspect_ext fun x => congrArg Units.val (h (.of (f := algebraMap ℤ _) x)))

lemma stain_map (x : Spec (.of A) ⟶ X.scm) (i : A →+* B) (u : X.Secˣ) :
    X.stain (spMap i ≫ x) u = Units.map i.toMonoidHom (X.stain x u) :=
  Units.ext (inspect_map x i u)

lemma stain_comp (a : X ⟶ Y) (x : Spec (.of A) ⟶ X.scm) (u : Y.Secˣ) :
    Y.stain (x ≫ a.scm) u = X.stain x (a.resUnit u) := rfl

lemma stain_desc_ctx (C : Ctx X.absolute) (u : ∀ p : X.absolute.Arg, C p → pˣ)
    (hn : ∀ {p q : X.absolute.Arg} (i : p ⟶ q) (s : C p),
      u q (C.map i s) = Units.map i.φ.toMonoidHom (u p s))
    (hi : ∀ (p : X.absolute.Arg) (s t : C p), u p s = u p t) :
    ∃ v : X.Secˣ, ∀ (p : X.absolute.Arg) (s : C p), X.stain p.x v = u p s := by
  obtain ⟨a, ha⟩ := C.unit_desc u (fun i s => (hn i s).symm) hi
  refine ⟨Units.map X.absoluteFunc.symm.toMulEquiv.toMonoidHom a,
    fun p s => Eq.trans (Units.ext ?_) (ha p s)⟩
  change X.inspect p.x (X.absoluteFunc.symm _) = _
  rw [← eval_absoluteFunc (x := p.x), RingEquiv.apply_symm_apply]
  rfl

lemma stain_desc (u : ∀ p : X.absolute.Arg, pˣ)
    (hn : ∀ {p q : X.absolute.Arg} (i : p ⟶ q), u q = Units.map i.φ.toMonoidHom (u p)) :
    ∃ v : X.Secˣ, ∀ p : X.absolute.Arg, X.stain p.x v = u p :=
  let ⟨v, h⟩ := stain_desc_ctx (.unit X.absolute) (fun p _ => u p)
    (fun i _ => hn i) (fun _ _ _ => rfl)
  ⟨v, fun p => h p ()⟩

namespace EtCov

lemma absolute_fpqc (hf : EtCov f) : Sch.FpqcEpi f.absolute := by
  have := hf.et
  have : Smooth f.absolute.scheme.left := (prop_absolute (@Smooth) f).mpr inferInstance
  have : Surjective f.absolute.scheme.left :=
    (prop_absolute (@Surjective) f).mpr ⟨surjective_scm hf.surj⟩
  exact @Sch.fpqcEpi_smooth _ _ _ _ f.absolute _ _

abbrev paper (hf : EtCov f) := Ctx.lifts f.absolute hf.absolute_fpqc

lemma stroke (hf : EtCov f) (s : hf.paper p) :
    s.val ≫ f.scm = p.x := s.property

lemma stroke_map (hf : EtCov f) (i : p ⟶ q) (s : hf.paper p) :
    (hf.paper.map i s).val = spMap i.φ ≫ s.val := rfl

abbrev selfLift (hf : EtCov f) (x : X.absolute.Arg) : hf.paper (x.push f.absolute) :=
  ⟨x.x, rfl⟩

/-- Lift induced by a factoring probe. -/
def via (hf : EtCov f) {d : V ⟶ Y} (x : V.absolute.Arg)
    (a : V ⟶ X) (h : a ≫ f = d) : hf.paper (x.push d.absolute) :=
  ⟨x.x ≫ a.scm, by
    change (x.x ≫ a.scm) ≫ f.scm = x.x ≫ d.scm
    rw [Category.assoc, ← comp_scm, h]⟩

lemma map_via (hf : EtCov f) {d : V ⟶ Y} {x y : V.absolute.Arg}
    (a : V ⟶ X) (h : a ≫ f = d) (i : x ⟶ y) :
    hf.paper.map (i.push d.absolute) (hf.via x a h) = hf.via y a h :=
  Subtype.ext (by
    change spMap i.φ ≫ x.x ≫ a.scm = y.x ≫ a.scm
    rw [← Category.assoc, show spMap i.φ ≫ x.x = y.x from i.comm])

end EtCov

namespace Ink
variable {hf : EtCov f}

/-- Probe compatibility. The unit read off at two lifts is inspection of the ink
along the probe provided these lifts arise geometrically from a pair of arrows. -/
def Mirror (z : Ink f) (c : hf.paper.Code) : Prop :=
  ∀ (p : Y.absolute.Arg) (s t : hf.paper p)
    {V : Land} (a b : V ⟶ X) (h : a ≫ f = b ≫ f) (v : Spec (.of p) ⟶ V.scm),
    v ≫ a.scm = s.val → v ≫ b.scm = t.val →
    c.app s t = V.stain v (z.app a b h)

/-! ### From Ink to code

Use a universal pair of arrows to define a value on any pair of lifts.
This works exactly because the pullback is again a land.
-/

lemma pair (s t : hf.paper p) :
    ∃ (V : Land) (a b : V ⟶ X) (v : Spec (.of p) ⟶ V.scm),
      a ≫ f = b ≫ f ∧ v ≫ a.scm = s.val ∧ v ≫ b.scm = t.val :=
  let ⟨_, _, _, h⟩ := hf.et.ft.pb f
  let ⟨v, hv⟩ := h.scm.exists_lift _ _ ((hf.stroke s).trans (hf.stroke t).symm)
  ⟨_, _, _, v, h.w, hv⟩

lemma triple (s t r : hf.paper p) :
    ∃ (V : Land) (a b d : V ⟶ X) (v : Spec (.of p) ⟶ V.scm),
      a ≫ f = b ≫ f ∧ b ≫ f = d ≫ f ∧
      v ≫ a.scm = s.val ∧ v ≫ b.scm = t.val ∧ v ≫ d.scm = r.val := by
  obtain ⟨W, b, d, w, h, hb, hd⟩ := pair t r
  obtain ⟨V, a, j, hp⟩ := hf.et.ft.pb (b ≫ f)
  have he : s.val ≫ f.scm = w ≫ (b ≫ f).scm := by
    rw [comp_scm, ← Category.assoc, hb, hf.stroke, hf.stroke]
  obtain ⟨v, ha, hj⟩ := hp.scm.exists_lift _ _ he
  exact ⟨V, a, j ≫ b, j ≫ d, v, hp.w, by rw [Category.assoc, Category.assoc, h], ha,
    by rw [comp_scm, ← Category.assoc, hj, hb],
    by rw [comp_scm, ← Category.assoc, hj, hd]⟩

lemma Mirror.code_unique {z : Ink f} {c d : hf.paper.Code} (h : z.Mirror c)
    (k : z.Mirror d) : c = d := by
  refine Ctx.Code.ext fun p s t => ?_
  obtain ⟨_, _, _, _, e, ha, hb⟩ := pair s t
  rw [h _ _ _ _ _ e _ ha hb, k _ _ _ _ _ e _ ha hb]

lemma pair_value (z : Ink f) (s t : hf.paper p) :
    ∃ u : pˣ, ∀ {V : Land} (a b : V ⟶ X) (h : a ≫ f = b ≫ f)
      (v : Spec (.of p) ⟶ V.scm),
      v ≫ a.scm = s.val → v ≫ b.scm = t.val → u = V.stain v (z.app a b h) := by
  obtain ⟨W, i, j, hp⟩ := hf.et.ft.pb f
  obtain ⟨w, hi, hj⟩ := hp.scm.exists_lift _ _ ((hf.stroke s).trans (hf.stroke t).symm)
  refine ⟨W.stain w (z.app i j hp.w), ?_⟩
  intro V a b h v ha hb
  obtain ⟨k, rfl, rfl⟩ := hp.exists_lift a b h
  have hw : w = v ≫ k.scm := hp.scm.hom_ext
    (by rw [hi, Category.assoc, ← comp_scm, ha]) (by rw [hj, Category.assoc, ← comp_scm, hb])
  rw [hw, stain_comp, naturality]

lemma code_exists (hf : EtCov f) (z : Ink f) : ∃ c : hf.paper.Code, z.Mirror c := by
  choose u e using fun (p : Y.absolute.Arg) (s t : hf.paper p) => pair_value z s t
  have hc {p : Y.absolute.Arg} (s t r : hf.paper p) : u p s t * u p t r = u p s r := by
    obtain ⟨V, a, b, d, v, h, k, ha, hb, hd⟩ := triple s t r
    rw [e _ _ _ _ _ h _ ha hb, e _ _ _ _ _ k _ hb hd, e _ _ _ _ _ (h.trans k) _ ha hd,
      ← map_mul, cocycle]
  have hn {p q : Y.absolute.Arg} (i : p ⟶ q) (s t : hf.paper p) :
      u q (hf.paper.map i s) (hf.paper.map i t) = Units.map i.φ.toMonoidHom (u p s t) := by
    obtain ⟨V, a, b, v, h, ha, hb⟩ := pair s t
    rw [e _ _ _ _ _ h _ ha hb, ← stain_map]
    exact e _ _ _ _ _ h _ (by rw [hf.stroke_map, Category.assoc, ha])
      (by rw [hf.stroke_map, Category.assoc, hb])
  exact ⟨⟨u _, hc, hn⟩, e⟩

/-! ### From code to Ink

A natural probe unit gives a geometric unit by stain descent on the test land.
-/

lemma Mirror.ink_unique {z z' : Ink f} {c : hf.paper.Code} (h : z.Mirror c)
    (k : z'.Mirror c) : z = z' :=
  ext fun a b e => stain_ext fun x =>
    (h _ (hf.via x a e) (hf.via x b rfl) a b e x.x rfl rfl).symm.trans
    (k _ (hf.via x a e) (hf.via x b rfl) a b e x.x rfl rfl)

lemma value_ink (c : hf.paper.Code) (a b : V ⟶ X) (h : a ≫ f = b ≫ f) :
    ∃ u : V.Secˣ, ∀ (p : Y.absolute.Arg) (s t : hf.paper p) (v : Spec (.of p) ⟶ V.scm),
      v ≫ a.scm = s.val → v ≫ b.scm = t.val → c.app s t = V.stain v u := by
  obtain ⟨u, hu⟩ := stain_desc (X := V)
    (fun x => c.app (hf.via x a h) (hf.via x b rfl)) (fun {x y} i => by
      have H := c.naturality (i.push (b ≫ f).absolute) (hf.via x a h) (hf.via x b rfl)
      rw [hf.map_via, hf.map_via] at H
      exact H)
  refine ⟨u, ?_⟩
  rintro ⟨A, y⟩ s t v hs ht
  change Spec (.of A) ⟶ V.scm at v
  have hv : v ≫ (b ≫ f).scm = y := by
    rw [comp_scm, ← Category.assoc, ht, hf.stroke]
  subst y
  let x : V.absolute.Arg := ⟨A, v⟩
  rw [← show hf.via x a h = s from Subtype.ext hs,
    ← show hf.via x b rfl = t from Subtype.ext ht]
  exact (hu x).symm

lemma ink_exists (c : hf.paper.Code) : ∃ z : Ink f, z.Mirror c := by
  choose u hu using fun (V : Land) (a b : V ⟶ X) (h : a ≫ f = b ≫ f) => value_ink c a b h
  refine ⟨⟨u _, ?_, ?_⟩, fun p s t _ a b h => hu _ a b h p s t⟩
  · intro V W i a b h
    refine stain_ext fun x => ?_
    have e : (i ≫ a) ≫ f = (i ≫ b) ≫ f := by rw [Category.assoc, Category.assoc, h]
    let s := hf.via x (i ≫ a) e
    let t := hf.via x (i ≫ b) rfl
    rw [← stain_comp, ← hu _ _ _ e _ s t x.x rfl rfl]
    refine (hu _ _ _ h _ s t _ ?_ ?_).symm
    · rw [Category.assoc x.x, ← comp_scm]; rfl
    · rw [Category.assoc x.x, ← comp_scm]; rfl
  · intro V a b d h k
    refine stain_ext fun x => ?_
    let s := hf.via x a (h.trans k)
    let t := hf.via x b k
    let r := hf.via x d rfl
    rw [map_mul, ← hu _ _ _ h _ s t x.x rfl rfl,
      ← hu _ _ _ k _ t r x.x rfl rfl, ← hu _ _ _ (h.trans k) _ s r x.x rfl rfl]
    exact c.cocycle ..

/-! ### Identification and functoriality -/

variable (hf : EtCov f)

def code (z : Ink f) : hf.paper.Code := (code_exists hf z).choose

lemma code_mirror (z : Ink f) : z.Mirror (code hf z) := (code_exists hf z).choose_spec

lemma code_injective : Function.Injective (code hf) := by
  intro p q h
  exact (code_mirror hf p).ink_unique (by rw [h]; exact code_mirror hf q)

lemma code_surjective : Function.Surjective (code hf) := fun c =>
  let ⟨z, hz⟩ := ink_exists c
  ⟨z, (code_mirror hf z).code_unique hz⟩

lemma code_zero : code hf 0 = 1 :=
  (code_mirror hf 0).code_unique (fun _ _ _ _ _ _ _ _ _ _ => (map_one _).symm)

lemma code_add (z w : Ink f) : code hf (z + w) = code hf z * code hf w := by
  apply (code_mirror hf _).code_unique
  intro p s t V a b h v ha hb
  rw [Ctx.Code.mul_app, add_app, map_mul, code_mirror hf z _ _ _ _ _ h _ ha hb,
    code_mirror hf w _ _ _ _ _ h _ ha hb]

def restrictCtx (hg : EtCov g) (i : X' ⟶ X) (j : Y' ⟶ Y) (e : i ≫ f = g ≫ j) :
    hg.paper ⟶ hf.paper.pull j.absolute where
  app {p} s := ⟨s.val ≫ i.scm, by
    change (s.val ≫ i.scm) ≫ f.scm = p.x ≫ j.scm
    rw [Category.assoc, scm_sq e, ← Category.assoc, hg.stroke]⟩
  naturality _ _ := Subtype.ext (Category.assoc ..)

lemma code_restrict (hg : EtCov g) (i : X' ⟶ X) (j : Y' ⟶ Y) (e : i ≫ f = g ≫ j)
    (z : Ink f) :
    code hg (restrict i j e z) = Ctx.Code.restrict (restrictCtx hf hg i j e)
      (Ctx.Code.pull j.absolute (code hf z)) := by
  apply (code_mirror hg _).code_unique
  intro p s t V a b h v ha hb
  let k := restrictCtx hf hg i j e
  refine code_mirror hf z (p.push j.absolute) (k.app s) (k.app t) _ _ (restrict_w e h) v ?_ ?_
  · rw [comp_scm, ← Category.assoc, ha]; rfl
  · rw [comp_scm, ← Category.assoc, hb]; rfl

lemma code_δ_app (u : X.Secˣ) (s t : hf.paper p) :
    (code hf (δ f u)).app s t = X.stain s.val u / X.stain t.val u := by
  obtain ⟨V, a, b, v, h, ha, hb⟩ := pair s t
  rw [code_mirror hf (δ f u) _ _ _ _ _ h _ ha hb, δ_app, map_div,
    ← stain_comp, ← stain_comp, ha, hb]

end Ink

/-! ### The sheaf property for units -/

namespace EtCov

lemma res_injective (hf : EtCov f) : Function.Injective f.res := by
  intro u v h
  refine Y.absoluteFunc.injective (hf.paper.func_ext fun p s => ?_)
  unfold Sch.Arg.eval
  rw [eval_absoluteFunc, eval_absoluteFunc, ← hf.stroke s, inspect_comp, inspect_comp, h]

lemma resUnit_injective (hf : EtCov f) : Function.Injective f.resUnit :=
  fun _ _ e => Units.ext (hf.res_injective (congrArg Units.val e))

lemma desc_unit (hf : EtCov f) (u : X.Secˣ) (h : Ink.δ f u = 0) :
    ∃ v, f.resUnit v = u := by
  have hi (p : Y.absolute.Arg) (s t : hf.paper p) :
      X.stain s.val u = X.stain t.val u := by
    rw [← div_eq_one, ← Ink.code_δ_app, h, Ink.code_zero]; rfl
  obtain ⟨v, hv⟩ := stain_desc_ctx hf.paper (fun _ s => X.stain s.val u)
    (fun _ _ => stain_map ..) hi
  exact ⟨v, stain_ext fun x => hv _ (hf.selfLift x)⟩

end EtCov
end BSD.Moon.Land

end OAI.NumberTheory.BirchSwinnertonDyer
