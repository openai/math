module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupLeaves

/-!
# PointedDomain morphisms, mapping domain onto leaf
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Datum.Hom

variable {D E F : Datum}

def onPlus (f : D.Hom E) : D.plus →* E.plus :=
  (f.φ.hom.comp D.plus.subtype).codRestrict E.plus (f.plus_mem)

lemma continuous (f : D.Hom E) : Continuous f.map := by
  obtain ⟨x⟩ := D.nonempty
  have c : Continuous f.onPlus := (f.φ.continuous.comp continuous_subtype_val).subtype_mk _
  exact (D.quotient x).continuous_iff.mpr <|
    ((E.quotient (f.map x)).continuous.comp c).congr (fun g => (f.equivariant g x).symm)

def comp (g : E.Hom F) (f : D.Hom E) : D.Hom F where
  φ := g.φ.comp f.φ
  plus_mem a := g.plus_mem (f.onPlus a)
  map x := g.map (f.map x)
  equivariant a x := by rw [f.equivariant,g.equivariant]; rfl
  compat x t := by rw [g.compat,f.compat]; rfl

def id (D : Datum) : D.Hom D where
  φ := D.P.id
  plus_mem a := a.property
  map x := x
  equivariant _ _ := rfl
  compat _ _ := rfl

lemma Emb.comp {g : E.Hom F} {f : D.Hom E} (G : g.Emb) (H : f.Emb) : (g.comp f).Emb :=
  ⟨G.1.comp H.1,G.2.comp H.2⟩

lemma id_emb (D) : (id D).Emb := ⟨fun _ _ h => h,fun _ _ h => h⟩

def toPointedDomain {m n : PointedDomain} (f : m.D.Hom n.D) (x : m.dom)
    (hy : f.map x.val ∈ connectedComponent n.p) : m.Hom n where
  toHom := f
  connected := by
    rw [connectedComponent_eq x.property,connectedComponent_eq hy]
    exact f.continuous.mapsTo_connectedComponent x.val

lemma of_injective (q : D.P.Hom E.P) (x : D.X) (y : E.X)
    (h : ∀ t, E.h y t = q (D.h x t)) (i : Function.Injective E.h) :
    ∃ f : D.Hom E, f.φ = q ∧ f.map x = y := by
  have pl (a : D.plus) := (D.varnish x).plus_mono (E.varnish y) q h a.property
  let P (x : D.X) (y : E.X) := ∀ t, E.h y t = q (D.h x t)
  have move {x y} (p : P x y) (a : D.plus) :
      P (a • x) ((⟨_,pl a⟩ : E.plus) • y) := by
    intro t
    rw [E.equivariant,D.equivariant,p,map_mul,map_mul,map_inv]
  have uniq {x y z} (p : P x y) (p' : P x z) : y = z :=
    i (Hodge.ext_fun (fun t => (p t).trans (p' t).symm))
  have ex : ∀ z, ∃ w, P z w := by
    intro z
    obtain ⟨a,rfl⟩ := D.transitive x z
    exact ⟨_,move h a⟩
  choose f pf using ex
  exact ⟨⟨q,pl,f,fun a z => uniq (pf _) (move (pf z) a), pf⟩,rfl,uniq (pf x) h⟩

end Datum.Hom

namespace PointedDomain.Hom
variable {m n p : PointedDomain}

lemma of_injective (q : m.P.Hom n.P) (x : m.dom) (y : n.dom)
    (h : ∀ t, q (m.h x t) = n.h y t) (i : Function.Injective n.D.h) :
    ∃ f : m.Hom n, f.φ = q ∧ f.onDom x = y := by
  obtain ⟨a,e,k⟩ := Datum.Hom.of_injective q x.val y.val (fun t => (h t).symm) i
  exact ⟨a.toPointedDomain x (k.symm ▸ y.property), e, Subtype.ext k⟩

def comp (g : n.Hom p) (f : m.Hom n) : m.Hom p where
  toHom := g.toHom.comp f.toHom
  connected := g.connected.comp f.connected

def id (m : PointedDomain) : m.Hom m where
  toHom := Datum.Hom.id m.D
  connected := mapsTo_id _

variable (f : m.Hom n)

lemma cont : Continuous f.onDom :=
  (f.toHom.continuous.comp continuous_subtype_val).subtype_mk _

lemma hue (x : m.dom) (t) : n.h (f.onDom x) t = f.φ (m.h x t) :=
  f.compat x.val t

lemma mumfordTate (x : m.dom) :
    f.φ.push (m.h x).mumfordTate = (n.h (f.onDom x)).mumfordTate :=
  (m.h x).pigment_push _ _ (f.hue x)

lemma moves {a} (ha : a ∈ m.moves) : f.φ a ∈ n.moves :=
  (n.moves_iff (f.onPlus ⟨_,m.moves_le ha⟩) (f.onDom m.pt)).mpr (by
    have e := f.connected (m.act a m.pt).property
    rw [act_val ha, f.equivariant] at e
    exact e)

lemma act {a} (ha : a ∈ m.moves) (x : m.dom) :
    f.onDom (m.act a x) = n.act (f.φ a) (f.onDom x) := by
  apply Subtype.ext
  change f.map (m.act a x).val = _
  rw [act_val ha,act_val (f.moves ha),f.equivariant]; rfl

lemma mem_grove (x : m.dom) : f.onDom x ∈ n.grove f.φ.im := by
  rw [grove,mem_ofPred, ← f.mumfordTate]
  exact f.φ.push_le_im _

lemma action_group :
    m.actionGroup.map f.φ.hom = n.breeze f.φ.im := by
  have e (p : PointedDomain) : p.D.plus = p.D.stain.plus := rfl
  rw [breeze,actionGroup,e,e]
  exact f.φ.map_warm_plus m.D.drop n.D.drop ((m.D.varnish m.pt.val).strict_U
    (n.D.varnish (f.onDom m.pt).val) _ (f.hue m.pt))

lemma range_eq (x : m.dom) :
    range f.onDom = n.leaf f.φ.im (f.onDom x) := by
  rw [leaf, ← f.action_group]
  apply subset_antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨g,hg,rfl⟩ := warm_transitive x y
    exact ⟨_,⟨g,hg,rfl⟩,(f.act (m.warm_moves hg) x).symm⟩
  · rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨_,f.act (m.warm_moves hg) x⟩

lemma surj (h : Function.Surjective f.φ) : Function.Surjective f.onDom := by
  intro y
  change y ∈ range f.onDom
  have e : n.breeze f.φ.im = n.actionGroup := by
    rw [breeze, f.φ.im_top.mpr h, inf_eq_left.mpr (fun g _ => g.property)]
  rw [f.range_eq m.pt,leaf,e]
  exact warm_transitive _ _

end PointedDomain.Hom

namespace Datum.Hom
variable {D : Datum}

def shift (a : D.P.pts ℚ) : D.Hom D where
  φ := inner a.property
  plus_mem g := by
    have k := (D.rationalLift a).property
    exact mul_mem (mul_mem k g.property) (inv_mem k)
  map x := D.rationalLift a • x
  equivariant g x := by
    change _ = (D.rationalLift a * g * (D.rationalLift a)⁻¹) • _
    rw [mul_smul,inv_smul_smul,mul_smul]
  compat := D.equivariant _

lemma shift_emb (a : D.P.pts ℚ) : (shift (D := D) a).Emb :=
  ⟨(MulAut.conj _).injective,MulAction.injective _⟩

end Datum.Hom

def PointedDomain.Hom.shift {m : PointedDomain} {g : m.P} (hg : g ∈ m.moves) (q : g ∈ m.P.pts ℚ) : m.Hom m where
  toHom := Datum.Hom.shift ⟨_,q⟩
  connected := fun x hx => (m.moves_iff (m.D.rationalLift ⟨_,q⟩) ⟨x,hx⟩).mp hg

lemma PointedDomain.Hom.shift_act {m : PointedDomain} {g : m.P} (hg : g ∈ m.moves) (q : g ∈ m.P.pts ℚ)
    (x : m.dom) : (shift hg q).onDom x = m.act g x := Subtype.ext (act_val hg x).symm
