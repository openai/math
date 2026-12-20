module
public import OAI.NumberTheory.BSD.C06.LexCut.Detect
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Cuts and quotients from site data

* `Cut.exists_of_site`: cut from arrow-stable sections on site
  satisfying pullback along pencil columns.
* `Cut.hasQuot_of_site`: quotient exists if the cut is acyclic on site.
* `Hom.acyclic_of_site`: acyclicity on site descends along maps
  surjective there.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD

open AG

variable {C : Stage} {I P : Type}

section ladder

variable {A B D A' B' D' A'' B'' D'' : C.Obj}
variable {f : A ⟶ₒ B} {g : B ⟶ₒ D}
variable {f' : A' ⟶ₒ B'} {g' : B' ⟶ₒ D'}
variable {f'' : A'' ⟶ₒ B''} {g'' : B'' ⟶ₒ D''}
variable {a : A ⟶ₒ A'} {b : B ⟶ₒ B'} {d : D ⟶ₒ D'}
variable {a' : A' ⟶ₒ A''} {b' : B' ⟶ₒ B''} {d' : D' ⟶ₒ D''}

private theorem ladder_sub
    (hf : b ∘ₒ f = f' ∘ₒ a) (hg : d ∘ₒ g = g' ∘ₒ b)
    (ha : Function.Injective a) (hb : Function.Injective b) (hd : Function.Injective d)
    (he : f'.LExact g')
    (lift : ∀ x y, f' x = b y → ∃ z, a z = x) :
    f.LExact g := by
  have sf (x) : b (f x) = f' (a x) := DFunLike.congr_fun hf x
  have sg (x) : d (g x) = g' (b x) := DFunLike.congr_fun hg x
  refine ⟨fun _ _ h => ha (he.injective ?_), Obj.Hom.exact_iff.mpr fun y => ?_⟩
  · rw [← sf, ← sf, h]
  constructor
  · rintro ⟨x,rfl⟩
    apply hd
    rw [sg, sf, he.exact.apply_eq_zero, map_zero]
  · intro hy
    obtain ⟨x,hx⟩ := he.exact.exists_eq (y := b y) (by rw [← sg, hy, map_zero])
    obtain ⟨z,rfl⟩ := lift x y hx
    exact ⟨z,hb ((sf z).trans hx)⟩

private theorem ladder_quot
    (he : f.Short g) (he' : f'.LExact g')
    (ha : a.Short a') (hb : b.Short b') (hd : d.Short d')
    (hf : b ∘ₒ f = f' ∘ₒ a) (hg : d ∘ₒ g = g' ∘ₒ b)
    (hf' : b' ∘ₒ f' = f'' ∘ₒ a') (hg' : d' ∘ₒ g' = g'' ∘ₒ b') :
    f''.LExact g'' := by
  have sf (x) : b (f x) = f' (a x) := DFunLike.congr_fun hf x
  have sg (x) : d (g x) = g' (b x) := DFunLike.congr_fun hg x
  have sf' (x) : b' (f' x) = f'' (a' x) := DFunLike.congr_fun hf' x
  have sg' (x) : d' (g' x) = g'' (b' x) := DFunLike.congr_fun hg' x
  refine ⟨?_, Obj.Hom.exact_iff.mpr fun y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := ha.surjective x
    obtain ⟨y,hy⟩ := hb.exact.exists_eq ((sf' x).trans hx)
    have hy' : g y = 0 := by
      apply hd.injective
      rw [sg, hy, he'.exact.apply_eq_zero, map_zero]
    obtain ⟨z,rfl⟩ := he.exact.exists_eq hy'
    rw [← he'.injective ((sf z).symm.trans hy), ha.exact.apply_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := ha.surjective x
    rw [← sf', ← sg', he'.exact.apply_eq_zero, map_zero]
  · intro hy
    obtain ⟨y,rfl⟩ := hb.surjective y
    obtain ⟨z,hz⟩ := hd.exact.exists_eq ((sg' y).trans hy)
    obtain ⟨t,rfl⟩ := he.surjective z
    have ht : g' (y - b t) = 0 := by rw [map_sub, ← sg, hz, sub_self]
    obtain ⟨x,hx⟩ := he'.exact.exists_eq ht
    refine ⟨a' x, ?_⟩
    rw [← sf', hx, map_sub, hb.exact.apply_eq_zero, sub_zero]

private theorem prodMap_injective_aux (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (a.prodMap b) :=
  fun _ _ e => Prod.ext (ha (congrArg Prod.fst e)) (hb (congrArg Prod.snd e))

private theorem prodMap_short_aux (ha : a.Short a') (hb : b.Short b') :
    (a.prodMap b).Short (a'.prodMap b') := by
  refine ⟨prodMap_injective_aux ha.injective hb.injective, Obj.Hom.exact_iff.mpr fun y => ?_,
    fun y => ?_⟩
  · constructor
    · rintro ⟨x,rfl⟩
      exact Prod.ext (ha.exact.apply_eq_zero x.1) (hb.exact.apply_eq_zero x.2)
    · intro hy
      obtain ⟨x,hx⟩ := ha.exact.exists_eq (y := y.1) (congrArg Prod.fst hy)
      obtain ⟨z,hz⟩ := hb.exact.exists_eq (y := y.2) (congrArg Prod.snd hy)
      exact ⟨(x,z), Prod.ext hx hz⟩
  · obtain ⟨x,hx⟩ := ha.surjective y.1
    obtain ⟨z,hz⟩ := hb.surjective y.2
    exact ⟨(x,z), Prod.ext hx hz⟩

end ladder

namespace SecData

variable {X : Space} {B : I → VB X} {s : Line.Setup X P} {F G H : SecData B C}

theorem PencilLex.of_short {u : F.Hom G} {v : G.Hom H}
    (h : ∀ i, (u.app i).Short (v.app i))
    (hf : F.PencilFull s) (hg : G.PencilLex s) : H.PencilLex s := by
  intro i p
  obtain ⟨j,k,e,g,sf⟩ := hf i p
  exact ⟨j,k,e,g,ladder_quot sf (hg.lexact p i j k e g)
    (h i) (prodMap_short_aux (h j) (h j)) (h k)
    (u.naturality_pencilCol ..) (u.naturality_pencilRow ..)
    (v.naturality_pencilCol ..) (v.naturality_pencilRow ..)⟩

theorem PencilFull.of_surjective (hf : F.PencilFull s) (hg : G.PencilLex s)
    (t : F.Hom G) (ht : ∀ i, Function.Surjective (t.app i)) : G.PencilFull s := by
  intro i p
  obtain ⟨j,k,e,g,sf⟩ := hf i p
  have sg := hg.lexact p i j k e g
  refine ⟨j,k,e,g, sg.1, sg.2, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := ht k y
  obtain ⟨x,rfl⟩ := sf.surjective x
  exact ⟨_, (DFunLike.congr_fun (t.naturality_pencilRow (s.pen p) j k g) x).symm⟩

/-- An arrow-stable family of cuts. -/
structure SubData (F : SecData B C) where
  obj (i : I) : (F.obj i).Cut
  map_le (i j : I) (f : B i ⟶ᵥ B j) : (F.map i j f).map (obj i) ≤ obj j

namespace SubData

variable (Z : SubData F)

@[implicit_reducible] def sub : SecData B C where
  obj i := (Z.obj i).sub
  map i j f := (F.map i j f).subMap _ _ (Z.map_le i j f)
  map_id i := Obj.Hom.ext fun x => Subtype.ext (DFunLike.congr_fun (F.map_id i) x.1)
  map_comp i j k g f := Obj.Hom.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (F.map_comp i j k g f) x.1)
  map_add i j f g := Obj.Hom.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (F.map_add i j f g) x.1)

def incl : Z.sub.Hom F where
  app i := (Z.obj i).incl
  naturality _ _ _ := rfl

theorem incl_injective (i : I) : Function.Injective (Z.incl.app i) :=
  (Z.obj i).incl_injective

theorem pencilLex (hf : F.PencilLex s)
    (h : ∀ i p, ∃ (j : I) (e : (B i).twist (s.d p) ≃ᵥ B j),
      (F.map i j ((s.pen p).stepS e)).comap (Z.obj j) ⊓
      (F.map i j ((s.pen p).stepT e)).comap (Z.obj j) ≤ Z.obj i) :
    Z.sub.PencilLex s := by
  intro i p
  obtain ⟨j,e,hj⟩ := h i p
  obtain ⟨k,g,_⟩ := h j p
  refine ⟨j,k,e,g, ladder_sub
    (Z.incl.naturality_pencilCol ..) (Z.incl.naturality_pencilRow ..)
    (Z.incl_injective i)
    (prodMap_injective_aux (Z.incl_injective j) (Z.incl_injective j))
    (Z.incl_injective k) (hf.lexact p i j k e g) ?_⟩
  intro x y hxy
  refine ⟨⟨x,hj ⟨?_,?_⟩⟩,rfl⟩
  · change (F.pencilCol (s.pen p) i j e x).1 ∈ Z.obj j
    rw [hxy]; exact y.1.2
  · change (F.pencilCol (s.pen p) i j e x).2 ∈ Z.obj j
    rw [hxy]; exact y.2.2

end SubData
end SecData

namespace LexMod

variable {S : LexChart} {F G H : LexMod S C}
variable (U : I → S.Obj) {L : I → Line S.X} {s : Line.Setup S.X P}

theorem Hom.acyclic_of_site [LexSiteAPI]
    (t : F.Hom G) (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (ha : ∀ i, F.Acyclic (U i).vb) (ht : ∀ i, Function.Surjective (t.app (U i))) :
    ∀ i, G.Acyclic (U i).vb :=
  G.acyclic_of_pencilFull U hs e
    ((F.pencilFull U hs.toStable e ha).of_surjective
      (G.pencilLex U hs.toStable e) (t.restrict U) ht)

theorem Short.acyclic_of_site [LexSiteAPI] {p : F.Hom G} {q : G.Hom H}
    (h : Short p q) (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (ha : ∀ i, F.Acyclic (U i).vb) (hb : ∀ i, G.Acyclic (U i).vb) :
    ∀ i, H.Acyclic (U i).vb :=
  q.acyclic_of_site U hs e hb (fun i => (h.app _ (ha i)).surjective)

namespace Cut

/-- Construct a cut from arrow-stable data on a site satisfying
pullback along the pencil columns. -/
theorem exists_of_site [LexCogenAPI] [LexSiteAPI]
    (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (X : ∀ i, (F.obj (U i)).Cut)
    (hm : ∀ i j f, (F.map (U i) (U j) f).map (X i) ≤ X j)
    (he : ∀ i p, ∃ (j : I) (a : (U i).vb.twist (s.d p) ≃ᵥ (U j).vb),
      (F.map (U i) (U j) ((s.pen p).stepS a)).comap (X j) ⊓
      (F.map (U i) (U j) ((s.pen p).stepT a)).comap (X j) ≤ X i) :
    ∃ Y : F.Cut, ∀ i, Y.obj (U i) = X i := by
  let Z : (F.restrict U).SubData := ⟨X,hm⟩
  obtain ⟨G,⟨v⟩⟩ := exists_of_pencilLex U hs e
    (Z.pencilLex (F.pencilLex U hs.toStable e) he)
  have hc := cogen_of_site U hs e
  let t := extendHom U hc (Z.incl.comp v.hom)
  have ht (i) : t.app (U i) = (X i).incl ∘ₒ (v.app i).hom :=
    extendHom_app U hc (Z.incl.comp v.hom) i
  have inj := t.injective_of_cogen U hc (fun i => by
    rw [ht]; exact (X i).incl_injective.comp (v.app i).injective)
  refine ⟨t.range inj, fun i => ?_⟩
  simp [ht, Obj.Hom.range_comp]

/-- A quotient exists for a cut acyclic on the site. -/
theorem hasQuot_of_site [LexCogenAPI] [LexSiteAPI]
    (X : F.Cut) (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (ha : ∀ i, X.Acyclic (U i).vb) : X.HasQuot := by
  let T : SecData (fun i => (U i).vb) C := {
    obj i := (X.obj (U i)).quot
    map i j := X.qmap (U i) (U j)
    map_id i := X.qmap_id (U i)
    map_comp i j k := X.qmap_comp (U i) (U j) (U k)
    map_add i j := X.qmap_add (U i) (U j) }
  let p : (F.restrict U).Hom T := ⟨fun i => (X.obj (U i)).proj, fun _ _ _ => rfl⟩
  have short (i) : ((X.incl.restrict U).app i).Short (p.app i) := (X.obj (U i)).short
  have lex : T.PencilLex s := SecData.PencilLex.of_short short
    (X.sub.pencilFull U hs.toStable e ha) (F.pencilLex U hs.toStable e)
  obtain ⟨G,⟨v⟩⟩ := exists_of_pencilLex U hs e lex
  have hc := cogen_of_site U hs e
  refine ⟨G, extendHom U hc (v.symm.hom.comp p), Short.of_cogen hc (fun i => ?_)⟩
  rw [extendHom_app]
  exact (short i).transport (.refl _) (.refl _) (v.symm.app i) rfl rfl

end Cut
end LexMod
end OAI.NumberTheory.BSD
