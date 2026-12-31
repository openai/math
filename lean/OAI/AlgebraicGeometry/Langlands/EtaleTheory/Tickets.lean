module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Topology

/-!
# Tickets: locally constant labels

We shall realize a finite monodromy set geometrically by taking the space
where one of the labels is marked. A `Tickets` structure is locally
constant label data. After pullback along any map into the base there are
valid choices of a label at each probe ("sections"). Locally on charts
there is a frame of sections, enumerating all labels bijectively at each
point; and two valid choices matching at a point match in a neighborhood.
The base may be an arbitrary space, not necessarily a scheme.

All stalks have the same label type.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site Filter Topology

variable {S : Site} {X U V : Spc} {I : Type 1}

/-- Locally constant label data. -/
structure Tickets (S : Site) (X : Spc) (I : Type 1) where
  Mem {U : Spc} (u : U ⟶ X) : (S.Pt U → I) → Prop
  pull {U V : Spc} {u : U ⟶ X} {s} (h : Mem u s) (f : V ⟶ U) :
    Mem (f ≫ u) (fun q => s (q.map f))
  mem_local {U : Spc} {u : U ⟶ X} {s : S.Pt U → I} :
    (∀ p : S.Pt U, p.Near (fun f => Mem (f ≫ u) (fun q => s (q.map f)))) →
    Mem u s
  agree {U : Spc} {u : U ⟶ X} {s t} (h : Mem u s) (k : Mem u t) :
    IsOpen {p | s p = t p}
  frames {U : Spc} (u : U ⟶ X) (p : S.Pt U) :
    p.Near fun {V} f => ∃ e : S.Pt V → Equiv.Perm I,
      ∀ i, Mem (f ≫ u) (fun q => e q i)

namespace Tickets

variable (T : Tickets S X I) {u : U ⟶ X} {s : S.Pt U → I}

def Frame (u : U ⟶ X) (e : S.Pt U → Equiv.Perm I) : Prop :=
  ∀ i, T.Mem u (fun q => e q i)

lemma frame_pull {e} (h : T.Frame u e) (f : V ⟶ U) :
    T.Frame (f ≫ u) (fun q => e (q.map f)) :=
  fun i => T.pull (h i) _

lemma mem_of_agree
    (h : ∀ {V} (f : V ⟶ U) t, T.Mem (f ≫ u) t →
      IsOpen {q | t q = s (Pt.map q f)}) :
    T.Mem u s := by
  refine T.mem_local (fun p => ?_)
  obtain ⟨_,f,hf,⟨e,l⟩,q,rfl⟩ := T.frames u p
  obtain ⟨i,hi⟩ := (e q).surjective (s (q.map f))
  obtain ⟨_,g,hg,w,r,rfl⟩ := (h f _ (l i)) q hi
  exact ⟨_,_,S.comp hg hf,(congrArg (T.Mem _) (funext w)).mp (T.pull (l i) g),r,rfl⟩

lemma frame_coord {e} (h : T.Frame u e) (k : T.Mem u s) (p) :
    ∀ᶠ q in 𝓝 p, (e q).symm (s q) = (e p).symm (s p) := by
  filter_upwards [(T.agree (h ((e p).symm (s p))) k).mem_nhds
    ((e p).apply_symm_apply _)] with q he
  exact (e q).symm_apply_eq.mpr he.symm

lemma frame_section {e} (h : T.Frame u e) (a : S.Pt U → I)
    (ha : ∀ p, ∀ᶠ q in 𝓝 p, a q = a p) :
    T.Mem u (fun p => e p (a p)) := by
  refine T.mem_local (fun p => ?_)
  obtain ⟨_,f,hf,k,w⟩ := Pt.eventually_iff.mp (ha p)
  exact ⟨_,_,hf,(congrArg (T.Mem _) (funext fun q =>
    congrArg (e (Pt.map q f)) (k q))).mpr (T.pull (h (a p)) f),w⟩

lemma frame_probe (p : S.Pt X) :
    ∃ e, T.Frame p.x e := by
  obtain ⟨_,f,_,⟨e,h⟩,⟨q,u⟩,w⟩ := T.frames p.x (Pt.origin _)
  obtain ⟨rfl,y⟩ := Pt.mk.inj w
  have hh := T.frame_pull h u
  rw [← Category.assoc, (show u ≫ f = _ from eq_of_heq y), Category.id_comp] at hh
  exact ⟨_,hh⟩

lemma exists_probe (p : S.Pt X) (i : I) :
    ∃ s, T.Mem p.x s ∧ s (Pt.origin _) = i := by
  obtain ⟨e,h⟩ := T.frame_probe p
  obtain ⟨j,rfl⟩ := (e (Pt.origin _)).surjective i
  exact ⟨_, h j, rfl⟩

lemma ext_probe (p : S.Pt X) {s t} (h : T.Mem p.x s) (k : T.Mem p.x t)
    (w : s (Pt.origin _) = t (Pt.origin _)) : s = t :=
  funext (Pt.of_near_origin ((T.agree h k) _ w))

/-- A space representing tickets, i.e. sections after any pullback. -/
structure Display where
  Y : Spc
  f : Y ⟶ X
  taut : S.Pt Y → I
  mem : T.Mem f taut
  lift {U : Spc} {u : U ⟶ X} {s : _} (h : T.Mem u s) :
    ∃ g, g ≫ f = u ∧ ∀ p : S.Pt U, taut (p.map g) = s p
  ext {U : Spc} {a b : U ⟶ Y} (e : a ≫ f = b ≫ f)
    (h : ∀ p : S.Pt U, taut (p.map a) = taut (p.map b)) : a = b

variable {T}

lemma Display.probe (D : T.Display) (p : S.Pt X) (i : I) :
    ∃ q : S.Pt D.Y, q.map D.f = p ∧ D.taut q = i := by
  obtain ⟨s,h,rfl⟩ := T.exists_probe p i
  obtain ⟨g,e,k⟩ := D.lift h
  exact ⟨⟨_,g⟩,congrArg (Pt.mk _) e,k (Pt.origin _)⟩

lemma Display.probe_ext (D : T.Display) {p q : S.Pt D.Y}
    (e : p.map D.f = q.map D.f) (w : D.taut p = D.taut q) :
    p = q := by
  obtain ⟨p,x⟩ := p
  obtain ⟨q,y⟩ := q
  obtain ⟨rfl,h⟩ := Pt.mk.inj e
  have hx := T.pull D.mem x
  have he : x ≫ D.f = y ≫ D.f := eq_of_heq h
  rw [he] at hx
  exact congrArg _ (D.ext he (congrFun (T.ext_probe ⟨p,y ≫ D.f⟩ hx (T.pull D.mem y) w)))

end Tickets

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
