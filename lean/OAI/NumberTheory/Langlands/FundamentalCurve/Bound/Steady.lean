module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Grow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Contraction

/-!
Refinement for a frame when we have fiberwise refinement and
sufficient stability of the test restriction. We can always refine
by a context-preserving arrow with base a stretch (`Mark`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

variable {k Z : Type} [CommRing k] [Group Z]
variable {s : Size} {F : Frame k Z} {c d : Context Z}
variable {X Y T : F.site.Test}

/-- Hypotheses for refinement with good arrows. -/
structure Steady (s : Size) (F : Frame k Z) : Prop where
  field : s.fits k
  refines (c : _) : Refines s (F.P.obj c)
  stable {c : _} {x y : (F.P.obj c).Test} (f : x ⟶ y) :
    Stable (baseMap f) → F.good y → F.good x
  down {c : _} {x y : (F.P.obj c).Test} (f : x ⟶ y) :
    Stretch (baseMap f) → F.good x → F.good y

namespace Steady

def Still (f : X ⟶ Y) : Prop := ∃ h, F.subst f = eqToHom h

lemma Still.join {f : X ⟶ Y} (p : Still f) (g : Y ⟶ T) :
    Still g ↔ Still (f ≫ g) := by
  obtain ⟨h,p⟩ := p
  simp only [Still,F.subst_comp,p]
  exact ⟨fun ⟨e,w⟩ => ⟨h.trans e,by rw [w,eqToHom_trans]⟩, fun ⟨e,w⟩ =>
    ⟨h.symm.trans e, by rw [← cancel_epi (eqToHom h),w,eqToHom_trans]⟩⟩

section
variable [F.Vertical]

lemma cart {x : (F.P.obj c).Test} {y : (F.P.obj d).Test} {hx hy}
    (f : F.test x hx ⟶ F.test y hy) (e : c = d) (h : F.subst f = eqToHom e) :
    Cartesian f := by
  subst d
  obtain ⟨p,w⟩ := Pseudo.exists_incl_map (A := x) (A' := y) f h
  apply F.cartesian_of_total
  have e : F.toTotal.map f = (F.P.incl _).map p := w
  rw [e]
  exact (Pseudo.cartesian_incl_map_iff p).mpr (IsPrest.cartesian _)

lemma Still.cartesian {f : X ⟶ Y} (p : Still f) : Cartesian f := by
  obtain ⟨e,h⟩ := p
  exact cart (hx := F.ok X) (hy := F.ok Y) f e h

lemma lifting (m : Steady s F) {A} (p : A ⟶ Y.base)
    (h : IsFlatMap p ∨ Stable p) :
    ∃ (x : F.site.Obj A) (f : ⟨_,x⟩ ⟶ Y), Still f ∧ baseMap f = p := by
  obtain ⟨x,a,_,rfl⟩ := IsPrest.hasLift (F.fiber Y) p
  have hx := h.elim (fun g => Frame.Vertical.stable (F := F) a g (F.ok Y))
    (fun g => m.stable a g (F.ok Y))
  exact ⟨(F.test _ hx).data,F.fiberMap (ha := hx) (hb := F.ok Y) a,
    ⟨rfl,rfl⟩,F.baseMap_fiberMap _ _ a⟩

end

structure Mark (s : Size) (X : F.site.Test) where
  dst : (F.P.obj (F.idx X)).Test
  a : F.fiber X ⟶ dst
  ok : s.ok dst.base
  live : F.good dst
  stretch : Stretch (baseMap a)

variable (M N : Mark s X)

abbrev Mark.test : F.site.Test := F.test M.dst M.live

abbrev Mark.f : X ⟶ M.test := F.fiberMap (ha := F.ok X) (hb := M.live) M.a

lemma Mark.base : baseMap M.f = baseMap M.a := F.baseMap_fiberMap _ _ _

lemma Mark.still : Still M.f := ⟨rfl,rfl⟩

abbrev Mark.change (u : N.dst ⟶ M.dst) : N.test ⟶ M.test := F.fiberMap u

lemma Mark.comm (u : N.dst ⟶ M.dst) (e : N.a ≫ u = M.a) :
    N.f ≫ M.change N u = M.f :=
  (F.fiberMap_comp (F.ok X) N.live M.live N.a u).symm.trans
    (congrArg (F.fiberMap (ha := F.ok X) (hb := M.live)) e)

lemma fiber_arr {x y : (F.P.obj c).Test} (hx hy) (a : x ⟶ y)
    (σ : c ⟶ F.idx T) (b : (F.P.map σ).obj y ⟶ F.fiber T) :
    (F.fiberMap (ha := hx) (hb := hy) a ≫ F.arr σ b : _ ⟶ T) =
      F.arr σ ((F.P.map σ).map a ≫ b) :=
  Pseudo.incl_comp_arr (X := F.toTotal.obj T) a σ b

variable [F.Vertical] (m : Steady s F)
include m

lemma make {y : (F.P.obj (F.idx X)).Test} (f : F.fiber X ⟶ y)
    (hy : s.ok y.base) {C} (b : X.base ⟶ C) (hc : s.ok C) :
    ∃ (N : Mark s X) (u : N.dst ⟶ y) (q : N.dst.base ⟶ C),
      N.a ≫ u = f ∧ baseMap N.a ≫ q = b := by
  obtain ⟨_,t,p,q,h,st,w,v⟩ := grow m.field (baseMap f) b hy hc
  obtain ⟨_,u,cu,rfl⟩ := IsPrest.hasLift y p
  obtain ⟨a,e,rfl⟩ := cu.exists_lift f t w.symm
  exact ⟨⟨_,a,h,m.down a st (F.ok X),st⟩,u,q,e,v⟩

lemma start (X : F.site.Test) : Nonempty (Mark s X) := by
  have := m.refines (F.idx X)
  obtain ⟨_,a,h⟩ := Refines.hit (s := s) (F.fiber X)
  obtain ⟨M,_⟩ := m.make a h (by exact baseMap a) h
  exact ⟨M⟩

lemma scale (σ : F.idx X ⟶ c) {y : (F.P.obj c).Test}
    (t : (F.P.map σ).obj (F.fiber X) ⟶ y) (p : y ⟶ (F.P.map σ).obj M.dst)
    (w : t ≫ p = (F.P.map σ).map M.a) (hy : s.ok y.base) :
    ∃ (N : Mark s X) (u : N.dst ⟶ M.dst) (r : (F.P.map σ).obj N.dst ⟶ y),
      N.a ≫ u = M.a ∧ (F.P.map σ).map N.a ≫ r = t ∧
      r ≫ p = (F.P.map σ).map u := by
  obtain ⟨N,u,q,e,v⟩ := m.make M.a M.ok (by exact baseMap t) hy
  have sq : (F.P.map σ).map N.a ≫ (F.P.map σ).map u = t ≫ p := by
    rw [← DisplayMap.map_comp,e,w]
  have := N.stretch.epi
  have h : baseMap ((F.P.map σ).map u) = q ≫ baseMap p := by
    have z := congrArg baseMap sq
    rw [baseMap_comp, DisplayMap.base_map,baseMap_comp] at z
    rw [← cancel_epi (baseMap N.a),z,← Category.assoc,v]
  have cp := IsPrest.cartesian p
  obtain ⟨r,g,b⟩ := cp.exists_lift _ _ h
  exact ⟨N,u,r,e,cp.ext (by rw [baseMap_comp,b,DisplayMap.base_map]; exact v)
    (by rw [Category.assoc,g,sq]),g⟩

lemma factor (f : X ⟶ Y) (hy : s.ok Y.base) :
    ∃ (N : Mark s X) (g : N.test ⟶ M.test) (h : N.test ⟶ Y),
      N.f ≫ g = M.f ∧ N.f ≫ h = f := by
  have := m.refines (F.idx Y)
  generalize e : F.subst f = σ
  obtain ⟨b,rfl⟩ := F.exists_arr f e
  obtain ⟨_,t,p,q,w,i,j⟩ := Refines.pair ((F.P.map σ).map M.a) b M.ok hy
  obtain ⟨N,u,r,n,v,_⟩ := m.scale M σ t p i w
  refine ⟨N,M.change N u,F.arr σ (r ≫ q),M.comm N u n,?_⟩
  have z : (F.P.map σ).map N.a ≫ r ≫ q = b := by rw [← Category.assoc,v,j]
  exact (fiber_arr (F.ok X) N.live N.a σ (T := Y) (r ≫ q)).trans
    (congrArg (F.arr (X := X) (Y := Y) σ) z)

lemma equalize (f g : M.test ⟶ Y) (hy : s.ok Y.base)
    (h : M.f ≫ f = M.f ≫ g) :
    ∃ (N : Mark s X) (u : N.test ⟶ M.test), N.f ≫ u = M.f ∧ u ≫ f = u ≫ g := by
  have := m.refines (F.idx Y)
  generalize e : F.subst f = σ
  have d : F.subst g = σ := by
    have z := congrArg (fun k => F.subst k) h
    change 𝟙 (F.idx M.test) ≫ F.subst f = 𝟙 _ ≫ F.subst g at z
    simpa [e] using z.symm
  obtain ⟨a,rfl⟩ := F.exists_arr f e
  obtain ⟨b,rfl⟩ := F.exists_arr g d
  have e' : (F.P.map σ).map M.a ≫ a = (F.P.map σ).map M.a ≫ b :=
    F.arr_inj.mp (((fiber_arr (F.ok X) M.live M.a σ (T := Y) a).symm.trans h).trans
      (fiber_arr (F.ok X) M.live M.a σ b))
  obtain ⟨_,t,p,w,i,j⟩ := Refines.eq ((F.P.map σ).map M.a) a b M.ok hy e'
  obtain ⟨N,u,r,n,_,v⟩ := m.scale M σ t p i w
  refine ⟨N,M.change N u,M.comm N u n,?_⟩
  have z : (F.P.map σ).map u ≫ a = (F.P.map σ).map u ≫ b := by
    rw [← v,Category.assoc,Category.assoc,j]
  exact ((fiber_arr N.live M.live u σ (T := Y) a).trans (F.arr_inj.mpr z)).trans
    (fiber_arr N.live M.live u σ b).symm

lemma single (f : X ⟶ Y) (hy : s.ok Y.base) :
    ∃ (M : Mark s X) (p : M.test ⟶ Y), M.f ≫ p = f := by
  obtain ⟨M,_,p,_,w⟩ := m.factor (m.start X).some f hy
  exact ⟨M,p,w⟩

lemma pair (f : X ⟶ Y) (g : X ⟶ T) (hy : s.ok Y.base) (ht : s.ok T.base) :
    ∃ (N : Mark s X) (a : N.test ⟶ Y) (b : N.test ⟶ T),
      N.f ≫ a = f ∧ N.f ≫ b = g := by
  obtain ⟨M,p,rfl⟩ := m.single f hy
  obtain ⟨N,u,b,e,w⟩ := m.factor M g ht
  exact ⟨N,u ≫ p,b,by rw [← Category.assoc,e],w⟩

lemma eq (t : X ⟶ T) (f g : T ⟶ Y) (ht : s.ok T.base) (hy : s.ok Y.base)
    (e : t ≫ f = t ≫ g) :
    ∃ (N : Mark s X) (p : N.test ⟶ T), N.f ≫ p = t ∧ p ≫ f = p ≫ g := by
  obtain ⟨M,p,rfl⟩ := m.single t ht
  rw [Category.assoc,Category.assoc] at e
  obtain ⟨N,u,i,j⟩ := m.equalize M _ _ hy e
  exact ⟨N,u ≫ p,by rw [← Category.assoc,i],by rw [Category.assoc,Category.assoc,j]⟩

theorem refinements : Refines s F.site where
  hit X := by
    obtain ⟨M⟩ := m.start X
    exact ⟨M.test,M.f,M.ok⟩
  pair f g hf hg := by
    obtain ⟨M,p,q,e⟩ := m.pair f g hf hg
    exact ⟨M.test,M.f,p,q,M.ok,e⟩
  eq t f g ht hy e := by
    obtain ⟨M,p,w⟩ := m.eq t f g ht hy e
    exact ⟨M.test,M.f,p,M.ok,w⟩

def dilates (m : Steady s F) : Dilates s F.site where
  good := Still
  id _ := ⟨rfl,rfl⟩
  cartesian := Still.cartesian
  join h := h.join _
  lift _ := m.lifting
  reach Y f _ p h := by
    obtain ⟨M,a,rfl⟩ := m.single f Y.data.property
    obtain ⟨N,u,q,e,w⟩ := m.make M.a M.ok p h
    have v := M.comm N u e
    exact ⟨cut N.test N.ok,N.f,(M.change N u ≫ a : N.test ⟶ val Y),q,N.still,
      show Stretch (baseMap N.f) from N.base.symm ▸ N.stretch,
      show N.f ≫ M.change N u ≫ a = _ by rw [← Category.assoc,v],
      show baseMap N.f ≫ q = p from (congrArg (· ≫ q) N.base).trans w⟩
