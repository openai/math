module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Side

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
The common site on the union of full test sets, with pro-arrows.
-/

open Ambient

variable {s : Size} {k : Type} [Field k] {C : Type 2} [Category.{1} C]
variable {F : Baff s k ⥤ C}

lemma Wire.id_comp {G K : Grid F} (a : Wire G K) :
    (Wire.id G).comp a = a :=
  Wire.ext (Category.id_comp _) (Category.comp_id _)

lemma Wire.comp_id {G K : Grid F} (a : Wire G K) :
    a.comp (Wire.id K) = a :=
  Wire.ext (Category.comp_id _) (Category.id_comp _)

lemma Wire.assoc {G K M N : Grid F} (a : Wire G K) (b : Wire K M) (c : Wire M N) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  Wire.ext (Category.assoc ..) (Category.assoc ..).symm

namespace Hub

variable {I : Type} (r : I → Side F)

structure Packet (A : Aff k) where
  i : I
  X : (r i).D.Test
  eq : (r i).base X = A

variable {r}

abbrev Packet.grid {A} (p : Packet r A) : Grid F :=
  (r p.i).grid p.X

def proj {A B} (p : Packet r A) (q : Packet r B) :
    Wire p.grid q.grid → (A ⟶ B) := by
  obtain ⟨_,_,rfl⟩ := p
  obtain ⟨_,_,rfl⟩ := q
  exact Wire.path

def shrink {A B} (p : Packet r A) (q : Packet r B) :=
  equivShrink.{1} (Wire p.grid q.grid)

variable (r)

def site : Display k where
  Obj := Packet r
  Arr p q := Shrink (Wire p.grid q.grid)
  id p := shrink p p (Wire.id _)
  comp {_ _ _ p q v} a b := shrink p v (((shrink p q).symm a).comp ((shrink q v).symm b))
  id_comp _ := by simp [Wire.id_comp]
  comp_id _ := by simp [Wire.comp_id]
  assoc _ _ _ := by simp [Wire.assoc]
  proj {_ _ p q} a := proj p q ((shrink p q).symm a)
  proj_id p := by
    obtain ⟨_,_,rfl⟩ := p
    rw [Equiv.symm_apply_apply]; rfl
  proj_comp {_ _ _ p q v} a b := by
    obtain ⟨_,_,rfl⟩ := p
    obtain ⟨_,_,rfl⟩ := q
    obtain ⟨_,_,rfl⟩ := v
    rw [Equiv.symm_apply_apply]; rfl

variable {r}

abbrev grid (T : (site r).Test) := T.data.grid

variable {T U V : (site r).Test}

def wire : (T ⟶ U) ≃ Wire (grid T) (grid U) :=
  (shrink _ _).symm

lemma wire_id (T : (site r).Test) : wire (𝟙 T) = Wire.id _ :=
  (shrink _ _).symm_apply_apply _

lemma wire_comp (a : T ⟶ U) (b : U ⟶ V) :
    wire (a ≫ b) = (wire a).comp (wire b) :=
  (shrink _ _).symm_apply_apply _

variable (r)

abbrev enter (i : I) (X : (r i).D.Test) : (site r).Test :=
  ⟨_,i,X,rfl⟩

lemma enters (T : (site r).Test) : ∃ i X, enter r i X = T := by
  obtain ⟨_,_,_,rfl⟩ := T
  exact ⟨_,_,rfl⟩

lemma wire_path {i j} {X Y} (f : enter r i X ⟶ enter r j Y) :
    (wire f).path = baseMap f := rfl

def view (i : I) : View (r i).e (r i).D (site r) where
  data X := (enter r i X).data
  map' f := wire.symm ((r i).wire f)
  id' _ := wire.injective (by rw [Equiv.apply_symm_apply,Side.wire_id,wire_id])
  comp' _ _ := wire.injective (by simp only [wire_comp,Equiv.apply_symm_apply,Side.wire_comp])
  base' f := by rw [← wire_path,Equiv.apply_symm_apply]; rfl

variable (i : I)
variable {X Y : (r i).D.Test}

lemma wire_view (f : X ⟶ Y) : wire ((view r i).map f) = (r i).wire f :=
  wire.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
lemma cartesian {f : X ⟶ Y} (hf : (r i).d.good f) :
    Cartesian ((view r i).map f) := by
  intro T
  obtain ⟨j,Z,rfl⟩ := enters r T
  intro g p e
  have m : (wire g).path = p ≫ (r i).path f := e.trans (by rw [View.base_map])
  obtain ⟨_,u,h,_⟩ := (r i).d.hit Y
  have h' := ((r i).d.join hf).mp h
  obtain ⟨w,⟨a,b⟩,_⟩ := (r i).trace_spec h' p ((r i).trace (wire g) u) (by
    rw [Side.trace_over, m,Side.path_comp,Category.assoc])
  have eq : w.comp ((r i).wire f) = wire g := by
    refine (r i).trace_ext h ?_ ?_
    · change w.path ≫ (r i).path f = _
      rw [a,m]
    · rw [Side.trace_wire_comp,b]
  refine ⟨wire.symm w, ⟨wire.injective ?_, ?_⟩, ?_⟩
  · rwa [wire_comp,wire_view,Equiv.apply_symm_apply]
  · change (wire _).path = _
    rw [Equiv.apply_symm_apply,a]
  · rintro l ⟨d,t⟩
    apply wire.injective
    rw [Equiv.apply_symm_apply]
    have q : (wire l).comp ((r i).wire f) = wire g := by rw [← d,wire_comp,wire_view]
    exact (r i).trace_ext h' (t.trans a.symm)
      (by rw [← Side.trace_wire_comp,q,b])

lemma closed : Closed (fun T => ∃ X, (view r i).obj X = T) := by
  rintro _ ⟨X,rfl⟩ A
  obtain ⟨A,rfl⟩ := (r i).e.obj_bijective.2 A
  intro p h
  obtain ⟨x,f,g,e⟩ := (r i).d.lift X ((r i).e.pull p) h
  exact ⟨_, (view r i).map f, ⟨⟨_,x⟩,rfl⟩, cartesian r i g, by rw [View.base_map,e]; rfl⟩

instance : IsSite (site r) where
  hasLift T := by
    obtain ⟨j,X,rfl⟩ := enters r T
    intro A p h
    obtain ⟨_,f,_,g,e⟩ := closed r j ⟨X,rfl⟩ p (.inl h)
    exact ⟨_,f,g,e⟩

instance : IsSiteView (view r i) where
  vflat {X Y f} h := by
    refine ⟨?_, by rw [View.base_map]; exact h.flat⟩
    obtain ⟨_,g,hg,e⟩ := (r i).d.lift Y _ (.inl h.flat)
    let u := h.cartesian.iso ((r i).d.cartesian hg) (.refl _) (by simp [e])
    have : IsIso ((view r i).map u.hom) := (view r i).functor.map_isIso u.hom
    have q := (Cartesian.of_iso ((view r i).map u.hom)).comp (cartesian r i hg)
    rwa [← View.map_comp,Cartesian.iso_fac] at q

section

variable {k' l : Type} [CommRing k'] [CommRing l]
variable {D : Display k'} {E : Display l}

/-- Transport a local assertion to another site, then pull back. -/
lemma along (G : D.Test ⥤ E.Test) [G.IsContinuous D.J E.J]
    {X : D.Test} {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}
    (h : Locally X P)
    {Z : E.Test} (a : Z ⟶ G.obj X)
    {Q : ∀ ⦃W⦄, (W ⟶ Z) → Prop}
    (t : ∀ ⦃W⦄ (f : W ⟶ Z) ⦃Y⦄ (b : W ⟶ G.obj Y) (g : Y ⟶ X),
      P g → b ≫ G.map g = f ≫ a → Q f) :
    Locally Z Q := by
  have k := (CoverPreserving.of_isContinuous G D.J E.J).cover_preserve h
  refine Locally.of_sieve (E.J.pullback_stable a k) ?_
  rintro W f ⟨Y,b,g,h,w⟩
  exact t f _ _ (Locally.holds h) w.symm

end

set_option backward.isDefEq.respectTransparency false in
lemma faithful (f g : X ⟶ Y) (h : (view r i).map f = (view r i).map g) :
    Locally X (fun _ a => a ≫ f = a ≫ g) := by
  have w : (r i).wire f = (r i).wire g := by rw [← wire_view,h,wire_view]
  have e : baseMap f = baseMap g := (r i).e.map_bijective.1 (congrArg Wire.path w)
  obtain ⟨_,u,hu,_⟩ := (r i).d.hit Y
  obtain ⟨_,a,p,q,ep,eq,t⟩ := Scope.eq (r i).L
    (show Scope.root _ (f ≫ u) = Scope.root _ (g ≫ u) by
      rw [← (r i).trace_wire,w,(r i).trace_wire])
  simp only [Category.comp_id] at t
  refine along (send _ _).functor ((r i).L.faithful t) a ?_
  intro _ l _ b h z m
  refine ((r i).d.cartesian hu).ext (by simp [e]) ?_
  rw [Category.assoc,Category.assoc,← ep,← eq,← Category.assoc,← Category.assoc,← m,
    Category.assoc,Category.assoc]
  exact congrArg (fun j => b ≫ valMap j) z

set_option backward.isDefEq.respectTransparency false in
lemma full (f : (view r i).obj X ⟶ (view r i).obj Y) :
    Locally X (fun Z l => ∃ g : Z ⟶ Y, (view r i).map g = (view r i).map l ≫ f) := by
  obtain ⟨_,u,hu,_⟩ := (r i).d.hit Y
  obtain ⟨_,a,p,d⟩ := Scope.rep (r i).L ((r i).trace (wire f) u)
  refine along (send _ _).functor ((r i).L.full p) a ?_
  rintro Z l _ b h ⟨q,t⟩ m
  let w := ((r i).wire l).comp (wire f)
  have e : (r i).trace w u = Scope.root _ (b ≫ valMap q) := by
    unfold w
    rw [Side.trace_comp, ← d]
    change ((Scope.pre _).obj _).map l.op _ = _
    have v := germ_comp ((r i).L.test _) l a p
    refine v.symm.trans ?_
    change Scope.mk _ _ _ = Scope.mk _ _ _
    rw [← m]
    change Scope.mk _ (b ≫ valMap h) p = _
    rw [Scope.mk_move _ b h, ← t, Scope.mk_move,Category.comp_id]
  have t₁ := (r i).trace_over w u
  rw [e] at t₁
  change (r i).read ((Scope.atTest _ _).map _ _) = _ at t₁
  have idx (A) : (r i).port A = (r i).index (𝟙 _) := by
    change _ = _ ≫ F.map (𝟙 _); simp
  rw [Scope.root_map,idx,(r i).read_mk] at t₁
  obtain ⟨g,j,j'⟩ := ((r i).d.cartesian hu).exists_lift
    (b ≫ valMap q) ((r i).e.pull w.path) ((r i).e.map_bijective.1
      (show (r i).path (b ≫ valMap q) = _ from
        (Category.comp_id _).symm.trans t₁))
  refine ⟨g, wire.injective ?_⟩
  rw [wire_comp,wire_view,wire_view]
  exact (r i).trace_ext hu (congrArg (r i).e.map j') (by rw [Side.trace_wire,j]; exact e.symm)

end Hub
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
