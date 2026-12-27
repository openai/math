module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Space

/-!
# Exponential germs

Bounded elements modulo infinitesimal elements, with level filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable {X Y Z W : Obj G P}

def Obj.q (X : Obj G P) := QuotientAddGroup.mk' X.std.infinitesimal

def Obj.live (X : Obj G P) := X.std.bounded.map X.q

namespace Obj

variable (X)

def opQ (u : Op G P) :=
  QuotientAddGroup.map X.std.infinitesimal X.std.infinitesimal
    (AddMonoidHom.mk' (u • ·) (smul_add _))
    (fun _ hx => Region.Tiny.op hx u)

theorem opQ_q (u : Op G P) (x : Pre X) : X.opQ u (X.q x) = X.q (u • x) := rfl

def opLive (u : Op G P) : X.live →+ X.live :=
  ((X.opQ u).comp X.live.subtype).codRestrict _ (by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨_,Region.Bdd.op hx u,rfl⟩)

@[instance_reducible] def liveAction : DistribMulAction (Op G P) X.live where
  smul u := X.opLive u
  smul_zero u := map_zero _
  smul_add u := map_add _
  one_smul := by
    rintro ⟨_,x,_,rfl⟩
    exact Subtype.ext (show X.opQ 1 (X.q x) = _ from by rw [opQ_q,one_smul])
  mul_smul u v := by
    rintro ⟨_,x,_,rfl⟩
    exact Subtype.ext (congrArg X.q (mul_smul u v x))

end Obj

def Elt (X : Obj G P) : Space G P where
  sort := X.live
  action := X.liveAction
  level a := ((X.std.subgroup a).map X.q).comap X.live.subtype
  mono := by
    rintro _ _ h _ ⟨x,l,e⟩
    exact ⟨x,Region.Level.mono l h,e⟩
  op := by
    rintro a u _ ⟨x,l,e⟩
    exact ⟨_,Region.Level.op l u,congrArg (X.opQ u) e⟩
  bounded := by
    rintro ⟨_,x,⟨a,l⟩,rfl⟩
    exact ⟨a,x,l,rfl⟩
  separation := by
    rintro ⟨_,x,_,rfl⟩ h
    refine Subtype.ext (show X.q x = 0 from (QuotientAddGroup.eq_zero_iff ..).mpr (fun a => ?_))
    obtain ⟨y,l,e⟩ := h a
    change X.q y = X.q x at e
    have t : X.std.Tiny (x-y) := (QuotientAddGroup.eq_zero_iff ..).mp
      (show X.q (x-y) = 0 by rw [map_sub,e,sub_self])
    simpa using (t a).add l

def Rep (x : Pre X) (ξ : Elt X) : Prop := X.q x = ξ.1

variable {x y : Pre X} {ξ η : Elt X} {a b : ℝ}

theorem exists_rep (ξ : Elt X) : ∃ x, Rep x ξ :=
  let ⟨x,_,h⟩ := ξ.2; ⟨x,h⟩

theorem Region.Bdd.rep (hx : X.std.Bdd x) : ∃ ξ, Rep x ξ :=
  ⟨⟨_,x,hx,rfl⟩,rfl⟩

namespace Rep

theorem zero : Rep (0 : Pre X) 0 := map_zero _
theorem neg (h : Rep x ξ) : Rep (-x) (-ξ) := (map_neg ..).trans (congrArg Neg.neg h)
theorem add (h : Rep x ξ) (k : Rep y η) : Rep (x+y) (ξ+η) :=
  (map_add ..).trans (congrArg₂ (·+·) h k)
theorem sub (h : Rep x ξ) (k : Rep y η) : Rep (x-y) (ξ-η) :=
  (map_sub ..).trans (congrArg₂ (·-·) h k)

theorem unique (h : Rep x ξ) (k : Rep x η) : ξ = η :=
  @Subtype.ext _ (· ∈ X.live) _ _ (h.symm.trans k)

theorem zero_iff : Rep x 0 ↔ X.std.Tiny x := QuotientAddGroup.eq_zero_iff ..

theorem tiny (h : Rep x 0) : X.std.Tiny x := zero_iff.mp h

theorem sub_tiny (h : Rep x ξ) (k : Rep y ξ) : X.std.Tiny (x-y) := by
  have := h.sub k
  rw [sub_self] at this
  exact this.tiny

theorem of_sub (h : Rep x ξ) (t : X.std.Tiny (x-y)) : Rep y ξ := by
  simpa using h.sub (zero_iff.mpr t)

theorem eq_of_sub (h : Rep x ξ) (k : Rep y η) (t : X.std.Tiny (x-y)) : ξ = η :=
  (h.of_sub t).unique k

theorem bdd (h : Rep x ξ) : X.std.Bdd x := by
  obtain ⟨z,hz,r⟩ := ξ.2
  simpa using (h.sub_tiny r).bdd.add hz

end Rep

theorem Rep.op (h : Rep x ξ) (u : Op G P) : Rep (u • x) (u • ξ) :=
  congrArg (X.opQ u) h

theorem level_exists_rep : Level a ξ ↔ ∃ x, Rep x ξ ∧ X.std.Level a x :=
  exists_congr fun _ => and_comm

theorem Rep.level (hx : Rep x ξ) : Level a ξ ↔ X.std.Level a x := by
  rw [level_exists_rep]
  constructor
  · rintro ⟨y,r,h⟩
    simpa using (hx.sub_tiny r a).add h
  · exact fun h => ⟨_,hx,h⟩

def Preserves (f : Pre X →+ Pre Y) : Prop :=
  ∀ ⦃a x⦄, X.std.Level a x → Y.std.Level a (f x)

namespace Preserves
variable {f : Pre X →+ Pre Y} (hf : Preserves f)

include hf

theorem bdd (hx : X.std.Bdd x) : Y.std.Bdd (f x) := let ⟨_,h⟩ := hx; (hf h).bdd
theorem tiny (hx : X.std.Tiny x) : Y.std.Tiny (f x) := fun a => hf (hx a)

end Preserves

variable {f : Elt X ⟶ Elt Y} {g : Elt Y ⟶ Elt Z}

/-! ## Germs of raw maps

A raw map represents a germ morphism if its bounded graph projects onto
exactly the graph on germ elements. This allows changing an input by an
infinitesimal; sometimes the stronger direct representation holds.
-/

structure Graph (p : Raw X Y) (f : Elt X ⟶ Elt Y) : Prop where
  lift (ξ : Elt X) : ∃ x, Rep x ξ ∧ Rep (p.run x) (f ξ)
  rep ⦃x : Pre X⦄ ⦃ξ : Elt X⦄ : Rep x ξ → Y.std.Bdd (p.run x) → Rep (p.run x) (f ξ)

def Direct (p : Raw X Y) (f : Elt X ⟶ Elt Y) : Prop :=
  ∀ ⦃x ξ⦄, Rep x ξ → Rep (p.run x) (f ξ)

/-- The associated germ morphism when the graph works. -/
def Raw.germ (p : Raw X Y) : Elt X ⟶ Elt Y :=
  Classical.epsilon (Graph p)

variable {p : Raw X Y}

theorem Graph.unique (h : Graph p f) {g} (k : Graph p g) : f = g := by
  ext ξ
  obtain ⟨x,r,s⟩ := h.lift ξ
  exact s.unique (k.rep r s.bdd)

theorem Graph.germ (h : Graph p f) : p.germ = f :=
  (h.unique (Classical.epsilon_spec ⟨f,h⟩)).symm

theorem Direct.graph (h : Direct p f) : Graph p f :=
  ⟨fun ξ => let ⟨x,r⟩ := exists_rep ξ; ⟨x,r,h r⟩,
   fun _ _ r _ => h r⟩

theorem Direct.germ (h : Direct p f) : p.germ = f := h.graph.germ

theorem Direct.preserves (h : Direct p f) : Preserves p.run := by
  intro _ x hx
  obtain ⟨ξ,r⟩ := hx.bdd.rep
  exact (h r).level.mp ((r.level.mpr hx).map f)

theorem Direct.id (X : Obj G P) : Direct (Raw.id X) (𝟙 (Elt X)) := by
  intro _ _ h; simpa

theorem Direct.zero : Direct (0 : Raw X Y) 0 := by
  intro _ _ _
  rw [Raw.zero_run,zero_app]
  exact Rep.zero

theorem Direct.comp (h : Direct p f) {q : Raw Y Z} (k : Direct q g) :
    Direct (p.comp q) (f ≫ g) := by
  intro _ _ r
  rw [Raw.comp_run,comp_app]
  exact k (h r)

theorem Direct.add (h : Direct p f) {q : Raw X Y} {g} (k : Direct q g) :
    Direct (p+q) (f+g) := by
  intro _ _ r
  rw [Raw.add_run,add_app]
  exact (h r).add (k r)

theorem Direct.sub (h : Direct p f) {q : Raw X Y} {g} (k : Direct q g) :
    Direct (p-q) (f-g) := by
  intro _ _ r
  rw [Raw.sub_run,sub_app]
  exact (h r).sub (k r)

/-- Direct maps respect equations. -/
theorem Direct.congr (h : Direct p f) {q : Raw X Y} {g} (k : Direct q g)
    (e : ∀ i, p i = q i) : f = g := by rw [← h.germ,← k.germ,Raw.ext e]

theorem Graph.sub_direct (h : Graph p f) {q : Raw X Y} {g} (k : Direct q g) :
    Graph (p-q) (f-g) where
  lift ξ := by
    obtain ⟨x,r,s⟩ := h.lift ξ
    exact ⟨x,r,by rw [Raw.sub_run,sub_app]; exact s.sub (k r)⟩
  rep := by
    intro _ _ r b
    rw [Raw.sub_run] at b
    rw [Raw.sub_run,sub_app]
    exact (h.rep r (by simpa using b.add (k r).bdd)).sub (k r)

theorem Graph.comp_zero (h : Graph p f) {q : Raw Y Z} (k : Graph q g)
    (e : p.comp q = 0) : f ≫ g = 0 := by
  ext ξ
  obtain ⟨x,_,s⟩ := h.lift ξ
  have w : Rep (q.run (p.run x)) 0 := by rw [← Raw.comp_run,e,Raw.zero_run]; exact Rep.zero
  exact (k.rep s w.bdd).unique w

/-- Construct a germ morphism by its graph. -/
theorem graph_of (p : Raw X Y)
    (hex : ∀ a x, X.std.Level a x →
      ∃ y, X.std.Tiny (x-y) ∧ Y.std.Level a (p.run y))
    (hu : ∀ x, X.std.Tiny x → Y.std.Bdd (p.run x) → Y.std.Tiny (p.run x)) :
    Graph p p.germ := by
  have hl a ξ (h : Level a ξ) : ∃ x, Rep x ξ ∧ Y.std.Level a (p.run x) := by
    obtain ⟨x,r,h⟩ := level_exists_rep.mp h
    obtain ⟨y,t,k⟩ := hex a x h
    exact ⟨y,r.of_sub t,k⟩
  have lift ξ : ∃ η x, Rep x ξ ∧ Rep (p.run x) η := by
    obtain ⟨a,h⟩ := exists_level ξ
    obtain ⟨x,r,k⟩ := hl a ξ h
    obtain ⟨η,s⟩ := k.bdd.rep
    exact ⟨η,x,r,s⟩
  choose l hlift using lift
  have rep : ∀ {x ξ}, Rep x ξ → Y.std.Bdd (p.run x) → Rep (p.run x) (l ξ) := by
    intro x ξ r b
    obtain ⟨y,s,t⟩ := hlift ξ
    refine t.of_sub ?_
    rw [← map_sub]
    exact hu _ (s.sub_tiny r) (by rw [map_sub]; exact t.bdd.sub b)
  have eq : ∀ {x ξ η}, Rep x ξ → Rep (p.run x) η → l ξ = η :=
    fun r s => (rep r s.bdd).unique s
  let f : Elt X ⟶ Elt Y :=
    ⟨AddMonoidHom.mk' l (by
        intro ξ η
        obtain ⟨_,r,r'⟩ := hlift ξ
        obtain ⟨_,s,s'⟩ := hlift η
        exact eq (r.add s) (by rw [map_add]; exact r'.add s')),
      by
        intro a ξ h
        obtain ⟨_,r,k⟩ := hl _ _ h
        exact (rep r k.bdd).level.mpr k,
      by
        intro u ξ
        obtain ⟨_,r,s⟩ := hlift ξ
        exact eq (r.op u) (by rw [Raw.run_op]; exact s.op u)⟩
  have hf : Graph p f := ⟨hlift, @rep⟩
  rw [hf.germ]; exact hf

theorem Preserves.direct (hp : Preserves p.run) : Direct p p.germ := by
  have h := graph_of p (fun _ x l => ⟨x,by simp,hp l⟩)
    (fun _ t _ => hp.tiny t)
  exact fun _ _ r => h.rep r (hp.bdd r.bdd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
