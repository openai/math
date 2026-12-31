module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Rail

/-!
# Detector-based action construction

The input is an assignment of a functor to each raw kernel generator.
Detector sensors (evaluating in the joint palette) act on its readings at
paying cells and propagate that action through scripts.
Here we first build the action on the raw kernel. `Scope` is the sensor data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG

/-- Detector equations: evaluation via the given assignment matches the
sensor. A coherent diagram of sensors is unnecessary; existential edge
compatibility suffices. -/
structure Scope {C D J M : DGCat.{0}} {A I : Type}
    (r : Rail C D) (meter : I → D.Obj ⥤ M.Obj)
    (scan : r.shape.Obj → I → J.Obj ⥤ M.Obj)
    (run : A → J.Obj) (design : A → C.Obj) where
  read (a : A) (i : r.shape.Obj) (t : I) :
    (meter t).obj (r.spot (design a) i) ≅ (scan i t).obj (run a)
  step {i j} (f : r.shape.edge i j) (t) :
    ∃ g : scan i t ⟶ scan j t, ∀ a,
      (meter t).map ((r.jump f).app (design a)) ≫ (read a _ _).hom =
        (read a _ _).hom ≫ g.app (run a)

namespace Scope

variable {C D J M : DGCat.{0}} {A I : Type} {r : Rail C D}
    {meter : I → D.Obj ⥤ M.Obj}
    {scan : r.shape.Obj → I → J.Obj ⥤ M.Obj}
    {run : A → J.Obj} {design : A → C.Obj}
    (s : Scope r meter scan run design)


variable {x y z : A} {f : run x ⟶ run y} {g : run y ⟶ run z}
  {i j : r.shape.Obj}

abbrev Matches (i) (f : run x ⟶ run y) (v : r.spot (design x) i ⟶ r.spot (design y) i) : Prop :=
  ∀ t, (meter t).map v ≫ (s.read _ i t).hom =
    (s.read _ i t).hom ≫ (scan i t).map f

def Picks (f : run x ⟶ run y) : Prop :=
  ∀ i, ∃ v, s.Matches i f v

namespace Matches
variable {s}

theorem id (x : A) : s.Matches i (𝟙 (run x)) (𝟙 _) :=
  fun t => by simp

variable {u : r.spot (design x) i ⟶ r.spot (design y) i}
  {v : r.spot (design y) i ⟶ r.spot (design z) i}

theorem comp (h : s.Matches i f u) (k : s.Matches i g v) :
    s.Matches i (f ≫ g) (u ≫ v) := by
  intro t
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,k t,← Category.assoc,h t,
    Category.assoc]

theorem iso (h : s.Matches i f u) [IsIso f] (t) : IsIso ((meter t).map u) := by
  have : IsIso ((meter t).map u ≫ (s.read _ i t).hom) := by rw [h t]; infer_instance
  exact IsIso.of_isIso_comp_right _ (s.read _ i t).hom

theorem inverse (h : s.Matches i f u) [IsIso f] [IsIso u] :
    s.Matches i (inv f) (inv u) := by
  intro t
  rw [Functor.map_inv,Functor.map_inv,IsIso.inv_comp_eq,← Category.assoc,
    h t,Category.assoc,IsIso.hom_inv_id,Category.comp_id]


theorem add [∀ t, (meter t).Additive] [∀ i t, (scan i t).Additive]
    {f' : run x ⟶ run y} {u' : r.spot (design x) i ⟶ r.spot (design y) i}
    (h : s.Matches i f u) (k : s.Matches i f' u') :
    s.Matches i (f + f') (u + u') := by
  intro t
  rw [Functor.map_add,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add,h t,k t]

end Matches

variable {s}

theorem Picks.zero [∀ t, (meter t).Additive] [∀ i t, (scan i t).Additive] :
    s.Picks (x := x) (y := y) 0 :=
  fun _ => ⟨0,fun _ => by simp⟩

theorem Picks.id (x : A) : s.Picks (𝟙 (run x)) := fun _ => ⟨_,Matches.id _⟩

theorem Picks.comp (h : s.Picks f) (k : s.Picks g) : s.Picks (f ≫ g) := by
  intro i
  obtain ⟨u,hu⟩ := h i
  obtain ⟨v,hv⟩ := k i
  exact ⟨_, hu.comp hv⟩

theorem Picks.inverse
    (iso : ∀ {x y : D.Obj} (u : x ⟶ y), (∀ t, IsIso ((meter t).map u)) → IsIso u)
    [IsIso f] (h : s.Picks f) : s.Picks (inv f) := by
  intro i
  obtain ⟨u,hu⟩ := h i
  have := iso u hu.iso
  exact ⟨_, hu.inverse⟩

variable (s)

/-- Action of f, matching sensor equations. -/
def Flows (f : run x ⟶ run y) (u : design x ⟶ design y) : Prop :=
  ∀ i, s.Matches i f ((r.see i).map u)


variable (focus : ∀ a b, r.Focus (design a) (design b))
  (sep : ∀ a b i j (u v : r.spot (design a) i ⟶ r.spot (design b) j),
    (∀ t, (meter t).map u = (meter t).map v) → u = v)

include focus sep in
theorem acts (h : s.Picks f) : ∃ u, s.Flows f u := by
  choose v m using h
  obtain ⟨u,e⟩ := (focus x y).lift v (fun {i j} p => sep _ _ _ _ _ _ (fun t => by
    obtain ⟨g,tg⟩ := s.step p t
    rw [← cancel_mono (s.read _ j t).hom,Functor.map_comp,Functor.map_comp,
      Category.assoc,Category.assoc,m j t,tg y,← Category.assoc,tg x,
      Category.assoc,← g.naturality,← Category.assoc,← m i t,Category.assoc]))
  exact ⟨u,fun i => e i ▸ m i⟩

include focus sep in
theorem unique (u v : design x ⟶ design y) (h : s.Flows f u) (k : s.Flows f v) : u = v :=
  (focus _ _).ext fun i => sep _ _ _ _ _ _ fun t => by
    rw [← cancel_mono (s.read _ i t).hom,h i t,k i t]

variable [SmallCategory A] {a : A ⥤ J.Obj} (s : Scope r meter scan a.obj design)
  (picks : ∀ {x y} (f : x ⟶ y), s.Picks (a.map f))


def send {x y} (f : x ⟶ y) : design x ⟶ design y :=
  (s.acts focus sep (picks f)).choose

theorem flows_send {x y} (f : x ⟶ y) :
    s.Flows (a.map f) (send focus sep s @picks f) :=
  (s.acts focus sep (picks f)).choose_spec

@[instance_reducible] def assembled : A ⥤ C.Obj where
  obj := design
  map := send focus sep s @picks
  map_id x := s.unique focus sep _ _ (flows_send focus sep s @picks _) fun i => by
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    exact Matches.id _
  map_comp f g := s.unique focus sep _ _ (flows_send focus sep s @picks _) fun i => by
    rw [Functor.map_comp,Functor.map_comp]
    exact (flows_send focus sep s @picks f i).comp (flows_send focus sep s @picks g i)

theorem flows_assembled {x y} (f : x ⟶ y) :
    s.Flows (a.map f) ((assembled focus sep s @picks).map f) :=
  flows_send focus sep s @picks _

instance [Preadditive A] [a.Additive] [∀ t, (meter t).Additive]
    [∀ i t, (scan i t).Additive] :
    (assembled focus sep s @picks).Additive where
  map_add {x y} f g := s.unique focus sep _ _ (flows_send focus sep s @picks _) fun i => by
    rw [Functor.map_add,Functor.map_add]
    exact (flows_send focus sep s @picks f i).add (flows_send focus sep s @picks g i)

end Scope
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
