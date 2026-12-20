module
public import OAI.NumberTheory.BSD.AG.Space.TowerAffine
public import Mathlib.Algebra.Exact.Basic

/-!
# Continuity via Mayer–Vietoris: bookkeeping

`Scene` is a based tower packaged using one index type (`none` for
the limit) so that we can handle all transition maps uniformly.
`Groups` is an augmented direct system of abelian groups in that
shape. We show an elementary five-lemma criterion for continuity
of the middle object.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.Tower

abbrev IndexPlus := Option ℕ+

def Leads (i : ℕ+) : IndexPlus → Prop
  | none => True
  | some j => i ∣ j

theorem leads_trans {i j : ℕ+} {k : IndexPlus}
    (d : i ∣ j) (e : Leads j k) : Leads i k := by
  cases k
  · trivial
  · exact dvd_trans d e

structure Scene (B : Space) where
  X : IndexPlus → Space
  b : ∀ i, Hom (X i) B
  tower : Tower (fun i => X (some i)) (X none)
  lower : ∀ i j h, (b (some i)).comp (tower.lower i j h) = b (some j)
  proj : ∀ i, (b (some i)).comp (tower.proj i) = b none

variable {B : Space}

@[implicit_reducible] def Base.scene {X : ℕ+ → Space} {Y : Space}
    {T : Tower X Y} (b : T.Base B) : Scene B where
  X := Option.rec Y X
  b := Option.rec b.atTop b.atLevel
  tower := T
  lower := b.lower
  proj := b.proj

namespace Scene
variable (s : Scene B)

@[implicit_reducible] def base : s.tower.Base B where
  atLevel i := s.b (some i)
  atTop := s.b none
  lower := s.lower
  proj := s.proj

@[implicit_reducible] def link (i : ℕ+) : ∀ k, Leads i k → Hom (s.X k) (s.X (some i)) :=
  Option.rec (fun _ => s.tower.proj i) (fun j => s.tower.lower i j)

theorem link_comp (i j : ℕ+) (k : IndexPlus) (h : i ∣ j) (h' : Leads j k) :
    (s.link i (some j) h).comp (s.link j k h') =
      s.link i k (leads_trans h h') := by
  cases k
  · exact s.tower.lower_comp_proj ..
  · exact s.tower.lower_comp_lower ..

theorem comm (i : ℕ+) (k : IndexPlus) (h : Leads i k) :
    (s.b (some i)).comp (s.link i k h) = s.b k := by
  cases k
  · exact s.proj _
  · exact s.lower ..

abbrev op (U : Open B) (i : IndexPlus) := (s.b i).pre U

@[implicit_reducible] def restrict (U : Open B) : Scene B where
  X i := (s.op U i).space
  b i := (s.b i).comp (s.op U i).incl
  tower := s.base.preTower U
  lower i j h :=
    (Hom.congr_left (s.base.preTower_lower U i j h) _).trans
      (Hom.congr_right (s.lower i j h) _)
  proj i :=
    (Hom.congr_left (s.base.preTower_proj U i) _).trans
      (Hom.congr_right (s.proj i) _)

theorem incl_link (U : Open B) (i k h) :
    (s.op U (some i)).incl.comp ((s.restrict U).link i k h) =
      (s.link i k h).comp (s.op U k).incl := by
  cases k
  · exact s.base.preTower_proj ..
  · exact s.base.preTower_lower ..

@[implicit_reducible] def widen {U V : Open B} (e : U ≤ V) (i) :
    Hom ((s.restrict U).X i) ((s.restrict V).X i) :=
  Open.map (show s.op U i ≤ s.op V i from fun _ h => e h)

theorem widen_link {U V : Open B} (e : U ≤ V) (i k h) :
    (s.widen e (some i)).comp ((s.restrict U).link i k h) =
      ((s.restrict V).link i k h).comp (s.widen e k) := by
  apply (s.op V (some i)).isOpenImmersion_incl.cancel
  conv_rhs => rw [← Hom.comp_assoc,s.incl_link]
  exact s.incl_link U i k h

def On (U : Open B) : Prop :=
  ∀ i, ∃ f, U.incl.comp f = s.b (some i) ∧ f.IsAff

theorem on_top (h : ∀ i, (s.b (some i)).IsAff) : s.On ⊤ := by
  intro i
  have e := (⊤ : Open B).isOpenImmersion_incl.isIso (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  exact ⟨e.inv.comp _,by rw [← Hom.comp_assoc,e.comp_inv,Hom.id_comp],
    Hom.IsAff.comp e.isIso_inv.isAff (h i)⟩

variable {s} {U : Open B}

theorem On.mem (h : s.On U) (i : IndexPlus) (p : Point (s.X i)) :
    (s.b i).point p ∈ U := by
  cases i with
  | some i =>
    obtain ⟨f,hf,_⟩ := h i
    rw [← hf]
    exact (f p.x).property
  | none =>
    obtain ⟨f,hf,_⟩ := h 1
    rw [← s.proj 1,← hf]
    exact (f (s.tower.proj 1 p.x)).property

theorem On.restrict (h : s.On U) {V : Open B} (e : V ≤ U) :
    (s.restrict V).On V := by
  intro i
  obtain ⟨f,hf,a⟩ := h i
  let b := s.b (some i)
  have c : Cart ((s.op V (some i)).incl) (b.restrict V) f (Open.map e) := by
    refine ⟨U.isOpenImmersion_incl.cancel ?_,?_⟩
    · rw [← Hom.comp_assoc,hf]
      rfl
    · intro Z x y hxy
      have eq : b.comp x = V.incl.comp y :=
        (Hom.congr_right hf.symm x).trans (Hom.congr_left hxy U.incl)
      exact (b.cart_restrict V).lifts x y eq
  exact ⟨b.restrict V,rfl,c.flip.isAff a⟩

theorem On.affine [Affine U.space] (h : s.On U) : ∀ i, Affine (s.X i) := by
  have a (i) : Affine (s.X (some i)) := by
    obtain ⟨_,_,ha⟩ := h i
    exact Hom.IsAff.affine ha
  rintro (_|i)
  · exact s.tower.affine
  · exact a i

end Scene

/-- Augmented direct system over division levels; we use only transitivity. -/
structure Groups where
  M : IndexPlus → Type 1
  [add : ∀ i, AddCommGroup (M i)]
  map (i : ℕ+) (k : IndexPlus) (h : Leads i k) : M (some i) →+ M k
  comp (i j : ℕ+) (k : IndexPlus) (h : i ∣ j) (h' : Leads j k)
    (x : M (some i)) :
    map j k h' (map i (some j) h x) =
      map i k (leads_trans h h') x

attribute [instance] Groups.add

namespace Groups
variable (A : Groups)

abbrev push (i j : ℕ+) (h : i ∣ j) := A.map i (some j) h
abbrev tot (i : ℕ+) := A.map i none trivial

theorem tot_push {i j : ℕ+} (h : i ∣ j) (x : A.M (some i)) :
    A.tot j (A.push i j h x) = A.tot i x :=
  A.comp i j none h trivial x

theorem push_push {i j k : ℕ+} (h : i ∣ j) (h' : j ∣ k) (x : A.M (some i)) :
    A.push j k h' (A.push i j h x) = A.push i k (h.trans h') x :=
  A.comp i j (some k) h h' x

structure Colim : Prop where
  repr (x : A.M none) : ∃ i y, A.tot i y = x
  kill {i} (x : A.M (some i)) : A.tot i x = 0 → ∃ j d, A.push i j d x = 0

theorem colim_of_zero [∀ i, Subsingleton (A.M i)] : A.Colim :=
  ⟨fun _ => ⟨1,0,Subsingleton.elim _ _⟩,
    fun {_} _ _ => ⟨_,dvd_refl _,Subsingleton.elim _ _⟩⟩

@[implicit_reducible] def prod (B : Groups) : Groups where
  M i := A.M i × B.M i
  map i k h := (A.map i k h).prodMap (B.map i k h)
  comp i j k h h' x := Prod.ext (A.comp i j k h h' x.1) (B.comp i j k h h' x.2)

variable {A} {G : Groups}

theorem Colim.prod (a : A.Colim) (b : G.Colim) : (A.prod G).Colim where
  repr x := by
    obtain ⟨i,y,hy⟩ := a.repr x.1
    obtain ⟨j,z,hz⟩ := b.repr x.2
    exact ⟨i*j,(A.push _ _ (dvd_mul_right _ _) y,G.push _ _ (dvd_mul_left _ _) z),
      Prod.ext ((A.tot_push _ y).trans hy) ((G.tot_push _ z).trans hz)⟩
  kill {i} x h := by
    obtain ⟨j,d,hj⟩ := a.kill x.1 (congrArg Prod.fst h)
    obtain ⟨k,e,hk⟩ := b.kill x.2 (congrArg Prod.snd h)
    refine ⟨j*k,d.trans (dvd_mul_right _ _),Prod.ext ?_ ?_⟩
    · change A.push i (j*k) _ x.1 = 0
      rw [← A.push_push d (dvd_mul_right _ _),hj,map_zero]
    · change G.push i (j*k) _ x.2 = 0
      rw [← G.push_push e (dvd_mul_left _ _),hk,map_zero]

structure Arrow (A G : Groups) where
  f (i : IndexPlus) : A.M i →+ G.M i
  comm (i k) (h : Leads i k) (x : A.M (some i)) :
    f k (A.map i k h x) = G.map i k h (f (some i) x)

theorem Arrow.tot (f : Arrow A G) (i) (x) :
    f.f none (A.tot i x) = G.tot i (f.f (some i) x) :=
  f.comm ..

theorem Arrow.push (f : Arrow A G) {i j} (h : i ∣ j) (x) :
    f.f (some j) (A.push i j h x) = G.push i j h (f.f (some i) x) :=
  f.comm ..

open Function

variable {F H I : Groups}

theorem lift_aux (f : Arrow A G) (g : Arrow G H)
    (ex : ∀ i, Exact (f.f i) (g.f i))
    (h : H.Colim) {i} (x : G.M (some i)) (hx : g.f none (G.tot i x) = 0) :
    ∃ j d y, f.f (some j) y = G.push i j d x := by
  obtain ⟨j,d,e⟩ := h.kill (g.f (some i) x) ((g.tot i x).symm.trans hx)
  exact ⟨j,d, (ex _ _).mp ((g.push d x).trans e)⟩

theorem repr_aux (f : Arrow A G) (g : Arrow G H)
    (ex : ∀ i, Exact (f.f i) (g.f i))
    (b : G.Colim) (h : H.Colim) (x : A.M none) :
    ∃ i y, f.f none (A.tot i y) = f.f none x := by
  obtain ⟨i,z,hz⟩ := b.repr (f.f none x)
  obtain ⟨j,d,y,hy⟩ := lift_aux f g ex h z (by rw [hz,(ex _).apply_apply_eq_zero])
  exact ⟨j,y,by rw [f.tot,hy,G.tot_push,hz]⟩

theorem colim_kernel (f : Arrow A G) (g : Arrow G H)
    (inj : ∀ i, Injective (f.f i))
    (ex : ∀ i, Exact (f.f i) (g.f i))
    (b : G.Colim) (h : H.Colim) : A.Colim where
  repr x := by
    obtain ⟨i,y,e⟩ := repr_aux f g ex b h x
    exact ⟨i,y,inj _ e⟩
  kill {i} x hx := by
    obtain ⟨j,d,e⟩ := b.kill (f.f (some i) x) (by rw [← f.tot,hx,map_zero])
    exact ⟨j,d,inj _ (by rw [f.push,e,map_zero])⟩

theorem colim_five (f : Arrow F A) (g : Arrow A G)
    (u : Arrow G H) (v : Arrow H I)
    (ef : ∀ i, Exact (f.f i) (g.f i)) (eg : ∀ i, Exact (g.f i) (u.f i))
    (eu : ∀ i, Exact (u.f i) (v.f i))
    (hf : F.Colim) (a : A.Colim) (h : H.Colim) (hi : I.Colim) : G.Colim where
  repr x := by
    obtain ⟨i,y,e⟩ := repr_aux u v eu h hi x
    obtain ⟨z,hz⟩ := (eg _ (x - G.tot i y)).mp (by rw [map_sub,e,sub_self])
    obtain ⟨j,w,rfl⟩ := a.repr z
    refine ⟨j*i,G.push _ _ (dvd_mul_right _ _) (g.f _ w) +
      G.push _ _ (dvd_mul_left _ _) y,?_⟩
    rw [map_add,G.tot_push,G.tot_push,← g.tot,hz,sub_add_cancel]
  kill {i} x hx := by
    obtain ⟨j,d,y,hy⟩ := lift_aux g u eg h x (by rw [hx,map_zero])
    obtain ⟨z,hz⟩ := (ef _ (A.tot j y)).mp (by rw [g.tot,hy,G.tot_push,hx])
    obtain ⟨k,w,rfl⟩ := hf.repr z
    obtain ⟨l,e,he⟩ := a.kill (i := k*j)
      (A.push _ _ (dvd_mul_right _ _) (f.f _ w) -
        A.push _ _ (dvd_mul_left _ _) y)
      (by rw [map_sub,A.tot_push,A.tot_push,← f.tot,hz,sub_self])
    rw [map_sub,A.push_push,A.push_push,← f.push,sub_eq_zero] at he
    refine ⟨l,d.trans ((dvd_mul_left _ _).trans e),?_⟩
    rw [← G.push_push d ((dvd_mul_left _ _).trans e),← hy,← g.push,← he,
      (ef _).apply_apply_eq_zero]

end Groups
end OAI.NumberTheory.BSD.AG.Tower
