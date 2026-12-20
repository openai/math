module
public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Graded operators under transport

At a fixed degree. Applications to wall actions on
graded objects. Limit preservation of cover and triangle tests.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter

namespace OAI.NumberTheory.BSD

variable {J : Type*} {C : J → Stage} {E : Stage} {P : Transport C E}
    {u : Ultrafilter J} {σ : J → ℝ}
    {ι R I : Type*} [AddCommGroup I]
    {X Y Z : ∀ j, I → (C j).Obj} {x y z : I → E.Obj}

namespace GOp

variable (l : ∀ i, P.Link (fun j => X j i) (x i))
    (m : ∀ i, P.Link (fun j => Y j i) (y i))

/-- Transport at a fixed degree. -/
structure RelU (F : ∀ j, GOp (X j) (Y j)) (f : GOp x y) : Prop where
  deg (j) : (F j).deg = f.deg
  run (i k) : (l i).relHom (m k) (fun j => (F j).run i k) (f.run i k)

def transport (F : ∀ j, GOp (X j) (Y j)) (d : I) (h : ∀ j, (F j).deg = d) :
    GOp x y where
  deg := d
  run i k := (l i).map (m k) (fun j => (F j).run i k)
  off {i k} e := by
    have hf : (fun j => (F j).run i k) = 0 := funext fun j => (F j).off (by rwa [h])
    rw [hf, Transport.Link.map_zero]

@[simp] theorem deg_transport (F : ∀ j, GOp (X j) (Y j)) (d) (h) :
    (transport l m F d h).deg = d := rfl

theorem rel_transport (F : ∀ j, GOp (X j) (Y j)) (d) (h) :
    RelU l m F (transport l m F d h) := ⟨h, fun _ _ => rfl⟩

theorem rel_one : RelU l l (fun _ => 1) 1 where
  deg _ := rfl
  run i k := by
    by_cases h : i = k
    · subst k; simp only [run_one]; exact (l i).rel_id
    · have h' : i + (0 : I) ≠ k := by simpa using h
      rw [off 1 h']
      exact ((l i).rel_zero (l k)).congr fun _ => (off 1 h').symm

namespace RelU

variable {l m} {n : ∀ i, P.Link (fun j => Z j i) (z i)}
    {F F' : ∀ j, GOp (X j) (Y j)} {f f' : GOp x y}

theorem congr (h : RelU l m F f) (e : ∀ j, F j = F' j) : RelU l m F' f :=
  funext e ▸ h

theorem eq_of_deg (h : RelU l m F f) (h' : RelU l m F' f') (d : f.deg = f'.deg)
    (e : ∀ j, F j = F' j) : f = f' :=
  GOp.ext d (funext fun i => funext fun k => ((h.congr e).run i k).unique (h'.run i k))

theorem comp {G : ∀ j, GOp (Y j) (Z j)} {g : GOp y z}
    (b : RelU m n G g) (a : RelU l m F f) :
    RelU l n (fun j => G j ∘g F j) (g ∘g f) where
  deg j := by simp [a.deg, b.deg]
  run i k := by
    rw [run_comp_right _ _ rfl]
    exact ((b.run _ _).comp (a.run _ _)).congr fun j => by
      rw [run_comp_right _ _ (congrArg (i + ·) (a.deg j))]

theorem mul {A B : ∀ j, GOp (X j) (X j)} {a b : GOp x x}
    (ha : RelU l l A a) (hb : RelU l l B b) :
    RelU l l (fun j => A j * B j) (a * b) :=
  ha.comp hb

variable [P.Exact]

theorem range (h : RelU l m F f) (k) :
    (m k).relCut (fun j => (F j).range k) (f.range k) :=
  (h.run (k - f.deg) k).range.congr (fun j => by rw [GOp.range, h.deg])

theorem ker (h : RelU l m F f) (i) :
    (l i).relCut (fun j => (F j).ker i) (f.ker i) :=
  (h.run i (i + f.deg)).ker.congr (fun j => by rw [GOp.ker, h.deg])

variable [E.Strict]

theorem eq (h : RelU l m F f) (h' : RelU l m F' f') (hu : P.Limit u σ)
    (e : ∀ᶠ j in u, F j = F' j) : f = f' := by
  apply GOp.ext
  · obtain ⟨j, hj⟩ := e.exists
    rw [← h.deg j, ← h'.deg j, hj]
  funext i k
  exact hu.hom_eq (h.run i k) (h'.run i k) (e.mono fun _ he => by rw [he])

theorem commute {A B : ∀ j, GOp (X j) (X j)} {a b : GOp x x}
    (ha : RelU l l A a) (hb : RelU l l B b) (hu : P.Limit u σ)
    (h : ∀ᶠ j in u, Commute (A j) (B j)) : Commute a b :=
  (ha.mul hb).eq (hb.mul ha) hu h

theorem cover {G : ∀ j, GOp (Z j) (Y j)} {g : GOp z y}
    (a : RelU l m F f) (b : RelU n m G g) (hu : P.Limit u σ) {i}
    (h : ∀ᶠ j in u, (F j).Cover (G j) i) : f.Cover g i :=
  hu.eq ((a.range i).sup (b.range i)) (m i).rel_top h

end RelU
end GOp

namespace WallAct

section

variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] {w : WallPos ι R →+ I}
    (l : ∀ i, P.Link (fun j => X j i) (x i))
    (D : ∀ j, WallAct w (X j))

def RelU (d : WallAct w x) : Prop :=
  ∀ p, GOp.RelU l l (fun j => D j p) (d p)

def transport : WallAct w x where
  op p := GOp.transport l l (fun j => D j p) _ (fun j => (D j).deg p)
  deg _ := rfl
  zero := (GOp.rel_transport ..).eq_of_deg (GOp.rel_one l) (by simp) (fun j => (D j).zero)
  add p q := (GOp.rel_transport ..).eq_of_deg
    ((GOp.rel_transport ..).mul (GOp.rel_transport ..))
    (by simp [add_comm]) (fun j => (D j).add p q)

theorem rel_transport : RelU l D (transport l D) :=
  fun p => GOp.rel_transport _ _ _ _ (fun j => (D j).deg p)

variable {l D}

theorem RelU.single {d} (h : RelU l D d) (a s) :
    GOp.RelU l l (fun j => (D j).single a s) (d.single a s) := h _

end

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
    {W : ∀ j, Herm ι R → (C j).Obj} {w : Herm ι R → E.Obj}
    {l : ∀ A, P.Link (fun j => W j A) (w A)}
    {D : ∀ j, WallAct WallPos.weight (W j)}
    {d : WallAct WallPos.weight w} [P.Exact] [E.Strict]

theorem RelU.coverAt (hd : RelU l D d) (hu : P.Limit u σ) {a b A}
    (h : ∀ᶠ j in u, (D j).CoverAt a b A) : d.CoverAt a b A :=
  fun s t he => (hd.single a s).cover (hd.single b t) hu (h.mono fun _ hj => hj s t he)

theorem RelU.triangle (hd : RelU l D d) (hu : P.Limit u σ)
    (h : ∀ᶠ j in u, (D j).Triangle) : d.Triangle := by
  intro A y z hyz hy hz i s t h₁ h₂ h₃ h₄
  constructor
  · exact hu.le ((hd.single ..).range _) (((hd.single ..).range _).sup ((hd.single ..).range _))
      (h.mono fun _ hj => (hj A hyz hy hz i s t h₁ h₂ h₃ h₄).1)
  · exact hu.le ((hd.single ..).range _) (((hd.single ..).range _).sup ((hd.single ..).range _))
      (h.mono fun _ hj => (hj A hyz hy hz i s t h₁ h₂ h₃ h₄).2)

end WallAct

end OAI.NumberTheory.BSD
