module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Rail

/-!
# Transporting gauges under activation

An activation which is an isomorphism on bands (cheap in both directions
on the scalar side), and whose defect at high poles has the soot price,
takes a perfect mount to a mount. Thus the high sections on the cut object
may take their gauges directly from the rectangle.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open Casing
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X Z : Sounding C s}
variable {B : Type} [Fintype B]

/-- A retract with negligible complementary endomorphism. -/
structure Flake (F F' : Panel C T) where
  i : F ⟶ F'
  r : F' ⟶ F
  id : i ≫ r = 𝟙 _
  loss : Soot (𝟙 _ - r ≫ i)

namespace Flake
variable {F F' G G' : Panel C T}
attribute [reassoc] id

@[reducible] def ofIso (e : F ≅ F') : Flake F F' :=
  ⟨e.hom,e.inv,e.hom_inv_id,by rw [e.inv_hom_id,sub_self]; exact Soot.zero⟩

def adopt (a : Flake F F') (m : Casing F) (full : m.Perfect) : Casing F' where
  disk := m.disk
  put := a.r ≫ m.put
  run := m.run ≫ a.i
  lock := by simp [id_assoc,Casing.lock_assoc]
  paid := by rw [Category.assoc,id_assoc]; exact m.paid
  miss := by rw [Category.assoc,reassoc_of% show _ ≫ _ = _ from full]; exact a.loss

variable {m : Casing F} {n : Casing G}

lemma perfect (e : F ≅ F') (full : m.Perfect) :
    ((ofIso e).adopt m full).Perfect := by
  unfold Perfect adopt ofIso
  change (e.inv ≫ _) ≫ (_ ≫ _) = _
  rw [Category.assoc,reassoc_of% show _ ≫ _ = _ from full,e.inv_hom_id]

variable (a : Flake F F') (e : G ≅ G') {fm : m.Perfect} {fnn : n.Perfect}
  {f : F ⟶ G} {g : F' ⟶ G'} (sq : a.i ≫ g = f ≫ e.hom)
include sq

lemma fare (h : m.Fare n f) :
    (a.adopt m fm).Fare ((ofIso e).adopt n fnn) g := by
  change Good ((m.run ≫ _) ≫ g ≫ e.inv ≫ n.put)
  rw [Category.assoc,reassoc_of% sq,e.hom_inv_id_assoc]
  exact h

omit sq in
private lemma prepend {A : I → C} {b : G ⟶ dot T A} (h : n.Fare plain b) :
    ((ofIso e).adopt n fnn).Fare plain (e.inv ≫ b) := by
  rw [to_plain] at *
  change Good ((n.run ≫ e.hom) ≫ _)
  rw [Category.assoc,e.hom_inv_id_assoc]
  exact h

lemma seat (h : m.Seat n f) :
    (a.adopt m fm).Seat ((ofIso e).adopt n fnn) g := by
  obtain ⟨t,d,h⟩ := h
  refine ⟨_,prepend e d,?_⟩
  change (e.inv ≫ _) ≫ (m.run ≫ _) ≫ g = _
  rw [Category.assoc,Category.assoc,sq,reassoc_of% h,e.inv_hom_id]

lemma detect (h : m.Detect n f) :
    (a.adopt m fm).Detect ((ofIso e).adopt n fnn) g := by
  obtain ⟨t,d,h⟩ := h
  refine ⟨_,prepend e d,?_⟩
  change (m.run ≫ _) ≫ g ≫ (e.inv ≫ _) ≫ m.run ≫ _ = m.run ≫ _
  rw [Category.assoc,Category.assoc e.inv,reassoc_of% sq,e.hom_inv_id_assoc,reassoc_of% h]

omit sq
variable {Y Y' : I → C} (e : dot T Y ≅ dot T Y')

lemma fare_to_plain (he : Good e.hom) {f : F ⟶ dot T Y} {g : F' ⟶ dot T Y'}
    (sq : a.i ≫ g = f ≫ e.hom) (h : m.Fare plain f) :
    (a.adopt m fm).Fare plain g := by
  rw [to_plain] at h ⊢
  change Good ((m.run ≫ _) ≫ _)
  rw [Category.assoc,sq,← Category.assoc]
  exact h.comp he

lemma decode (he : Good e.inv) {f : B → (F ⟶ dot T Y)} {g : B → (F' ⟶ dot T Y')}
    (sq : ∀ b, a.i ≫ g b = f b ≫ e.hom) (h : m.Decode plain f) :
    (a.adopt m fm).Decode plain g := by
  obtain ⟨d,p,h⟩ := h
  refine ⟨fun b => e.inv ≫ d b ≫ a.i,?_,?_⟩
  · intro b
    rw [from_plain]
    change Good ((_ ≫ _ ≫ _) ≫ a.r ≫ m.put)
    rw [Category.assoc,Category.assoc,a.id_assoc]
    exact he.comp ((from_plain ..).mp (p b))
  · change (m.run ≫ _) ≫ _ = m.run ≫ _
    simpa only [Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc,reassoc_of% sq,
      e.hom_inv_id_assoc] using h =≫ a.i

end Flake

lemma Casing.Detect.full {F G : Panel C T} {m : Casing F} {n : Casing G}
    {f} (h : m.Detect n f) (p : m.Perfect) :
    ∃ g, f ≫ g = 𝟙 _ := by
  unfold Perfect at p
  obtain ⟨g,_,e⟩ := h
  exact ⟨g ≫ _, by simpa only [reassoc_of% p,p] using m.put ≫= e⟩

/-! ## Activation -/

/-- From the rectangle. -/
structure Fuze (X Z : Sounding C s) (H : Cut T) where
  link (v : s.Channel) (k j) : X.B v k j ≅ Z.B v k j
  cheap (v k j) : Good (link v k j).hom
  back (v k j) : Good (link v k j).inv
  tr (v) {k k' j j'} (e : k' ≤ k) (g : j' ≤ j) :
    (link v k j).hom ≫ Z.tr v e g = X.tr v e g ≫ (link v k' j').hom
  high {x} : Tall H x → Z.High x
  act {x} : Tall H x → (X.E x ⟶ Z.E x)
  read {x} (t : Tall H x) (hx : X.High x) (v) {k} (hk) (j) :
    act t ≫ Z.read v j (high t) hk = X.read v j hx hk ≫ (link v k j).hom
  soot {x} (t : Tall H x) {r} : act t ≫ r = 𝟙 _ → Soot (𝟙 _ - r ≫ act t)

variable {H : Cut T}

def Rail.Full (m : Rail X H) : Prop :=
  ∀ {x} (t : Tall H x), (m.col t).Perfect

namespace Fuze

open Flake

attribute [reassoc] tr read

variable {x : Caps s}
variable (a : Fuze X Z H) {m : Rail X H} (fm : m.Full)

include fm in
lemma split (t : Tall H x) : ∃ r, a.act t ≫ r = 𝟙 _ := by
  obtain ⟨j,_,_,l⟩ := long_enough x (-x.a) H 0
  obtain ⟨r,e⟩ := (m.detect t s.arch x.arch_neg l).full (fm t)
  refine ⟨Z.readA (a.high t) j ≫ (a.link ..).inv ≫ r,?_⟩
  rw [Sounding.readA,a.read_assoc t (m.high t),Iso.hom_inv_id_assoc,e]

@[reducible] def flake (t : Tall H x) : Flake (X.E x) (Z.E x) :=
  ⟨a.act t,_,(a.split fm t).choose_spec,a.soot t (a.split fm t).choose_spec⟩

@[reducible] def rail : Rail Z H where
  high := a.high
  col t := (a.flake fm t).adopt _ (fm t)
  bar v k j := (ofIso (a.link v k j)).adopt _ (m.perfect ..)
  perfect _ _ _ := Flake.perfect ..
  read t v _ hk j := Flake.fare _ _ (a.read t (m.high t) v _ j) (m.read t v hk j)
  seat t v _ hk _ e := Flake.seat _ _ (a.read t (m.high t) v _ _) (m.seat t v hk e)
  detect t v _ hk _ e := Flake.detect _ _ (a.read t (m.high t) v _ _) (m.detect t v hk e)
  tr v _ _ _ _ e g := Flake.fare _ _ (a.tr v e g) (m.tr v e g)
  ret v _ _ _ e g := by
    obtain ⟨r,p,l⟩ := m.ret v e g
    refine ⟨(a.link ..).inv ≫ r ≫ (a.link ..).hom,Flake.fare _ _ (Iso.hom_inv_id_assoc ..) p,?_⟩
    rw [← cancel_epi (a.link ..).hom,a.tr_assoc,Iso.hom_inv_id_assoc,reassoc_of% l,Category.comp_id]

end Fuze

variable {X' Z' : Sounding C s}

@[reducible] def Mount.activate {G : Glass B X Z} {G' : Glass B X' Z'}
    (m : Mount G H) (f : m.prim.Full) (g : m.raw.Full)
    (a : Fuze X X' H) (c : Fuze Z Z' H)
    (sq : ∀ b k j,
      (a.link s.arch k j).hom ≫ G'.color b k j = G.color b k j ≫ (c.link s.arch k j).hom) :
    Mount G' H where
  prim := a.rail f
  raw := c.rail g
  mundane v k j :=
    ⟨(c.back v k j).comp (m.mundane ..).put,(m.mundane ..).run.comp (c.cheap ..)⟩
  color k j b := Flake.fare_to_plain (fm:=m.prim.perfect ..) _ _ (c.cheap ..) (sq ..) (m.color k j b)
  decode t j e := by
    refine Flake.decode (fm:=f t) _ _ (c.back ..) ?_ (m.decode t e)
    intro b
    change a.act t ≫ _ = _
    rw [Glass.peek,Glass.peek,Sounding.readA,a.read_assoc t (m.prim.high t),sq,← Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
