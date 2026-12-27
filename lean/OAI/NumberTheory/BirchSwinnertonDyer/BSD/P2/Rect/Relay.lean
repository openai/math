module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Axis
public import Mathlib.Algebra.Order.Pi

/-!
Recovery operator on slot readings, one summand of one step,
also for families (partial order on widths).
A summand changes one axis; on spectator axes it
first projects to a particular tick reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


section

variable {A : Type*} [Preorder A]

/-- Arithmetic of a recovery summand.

x : current slot readings;
y : next readings (change one axis to a full-size run);
p : porthole within x (on spectator runs read one tick each);
q : corresponding porthole within y;
r : q shifted downward within y (r→q excision, r→y split mono);
s : source of readings at p and q (with forced shadow vanishings)
where we want to transport a reading on p to the one on q. -/
def Relay (F : Net A C) {x y} (p q r s : A) (f : F.obj x ⟶ F.obj y) : Prop :=
  ∃ (a : x ≤ p) (b : r ≤ y) (c : y ≤ q) (d : s ≤ p) (e : s ≤ q)
    (g : F.obj p ⟶ F.obj r),
    f = F.go a ≫ g ≫ F.go b ∧
    F.go d ≫ g ≫ F.go (b.trans c) = F.go e

namespace Relay

open Category

variable {F : Net A C} {x y p q r s : A} {f : F.obj x ⟶ F.obj y}

theorem post (k : Relay F p q r s f) {D : Type*} [Category* D] (T : C ⥤ D) :
    Relay (F ⋙ T) p q r s (T.map f) := by
  obtain ⟨a,b,c,d,e,g,rfl,h⟩ := k
  exact ⟨a,b,c,d,e,T.map g,by rw [T.map_comp,T.map_comp]; rfl,by
    have := congrArg T.map h
    rw [T.map_comp,T.map_comp] at this
    exact this⟩

theorem of_pre {A' : Type*} [Preorder A'] {G : Net A' C} {ι : A → A'} (m : Monotone ι)
    {u : G.obj (ι x) ⟶ G.obj (ι y)} (k : Relay (m.functor ⋙ G) p q r s u) :
    Relay G (ι p) (ι q) (ι r) (ι s) u := by
  obtain ⟨a,b,c,d,e,g,h,k⟩ := k
  exact ⟨m a,m b,m c,m d,m e,g,h,k⟩

theorem exists_of_split (a : x ≤ p) (b : r ≤ y) (c : y ≤ q) (d : s ≤ p) (e : s ≤ q)
    (i : IsSplitMono (F.go d)) (j : IsIso (F.go (b.trans c))) :
    ∃ f : F.obj x ⟶ F.obj y, Relay F p q r s f :=
  ⟨_,a,b,c,d,e,retraction (F.go d) ≫ F.go e ≫ inv (F.go (b.trans c)), rfl,
    by rw [assoc,IsSplitMono.id_assoc,assoc,IsIso.inv_hom_id,comp_id]⟩

theorem zero [HasZeroMorphisms C] (k : Relay F p q r s f) {z} (l : y ≤ z)
    (w : ∀ h : r ≤ z, F.go h = 0) : f ≫ F.go l = 0 := by
  obtain ⟨a,b,c,d,e,g,rfl,-⟩ := k
  rw [assoc,assoc,F.go_go,w,comp_zero,comp_zero]

theorem transports (k : Relay F p q r s f) {z t} {U : C}
    (l : z ≤ x) (c : y ≤ q) (m : z ≤ t) (n : s ≤ t) (tp : t ≤ p) (tq : t ≤ q)
    (u : U ⟶ F.obj z) (lift : ∃ v, u ≫ F.go m = v ≫ F.go n) :
    u ≫ F.go l ≫ f ≫ F.go c = u ≫ F.go (m.trans tq) := by
  obtain ⟨a,b,_,d,e,g,rfl,h⟩ := k
  obtain ⟨v,hv⟩ := lift
  rw [assoc,F.go_go_assoc,F.go_via_assoc t m tp,
    reassoc_of% hv,F.go_go_assoc,assoc,F.go_go,h]
  rw [F.go_via t m tq,reassoc_of% hv,F.go_go]

end Relay
end

section

variable {P : Type*} [Preorder P] {A B D : I → P}

def panel (h : A ≤ B) : I → Arc P := fun i => slot _ _ (h i)

theorem le_panel (h : A ≤ B) : sections B ≤ panel h := fun i => evalLE (h i)

theorem panelLE {D' : I → P} (h : A ≤ B) (g : D ≤ D') (l : A ≤ D) (u : B ≤ D') :
    panel h ≤ panel g := fun i => slotLE _ _ (l i) (u i)

theorem dropsLE (h : A ≤ B) (g : B ≤ D) : panel (h.trans g) ≤ panel g :=
  fun i => dropLE (h i) (g i)

theorem incsLE (h : A ≤ B) (g : B ≤ D) : panel h ≤ panel (h.trans g) :=
  fun i => incLE (h i) (g i)

end

variable {P W : Type*}

section
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] {a b d : I → P}

/-- Panel with top B, increments a. -/
def reading (B : I → P) (ha : 0 ≤ a) : I → Arc P :=
  panel (sub_le_self B ha)

theorem readLE (B : I → P) (ha : 0 ≤ a) : sections B ≤ reading B ha := le_panel _

theorem shareLE (B : I → P) (hd : 0 ≤ d) (db : d ≤ b) :
    reading B (hd.trans db) ≤ reading B hd :=
  dropsLE (sub_le_sub_left db _) _

end

theorem span_reading [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {a : I → P} (B : I → P) (ha : 0 ≤ a) (i) (o : W) :
    (reading B ha i).span o = mass (a i) := by simp [reading,panel,Arc.span]

theorem Tile.coord [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {A B D E : I → P} (t : Tile A B D E) (i) : Tile (A i) (B i) (D i) (E i) :=
  ⟨congrFun t.inf_eq i, congrFun t.sup_eq i⟩

variable [AddCommGroup P] [Lattice P]

theorem Tile.shifts [IsOrderedAddMonoid P] {A B D E : I → P}
    (t : Tile A B D E) : panel t.ab ≤ panel t.cd :=
  fun i => (t.coord i).shift

namespace ArcLaw

theorem panel_iso [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} {A B D E : I → P}
    [Finite I] [Preadditive C] (k : ArcLaw o F)
    (t : Tile A B D E) : IsIso (F.go t.shifts) :=
  iso_go F t.shifts (fun i s => (k i s).excision (t.coord i))

theorem drop_panel [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} {A B D : I → P}
    [Finite I] [Preadditive C] (k : ArcLaw o F)
    (h : A ≤ B) (g : B ≤ D) :
    IsSplitEpi (F.go (dropsLE h g)) :=
  splitEpi_go F _ (fun i s => ((k i s).ses_slot (h i) (g i)).splitEpi)

theorem inc_panel [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} {A B D : I → P}
    [Finite I] [Preadditive C] (k : ArcLaw o F)
    (h : A ≤ B) (g : B ≤ D) :
    IsSplitMono (F.go (incsLE h g)) :=
  splitMono_go F _ (fun i s => ((k i s).ses_slot (h i) (g i)).splitMono)

theorem read_iso [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} {B a : I → P}
    [Finite I] [Preadditive C] (k : ArcLaw o F)
    (ha : 0 ≤ a) (w : ∀ i, mass (a i) = (mass (B i) + o i)⁺) :
    IsIso (F.go (readLE B ha)) :=
  iso_go F _ (fun i s => (k i s).crit_eval (sub_le_self _ (ha i)) (by simpa using w i))

theorem share [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C} {b d : I → P}
    [Finite I] [Preadditive C] (k : ArcLaw o F)
    (B : I → P) (hd : 0 ≤ d) (db : d ≤ b) :
    IsSplitEpi (F.go (shareLE B hd db)) :=
  k.drop_panel (sub_le_sub_left db _) _

end ArcLaw

section
variable [IsOrderedAddMonoid P] {b d : I → P}

/-- The inlet corresponding to increment d within a reading with increment b.
It is the lower sub-slot of that increment; the outlet would be the upper
one (again a reading). -/
def inlet (B b : I → P) (hd : 0 ≤ d) : I → Arc P :=
  panel (show B-b ≤ B-b+d from le_add_of_nonneg_right hd)

theorem inletLE (B : I → P) (hd : 0 ≤ d) (db : d ≤ b) :
    inlet B b hd ≤ reading B (hd.trans db) :=
  incsLE _ (by simpa using add_le_add_right db (B-b))

end

/-- d corresponds to a dissection of b by support. -/
def Part {P : Type*} [AddCommGroup P] [Lattice P] (d b : P) : Prop :=
  Off d (b - d)

namespace Part

section

variable {Q : Type*} [AddCommGroup Q] [Lattice Q]

theorem self [IsOrderedAddMonoid Q] {x : Q}
    (hx : 0 ≤ x) : Part x x := by simp [Part,Off,hx]

theorem nonneg [IsOrderedAddMonoid Q] {x y : Q} (h : Part x y) : 0 ≤ x := Off.left h

variable [IsOrderedAddMonoid Q] {x y : Q}

theorem le (h : Part x y) : x ≤ y := sub_nonneg.mp (Off.right h)

theorem tile (h : Part x y) (c : Q) : Tile (c-y) (c-y+x) (c-x) c := by
  refine Tile.of_off ?_ (by simp)
  simpa using (show Off _ _ from h)

end

theorem coord [IsOrderedAddMonoid P] {b d : I → P}
    (h : Part d b) (i) : Part (d i) (b i) := congrFun h i

theorem pi [IsOrderedAddMonoid P] {b d : I → P}
    (h : ∀ i, Part (d i) (b i)) : Part d b := funext h

theorem pass [IsOrderedAddMonoid P] {b d : I → P}
    (h : Part d b) (B) : inlet B b h.nonneg ≤ reading B h.nonneg :=
  (h.tile B).shifts

end Part

variable [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} {F : Net (I → Arc P) C} {B a b d : I → P}

theorem ArcLaw.pass [Finite I] [Preadditive C] (k : ArcLaw o F) (h : Part d b) (B) :
    IsIso (F.go (h.pass B)) :=
  k.panel_iso (h.tile B)

theorem ArcLaw.inlet_zero [Flexible P] [Preadditive C] (k : ArcLaw o F) (B b : I → P)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (gap : ∃ j, a j + d j ≤ b j)
    (l : inlet B b ha ≤ reading B hd) :
    F.go l = 0 := by
  obtain ⟨j,h⟩ := gap
  refine k.via_diag (i := j) l ?_ (incLE le_rfl (sub_le_self _ (hd j)))
  have h' : B j - b j + a j ≤ B j - d j := by
    rw [le_sub_iff_add_le,add_assoc]
    simpa using add_le_add_right h (B j - b j)
  exact slotLE _ _ ((le_add_of_nonneg_right (ha j)).trans h') h'

/-- Relay predicate in slot geometry. The readings a,b are to change
at axis i; d is a choice of share of b (one tick per spectator);
H is the total shadow associated to that choice. -/
def Handoff (F : Net (I → Arc P) C) (B : I → P) (i : I)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (H : P)
    (f : F.obj (reading B ha) ⟶ F.obj (reading B hb)) : Prop :=
  Relay F
    (put i (reading B hd) (reading B ha i))
    (reading B hd)
    (inlet B b hd)
    (put i (reading B hd) (sec (B i - H)))
    f

theorem ArcLaw.handoff [Finite I] [Flexible P] [Fine P] [Preadditive C] (k : ArcLaw o F)
    {i : I} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (sp : ∀ j, j ≠ i → a j = b j) (db : Part d b)
    {H : P} (off : Off (a i) H)
    (w : mass (B i) + o i ≤ mass (a i) + mass H) :
    ∃ f, Handoff F B i ha hb hd H f := by
  let z := reading B hd
  refine Relay.exists_of_split ?_ (inletLE B hd db.le) (shareLE B hd db.le)
    (put_mono i z (sec_le_slot.mpr (sub_le_self _ off.right)))
    (put_le_self (sec_le_slot.mpr (sub_le_self _ off.right)))
    ?_ (k.pass db B)
  · intro j; by_cases g : j = i
    · simp [g]
    rw [put_ne _ _ _ g]
    exact dropLE (sub_le_sub_left ((db.le j).trans (sp j g).ge) _) _
  let t : Tile (B i - a i - H) (B i - H) (B i - a i) (B i) :=
    Off.tile_sub (by simpa)
  change IsSplitMono ((line F i z).go ((evalLE t.ab).trans t.shift))
  have := (k i z).eval_split t.ab (by rw [width_sub,width_sub,sub_sub]; exact sub_nonpos.mpr w)
  have := (k i z).excision t
  rw [← (line F i z).go_go (evalLE t.ab) t.shift]
  infer_instance

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
