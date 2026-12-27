module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd

/-!
# Parallel enlargement

Canopy: a basic star of a scene (this will be either a
pinned endpoint, or the market). Enlarge by y-leaves in
one go, one for each ordinary vertex. Every reset from a
valid two-stage removal lifts through this enlargement to
a product of two ticket resets.

`Canopy.Work` packages a pool of such removals.
We will use this analysis both to prove the sharp bound on
the washes, and to bound rank lost in the tail.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4

open Rack

variable (s : Scene)

def aux (j : s.Node) := s.g.aux j

lemma aux_axis (i j) : s.aux i ≠ s.axis j :=
  s.g.aux_ordinary _ _

variable {s} {i j : s.Node}

lemma aux_ne (ne : i ≠ j) : s.aux i ≠ s.aux j :=
  s.g.aux.injective.ne (Subtype.coe_injective.ne ne)

lemma axis_ne (ne : i ≠ j) : s.axis i ≠ s.axis j :=
  s.g.ordinary.injective.ne (Subtype.coe_injective.ne ne)

variable (s)

/-- Ticket at ordinary j. -/
def wing (j : s.Node) : Ticket Job := ⟨s.axis j,.tail,s.aux j,.all⟩

/-- Ticket at yⱼ with attachment i. -/
def hinge (G : Gate) (i j : s.Node) : Ticket Job := ⟨s.aux j,.head,s.axis i,G⟩

variable {s}

lemma apart_wing (ne : i ≠ j) : (s.wing i).Apart (s.wing j) :=
  ⟨axis_ne ne,s.aux_axis i j,s.aux_axis j i⟩

lemma apart_hinge {G H r q} (ne : i ≠ j) :
    (s.hinge G r i).Apart (s.hinge H q j) :=
  ⟨aux_ne ne,(s.aux_axis _ _).symm,(s.aux_axis _ _).symm⟩

lemma apart_cross {G r} (ne : i ≠ j) (nr : r ≠ j) :
    (s.hinge G r i).Apart (s.wing j) :=
  ⟨s.aux_axis _ _,axis_ne nr,aux_ne ne.symm⟩

structure Canopy (s : Scene) where
  c : ℝ
  bare : (s.g.rack c).Test
  knot : s.g.Knot
  gate : Gate
  fresh (i : s.Node) : s.aux i ∉ bare.face
  broad : b₀ ≤ knot.w.mass
  style : s.g.Admit knot.w
  stock : s.g.Stock s.n bare

namespace Canopy

variable (a : s.Canopy)

abbrev rack := s.g.rack a.c

/-- Shrunken y-spoke. -/
structure Shade where
  w : Window
  le : w ≤ a.knot.w
  mass : b₀ ≤ w.mass

def full : a.Shade :=
  ⟨_,le_rfl,a.broad⟩

lemma Shade.short {a : s.Canopy} (u : a.Shade) : s.g.P.Small u.w :=
  a.knot.short.of_le (fun _ => u.le)

lemma Shade.cap {a : s.Canopy} (u : a.Shade) : u.w.mass ≤ cap :=
  (Window.mass_mono u.le).trans (Horizon.Admit.mass _ a.style)

def face (I : Finset s.Node) := a.bare.face ∪ I.image s.aux

lemma face_mono : Monotone a.face :=
  fun _ _ h => Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image h)

lemma sub (I) : a.bare.face ⊆ a.face I := Finset.subset_union_left

lemma aux_mem {I} : s.aux i ∈ a.face I ↔ i ∈ I := by
  rw [face, Finset.mem_union, or_iff_right (a.fresh i), Finset.mem_image]
  constructor
  · rintro ⟨j,hj,eq⟩
    have e : j = i := by_contra fun ne => aux_ne ne eq
    rwa [← e]
  · exact fun h => ⟨_,h,rfl⟩

lemma diff (I) : a.face I \ a.bare.face = I.image s.aux := by
  ext v
  simp only [face,Finset.mem_union,Finset.mem_sdiff,and_not_self,or_and_right,false_or,
    and_iff_left_iff_imp,Finset.mem_image]
  rintro ⟨j,-,rfl⟩
  exact a.fresh _

open scoped Classical in
def wind (u : s.Node → a.Shade) (v : ℝ) : Window :=
  if h : ∃ i, s.aux i = v then (u h.choose).w else a.bare.wind v

lemma wind_new (u i) : a.wind u (s.aux i) = (u i).w := by
  have h : ∃ j, s.aux j = s.aux i := ⟨_,rfl⟩
  have eq : h.choose = i := by_contra fun ne => aux_ne ne h.choose_spec
  rw [wind,_root_.dite_eq_left h,eq]

lemma wind_old (u) {v} (hv : v ∈ a.bare.face) : a.wind u v = a.bare.wind v :=
  _root_.dite_eq_right (by rintro ⟨i,rfl⟩; exact a.fresh _ hv)

def sprig (u : s.Node → a.Shade) (I : Finset s.Node) : a.rack.Test :=
  .mk _ (a.face I) (a.sub _ a.bare.root_mem)
    (by
      intro v hv
      rcases Finset.mem_union.mp hv with hv|hv
      · exact a.bare.axes hv
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hv
      exact s.g.live_aux _)
    (a.wind u)
    (by
      intro v hv ne
      rcases Finset.mem_union.mp hv with hv|hv
      · rw [a.wind_old u hv]
        exact Test.short (Test.leaf_iff.mpr ⟨hv,ne⟩)
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hv
      rw [a.wind_new]
      exact (u _).short)

lemma sprig_new (u I i) : (a.sprig u I).wind (s.aux i) = (u i).w :=
  a.wind_new ..

lemma sprout (u I) : a.bare.Sprout (a.sprig u I) :=
  ⟨a.sub _,fun _ hv => a.wind_old u hv.1⟩

lemma extra {I v} (m : v ∈ a.face I) (ne : v ∉ a.bare.face) :
    ∃ i ∈ I, s.aux i = v :=
  Finset.mem_image.mp ((Finset.mem_union.mp m).resolve_left ne)

lemma mass (u I) {v} (m : v ∈ a.face I) (ne : v ∉ a.bare.face) :
    ((a.sprig u I).wind v).mass ∈ Set.Icc b₀ cap := by
  obtain ⟨i,-,rfl⟩ := a.extra m ne
  rw [sprig_new]
  exact ⟨(u _).mass,(u _).cap⟩

lemma grows (u I) : a.bare.Broad (a.sprig u I) b₀ :=
  ⟨a.sprout u I,fun _ hv ne => (a.mass u I hv ne).1⟩

lemma extra_card (u I) :
    ((a.sprig u I).face \ a.bare.face).card ≤ s.n.toNat := by
  change (a.face I \ _).card ≤ _
  rw [a.diff, ← s.card_node]
  exact Finset.card_image_le.trans (Finset.card_le_univ _)

abbrev panel (u) := a.sprig u Finset.univ
abbrev wide := a.panel (fun _ => a.full)

lemma shield (u I) : (a.sprig u I).Sprout (a.panel u) :=
  ⟨a.face_mono (Finset.subset_univ _), fun _ _ => rfl⟩

lemma leaf (u i) : (a.panel u).Leaf (s.aux i) :=
  Test.leaf_iff.mpr ⟨a.aux_mem.mpr (Finset.mem_univ _),
    (ne_of_mem_of_not_mem a.bare.root_mem (a.fresh i)).symm⟩

lemma shrink (u) : a.wide.Restrict (a.panel u) where
  sub := le_rfl
  center := rfl
  wind v hv := by
    change a.wind u v ≤ a.wind _ v
    by_cases h : v ∈ a.bare.face
    · rw [a.wind_old _ h,a.wind_old _ h]
    obtain ⟨i,-,rfl⟩ := a.extra hv.1 h
    rw [a.wind_new,a.wind_new]
    exact (u i).le

lemma wide_broad : a.bare.Broad a.wide b₀ :=
  a.grows ..

lemma wide_stock : s.g.Stock s.n a.wide where
  axes := by
    intro v hv
    by_cases h : v ∈ a.bare.face
    · exact a.stock.axes h
    obtain ⟨i,-,rfl⟩ := a.extra hv h
    exact s.g.roster_aux (Setting.in_next s.n i.property)
  admit v hv := by
    change s.g.Admit (a.wind (fun _ => a.full) v)
    by_cases h : v ∈ a.bare.face
    · rw [a.wind_old _ h]
      exact a.stock.admit v (Test.leaf_iff.mpr ⟨h,(Test.leaf_iff.mp hv).2⟩)
    obtain ⟨i,-,rfl⟩ := a.extra hv.1 h
    rw [a.wind_new]
    exact a.style

abbrev job (r j : s.Node) := s.g.chain a.c j (s.axis r) a.knot a.gate

lemma single (r j) : ((a.job r j).add a.bare).Sprout a.wide := by
  have g : a.bare.Graft ((a.job r j).add a.bare) (s.aux j) :=
    a.bare.graft_add (a.fresh j) ..
  refine ⟨?_,?_⟩
  · rw [g.face]
    exact Finset.insert_subset (a.leaf _ j).1 a.wide_broad.sub
  · intro v hv
    rcases (Test.graft_leaf_iff g).mp hv with rfl|hv
    · exact (a.sprig_new _ _ j).trans (Test.wind_add ..).symm
    · exact (a.wide_broad.wind hv).trans (g.wind hv).symm

structure Work where
  r : s.Node → s.Node
  pool : Finset s.Node
  ne {j : s.Node} : j ∈ pool → ∀ i, r i ≠ j
  job {j : s.Node} : j ∈ pool → (a.job (r j) j).Ok s.g.W a.bare

variable {a}

abbrev Work.top (w : a.Work) (j) := s.hinge a.gate (w.r j) j

lemma Work.wing (w : a.Work) (hj : j ∈ w.pool) :
    (s.wing j).Ok s.g.W a.wide :=
  (w.job hj).tok.sprout (a.single ..)

lemma Work.hinge (w : a.Work) (hj : j ∈ w.pool) :
    (w.top j).Ok s.g.W a.wide :=
  (w.job hj).uok.sprout (a.single ..)

end Canopy

section
variable {C : Type*} [Category* C] [Preadditive C]

open Classical in
/-- Ticket reset, extended by zero. -/
def click {r : Rack} {W : Job → Window} (X : Pond r.domain W C) (d : r.Test) (t : Ticket Job) : End (X.obj d) :=
  if h : t.Ok W d then Ticket.reset X h else 0

variable {r : Rack} {W : Job → Window} {X : Pond r.domain W C}
  {d : r.Test} {t u : Ticket Job}

lemma click_eq (X : Pond r.domain W C) (ok : t.Ok W d) :
    click X d t = Ticket.reset X ok :=
  _root_.dite_eq_left ok

lemma click_comm (l : X.Laws) (apart : t.Apart u) :
    Commute (click X d t) (click X d u) := by
  unfold click
  split
  · split
    · exact (Ticket.reset_comm l _ _ apart).symm
    · exact .zero_right _
  · exact .zero_left _

lemma click_cut (l : X.Laws) {A} (h : IsSector (d.face.erase t.j) A) :
    Commute (click X d t) (X.cut d A) := by
  unfold click
  split
  · exact (Ticket.reset_cut l _ h).symm
  · exact .zero_left _

end

section

variable {C : Type*} [Category* C] {X Y : C}

/-- The enlargement map intertwines these. -/
def Links (f : X ⟶ Y) (x : End X) (y : End Y) : Prop :=
  x ≫ f = f ≫ y

namespace Links
variable {f : X ⟶ Y} {x z : End X} {y t : End Y}

lemma one : Links f 1 1 := (Category.id_comp f).trans (Category.comp_id f).symm

lemma mul (h : Links f x y) (k : Links f z t) : Links f (x*z) (y*t) := by
  change (z ≫ x) ≫ f = f ≫ t ≫ y
  rw [Category.assoc,h,← Category.assoc,k,Category.assoc]

lemma sub [Preadditive C] (h : Links f x y) (k : Links f z t) :
    Links f (x-z) (y-t) := by
  erw [Links,Preadditive.sub_comp,Preadditive.comp_sub,h,k]

lemma nprod {ι : Type*} {p : ι → End X} {q : ι → End Y} {I : Finset ι}
    (h : ∀ i ∈ I, Links f (p i) (q i)) :
    Links f (P5.nprod I p) (P5.nprod I q) := by
  suffices ∀ l : List ι, (∀ i ∈ l, Links f (p i) (q i)) →
      Links f (l.map p).prod (l.map q).prod from this _ (by simpa)
  intro l; induction l <;> simp only [List.map_nil,List.prod_nil,List.mem_cons,List.map_cons,
    List.prod_cons] <;> intro g
  · exact .one
  · exact (g _ (.inl rfl)).mul (by aesop)

end Links
end

namespace Canopy

variable (a : s.Canopy) {C : Type*} [Category* C]

abbrev fixed := s.g.fixed a.c

def grow (X : a.fixed C) : X.obj a.bare ⟶ X.obj a.wide :=
  X.arr a.wide_broad.le

namespace Work
variable {a} [Preadditive C] (w : a.Work) (X : a.fixed C)

def front (j) := click X a.wide (w.top j)

def back (j : s.Node) :=
  if j ∈ w.pool then click X a.wide (s.wing j) else 0

def move (j) := w.front X j * w.back X j

def pass (j) := 1 - w.move X j

/-- Enlarged wash. -/
def rain (I) := nprod I (w.pass X)

lemma back_eq (h : j ∈ w.pool) :
    w.back X j = click X a.wide (s.wing j) := _root_.ite_eq_left h

lemma move_off (h : j ∉ w.pool) : w.move X j = 0 := by
  rw [move,back,_root_.ite_eq_right h,mul_zero]

lemma pass_off (h : j ∉ w.pool) : w.pass X j = 1 := by
  rw [pass,w.move_off X h,sub_zero]

variable {X} (l : X.Laws)
include l

lemma via (h : j ∈ w.pool) {d : a.rack.Test} (g : d.Graft a.bare (s.axis j)) :
    Links (a.grow X) (Chain.run X (w.job h) g ≫ X.arr g.le) (w.move X j) := by
  rw [move,front,w.back_eq X h,click_eq X (w.hinge h),click_eq X (w.wing h)]
  exact (Category.assoc ..).trans
    (Chain.via_sprout l (w.job h) g (a.single ..)).symm

lemma front_comm : NComm (w.front X) :=
  fun _ _ ne => click_comm l (apart_hinge ne)

lemma back_comm : NComm (w.back X) := by
  intro _ _ ne
  unfold back
  split
  · split
    · exact click_comm l (apart_wing ne)
    · exact .zero_right _
  · exact .zero_left _

lemma cross : CrossComm (w.front X) (w.back X) := by
  intro _ _ ne
  unfold back
  split
  · exact click_comm l (apart_cross ne (w.ne ‹_› _))
  · exact .zero_right _

lemma move_comm : NComm (w.move X) :=
  fun _ _ ne => ((w.front_comm l ne).mul_right (w.cross l ne)).mul_left
    (((w.cross l).symm ne).mul_right (w.back_comm l ne))

lemma pass_comm : NComm (w.pass X) :=
  fun _ _ ne => Commute.sub_left (.one_left _) (.sub_right (.one_right _) (w.move_comm l ne))

lemma rain_insert {I} (n : j ∉ I) :
    w.rain X (insert j I) = w.pass X j * w.rain X I :=
  nprod_insert (w.pass_comm l) n

lemma rain_inter (I) : w.rain X (I ∩ w.pool) = w.rain X I := by
  induction I using Finset.induction with
  | empty => rw [Finset.empty_inter]
  | insert j I n ih =>
    rw [w.rain_insert l n]
    by_cases h : j ∈ w.pool
    · rw [Finset.insert_inter_of_mem h,w.rain_insert l (by simp [n]),ih]
    · rw [Finset.insert_inter_of_notMem h,ih,w.pass_off X h,one_mul]

end Work
end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
