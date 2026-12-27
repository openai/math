module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip

/-!
# Comparing positions

A position is a section, generalized as an arrow from any test object.
Calculus for their agreements after increases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut

variable {I C T : Type*} [Finite I] [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

abbrev Sect (A : C) (X : Sh I T C) (a) := A ⟶ (Γ X).obj a

variable {A A' : C} {X Y Z : Sh I T C}
variable {a b c d e j : T} {ps qs : List (Cut T)}
variable {x : Sect A X a} {y : Sect A X b} {z : Sect A X c}

def climb (x : Sect A X a) (h : a ≤ b) : Sect A X b :=
  x ≫ (Γ X).map (homOfLE h)

def castRay (x : Sect A X a) (f : X ⟶ Y) : Sect A Y a :=
  x ≫ (Γmap f).app a

def drift (x : Sect A X a) (f : Sat X Y d) (h : a+d ≤ b) : Sect A Y b :=
  x ≫ f.Γ.app a b h

structure Both (j : T) (x : Sect A X a) (y : Sect A X b) : Prop where
  left : a ≤ j
  right : b ≤ j
  climbs : climb x left = climb y right

section
variable (x)

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

lemma climb_comp (u : A' ⟶ A) (h : a ≤ b) :
    climb (u ≫ x) h = u ≫ climb x h := Category.assoc ..

lemma castRay_comp (u : A' ⟶ A) (f : X ⟶ Y) :
    castRay (u ≫ x) f = u ≫ castRay x f := Category.assoc ..

lemma climb_self : climb x le_rfl = x := by simp [climb]

lemma climb_climb (h₁ : a ≤ b) (h₂ : b ≤ c) :
    climb (climb x h₁) h₂ = climb x (h₁.trans h₂) := by
  rw [climb,climb, Category.assoc, ← Functor.map_comp]
  rfl

lemma castRay_climb (h : a ≤ b) (f : X ⟶ Y) :
    castRay (climb x h) f = climb (castRay x f) h := by
  rw [castRay,climb,climb,castRay,Category.assoc,NatTrans.naturality,Category.assoc]

lemma castRay_id : castRay x (𝟙 _) = x := by
  rw [castRay]
  have h : (Γmap (𝟙 X)).app a = 𝟙 _ := (sections I C).map_id _
  rw [h,Category.comp_id]

lemma castRay_cast (f : X ⟶ Y) (g : Y ⟶ Z) :
    castRay (castRay x f) g = castRay x (f ≫ g) := by
  rw [castRay,castRay,castRay,Category.assoc]
  congr 1
  exact ((sections I C).map_comp _ _).symm

end

lemma drift_comp (u : A' ⟶ A) (f : Sat X Y d) (h : a+d ≤ b) :
    drift (u ≫ x) f h = u ≫ drift x f h := Category.assoc ..

lemma climb_drift (f : Sat X Y d) (h : a+d ≤ b) (k : b ≤ c) :
    climb (drift x f h) k = drift x f (h.trans k) := by
  rw [climb,drift,Category.assoc,Sat.post]
  rfl

lemma drift_climb (h : a ≤ b) (f : Sat X Y d) (k : b+d ≤ c) :
    drift (climb x h) f k = drift x f ((add_le_add_left h _).trans k) := by
  rw [drift,climb,Category.assoc,Sat.pre]
  rfl

lemma drift_cast (f : X ⟶ Y) (g : Sat Y Z d) (h : a+d ≤ b) :
    drift (castRay x f) g h = drift x (g.prepend f) h := by
  rw [drift,castRay,Category.assoc,drift,Sat.Γ_prepend]
  rfl

lemma castRay_drift (f : Sat X Y d) (g : Y ⟶ Z) (h : a+d ≤ b) :
    castRay (drift x f h) g = drift x (f.append g) h := by
  rw [castRay,drift,Category.assoc,drift,Sat.Γ_append]
  rfl

lemma drift_id (h : a+0 ≤ b) :
    drift x (Sat.id _) h = climb x (by simpa using h) := rfl

lemma drift_relax (f : Sat X Y d) (k : d ≤ e) (h : a+e ≤ b) :
    drift x (f.relax k) h = drift x f ((add_le_add_right k _).trans h) := rfl

end

namespace Both

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

lemma refl (x : Sect A X a) : Both a x x := ⟨le_rfl,le_rfl,rfl⟩

lemma symm (h : Both j x y) : Both j y x := ⟨h.right,h.left,h.climbs.symm⟩

lemma trans (h : Both j x y) (k : Both j y z) : Both j x z :=
  ⟨h.left,k.right,h.climbs.trans k.climbs⟩

lemma pre (h : Both j x y) (u : A' ⟶ A) : Both j (u ≫ x) (u ≫ y) :=
  ⟨h.left,h.right,by rw [climb_comp,climb_comp,h.climbs]⟩

lemma mono (h : Both j x y) (k : j ≤ d) : Both d x y := by
  refine ⟨h.left.trans k,h.right.trans k,?_⟩
  rw [← climb_climb _ h.left k,h.climbs,climb_climb]

lemma eq {y : Sect A X a} (h : Both a x y) : x = y := by
  simpa only [climb_self] using h.climbs

lemma reaches (x : Sect A X a) (h : a ≤ b) : Both b x (climb x h) :=
  ⟨h,le_rfl,(climb_self _).symm⟩

lemma lower (h : Both j x y) (k : d ≤ j) (m : Mono ((Γ X).map (homOfLE k)))
    (l : a ≤ d) (r : b ≤ d) : Both d x y := by
  refine ⟨l,r,(cancel_mono ((Γ X).map (homOfLE k))).mp ?_⟩
  change climb (climb x l) k = climb (climb y r) k
  rw [climb_climb,climb_climb,h.climbs]

lemma raise (h : Both j x y) (l : a ≤ c) (r : b ≤ e) (k : c ≤ j) (v : e ≤ j) :
    Both j (climb x l) (climb y r) :=
  ⟨k,v,by rw [climb_climb,climb_climb,h.climbs]⟩

lemma cast (h : Both j x y) (f : X ⟶ Y) :
    Both j (castRay x f) (castRay y f) :=
  ⟨h.left,h.right,by rw [← castRay_climb,← castRay_climb,h.climbs]⟩

lemma of_cast {f : X ⟶ Y} (m : Mono ((Γmap f).app j))
    (h : Both j (castRay x f) (castRay y f)) : Both j x y := by
  refine ⟨h.left,h.right,(cancel_mono ((Γmap f).app j)).mp ?_⟩
  change castRay _ f = castRay _ f
  rw [castRay_climb,castRay_climb,h.climbs]

end

lemma propagate {j' : T} (h : Both j x y) (f : Sat X Y d) (k : j+d ≤ j')
    (l : a+d ≤ c) (r : b+d ≤ e) (hl : c ≤ j') (hr : e ≤ j') :
    Both j' (drift x f l) (drift y f r) := by
  refine ⟨hl,hr,?_⟩
  rw [climb_drift,climb_drift,← drift_climb _ h.left _ k,
    ← drift_climb _ h.right _ k,h.climbs]

end Both

variable {p : Cut T}

lemma drift_refines (x : Sect A X a) {f : Sat X Y d} {g : Sat X Y e}
    (h : f.Refines g p) (l : a+d ≤ b) (r : a+e ≤ b)
    (k : a+(d+p) ≤ b) :
    drift x f l = drift x g r := by
  exact congrArg (fun f : Sat X Y (d+p) => drift x f k) h.eq_relax

/-- Transfer a comparison measured after multiplying both sides by p,
to one after multiplying by anything divisible by p. -/
lemma Both.exchange (h : Both (j+p) x y) (l : a ≤ j) (r : b ≤ j) {d : T}
    (hd : 0 ≤ d) (s : Sat.Slides X (d-p) p) : Both (j+d) x y := by
  have k : j+p+(d-p) ≤ j+d := le_of_eq (by abel)
  have k' : j+(d-p+p) ≤ j+d := by rw [sub_add_cancel]
  have xl := l.trans (le_add_of_nonneg_right hd)
  have yr := r.trans (le_add_of_nonneg_right hd)
  have e := congrArg (fun z => drift z s.sat k) h.climbs
  rw [drift_climb,drift_climb,
    drift_refines x s.refines _ ((add_zero _).le.trans xl) ((add_le_add_left l _).trans k'),
    drift_refines y s.refines _ ((add_zero _).le.trans yr) ((add_le_add_left r _).trans k'),
    drift_id,drift_id] at e
  exact ⟨xl,yr,e⟩

private lemma mono_sections : (sections I C).PreservesMonomorphisms := by
  unfold sections
  infer_instance

attribute [local instance] mono_sections

lemma Both.cancel (h : Both (j+p) x y) (l : a ≤ j) (r : b ≤ j) (hp : Reg X p) :
    Both j x y := by
  refine h.lower (le_add_of_nonneg_right p.2) ?_ l r
  let f := homOfLE (le_add_of_nonneg_right p.2 : j ≤ j+p)
  have := hp.mono_map f le_rfl
  exact inferInstanceAs (Mono ((sections I C).map (X.map f)))

/-- Project a position to slot -/
abbrev scout (x : Sect A X a) (ps) := castRay x (π X ps)

lemma scout_res (x : Sect A X a) (h : Restr X ps qs) :
    castRay (scout x ps) (res _ _ _ h) = scout x qs := by
  rw [scout,castRay_cast,π_res]

lemma scout_comp (x : Sect A X a) (ps) (u : A' ⟶ A) :
    scout (u ≫ x) ps = u ≫ scout x ps := castRay_comp ..

lemma scout_climb (x : Sect A X a) (ps) (h : a ≤ b) :
    scout (climb x h) ps = climb (scout x ps) h := castRay_climb ..

lemma scout_drift (x : Sect A X a) (ps) (f : Sat X Y d) (h : a+d ≤ b) :
    scout (drift x f h) ps = drift (scout x ps) (f.qslot ps) h := by
  have sq : f.append (π _ ps) = (f.qslot ps).prepend (π _ ps) :=
    Sat.ext fun _ _ _ => (f.π_qslot ..).symm
  rw [scout,scout,castRay_drift,drift_cast,sq]

lemma res_drift (x : Sect A (QSlot X ps) a) (f : Sat (QSlot X ps) (QSlot Y ps) d)
    (hx : Restr X ps qs) (hy : Restr Y ps qs) (h : a+d ≤ b) :
    castRay (drift x f h) (res _ _ _ hy) =
      drift (castRay x (res _ _ _ hx)) (f.descend hx hy) h := by
  have sq : f.append (res _ _ _ hy) = (f.descend hx hy).prepend (res _ _ _ hx) :=
    Sat.ext fun _ _ _ => (f.res_descend ..).symm
  rw [castRay_drift,drift_cast,sq]

set_option backward.isDefEq.respectTransparency false in
private lemma stripe_factor (g : Step X j ps d qs) (r : Restr X qs ps)
    (x : Sect A (QSlot X qs) j) :
    castRay x (res _ _ _ r) ≫ (sections I C).map g.hom = climb x g.le := by
  have h : Step X j qs j ps := Step.self.mpr r
  have m : (res _ _ _ r).app j ≫ g.hom = (QSlot X qs).map (homOfLE g.le) := by
    have t := h.hom_trans g
    rw [h.hom_eq_res, Step.hom_eq_map] at t
    exact t
  rw [castRay,Category.assoc,climb]
  congr 1
  exact ((sections I C).map_comp _ _).symm.trans (congrArg _ m)

set_option backward.isDefEq.respectTransparency false in
/-- Comparing after an increase and then shortening a cut
can give comparison before that increase. -/
lemma Both.stripe {rs : List (Cut T)} (g : Stripe j d ps qs rs)
    (reg : Regular X rs) (r : Restr X qs ps)
    {x : Sect A (QSlot X qs) a} {y : Sect A (QSlot X qs) b}
    (h : Both d x y) (l : a ≤ j) (k : b ≤ j) :
    Both j (castRay x (res _ _ _ r)) (castRay y (res _ _ _ r)) := by
  let t := g.fst.step (F := X)
  have : Mono t.hom := (g.ses reg).mono
  refine ⟨l,k,(cancel_mono ((sections I C).map t.hom)).mp ?_⟩
  rw [← castRay_climb, ← castRay_climb, stripe_factor, stripe_factor,
    climb_climb, climb_climb,h.climbs]

/-! ## Matching on a stamp -/

/-- Travel between positions, measured by matching on a stamp ps,
via a move w and with report at j. -/
def Sails (w : Sat (QSlot X ps) (QSlot Y ps) d) (j : T)
    (x : Sect A X a) (y : Sect A Y b) : Prop :=
  Both j (drift (scout x ps) w le_rfl) (scout y ps)

/-- Scalar version -/
def Hops (ps : List (Cut T)) (j : T) (x : Sect A X a) (y : Sect A X b) : Prop :=
  Both j (scout x ps) (scout y ps)

lemma hops_iff_sails : Hops ps j x y ↔ Sails (Sat.id (QSlot X ps)) j x y := by
  rw [Hops,Sails,drift_id]
  constructor
  · intro h
    have k := Both.reaches (scout x ps) (add_zero a).ge
    exact (k.symm.mono ((add_zero a).le.trans h.left)).trans h
  · intro h
    exact ((Both.reaches _ (add_zero a).ge).mono h.left).trans h

namespace Hops

lemma both (h : Hops ps j x y) : Both j (scout x ps) (scout y ps) := h

lemma mono (h : Hops ps j x y) (k : j ≤ d) : Hops ps d x y := h.both.mono k

lemma symm (h : Hops ps j x y) : Hops ps j y x := h.both.symm

lemma trans (h : Hops ps j x y) (k : Hops ps j y z) : Hops ps j x z :=
  h.both.trans k

lemma pre (h : Hops ps j x y) (u : A' ⟶ A) : Hops ps j (u ≫ x) (u ≫ y) := by
  rw [Hops, scout_comp, scout_comp]
  exact h.both.pre u

lemma propagate {j' : T} (h : Hops ps j x y) (f : Sat X Y d) (k : j+d ≤ j')
    (l : a+d ≤ c) (r : b+d ≤ e) (hl : c ≤ j') (hr : e ≤ j') :
    Hops ps j' (drift x f l) (drift y f r) := by
  rw [Hops,scout_drift,scout_drift]
  exact h.both.propagate _ k l r hl hr

lemma smaller (h : Hops ps j x y) (r : Restr X ps qs) : Hops qs j x y := by
  have t := h.both.cast (res _ _ _ r)
  rw [scout_res, scout_res] at t
  exact t

end Hops

lemma Both.hops (h : Both j x y) (ps) : Hops ps j x y := h.cast _

namespace Sails

variable {w : Sat (QSlot X ps) (QSlot Y ps) d} {v : Sect A Y b}

lemma both (h : Sails w j x v) :
    Both j (drift (scout x ps) w le_rfl) (scout v ps) := h

lemma pre (h : Sails w j x v) (u : A' ⟶ A) : Sails w j (u ≫ x) (u ≫ v) := by
  rw [Sails, scout_comp, scout_comp, drift_comp]
  exact h.both.pre _

lemma mono (h : Sails w j x v) (k : j ≤ e) : Sails w e x v :=
  h.both.mono k

lemma smaller (h : Sails w j x v) (r : Restr X ps qs) (s : Restr Y ps qs) :
    Sails (w.descend r s) j x v := by
  have t := h.both.cast (res _ _ _ s)
  rw [res_drift _ _ r,scout_res, scout_res] at t
  exact t

end Sails

/-- Critical lift condition -/
abbrev Berth (X : Sh I T C) (ps) (b) :=
  IsIso ((Γmap (π X ps)).app b)

/-- With an applicable guard and critical lift, one can travel. -/
lemma can_sail
    (x : Sect A X a) (w : Sat (QSlot X ps) (QSlot Y ps) d)
    (report : b+p = j)
    (funded : a+d+c ≤ j)
    (div : Sat.Slides (QSlot Y ps) (c-p) p)
    (lift : Berth Y ps b) :
    ∃ v : Sect A Y b, Sails w j x v := by
  have cash : 0 ≤ c := by simpa using div.le
  have depart : a+d ≤ j := (le_add_of_nonneg_right cash).trans funded
  have step : a+(d+(c-p)) ≤ b := by
    rw [← add_sub_assoc, ← add_sub_assoc, ← add_assoc,sub_le_iff_le_add,report]
    exact funded
  have reach : b ≤ j := report ▸ le_add_of_nonneg_right p.2
  let u := drift (scout x ps) (div.slide w) step
  refine ⟨u ≫ inv ((Γmap (π Y ps)).app b),depart,reach,?_⟩
  have h : scout (u ≫ inv ((Γmap (π Y ps)).app b)) ps = u := by
    rw [scout,castRay,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [h]
  dsimp only [u]
  rw [climb_drift,climb_drift]
  exact (drift_refines _ (div.slide_refines w) _ _ (by
    rw [add_assoc d,sub_add_cancel,← add_assoc]; exact funded)).symm

lemma can_hop
    (x : Sect A X a)
    (report : b+p = j)
    (funded : a+c ≤ j)
    (div : Sat.Slides (QSlot X ps) (c-p) p)
    (lift : Berth X ps b) :
    ∃ y : Sect A X b, Hops ps j x y := by
  simp only [hops_iff_sails]
  exact can_sail x _ report (by simpa using funded) div lift

/-! ## Through a protected contact -/

variable {a' b' : T}

abbrev Decodes (Y X : Sh I T C) (ps : List (Cut T)) :=
  QSlot Y ps ⟶ QSlot X ps

/-- Close through decoding -/
def Close (j : T) (r : Decodes Y X ps) (x : Sect A X a) (v : Sect A Y a') : Prop :=
  Both j (scout x ps) (castRay (scout v ps) r)

def Zoomable (rx : Restr X ps qs) (ry : Restr Y ps qs)
    (r : Decodes Y X ps) (s : Decodes Y X qs) : Prop :=
  r ≫ res _ _ _ rx = res _ _ _ ry ≫ s

omit [Finite I] in
lemma zoomable_id (rx : Restr X ps qs) : Zoomable rx rx (𝟙 _) (𝟙 _) := by
  rw [Zoomable,Category.id_comp,Category.comp_id]

lemma close_id : Close j (ps := ps) (𝟙 _) x y ↔ Hops ps j x y := by
  rw [Close, Hops,castRay_id]

namespace Close

variable {v : Sect A Y a'}
variable {rx : Restr X ps qs} {ry : Restr Y ps qs}
variable {r : Decodes Y X ps} {s : Decodes Y X qs}

lemma both (h : Close j r x v) :
    Both j (scout x ps) (castRay (scout v ps) r) := h

lemma mono (h : Close j r x v) (e : j ≤ d) :
    Close d r x v :=
  h.both.mono e

lemma climb_to (h : Close j r x v)
    (l : a ≤ b) (k : a' ≤ b') (k' : b' ≤ b) (e : j ≤ b) :
    Close b r (climb x l) (climb v k) := by
  rw [Close, scout_climb, scout_climb, castRay_climb]
  exact (h.mono e).both.raise _ _ le_rfl k'

lemma zoom (h : Close j r x v) (g : Zoomable rx ry r s) :
    Close j s x v := by
  have k := h.both.cast (res _ _ _ rx)
  rw [scout_res,castRay_cast,g,← castRay_cast,scout_res] at k
  exact k

lemma of_zoom (g : Zoomable rx ry r s)
    (m : Mono ((Γmap (res _ _ _ rx)).app j)) (h : Close j s x v) :
    Close j r x v := by
  apply Both.of_cast m
  rw [scout_res,castRay_cast,g,← castRay_cast,scout_res]
  exact h

end Close

omit [Finite I] in
lemma restrict_head (X : Sh I T C) (p q) : Restr X [p] [p,q] := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst t
  exact killed _ (by simp)

omit [Finite I] in
lemma restrict_tail (X : Sh I T C) (p q) : Restr X [q] [p,q] := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst t
  exact killed _ (by simp)

omit [Finite I] in
lemma restrict_shrink (X : Sh I T C) {p q : Cut T} (e : p ≤ q) (k) :
    Restr X [q,k] [p,k] := by
  intro t ht
  simp at ht
  rcases ht with rfl|rfl
  · exact (killed X (by simp)).mono e
  · exact killed _ (by simp)

/-- Divisibility/regularity data allowing an output to be read
through the short guard after testing agreement at the long guard's
contact with the stamp. `d` denominator; `e` extra away fee;
`gap` arch loss plus which the short guard becomes long. -/
structure Shelter (X : Sh I T C) (k s t d e gap : Cut T) (b j : T) : Prop where
  report : b+d = j
  longer : s+gap = t
  divides : Sat.Slides (QSlot X [k]) (gap.val+e.val-d.val) d
  lift : Mono ((Γmap (res _ _ _ (restrict_head X s k))).app b)
  away : Reg (QSlot X [t,k]) e
  regular : Regular X [gap,k]

namespace Shelter
-- Avoid d e type (used above)
variable {k s t n m gap : Cut T}

lemma le (h : Shelter X k s t n m gap b j) : s ≤ t :=
  h.longer ▸ le_self_add

lemma lower (h : Shelter X k s t n m gap b j)
    {v : Sect A Y b'}
    {r : Decodes Y X [s]} {r' : Decodes Y X [s,k]} {r'' : Decodes Y X [t,k]}
    (z₁ : Zoomable (restrict_head X s k) (restrict_head Y s k) r r')
    (z₂ : Zoomable (restrict_shrink X h.le k) (restrict_shrink Y h.le k) r'' r')
    (l : b' ≤ b) (g : Close j r'' y v) : Close b r y v := by
  have g₀ : Both (b+n) (scout y [t,k]) (castRay (scout v [t,k]) r'') :=
    h.report.symm ▸ g.both
  have g₁ := g₀.exchange le_rfl l (add_nonneg gap.2 m.2)
    (h.divides.descend (restrict_tail X t k))
  rw [← add_assoc] at g₁
  have le := le_add_of_nonneg_right (a := b) gap.2
  have g₂ := g₁.cancel le (l.trans le) h.away
  have stripe : Stripe b (b+gap) [s,k] [t,k] [gap,k] := .tail rfl h.longer
  have g₃ := Both.stripe stripe h.regular (restrict_shrink X h.le k) g₂ le_rfl l
  rw [scout_res,castRay_cast,z₂,← castRay_cast,scout_res] at g₃
  exact Close.of_zoom z₁ h.lift g₃

lemma lower_id (h : Shelter X k s t n m gap b j)
    (l : a ≤ b) (g : Hops [t,k] j y x) :
    Hops [s] b y x :=
  close_id.mp (h.lower (zoomable_id _) (zoomable_id _) l (close_id.mpr g))

/-- Send closeness through protected travel. -/
lemma sends (h : Shelter X k s t n m gap b j)
    {v : Sect A Y a'} {u : Sect A Z b'}
    {w : Sat (QSlot Y [k]) (QSlot Z [k]) d}
    {r : Decodes Z X [s]} {r' : Decodes Z X [s,k]} {r'' : Decodes Z X [t,k]}
    {f : Decodes Y X ps} {f' : Decodes Y X [t,k]}
    {rx : Restr X ps [t,k]} {ry : Restr Y ps [t,k]}
    (z₀ : Zoomable rx ry f f')
    (z₁ : Zoomable (restrict_head X s k) (restrict_head Z s k) r r')
    (z₂ : Zoomable (restrict_shrink X h.le k) (restrict_shrink Z h.le k) r'' r')
    (fee : 0 ≤ d)
    (read :
      (w.descend (restrict_tail Y t k) (restrict_tail Z t k)).append r'' =
        ((Sat.id _).relax fee).prepend f')
    (l : b' ≤ b)
    (g : Hops [k] j x y)
    (g' : Sails w j v u)
    (close : Close a f x v) :
    Close b r y u := by
  apply h.lower z₁ z₂ l
  have g₁ := g.smaller (restrict_tail X t k)
  have g₂ := (g'.smaller (restrict_tail Y t k) (restrict_tail Z t k)).both.cast r''
  rw [castRay_drift,read,← drift_cast,drift_relax,drift_id] at g₂
  have g₃ := (close.zoom z₀).both.mono g.both.left
  exact g₁.both.symm.trans (g₃.trans (((Both.reaches _ _).mono g₂.left).trans g₂))

/-- Variant comparing scalar travels directly. -/
lemma sends_id (h : Shelter X k s t n m gap b j)
    {x' : Sect A X a} {y' : Sect A X b}
    (r : Restr X ps [t,k])
    (g : Hops [k] j x y)
    (g' : Hops [k] j x' y')
    (close : Hops ps a x x') :
    Hops [s] b y y' := by
  apply h.lower_id le_rfl
  exact (g.smaller (restrict_tail X t k)).symm.trans
    (((close.smaller r).mono g.both.left).trans (g'.smaller (restrict_tail X t k)))

end Shelter

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
