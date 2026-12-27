module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.IHom

/-!
# The raw map complex

Finite sums of graded maps of underlying graded sheaves.
No compatibility with differential required; closed maps are cycles here.
Carrier style as for sections (cf. `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Global`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {A B C D : Box X}

/-! ## Construction -/

/-- Stalkwise Hom. -/
abbrev homAt (A B : Box X) (x : X.Pt) : DG :=
  (A.stalk x).iHom (B.stalk x)

/-- Preserving the section predicate on all tests. -/
def GlMap (A B : Box X) (u : ∀ x, homAt A B x) : Prop :=
  ∀ ⦃Y⦄ ⦃f : Y ⟶ X⦄ ⦃s⦄, A.Gl f s → B.Gl f (fun y ↦ u (f y) (s y))

namespace GlMap

variable {u v : ∀ x, homAt A B x}

theorem zero (A B : Box X) : GlMap A B 0 :=
  fun _ _ _ _ ↦ B.gl_zero _

theorem add (h : GlMap A B u) (k : GlMap A B v) : GlMap A B (u+v) :=
  fun _ _ _ hs ↦ (h hs).add (k hs)

theorem neg (h : GlMap A B u) : GlMap A B (-u) :=
  fun _ _ _ hs ↦ (h hs).neg

theorem sub (h : GlMap A B u) (k : GlMap A B v) : GlMap A B (u-v) :=
  fun _ _ _ hs ↦ (h hs).sub (k hs)

theorem nsmul (h : GlMap A B u) (n : ℕ) : GlMap A B (n • u) :=
  fun _ _ _ hs ↦ (h hs).nsmul n

theorem zsmul (h : GlMap A B u) (n : ℤ) : GlMap A B (n • u) :=
  fun _ _ _ hs ↦ (h hs).zsmul n

theorem d (h : GlMap A B u) : GlMap A B (fun x ↦ (homAt A B x).d (u x)) := by
  intro _ _ _ hs
  refine ((h hs).d.sub (h hs.d.odd).odd).congr fun y ↦ ?_
  rw [DG.iHom.d_apply, DG.iHom.odd_apply]

theorem part (h : GlMap A B u) (i : ℤ) :
    GlMap A B (fun x ↦ (homAt A B x).part i (u x)) := by
  intro Y f s hs
  refine hs.induction
    (fun t ↦ B.Gl f (fun y ↦ (homAt A B (f y)).part i (u (f y)) (t y))) ?_ ?_
  · intro j t ht d
    exact ((h ht).part (j+i)).congr fun y ↦ (DG.iHom.part_apply _ _ (d y)).symm
  · intro r t hr ht
    exact (hr.add ht).congr fun y ↦ (map_add _ (r y) (t y)).symm

end GlMap

/-- Carrier of `A.raw B`. -/
structure RawMap (A B : Box X) where
  fn : ∀ x, homAt A B x
  gl' : GlMap A B fn
  joint' : DG.Joint (homAt A B) fn

namespace RawMap

theorem inj : Function.Injective (fn (A := A) (B := B)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

instance : Zero (RawMap A B) :=
  ⟨⟨_, .zero .., DG.joint_zero _⟩⟩

instance : Add (RawMap A B) :=
  ⟨fun u v ↦ ⟨_, u.gl'.add v.gl', u.joint'.add v.joint'⟩⟩

instance : Neg (RawMap A B) :=
  ⟨fun u ↦ ⟨_, u.gl'.neg, u.joint'.neg⟩⟩

instance : _root_.Sub (RawMap A B) :=
  ⟨fun u v ↦ ⟨_, u.gl'.sub v.gl', u.joint'.sub v.joint'⟩⟩

instance : SMul ℤ (RawMap A B) :=
  ⟨fun n u ↦ ⟨_, u.gl'.zsmul n, u.joint'.smul n⟩⟩

instance : SMul ℕ (RawMap A B) :=
  ⟨fun n u ↦ ⟨_, u.gl'.nsmul n, by simpa using u.joint'.smul (n : ℤ)⟩⟩

instance : AddCommGroup (RawMap A B) :=
  inj.addCommGroup fn rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def inc : RawMap A B →+ ∀ x, homAt A B x :=
  ⟨⟨fn, rfl⟩, fun _ _ ↦ rfl⟩

@[instance_reducible]
def d : RawMap A B →+ RawMap A B where
  toFun s := ⟨_, s.gl'.d, s.joint'.diff⟩
  map_zero' := inj <| funext fun _ ↦ map_zero _
  map_add' _ _ := inj <| funext fun _ ↦ map_add ..

@[instance_reducible]
def part (i : ℤ) : RawMap A B →+ RawMap A B where
  toFun s := ⟨_, s.gl'.part i, DG.joint_part ..⟩
  map_zero' := inj <| funext fun _ ↦ map_zero _
  map_add' _ _ := inj <| funext fun _ ↦ map_add ..

end RawMap

/-- Raw map complex. -/
@[instance_reducible]
def raw (A B : Box X) : DG where
  carrier := RawMap A B
  d := RawMap.d
  part := RawMap.part
  d_d _ := RawMap.inj <| funext fun x ↦ (homAt A B x).d_d _
  part_d _ _ := RawMap.inj <| funext fun x ↦ (homAt A B x).part_d ..
  part_part i j s := by
    apply RawMap.inj
    rw [apply_ite RawMap.fn]
    exact (DG.weakPi (homAt A B)).part_part i j s.fn
  sum_part s := by
    obtain ⟨t, ht⟩ := (DG.weakPi (homAt A B)).small_iff.mp s.joint'
    refine ⟨t, RawMap.inj ?_⟩
    change RawMap.inc _ = _
    rw [map_sum]
    exact ht

instance : DFunLike (A.raw B) X.Pt (fun x ↦ (homAt A B x).carrier) where
  coe := RawMap.fn
  coe_injective := RawMap.inj

/-! ## Pointwise API -/

theorem RawMap.gl (u : A.raw B) : GlMap A B u := u.gl'
theorem RawMap.joint (u : A.raw B) : DG.Joint (homAt A B) u := u.joint'

namespace raw

@[ext] theorem ext {s t : A.raw B} (e : ∀ x, s x = t x) : s = t := DFunLike.ext _ _ e

theorem ext' {u v : A.raw B} (e : ∀ x a, u x a = v x a) : u = v :=
  ext fun x ↦ DFunLike.ext _ _ (e x)

/-- Constructor. -/
@[instance_reducible]
def mk (s) (g : GlMap A B s) (j : DG.Joint (homAt A B) s) : A.raw B := ⟨s, g, j⟩

@[simp] theorem mk_apply (s) (g : GlMap A B s) (j : DG.Joint (homAt A B) s) (x) :
    mk s g j x = s x := rfl

variable (s t : A.raw B) {i : ℤ}

@[simp] theorem zero_apply (x) : (0 : A.raw B) x = 0 := rfl
@[simp] theorem add_apply (x) : (s+t) x = s x + t x := rfl
@[simp] theorem neg_apply (x) : (-s) x = -s x := rfl
@[simp] theorem sub_apply (x) : (s-t) x = s x - t x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (x) : (n • s) x = n • s x := rfl
@[simp] theorem zsmul_apply (n : ℤ) (x) : (n • s) x = n • s x := rfl
@[simp] theorem d_apply (x) : (A.raw B).d s x = (homAt A B x).d (s x) := rfl
@[simp] theorem part_apply (j x) : (A.raw B).part j s x = (homAt A B x).part j (s x) := rfl

variable {s}

theorem deg_iff : (A.raw B).Deg i s ↔ ∀ x, (homAt A B x).Deg i (s x) := DFunLike.ext_iff
theorem cycle_iff : (A.raw B).Cycle s ↔ ∀ x, (homAt A B x).Cycle (s x) := DFunLike.ext_iff

end raw

/-- Evaluation at a point. -/
@[instance_reducible]
def germ (x : X.Pt) : (A.raw B).Hom (homAt A B x) where
  toFun s := s x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun _ _ h ↦ raw.deg_iff.mp h x
  d_map _ := rfl

@[simp] theorem germ_apply (x) (s : A.raw B) : germ x s = s x := rfl

namespace raw

@[simp] theorem tw_apply (s : A.raw B) (j x) : tw j s x = tw j (s x) :=
  map_tw (germ x) _ _

@[simp] theorem par_apply (s : A.raw B) (j x) :
    (A.raw B).par j s x = (homAt A B x).par j (s x) :=
  ((germ x).graded.par j s).symm

@[simp] theorem odd_apply (s : A.raw B) (x) : (A.raw B).odd s x = (homAt A B x).odd (s x) :=
  par_apply s 1 x

theorem sum_apply {I : Type*} (t : Finset I) (s : I → (A.raw B)) (x) :
    (∑ i ∈ t, s i) x = ∑ i ∈ t, s i x :=
  map_sum (germ x) _ _

end raw

/-- Inverse image of raw maps. -/
@[instance_reducible]
def rp (f : Y ⟶ X) : (A.raw B).Hom ((pull f A).raw (pull f B)) where
  toFun u := ⟨fun y ↦ u (f y),
    fun _ g _ hs ↦ u.gl (f := g ≫ f) hs, u.joint.comp f⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun _ _ h ↦ raw.deg_iff.mpr fun y ↦ raw.deg_iff.mp h (f y)
  d_map _ := rfl

@[simp] theorem rp_apply (f : Y ⟶ X) (u : A.raw B) (y) : rp f u y = u (f y) := rfl

theorem rp_id (u : A.raw B) : rp (𝟙 X) u = u := rfl

theorem rp_pull (f : Y ⟶ X) (g : Z ⟶ Y) (u : A.raw B) :
    rp (g ≫ f) u = rp g (rp f u) := rfl

/-! ## Closed, monic, epic -/

namespace RawMap

/-- Closed of specified degree. -/
structure Closed (u : A.raw B) (k : ℤ) : Prop where
  deg : (A.raw B).Deg k u
  cyc : (A.raw B).Cycle u

/-- Pointwise injective. -/
def Monic (u : A.raw B) : Prop := ∀ x, Function.Injective (u x)

/-- Pointwise surjective. -/
def Epic (u : A.raw B) : Prop := ∀ x, Function.Surjective (u x)

/-- Pointwise bijective. -/
def Bij (u : A.raw B) : Prop := ∀ x, Function.Bijective (u x)

variable {u v : A.raw B} {k : ℤ}

theorem Monic.rp (h : u.Monic) (f : Y ⟶ X) : (rp f u).Monic := fun y ↦ h (f y)
theorem Epic.rp (h : u.Epic) (f : Y ⟶ X) : (rp f u).Epic := fun y ↦ h (f y)
theorem Bij.rp (h : u.Bij) (f : Y ⟶ X) : (rp f u).Bij := fun y ↦ h (f y)

theorem Monic.bij (h : u.Monic) (g : u.Epic) : u.Bij := fun x ↦ ⟨h x, g x⟩
theorem Bij.monic (h : u.Bij) : u.Monic := fun x ↦ (h x).1
theorem Bij.epic (h : u.Bij) : u.Epic := fun x ↦ (h x).2

namespace Closed

theorem zero (n) : (0 : A.raw B).Closed n := ⟨DG.deg_zero .., DG.cycle_zero _⟩

theorem add (h : u.Closed k) (g : v.Closed k) : (u+v).Closed k :=
  ⟨h.deg.add g.deg, h.cyc.add g.cyc⟩

theorem neg (h : u.Closed k) : (-u).Closed k :=
  ⟨h.deg.neg, h.cyc.neg⟩

theorem sub (h : u.Closed k) (g : v.Closed k) : (u-v).Closed k :=
  ⟨h.deg.sub g.deg, h.cyc.sub g.cyc⟩

theorem cast (h : u.Closed k) {l} (e : k = l) : u.Closed l := e ▸ h

theorem rp (h : u.Closed k) (f : Y ⟶ X) : (rp f u).Closed k :=
  ⟨(Box.rp f).deg₀ h.deg, (Box.rp f).cycle h.cyc⟩

theorem deg_at (h : u.Closed k) (x) : (homAt A B x).Deg k (u x) :=
  raw.deg_iff.mp h.deg x

theorem cycle_at (h : u.Closed k) (x) : (homAt A B x).Cycle (u x) :=
  raw.cycle_iff.mp h.cyc x

def hom (h : u.Closed k) (x) : (A.stalk x).Hom (B.stalk x) k :=
  DG.iHom.toHom _ (h.deg_at x) (h.cycle_at x)

@[simp] theorem hom_apply (h : u.Closed k) (x a) : h.hom x a = u x a := rfl

end Closed
end RawMap

/-! ## Identity and composition -/

/-- Identity. -/
def rid (A : Box X) : A.raw A :=
  ⟨fun _ ↦ DG.iHom.id _, fun _ _ _ h ↦ h,
    DG.joint_of_deg 0 (fun _ ↦ DG.iHom.deg_id _)⟩

@[simp] theorem rid_apply (x) : rid A x = DG.iHom.id (A.stalk x) := rfl

theorem closed_rid (A : Box X) : (rid A).Closed 0 :=
  ⟨raw.deg_iff.mpr fun _ ↦ DG.iHom.deg_id _, raw.cycle_iff.mpr fun _ ↦ DG.iHom.cycle_id _⟩

@[simp] theorem d_rid : (A.raw A).d (rid A) = 0 :=
  (closed_rid A).cyc.eq

theorem bij_rid (A : Box X) : (rid A).Bij := fun _ ↦ Function.bijective_id

theorem rp_rid (f : Y ⟶ X) (A : Box X) : rp f (rid A) = rid (pull f A) := rfl

/-- Composition, right input applied first. -/
def RawMap.comp (u : B.raw C) (v : A.raw B) : A.raw C :=
  ⟨fun x ↦ DG.iHom.comp (u x) (v x),
    fun _ _ _ h ↦ u.gl (v.gl h), u.joint.pair v.joint (fun _ ↦ DG.iHom.compPair _ _ _)⟩

namespace raw

@[simp] theorem comp_apply (u : B.raw C) (v : A.raw B) (x) :
    u.comp v x = DG.iHom.comp (u x) (v x) := rfl

@[simp] theorem add_comp (u u' : B.raw C) (v : A.raw B) :
    (u + u').comp v = u.comp v + u'.comp v := rfl

@[simp] theorem comp_add (u : B.raw C) (v v' : A.raw B) :
    u.comp (v + v') = u.comp v + u.comp v' :=
  raw.ext' fun x a ↦ map_add (u x) (v x a) (v' x a)

variable {i j : ℤ} {u : B.raw C} {v : A.raw B}

theorem deg_comp (hu : (B.raw C).Deg i u) (hv : (A.raw B).Deg j v) :
    (A.raw C).Deg (i+j) (u.comp v) :=
  raw.deg_iff.mpr fun x ↦ (DG.iHom.compPair _ _ _).deg (raw.deg_iff.mp hu x) (raw.deg_iff.mp hv x)

section
variable (u v)

theorem d_comp :
    (A.raw C).d (u.comp v) =
    ((B.raw C).d u).comp v + ((B.raw C).odd u).comp ((A.raw B).d v) := by
  apply raw.ext
  intro x
  rw [raw.d_apply, comp_apply, raw.add_apply, comp_apply, comp_apply, raw.odd_apply]
  exact (DG.iHom.compPair _ _ _).d_apply ..

theorem rp_comp (f : Y ⟶ X) :
    rp f (u.comp v) = (rp f u).comp (rp f v) := rfl

@[simp] theorem comp_assoc (w : D.raw A) :
    (u.comp v).comp w = u.comp (v.comp w) := rfl

@[simp] theorem rid_comp : (rid C).comp u = u := rfl

@[simp] theorem comp_rid : u.comp (rid B) = u := rfl

@[simp] theorem zero_comp : (0 : B.raw C).comp v = 0 := rfl

@[simp] theorem comp_zero : u.comp (0 : A.raw B) = 0 :=
  raw.ext' fun x _ ↦ map_zero (u x)

@[simp] theorem neg_comp : (-u).comp v = -(u.comp v) := rfl

@[simp] theorem comp_neg : u.comp (-v) = -(u.comp v) :=
  raw.ext' fun x a ↦ map_neg (u x) (v x a)

@[simp] theorem sub_comp (t : B.raw C) :
    (u-t).comp v = u.comp v - t.comp v := rfl

@[simp] theorem comp_sub (t : A.raw B) :
    u.comp (v-t) = u.comp v - u.comp t :=
  raw.ext' fun x a ↦ map_sub (u x) (v x a) (t x a)

@[simp] theorem nsmul_comp (n : ℕ) : (n • u).comp v = n • u.comp v := rfl

@[simp] theorem comp_nsmul (n : ℕ) : u.comp (n • v) = n • u.comp v :=
  raw.ext' fun x a ↦ map_nsmul (u x) n (v x a)

@[simp] theorem zsmul_comp (n : ℤ) : (n • u).comp v = n • u.comp v := rfl

@[simp] theorem comp_zsmul (n : ℤ) : u.comp (n • v) = n • u.comp v :=
  raw.ext' fun x a ↦ map_zsmul (u x) n (v x a)

end

end raw

open raw

/-- Composition pairing. -/
def mulPair : DG.Pair (B.raw C) (A.raw B) (A.raw C) :=
  .mk' RawMap.comp add_comp comp_add (fun _ _ _ _ ↦ deg_comp) d_comp

variable {i j : ℤ} {u : B.raw C} {v : A.raw B}

@[simp] theorem mulPair_apply : mulPair u v = u.comp v := rfl

namespace raw

theorem cycle_comp (hu : (B.raw C).Cycle u) (hv : (A.raw B).Cycle v) :
    (A.raw C).Cycle (u.comp v) :=
  mulPair.cycle hu hv

theorem odd_comp (t : B.raw C) (s : A.raw B) :
    (A.raw C).odd (t.comp s) = ((B.raw C).odd t).comp ((A.raw B).odd s) :=
  mulPair.odd_apply ..

@[simp] theorem tw_comp (t : B.raw C) (s : A.raw B) (k) :
    (tw k t).comp s = tw k (t.comp s) :=
  map_tw (mulPair.toAddMonoidHom.flip s) k t

@[simp] theorem comp_tw (t : B.raw C) (s : A.raw B) (k) :
    t.comp (tw k s) = tw k (t.comp s) :=
  map_tw (mulPair t) k s

theorem sum_comp {I : Type*} (t : Finset I) (f : I → (B.raw C)) :
    (∑ i ∈ t, f i).comp v = ∑ i ∈ t, (f i).comp v :=
  map_sum (mulPair.toAddMonoidHom.flip v) f t

theorem comp_sum {I : Type*} (t : Finset I) (f : I → (A.raw B)) :
    u.comp (∑ i ∈ t, f i) = ∑ i ∈ t, u.comp (f i) :=
  map_sum (mulPair u) f t

end raw

/-! ## Cancellation -/

namespace RawMap

theorem Monic.comp (hu : u.Monic) (hv : v.Monic) : (u.comp v).Monic :=
  fun x ↦ (hu x).comp (hv x)

theorem Epic.comp (hu : u.Epic) (hv : v.Epic) : (u.comp v).Epic :=
  fun x ↦ (hu x).comp (hv x)

theorem Bij.comp (hu : u.Bij) (hv : v.Bij) : (u.comp v).Bij :=
  fun x ↦ (hu x).comp (hv x)

theorem Monic.cancel (hu : u.Monic) {w : A.raw B} (eq : u.comp v = u.comp w) : v = w :=
  raw.ext' fun x a ↦ hu x (congrArg (fun t : A.raw C ↦ t x a) eq)

theorem Epic.cancel (hv : v.Epic) {w : B.raw C} (eq : u.comp v = w.comp v) : u = w :=
  raw.ext' fun x b ↦ by
    obtain ⟨a, rfl⟩ := hv x b
    exact congrArg (fun t : A.raw C ↦ t x a) eq

theorem Closed.comp (hu : u.Closed i) (hv : v.Closed j) : (u.comp v).Closed (i+j) :=
  ⟨deg_comp hu.deg hv.deg, cycle_comp hu.cyc hv.cyc⟩

theorem Closed.comp_left (hu : u.Closed 0) (hv : v.Closed j) : (u.comp v).Closed j :=
  (hu.comp hv).cast (zero_add _)

theorem Closed.comp_right (hu : u.Closed i) (hv : v.Closed 0) : (u.comp v).Closed i :=
  (hu.comp hv).cast (add_zero _)

theorem Monic.tw (hu : u.Monic) (k) : (tw k u).Monic := by
  intro x
  by_cases h : Even k
  · rw [Plate.tw, _root_.ite_eq_left h]
    exact hu x
  · rw [Plate.tw, _root_.ite_eq_right h]
    exact neg_injective.comp (hu x)

theorem Monic.cycle (hu : u.Monic) (h : u.Closed i) (g : (A.raw C).Cycle (u.comp v)) :
    (A.raw B).Cycle v := by
  apply (hu.tw i).cancel
  rw [comp_zero]
  have e := g.eq
  rw [d_comp, h.cyc.eq, zero_comp, zero_add, h.deg.odd] at e
  exact e

theorem Epic.cycle (hv : v.Epic) (h : (A.raw B).Cycle v) (g : (A.raw C).Cycle (u.comp v)) :
    (B.raw C).Cycle u := by
  apply hv.cancel
  rw [zero_comp]
  have e := g.eq
  rw [d_comp, h.eq, comp_zero, add_zero] at e
  exact e

theorem Monic.deg (hu : u.Monic) (h : (B.raw C).Deg i u)
    (g : (A.raw C).Deg (i+j) (u.comp v)) : (A.raw B).Deg j v := by
  apply hu.cancel
  have t := mulPair.part_left h (i+j) v
  rw [add_sub_cancel_left] at t
  exact t.symm.trans g.eq

theorem Epic.deg (hv : v.Epic) (h : (A.raw B).Deg j v)
    (g : (A.raw C).Deg (i+j) (u.comp v)) : (B.raw C).Deg i u := by
  apply hv.cancel
  have t := mulPair.part_right h (i+j) u
  rw [add_sub_cancel_right] at t
  exact t.symm.trans g.eq

theorem Monic.closed (hu : u.Monic) (h : u.Closed i) (g : (u.comp v).Closed (i+j)) :
    v.Closed j :=
  ⟨hu.deg h.deg g.deg, hu.cycle h g.cyc⟩

theorem Epic.closed (hv : v.Epic) (h : v.Closed j) (g : (u.comp v).Closed (i+j)) :
    u.Closed i :=
  ⟨hv.deg h.deg g.deg, hv.cycle h.cyc g.cyc⟩

theorem Monic.deg₀ (hu : u.Monic) (h : (B.raw C).Deg 0 u)
    (g : (A.raw C).Deg j (u.comp v)) : (A.raw B).Deg j v :=
  hu.deg h (g.cast (zero_add _).symm)

theorem Epic.deg₀ (hv : v.Epic) (h : (A.raw B).Deg 0 v)
    (g : (A.raw C).Deg i (u.comp v)) : (B.raw C).Deg i u :=
  hv.deg h (g.cast (add_zero _).symm)

theorem Monic.closed₀ (hu : u.Monic) (h : u.Closed 0) (g : (u.comp v).Closed j) :
    v.Closed j :=
  hu.closed h (g.cast (zero_add _).symm)

theorem Epic.closed₀ (hv : v.Epic) (h : v.Closed 0) (g : (u.comp v).Closed i) :
    u.Closed i :=
  hv.closed h (g.cast (add_zero _).symm)

namespace Closed

/-- Postcomposition, as a map of complexes. -/
def post (h : u.Closed i) : (A.raw B).Hom (A.raw C) i :=
  mulPair.left u h.deg h.cyc

@[simp] theorem post_apply (h : u.Closed i) : h.post v = u.comp v := rfl

/-- Precomposition, as a map of complexes (degree zero). -/
def pre (h : v.Closed 0) : (B.raw C).Hom (A.raw C) where
  toFun t := t.comp v
  map_zero' := zero_comp _
  map_add' _ _ := add_comp ..
  map_deg := fun _ _ g ↦ deg_comp g h.deg
  d_map t := by
    change (A.raw C).d (t.comp v) = _
    rw [d_comp, h.cyc.eq, comp_zero, add_zero, tw_zero_apply]
    rfl

@[simp] theorem pre_apply (h : v.Closed 0) : h.pre u = u.comp v := rfl

end Closed

/-! ## Exactness -/

/-- Exact on stalks. -/
def Exact (m : A.raw B) (n : B.raw C) : Prop :=
  ∀ x, Function.Exact (m x) (n x)

/-- Short exact sequence. -/
structure SES (m : A.raw B) (n : B.raw C) : Prop where
  left : m.Closed 0
  right : n.Closed 0
  monic : m.Monic
  exact : m.Exact n
  epic : n.Epic

variable {m : A.raw B} {n : B.raw C}

theorem Exact.rp (h : m.Exact n) (f : Y ⟶ X) :
    (rp f m).Exact (rp f n) :=
  fun y ↦ h (f y)

theorem Exact.zero (h : m.Exact n) : n.comp m = 0 :=
  raw.ext' fun x a ↦ (h x _).mpr ⟨a, rfl⟩

theorem SES.rp (h : m.SES n) (f : Y ⟶ X) :
    (rp f m).SES (rp f n) :=
  ⟨h.left.rp f, h.right.rp f, h.monic.rp f, h.exact.rp f, h.epic.rp f⟩

theorem SES.zero (h : m.SES n) : n.comp m = 0 := h.exact.zero

end RawMap

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
