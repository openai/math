module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.DiscDescent

/-! Constructing a loop ring on the small disc. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Nonstandard
namespace SmallDisc
namespace Clear

variable [M : World] [Arith M]
variable {p : ★ℝ → Prop} [Alcove p] (c : Clear p)

def ring : Subring (DiscFunction p) where
  carrier := {x | ∃ f, Drop p f ∧ line p f = x}
  zero_mem' := by obtain ⟨_,a,e,-⟩ := c.zero; exact ⟨_,a,e⟩
  one_mem' := by obtain ⟨_,a,e,-⟩ := c.const Holds.one; exact ⟨_,a,e⟩
  add_mem' := by
    rintro _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    obtain ⟨_,d,e,-⟩ := c.add a b
    exact ⟨_,d,e⟩
  mul_mem' := by
    rintro _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    obtain ⟨_,d,e,-⟩ := c.mul a b
    exact ⟨_,d,e⟩
  neg_mem' := by
    rintro _ ⟨_,a,rfl⟩
    obtain ⟨g,b,e,-⟩ := c.const (Holds.one.neg)
    obtain ⟨_,d,m,-⟩ := c.mul b a
    exact ⟨_,d,by rw [m,show line p g = -1 from e, neg_one_mul]⟩

def atMap (w : Patch p) : c.ring →+* ★ℂ := (Pi.evalRingHom _ w).comp c.ring.subtype

def rep (x : c.ring) : Temp := x.prop.choose
lemma drop (x : c.ring) : Drop p (c.rep x) := x.prop.choose_spec.1

lemma rep_eq (x : c.ring) : line p (c.rep x) = x := x.prop.choose_spec.2

def vel (x : c.ring) : c.ring :=
  ⟨note p (c.rep x), by obtain ⟨_,a,e,-⟩ := c.derive (c.drop x); exact ⟨_,a,e⟩⟩

def ord (x : c.ring) := rank (c.rep x)

lemma unique' {f : Temp} (x : c.ring) (e : line p f = x) :
    (c.vel x).val = note p f ∧ c.ord x = rank f :=
  c.unique ((c.rep_eq x).trans e.symm)

lemma add' (x y : c.ring) : c.vel (x+y) = c.vel x + c.vel y ∧
    min (c.ord x) (c.ord y) ≤ c.ord (x+y) := by
  obtain ⟨_,_,e,f,g⟩ := c.add (c.drop x) (c.drop y)
  rw [c.rep_eq,c.rep_eq] at e
  obtain ⟨a,b⟩ := c.unique' (x+y) e
  exact ⟨Subtype.ext (a.trans f),b.symm ▸ g⟩

lemma mul' (x y : c.ring) : c.vel (x*y) = x*c.vel y + y*c.vel x ∧
    c.ord (x*y) = c.ord x + c.ord y := by
  obtain ⟨_,_,e,f,g⟩ := c.mul (c.drop x) (c.drop y)
  rw [c.rep_eq,c.rep_eq] at e f
  obtain ⟨a,b⟩ := c.unique' (x*y) e
  exact ⟨Subtype.ext (a.trans f),b.trans g⟩

lemma high' (x : c.ring) : c.ord x = peak ↔ x = 0 := by
  constructor
  · intro h
    exact Subtype.ext ((c.rep_eq x).symm.trans (c.high (c.drop x) h))
  · rintro rfl
    obtain ⟨_,_,e,g⟩ := c.zero
    exact (c.unique' 0 e).2.trans g

lemma isDomain : IsDomain c.ring := by
  have : Nontrivial c.ring := (c.atMap (pin p)).domain_nontrivial
  have : NoZeroDivisors c.ring := ⟨fun {x y} h => by
    rw [← high', (c.mul' x y).2] at h
    rw [← high', ← high']
    exact c.prime _ _ h⟩
  exact NoZeroDivisors.to_isDomain _

def orderIdeal (x : c.ring) : Ideal c.ring where
  carrier := {y | c.ord x ≤ c.ord y}
  zero_mem' := by
    change c.ord x ≤ c.ord 0
    rw [(c.high' 0).mpr rfl]
    exact c.max _
  add_mem' := by
    have := c.linear
    exact fun y z a b => le_trans (le_min a b) (c.add' y z).2
  smul_mem' a b h := by
    have := c.linear
    change c.ord x ≤ c.ord (a*b)
    rw [(c.mul' a b).2]
    exact le_trans h (c.le_add _ _)

def s : c.ring := ⟨Subtype.val,by obtain ⟨_,a,e,-⟩ := c.coord; exact ⟨_,a,e⟩⟩

lemma vel_s : c.vel c.s = 1 := by
  obtain ⟨_,_,e,f⟩ := c.coord
  exact Subtype.ext ((c.unique' c.s e).1.trans f)

lemma slope' (x : c.ring) : ∃ y : c.ring, ∀ z, x.val z - x.val (pin p) = z.1 * y.val z := by
  obtain ⟨g,b,e⟩ := c.slope (c.drop x)
  rw [c.rep_eq] at e
  exact ⟨⟨_,g,b,rfl⟩,e⟩

lemma dvd (x : c.ring) (h : x.val (pin p) = 0) : c.s ∣ x := by
  obtain ⟨y,e⟩ := c.slope' x
  simp only [h,sub_zero] at e
  exact ⟨y,Subtype.ext (funext e)⟩

lemma isUnit (x : c.ring) (h : x.val (pin p) = 1) : IsUnit x := by
  obtain ⟨g,b,e⟩ := c.unit (c.drop x) (by rwa [c.rep_eq])
  rw [c.rep_eq] at e
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,g,b,rfl⟩,Subtype.ext e⟩

lemma rank_step (x : c.ring) (hx : x ≠ 0) (h : x.val (pin p) = 0) :
    c.orderIdeal x ≤ c.orderIdeal (c.vel x) ∧ c.vel x ∉ c.orderIdeal x := by
  have := c.linear
  obtain ⟨_,_,e,g⟩ := c.derive (c.drop x)
  have lt : c.ord (c.vel x) < c.ord x := by
    rw [(c.unique' (c.vel x) e).2]
    exact g (by rwa [c.rep_eq]) (mt (c.high' x).mp hx)
  exact ⟨fun _ a => lt.le.trans a,lt.not_ge⟩

variable {K : Type} [Field K]

include c in
lemma finish (σ : K →+* ★ℂ) (hs : ∀ x, Holds p (σ x)) : Nonempty (SmallDisc p σ) := by
  let base : K →+* c.ring :=
    ((Pi.constRingHom (Patch p) (★ℂ)).comp σ).codRestrict c.ring fun x => by
      obtain ⟨_,a,e,-⟩ := c.const (hs x)
      exact ⟨_,a,e⟩
  let := base.toAlgebra
  have vel_base (x : K) : c.vel (algebraMap K c.ring x) = 0 := by
    obtain ⟨_,_,e,f⟩ := c.const (hs x)
    exact Subtype.ext ((c.unique' (base x) e).1.trans f)
  let D : Derivation K c.ring c.ring := {
    toFun := c.vel
    map_add' x y := (c.add' x y).1
    map_smul' x y := by simp [Algebra.smul_def,(c.mul' _ _).1,vel_base]
    map_one_eq_zero' := by change c.vel 1 = 0; simpa using vel_base 1
    leibniz' x y := (c.mul' x y).1
  }
  have := c.linear
  let d : Loop K c.ring (★ℂ) := {
    s := c.s
    D := D
    ev := c.atMap (pin p)
    D_s := c.vel_s
    ev_s := rfl
    dvd := c.dvd _
    isUnit := c.isUnit _
    rank := c.orderIdeal
    mem_rank x := le_refl (c.ord x)
    rank_step := c.rank_step _
  }

  exact ⟨{
    R := c.ring
    domain := c.isDomain
    d := d
    eval h := c.atMap ⟨_,h⟩
    center := rfl
    base _ _ := rfl
    coord _ := rfl
    model x := ⟨_, c.drop x, fun _ h => congrFun (c.rep_eq x).symm ⟨_,h⟩⟩
    germ := fun {f} a => ⟨⟨_,f,a,rfl⟩,fun _ _ => rfl⟩
    ext e := Subtype.ext (funext fun z => e z.2)
    slope h x := by
      obtain ⟨y,e⟩ := c.slope' x
      refine ⟨_,?_,e ⟨_,h⟩⟩
      rw [← c.rep_eq y]
      exact (c.drop y).soft h
    write := fun {x} {f} _ e _ h =>
      congrFun (c.unique' (f := f) x (funext fun z => (e z.2).symm)).1 ⟨_,h⟩
  }⟩

end Clear

theorem build : ∀ᵂ M, ∀ {p}, [Alcove p] → Deep p → ∀ {K : Type} [Field K] (σ : K →+* ★ℂ),
    (∀ x, Holds p (σ x)) → Nonempty (SmallDisc p σ) := by
  eventually M =>
  intro p _ h K _ σ hs
  exact (‡clear p h).finish σ hs

end SmallDisc
end OAI.AlgebraicGeometry.ZilberPink.Availability
