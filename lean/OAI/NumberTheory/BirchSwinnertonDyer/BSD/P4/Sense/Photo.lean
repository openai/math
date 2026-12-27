module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Stain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.One

/-!
# Coherence by taking a snapshot

To each input point in a diagram to check, attach:
* a tag (leg and clearance, extended globally),
* a dummy scalar point of the clearing degree (useful when the shape is empty),
* all cleared scalar coordinates.

This propagates through the diagram. Tags add; the dummy point and coordinates
evolve via scalar transactions. Scalar coherence thus implies coherence on
output snapshots, whence a mirror equation.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

abbrev Tag := (Refinement.Axis 0 → Leg) × (Refinement.Axis 0 → ℕ)

@[expose] def Photo (v : Pt (S.X x)) (i : Tag) (t : Pt S.mat) (a : x.ι → Pt S.mat) : Prop :=
  ∃ k, S.Pass x v.deg k ∧ S.price v.deg k = t.deg ∧
    (carry S.B.k v.deg.leg, carry S.B.k k) = i ∧
    ∀ l, S.Stain v k l (a l)

theorem photo (v : Pt (S.X x)) : ∃ i t a, S.Photo v i t a :=
  let ⟨k,p,_⟩ := S.pass_above x v.deg 0
  ⟨_, ⟨_,0⟩, _, k, p, rfl, rfl, fun _ => ⟨p,rfl⟩⟩

theorem photo_base (w : Pt S.mat) : S.Photo (S.basePt w) 0 w (fun _ => w) := by
  have h := S.stain_base w
  exact ⟨0, h.pass, h.deg.symm, Prod.ext (map_zero _) (map_zero _), fun _ => h⟩

variable {S} {v : Pt (S.X x)} {i : Tag} {t : Pt S.mat} {a : x.ι → Pt S.mat}

private theorem carry_inj {W V N : Type} [AddCommMonoid N] [Preorder N]
    (g : W ↪ V) : Function.Injective (carry (L := N) g) :=
  fun _ _ h => funext fun i => by simpa using congrFun h (g i)

theorem Photo.mirror (p : S.Photo v i t a)
    {x' : Wrd I} {v' : Pt (S.X x')} {i' t' a'} (q : S.Photo v' i' t' a')
    {θ : x.ι ≃ x'.ι}
    (ei : i = i') (et : t = t') (ea : ∀ l, a l = a' (θ l)) : S.Mirror v v' θ := by
  subst i' t'
  obtain ⟨k,h,d,g,r⟩ := p
  obtain ⟨k',h',d',g',r'⟩ := q
  obtain ⟨el,ek⟩ := Prod.mk.inj (g.trans g'.symm)
  obtain rfl := carry_inj _ ek
  refine mirror_stain (LegTwist.ext (add_right_cancel (d.trans d'.symm)) (carry_inj _ el))
    h h' fun l => ?_
  exact (r l).eq.trans ((ea l).trans (r' (θ l)).eq.symm)


variable {e : I ↪ K} {f : J ↪ K}
variable (h : S.B.Sub e C) (g : B.Sub f C) (hd : Disjoint S.B.s B.s)

private theorem carry_sub {W V : Type} {A : AxBlock (Refinement.Axis 0) W}
    {D : AxBlock (Refinement.Axis 0) V} {e} (h : A.Sub e D)
    {N : Type} [AddCommMonoid N] [Preorder N] (n : W → N) :
    carry D.k (carry e n) = carry A.k n := by
  rw [carry_trans, show e.trans D.k = A.k from by ext1 w; exact h.eq _]

theorem Photo.grow (p : S.Photo v i t a) :
    (S.withB C).Photo ((S.grow e h x).pt v) i ((S.matGrow e h).pt t)
      (fun l => (S.matGrow e h).pt (a l)) := by
  obtain ⟨k,p,d,g,r⟩ := p
  obtain ⟨p',d',_⟩ := S.stamp_grow h x p
  rw [d] at d'
  refine ⟨_,p',d',?_,fun l => Stamp.stain (S.stamp_grow h x) (r l)⟩
  rw [leg_grow]
  change (carry C.k _, carry C.k _) = i
  rw [carry_sub h, carry_sub h, g]

theorem Photo.red (p : S.Photo v i t a) {n} (hn : n ≤ S.n) :
    (S.withN n).Photo ((S.red hn x).pt v) i ((S.matReduce hn).pt t)
      (fun l => (S.matReduce hn).pt (a l)) := by
  obtain ⟨k,p,d,g,r⟩ := p
  obtain ⟨_,d',_⟩ := S.stamp_red hn x p
  rw [carry_refl, d] at d'
  exact ⟨k,S.red_grid hn p,d',g, fun l => (r l).red hn⟩

theorem Photo.stack (p : S.Photo v i t a) {v' : Pt ((S.withB B).X y)} {i' t' a'}
    (q : (S.withB B).Photo v' i' t' a') :
    (S.withB C).Photo ((S.stack e f h g hd x y).pt v v') (i+i')
      ((S.matStack e f h g hd).pt t t')
      (fun l => (S.matStack e f h g hd).pt (a l.1) (a' l.2)) := by
  obtain ⟨k,p,d,m,r⟩ := p
  obtain ⟨k',p',d',m',r'⟩ := q
  obtain ⟨pz,dz,_⟩ := S.stamp_stack h g hd x y p p'
  rw [d, d'] at dz
  refine ⟨_,pz,dz,?_,fun l => Stamp₂.stain (S.stamp_stack h g hd x y) (r l.1) (r' l.2)⟩
  rw [leg_stack]
  change (carry C.k _, carry C.k _) = i+i'
  rw [map_add,map_add,carry_sub h,carry_sub h,carry_sub g,carry_sub g, ← m, ← m']
  rfl

theorem Photo.square {v : Pt (S.X 1)} {a}
    (p : S.Photo v i t a) {v' : Pt ((S.withB B).X 1)} {i' t' a'}
    (q : (S.withB B).Photo v' i' t' a') :
    (S.withB C).Photo ((S.square e f h g hd).pt v v') (i+i')
      ((S.matStack e f h g hd).pt t t')
      (fun _ => (S.matStack e f h g hd).pt (a ()) (a' ())) := by
  obtain ⟨k,p,d,m,r⟩ := p
  obtain ⟨k',p',d',m',r'⟩ := q
  obtain ⟨pz,dz,_⟩ := S.stamp_square h g hd p p'
  rw [d, d'] at dz
  refine ⟨_,pz,dz,?_,fun _ => Stamp₂.stain (S.stamp_square h g hd) (r ()) (r' ())⟩
  rw [leg_square]
  change (carry C.k _, carry C.k _) = i+i'
  rw [map_add,map_add,carry_sub h,carry_sub h,carry_sub g,carry_sub g, ← m, ← m']
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
