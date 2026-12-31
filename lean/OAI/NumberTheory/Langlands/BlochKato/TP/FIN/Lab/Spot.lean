module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Torch
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Tile

/-!
# A finite family of edge tests acting on projected parts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]

structure Sample (p : ℕ) [Fact p.Prime] where
  point : Ray p
  zone : Set (Ray p)

structure Spot (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] where
  R : Type
  [ring : CommRing R]
  T : Test p R
  d : ℤ
  x : Sample p
  y : Sample p
  act : R →ₙ+* AddMonoid.End V

attribute [instance] Spot.ring

def Sample.Fixes (s : Sample p) {Y : Type} (f : Steps (Ray p) Y) : Prop :=
  ∀ i ∈ s.zone, f i = f s.point

namespace Spot
variable (s : Spot p V)

abbrev Q := RatR p s.R
abbrev lift := valR p s.R

abbrev xval (f : Light p) := s.T.x (f s.x.point)
abbrev yval (f : Light p) := s.T.y (phi p s.d (f s.y.point))

structure Ok (m : Mesh (Torch p) V) : Prop where
  sound : s.T.Sound
  root {f : Light p} : s.x.Fixes f → ∀ v, s.act 1 (m.x (ignite p f) v) = s.act (s.xval f) v
  leaf {f : Light p} : s.y.Fixes f → ∀ v, s.act 1 (m.y (ignite p f) v) = s.act (s.yval f) v

lemma clear (h : s.T.Sound) : ClearP p s.lift := by
  apply clear_away
  refine IsLocalization.injective (M := Submonoid.powers (p:s.R)) _ ?_
  rintro _ ⟨n,rfl⟩
  exact (h.regular.pow n).mem_nonZeroDivisors

end Spot

structure Atlas (m : Mesh (Torch p) V) where
  I : Type
  [finite : Fintype I]
  atSpot : I → Spot p V
  ok (i) : (atSpot i).Ok m
  cover : ∑ i, (atSpot i).act 1 = 1
  disjoint : ∀ i j, i ≠ j → (atSpot i).act 1 * (atSpot j).act 1 = 0

attribute [instance] Atlas.finite

namespace Atlas

variable {m : Mesh (Torch p) V} (A : Atlas m)

abbrev R := ∀ i, (A.atSpot i).R
abbrev Q := ∀ i, (A.atSpot i).Q
abbrev lift := ClearP.piMap (fun i => (A.atSpot i).lift)
lemma clear : ClearP p A.lift := ClearP.pi fun i => (A.atSpot i).clear (A.ok i).sound

lemma orth {i j} (ne : i ≠ j) (a b) :
    (A.atSpot i).act a * (A.atSpot j).act b = 0 := by
  rw [← mul_one a,← one_mul b,map_mul,map_mul,mul_assoc,← mul_assoc _ ((A.atSpot j).act 1),
      A.disjoint _ _ ne,zero_mul,mul_zero]

def integral : A.R →+* AddMonoid.End V where
  toFun f := ∑ i, (A.atSpot i).act (f i)
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]
  map_one' := A.cover
  map_mul' f g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi,Pi.mul_apply,map_mul]
    exact fun j _ ne => A.orth (Ne.symm ne) _ _

def action : Act A.Q V :=
  A.clear.act ⟨A.integral⟩ (by rw [← map_natCast m.x.action]; exact (torch_unit p).map _)

lemma eval_lift (f : A.R) (v) :
    A.action (A.lift f) v = ∑ i, (A.atSpot i).act (f i) v := by
  rw [action,A.clear.act_apply]
  exact AddMonoidHom.finsetSum_apply (fun i => ((A.atSpot i).act (f i) : V →+ V)) _ _

lemma cover_eval (v) :
    ∑ i, (A.atSpot i).act 1 v = v := by
  have := A.eval_lift 1 v
  rw [map_one,act_one] at this
  exact this.symm

abbrev x : Torch p →+* A.Q :=
  RingHom.pi fun i => (A.atSpot i).T.xQ.comp (Steps.eval (A.atSpot i).x.point)

abbrev y : Torch p →+* A.Q :=
  RingHom.pi fun i => (leaf (A.atSpot i).T (A.atSpot i).d).comp (Steps.eval (A.atSpot i).y.point)

private lemma match_aux (a : Act (Torch p) V) (f : Torch p →+* A.Q)
    (s : A.I → Sample p)
    (h : ∀ g : Light p, (∀ i, (s i).Fixes g) →
      ∀ v, a (ignite p g) v = A.action (f (ignite p g)) v)
    {r : Torch p} (fixed : ∀ i, (s i).Fixes r) :
    a r = A.action (f r) := by
  obtain ⟨n,g,e⟩ := (torch_clear p).clear r
  have hg (i) : (s i).Fixes g := by
    intro x hx
    apply (clear_inc p).inj
    change (ignite p g) x = (ignite p g) _
    rw [← e]
    exact congrArg ((p:AQ p)^n * ·) (fixed i x hx)
  refine AddMonoidHom.ext fun v => act_inj a ((torch_unit p).pow n) ?_
  rw [← act_mul,e,h g hg,← e,map_mul,act_mul,← Nat.cast_pow,map_natCast,act_nat,act_nat]

lemma match_x {r : Torch p} (fixed : ∀ i, (A.atSpot i).x.Fixes r) :
    m.x r = A.action (A.x r) := by
  refine A.match_aux _ _ (fun i => (A.atSpot i).x) ?_ fixed
  intro g hg v
  have e : A.x (ignite p g) = A.lift fun i => (A.atSpot i).xval g :=
    funext fun i => extend_inc _ _
  rw [e,A.eval_lift,← A.cover_eval (m.x _ v)]
  exact Finset.sum_congr rfl fun i _ => (A.ok i).root (hg i) v

lemma match_y {r : Torch p} (fixed : ∀ i, (A.atSpot i).y.Fixes r) :
    m.y r = A.action (A.y r) := by
  refine A.match_aux _ _ (fun i => (A.atSpot i).y) ?_ fixed
  intro g hg v
  have e : A.y (ignite p g) = A.lift fun i => (A.atSpot i).yval g :=
    funext fun i => leaf_inc _ _ _
  rw [e,A.eval_lift,← A.cover_eval (m.y _ v)]
  exact Finset.sum_congr rfl fun i _ => (A.ok i).leaf (hg i) v

end Atlas

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
