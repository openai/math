module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Cohom
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle
import OAI.NumberTheory.BSD.RADCOM.EC.H.Map

/-!
# Projection formula for twists from parameter space

Building block: a line on the point acts by sections, both on sections
of bundles over the point and on cohomology. An identification of
untwisted modules extends canonically to an identification of twisted
modules, also compatibly with scalar extension.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]

/-- Action of a line and its inverse between two modules. -/
structure LineAction (P : Line (pt R)) (V W : Type 1)
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W] where
  fwd : P.sects → V →ₗ[R] W
  bwd : (-P).sects → W →ₗ[R] V
  bwd_fwd (s t) (r : R) (h : t.val * s.val = algebraMap R _ r) (x : V) :
    bwd t (fwd s x) = r • x
  fwd_bwd (s t) (r : R) (h : s.val * t.val = algebraMap R _ r) (x : W) :
    fwd s (bwd t x) = r • x

namespace LineAction

variable {P : Line (pt R)}
variable {V W : Type 1} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]

lemma scalar (s : P.sects) (t : (-P).sects) :
    ∃ r, s.val * t.val = algebraMap R _ r := by
  have h := Line.mul_mem s.property t.property
  rw [add_neg_cancel, Line.mem_zero] at h
  obtain ⟨r,hr⟩ := (pt_reg_bijective R).2 ⟨_,h⟩
  exact ⟨r,congrArg Subtype.val hr.symm⟩

lemma dual (P : Line (pt R)) :
    ∃ (n : ℕ) (s : Fin n → P.sects) (t : Fin n → (-P).sects),
      ∑ i, (s i).val * (t i).val = 1 := by
  obtain ⟨n,s,t,hs,ht,h⟩ := (IsAffine.pt R).dual_line P
  exact ⟨n,fun i => ⟨_,hs i⟩, fun i => ⟨_,ht i⟩,h⟩

variable (a : LineAction P V W)

lemma sum_fwd_bwd {n : ℕ} (s : Fin n → P.sects) (t : Fin n → (-P).sects)
    (h : ∑ i, (s i).val * (t i).val = 1) (x : W) :
    ∑ i, a.fwd (s i) (a.bwd (t i) x) = x := by
  choose r hr using fun i => scalar (s i) (t i)
  simp_rw [fun i => a.fwd_bwd _ _ _ (hr i), ← Finset.sum_smul]
  have e : ∑ i, r i = 1 := by
    apply (pt_reg_bijective R).1
    refine Subtype.ext ?_
    change algebraMap R (pt R).Fn _ = algebraMap R _ _
    simp_rw [map_sum, ← hr, map_one, h]
  rw [e, one_smul]

lemma induction_fwd {p : W → Prop} (add : ∀ x y, p x → p y → p (x+y))
    (base : ∀ s x, p (a.fwd s x)) (x : W) : p x := by
  obtain ⟨_,s,t,e⟩ := dual P
  rw [← a.sum_fwd_bwd s t e x]
  exact Finset.sum_induction _ _ add (by simpa using base 0 0) (fun _ _ => base _ _)

variable {V' W' : Type 1} [AddCommGroup V'] [AddCommGroup W'] [Module R V'] [Module R W']
variable (b : LineAction P V' W')

lemma exists_lift (f : V →ₗ[R] V') :
    ∃ g : W →ₗ[R] W', ∀ s x, g (a.fwd s x) = b.fwd s (f x) := by
  obtain ⟨n,s,t,e⟩ := dual P
  refine ⟨∑ i, b.fwd (s i) ∘ₗ f ∘ₗ a.bwd (t i), fun u x => ?_⟩
  rw [LinearMap.sum_apply, ← b.sum_fwd_bwd s t e (b.fwd u _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨r,hr⟩ := scalar u (t i)
  rw [mul_comm] at hr
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    a.bwd_fwd _ _ _ hr, b.bwd_fwd _ _ _ hr, map_smul]

lemma exists_equiv (f : V ≃ₗ[R] V') :
    ∃ g : W ≃ₗ[R] W', ∀ s x, g (a.fwd s x) = b.fwd s (f x) := by
  obtain ⟨g,hg⟩ := a.exists_lift b f.toLinearMap
  obtain ⟨h,hh⟩ := b.exists_lift a f.symm.toLinearMap
  have left : ∀ x, h (g x) = x := by
    refine a.induction_fwd (fun x y hx hy => by rw [map_add, map_add, hx, hy]) ?_
    intro s x; simp [hg, hh]
  have right : ∀ x, g (h x) = x := by
    refine b.induction_fwd (fun x y hx hy => by rw [map_add, map_add, hx, hy]) ?_
    intro s x; simp [hg, hh]
  exact ⟨{ g with invFun := h, left_inv := left, right_inv := right },hg⟩

end LineAction

namespace FiberPt

def coeff (q : FiberPt Y R) (P : Line Y) : Line (pt R) :=
  (P.base q.φ).pull q.y

def coeffBase (q : FiberPt Y R) (P : Line Y) (f : R →+* S) (s : (q.coeff P).sects) :
    ((q.map f).coeff P).sects :=
  ⟨_, ((q.coeff P).extend_mem f s.property : _)⟩

end FiberPt

namespace LinFam

structure Action (P : Line Y) (M N : LinFam Y) where
  app : ∀ {R} [CommRing R] (q : FiberPt Y R), LineAction (q.coeff P) (M q) (N q)
  natural : ∀ {R S} [CommRing R] [CommRing S] (q : FiberPt Y R) (f : R →+* S) (s x),
    N.map q f ((app q).fwd s x) = (app (q.map f)).fwd (q.coeffBase P f s) (M.map q f x)

lemma Action.nonempty_iso {P : Line Y} {M N M' N' : LinFam Y}
    (a : Action P M N) (b : Action P M' N') (e : M.Iso M') : Nonempty (N.Iso N') := by
  choose g hg using fun {R} [CommRing R] (q : FiberPt Y R) =>
    (a.app q).exists_equiv (b.app q) (e.app q)
  refine ⟨⟨@g, fun q f => ?_⟩⟩
  refine (a.app q).induction_fwd ?_ ?_
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro s x
    rw [hg, a.natural, b.natural, hg, e.natural]

end LinFam

namespace Bundle

section

variable (V : Bundle (pt R) m) (P : Line (pt R))

def sectAction : LineAction P V.sects (V.twist P).sects where
  fwd s := {
    toFun x := ⟨s.val • x.val, smul_mem s.property x.property⟩
    map_add' _ _ := Subtype.ext (smul_add ..)
    map_smul' _ _ := Subtype.ext (smul_comm ..) }
  bwd t := {
    toFun x := ⟨t.val • x.val, by
      simpa only [twist_twist, add_neg_cancel, twist_zero] using smul_mem t.property x.property⟩
    map_add' _ _ := Subtype.ext (smul_add ..)
    map_smul' _ _ := Subtype.ext (smul_comm ..) }
  bwd_fwd s t r h x := Subtype.ext (show t.val • s.val • x.val = r • x.val from by
    rw [smul_smul, h, algebraMap_smul])
  fwd_bwd s t r h x := Subtype.ext (show s.val • t.val • x.val = r • x.val from by
    rw [smul_smul, h, algebraMap_smul])

end

def twistAction (V : Bundle Y m) (P : Line Y) :
    LinFam.Action P V.fam (V.twist P).fam where
  app q := (sectAction (q.vb V) (q.coeff P) : _)
  natural _ _ _ _ := rfl

end Bundle

namespace Line

section

variable {P : Line (pt A)} {L M : Line X}

def Hcoeff (e : P.pull X.toPt = M-L) (s : P.sects) (i : ℕ) :
    L.H i →ₗ[A] M.H i :=
  Hmap (show X.toPt.comap s.val ∈ (M-L).sects from
    e ▸ P.comap_mem _ s.property) i

lemma Hcoeff_comp {Q : Line (pt A)} (e : P.pull X.toPt = M-L)
    (e' : Q.pull X.toPt = L-M) (s t) (r) (h : t.val * s.val = algebraMap A _ r)
    {i : ℕ} (x : L.H i) :
    Hcoeff e' t i (Hcoeff e s i x) = r • x := by
  have h' : X.toPt.comap t.val * X.toPt.comap s.val = r • (1 : X.Fn) := by
    rw [← map_mul, h, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [Hcoeff, Hcoeff, ← Hmap_mul,
    Hmap_congr _ ((L-L).sects.smul_of_tower_mem r L.one_mem_sub) h', Hmap_smul L.one_mem_sub, Hmap_one]

def Haction (e : P.pull X.toPt = M-L) (i : ℕ) : LineAction P (L.H i) (M.H i) where
  fwd s := Hcoeff e s i
  bwd t := Hcoeff (by rw [pull_neg, e, neg_sub]) t i
  bwd_fwd s t r h x := Hcoeff_comp _ _ s t r h x
  fwd_bwd s t r h x := Hcoeff_comp _ _ t s r h x

lemma Hcoeff_base [X.Admissible] (f : A →+* R) (e : P.pull X.toPt = M-L)
    (e' : (P.base f).pull (toPt (X.base f)) = M.base f-L.base f) (s : P.sects)
    {i : ℕ} (x : L.H i) :
    M.Hbase f i (Hcoeff e s i x) =
      Hcoeff e' ⟨_,P.extend_mem f s.property⟩ i (L.Hbase f i x) := by
  rw [Hcoeff, Hbase_Hmap]; rfl

end

variable [T.Admissible]

omit [T.Admissible] in
lemma coeff_pull (q : FiberPt Y R) (P : Line Y) (L : Line (T.prod Y)) :
    (q.coeff P).pull (toPt (T.base q.φ)) =
      q.fiber (L+P.pull (snd _ _)) - q.fiber L := by
  unfold FiberPt.fiber
  rw [base_add, pull_add, add_sub_cancel_left]; rfl

def cohomAction (L : Line (T.prod Y)) (i : ℕ) (P : Line Y) :
    LinFam.Action P (L.cohomFam i) ((L+P.pull (snd _ _)).cohomFam i) where
  app q := Haction (coeff_pull q P L) i
  natural q f s x := (Hcoeff_base f (coeff_pull q P L) (coeff_pull (q.map f) P L) s x : _)

end Line

/-- The projection formula for twists. -/
lemma Bundle.realizesTwist [T.Admissible] {U : Bundle Y m} {L : Line (T.prod Y)} {i : ℕ}
    (e : U.fam.Iso (L.cohomFam i)) (P : Line Y) :
    Nonempty ((U.twist P).fam.Iso ((L+P.pull (snd _ _)).cohomFam i)) :=
  (U.twistAction P).nonempty_iso (L.cohomAction i P) e

end OAI.NumberTheory.BSD.RADCOM.AG
