module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ink
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Universal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep

/-!
# Universal cycle: algebraic criterion
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site NumberTheory.Langlands.AG Space

namespace PointCycle

variable {X Y U : Spc} (f : X ⟶ Y) (u : U ⟶ Y)

/-- Induced map of fibers by a probe. -/
def subfiber (q : etale.Pt U) :
    pb f (q.x ≫ u) ⟶ pb f u :=
  pb.lift (pb.fst _ _) (pb.snd _ _ ≫ q.x)
    (by rw [pb.condition,Category.assoc])

/-- Section criterion for the image sheaf, using BC twice. -/
lemma mem {A : Sh etale X} (h : A.BC f)
    (k : (A.pull (pb.fst f u)).BC (pb.snd f u))
    (i)
    (s : ∀ q : etale.Pt U, (A.image f i).pt (q.map u))
    (x : (A.pull (pb.fst f u)).H i)
    (hs : ∀ q, A.fiber f (q.map u) i (s q) =
      (A.pull (pb.fst f u)).pullH (subfiber f u q) i x) :
    (A.image f i).Mem u s := by
  let B := A.pull (pb.fst f u)
  let g := pb.snd f u
  let b := A.base _ _ _ _ (pb.condition f u) i
  have e (q) : b.pt q (s q) = (B.edge g i x).val q := by
    apply (k q i).1
    change B.fiber g q i _ = _
    rw [B.fiber_edge g q i x]
    refine (A.fiber_base _ _ _ _ (pb.condition f u) q _ _).trans ?_
    erw [Sh.fiberTo, AddMonoidHom.comp_apply,hs]
    let m := pb.lift _ _ (Coeff.baseSquare _ _ _ _ (pb.condition f u) q.x)
    have hm : m ≫ subfiber f u q = pb.fst g q.x :=
      pb.hom_ext rfl (pb.condition g q.x).symm
    refine (B.pullH_pullH (subfiber f u q) m i x).trans ?_
    exact DFunLike.congr_fun ((A.resolved.H i).res_congr (u := pb.fst f u)
      hm (e := rfl) (d := rfl)) x
  change ((A.image f i).pull u).Global s
  have ib : b.Bijective := A.base_of_bc _ _ _ _ (pb.isPullback ..) h k i
  apply ib.injective.mem
  exact Eq.mpr (congrArg (fun t => (B.image g i).Global t) (funext e)) (B.edge g i x).2

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev mark {U : Spc} (t : U ⟶ X) : U ⟶ pb f (t ≫ f) :=
  pb.lift t (𝟙 U) rfl

/-- Data for constructing the universal point-cycle map, at all test schemes. -/
structure Canon (ℓ : ℕ) [Fact ℓ.Prime] (f : X ⟶ Y) where
  bc {F : Sh etale X} {n : ℕ} (k : F.Killed (ℓ^n)) : F.BC f
  local_bc {U : Spc} [IsScheme U] (u : U ⟶ Y) {F : Sh etale X} {n : ℕ}
    (k : F.Killed (ℓ^n)) : (F.pull (pb.fst f u)).BC (pb.snd f u)
  a {U : Spc} [IsScheme U] (t : U ⟶ X) (n : ℕ) : Ink (mark f t) (ℓ^(n+1))
  step {U : Spc} [IsScheme U] (t : U ⟶ X) (n : ℕ) :
    (Mu.down _ (pow_dvd_pow ℓ (Nat.le_succ _))).R.cycles 2 (a t (n+1)).z = (a t n).z
  stable {U : Spc} [IsScheme U] (t : U ⟶ X) (q : etale.Pt U) (n : ℕ) :
    ((Mu _ _).pullR (subfiber f (t ≫ f) q)).cycles 2 (a t n).z =
      (a (q.map t).x n).z
  onto {F : Sh etale X} {U : Spc} {u : U ⟶ X} (hu : OpenImm u)
    (q : etale.Pt U) (hl : (F.pull u).FinLisse) (n : ℕ) (k : F.Killed (ℓ^(n+1))) :
    (a (q.map u).x n).Full (F.pull (pb.fst _ _))

namespace Canon

variable {f} (h : InvertibleOn X ℓ) (d : Canon ℓ f)
variable (n : ℕ) {F : Sh etale X} (k : F.Killed (ℓ^(n+1)))

abbrev paint (h : InvertibleOn X ℓ) (d : Canon ℓ f) (n : ℕ)
    {U : Spc} [IsScheme U] (t : U ⟶ X) (F : Sh etale X) :
    ((NegTwist (h.pow (n+1)) F).pull t).gammaObj →+
      (F.pull (pb.fst f (t ≫ f))).H 2 :=
  (d.a t n).cls (F.pull (pb.fst _ _))

lemma specialize {U : Spc} [IsScheme U] (t : U ⟶ X) (q : etale.Pt U) (x) :
    (F.pull (pb.fst f (t ≫ f))).pullH (subfiber f (t ≫ f) q) 2
      (paint h d n t F x) =
      paint h d n (q.map t).x F (((NegTwist (h.pow _) F).pull t).gammaPull q.x x) :=
  (d.a t n).cls_pull (d.a (q.map t).x n)
    (u := subfiber f (t ≫ f) q) (v := q.x) rfl (d.stable t q n)
    (F.pull (pb.fst _ _)) x

def onPt (h : InvertibleOn X ℓ) (d : Canon ℓ f) (n : ℕ) {F : Sh etale X}
    (k : F.Killed (ℓ^(n+1))) (p : etale.Pt X) :
    (NegTwist (h.pow (n+1)) F).pt p →+ (F.image f 2).pt (p.map f) :=
  (AddEquiv.ofBijective _ (d.bc k _ _)).symm.toAddMonoidHom.comp
    ((paint h d n p.x F).comp ((NegTwist (h.pow _) F).evalEquiv p).symm.toAddMonoidHom)

lemma fiber_on (p : etale.Pt X) (s) :
    F.fiber f (p.map f) 2 (onPt h d n k p ((NegTwist (h.pow _) F).evalEquiv p s)) =
      paint h d n p.x F s :=
  ((AddEquiv.ofBijective _ (d.bc k _ _)).apply_symm_apply _).trans
    (congrArg (paint h d n p.x F) (AddEquiv.symm_apply_apply ..))

variable [Concrete] [IsScheme X]

def action (h : InvertibleOn X ℓ) (d : Canon ℓ f) (n : ℕ) {F : Sh etale X}
    (k : F.Killed (ℓ^(n+1))) :
    (NegTwist (h.pow (n+1)) F).Hom ((F.image f 2).pull f) := by
  refine Sh.mkHom (onPt h d n k) ?_
  intro V t ht s hs
  have := (Concrete.et ht).representable.scheme
  refine mem f (t ≫ f) (d.bc k) (d.local_bc _ k) _ (fun q => onPt h d n k (q.map t) (s q))
    (paint h d n t F ⟨s,hs⟩) ?_
  intro q
  exact (fiber_on h d n k (q.map t)
    (((NegTwist (h.pow _) F).pull t).gammaPull q.x ⟨s,hs⟩)).trans (specialize h d n t q ⟨s,hs⟩).symm

def make (h : InvertibleOn X ℓ) (d : Canon ℓ f) : PointCycle f h where
  act := action h d
  natural n {F G} k l a := by
    refine Sh.Hom.ext (funext fun p => AddMonoidHom.ext fun y => ?_)
    obtain ⟨s,rfl⟩ := ((NegTwist (h.pow (n+1)) F).evalEquiv p).surjective y
    apply (d.bc l (p.map f) 2).1
    refine (fiber_on h d n l p
      (((NegTwist.map (h.pow (n+1)) a).pull p.x).gamma s)).trans ?_
    refine ((d.a p.x n).cls_map (a.pull (pb.fst f (p.map f).x)) s).trans ?_
    exact (congrArg ((a.pull (pb.fst f (p.map f).x)).H 2) (fiber_on h d n k p s).symm).trans
      (a.fiber f (p.map f) 2 _).symm
  step n {F} k := by
    refine Sh.Hom.ext (funext fun p => AddMonoidHom.ext fun y => ?_)
    obtain ⟨s,rfl⟩ := ((NegTwist (h.pow (n+1)) F).evalEquiv p).surjective y
    apply (d.bc k (p.map f) 2).1
    let e := pow_dvd_pow ℓ (Nat.le_succ (n+1))
    exact (fiber_on h d (n+1) (k.dvd e) p
      (((NegTwist.pre (h.pow _) (h.pow _) F e).pull p.x).gamma s)).trans <|
        ((d.a p.x (n+1)).cls_pre _ e (d.step p.x n) (F.pull (pb.fst f (p.map f).x)) s).trans
          (fiber_on h d n k p s).symm
  onto n {F} k {U} {u} hu hl q y := by
    let p := q.map u
    obtain ⟨x,hx⟩ := d.onto hu q hl n k (F.fiber f (p.map f) 2 y)
    exact ⟨(NegTwist (h.pow (n+1)) F).evalEquiv p x,
      (d.bc k (p.map f) 2).1 ((fiber_on h d n k p x).trans hx)⟩

end Canon
end PointCycle
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
