module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparison

/-!
# Descent of external multiplication

We pose a compatibility equation (`Comp`) for the tight product,
testing in old caps. This equation is cap-independent by
naturality and the box assumption gives existence with isomorphism.
Thereafter it determines the product for all outputs (`mul_inc`), so
that coherence is inherited by comparison in caps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}

variable {h : G ≤ H} {W : Scalar G L M} {X : ScalarCore H L M}

structure MulJob (W : Scalar G L M) (h : G ≤ H) (X : ScalarCore H L M) where
  bounds : G.HasBounds
  plan : W.Plan h
  boxes : W.Boxes plan
  e : (X.restrict h).Eqv W.toScalarCore
  realizes : plan.Realizes e

namespace MulJob
variable (J : MulJob W h X)
variable {D E F U V : Twist A P S} {s t z : Set A}

include J in
lemma cap (d : H.On s D) : ∃ U, G.On s U ∧ D ≤ U :=
  Layout.Cofinal.on J.plan.cofinal d

include J in
lemma out (d : H.On s D) (u : G.On s U) :
    ∃ Z, G.On s Z ∧ D ≤ Z ∧ U ≤ Z := by
  obtain ⟨_,v,j⟩ := J.cap d
  obtain ⟨_,w,k,l⟩ := Layout.HasBounds.on J.bounds v u
  exact ⟨_,w,j.trans k,l⟩

lemma range (d : H.On s D) (u : G.On s U) (i : D ≤ U)
    (p : W.here u ⟶ W.here u) (hp : J.plan.Valid d.good u.good i p.raw) :
    SameRange (J.e.hereInc d u i) p :=
  SameRange.of_map_idem (RawOver.forget _) (Proj.Hom.raw_ext (J.plan.idem hp)) (J.realizes hp)

section
variable (x : Forked s t z) (d : H.On s D) (c : H.On t E)

def Comp (f : (M.kron x).obj (X.here d) (X.here c) ⟶ X.here (d.boxplus c x))
    (u : G.On s U) (v : G.On t V) (i : D ≤ U) (j : E ≤ V) : Prop :=
  f ≫ J.e.hereInc (d.boxplus c x) (u.boxplus v x) (Twist.boxplus_le_boxplus r i j) =
    (M.kron x).map (J.e.hereInc d u i) (J.e.hereInc c v j) ≫ W.hereMul x u v _ le_rfl

lemma comp_up {U' V'} (f)
    (u : G.On s U) (v : G.On t V) (i : D ≤ U) (j : E ≤ V)
    (u' : G.On s U') (v' : G.On t V') (i' : U ≤ U') (j' : V ≤ V') :
    J.Comp x d c f u v i j ↔ J.Comp x d c f u' v' (i.trans i') (j.trans j') := by
  have k := Twist.boxplus_le_boxplus r i' j'
  unfold Comp
  rw [← cancel_mono (W.hereMap (u.boxplus v x) (u'.boxplus v' x) k), Category.assoc,
    J.e.hereInc_out, Category.assoc,
    ← W.laws.mul_nat x u v _ u' v' _ le_rfl le_rfl i' j' k,
    ← Category.assoc _ _ (W.hereMul ..), ← Kronecker.map_comp,
    J.e.hereInc_out, J.e.hereInc_out]

lemma solve :
    ∃ f, IsIso f ∧ ∀ {U V} (u : G.On s U) (v : G.On t V) (i : D ≤ U) (j : E ≤ V),
      J.Comp x d c f u v i j := by
  obtain ⟨_,u,i,p,hp⟩ := J.plan.exists_valid_on d
  obtain ⟨_,v,j,q,hq⟩ := J.plan.exists_valid_on c
  have hh := ((J.range d u i p hp).kron (M.kron x) (J.range c v j q hq)).comp
    (W.hereMul x u v (u.boxplus v x) le_rfl)
  rw [← W.hereMul_boxEnd] at hh
  have hg := J.boxes x d c u v i j p q hp hq
  have k := hh.trans ((SameRange.pre_iso ..).trans
    (J.range (d.boxplus c x) (u.boxplus v x) _ (W.boxEnd x u v p q) hg).symm)
  obtain ⟨f,hf⟩ := k.1
  have : IsSplitMono ((M.kron x).map (J.e.hereInc d u i) (J.e.hereInc c v j)) := split_kron _
  refine ⟨f,k.isIso hf,?_⟩
  intro _ _ u' v' i' j'
  obtain ⟨_,l,m,m'⟩ := Layout.HasBounds.on J.bounds u u'
  obtain ⟨_,r,n,n'⟩ := Layout.HasBounds.on J.bounds v v'
  rw [J.comp_up x d c f u' v' i' j' l r m' n',
    ← J.comp_up x d c f u v i j l r m n]
  exact hf

def tight : (M.kron x).obj (X.here d) (X.here c) ⟶ X.here (d.boxplus c x) :=
  (J.solve x d c).choose

instance : IsIso (J.tight x d c) :=
  (J.solve x d c).choose_spec.1

lemma tight_comp (u : G.On s U) (v : G.On t V) (i : D ≤ U) (j : E ≤ V) :
    J.tight x d c ≫ J.e.hereInc (d.boxplus c x) (u.boxplus v x) (Twist.boxplus_le_boxplus r i j) =
      (M.kron x).map (J.e.hereInc d u i) (J.e.hereInc c v j) ≫ W.hereMul x u v _ le_rfl :=
  (J.solve x d c).choose_spec.2 u v i j

lemma tight_enlarge {s' t' z'} (x' : Forked s' t' z') (l : s ⊆ s') (m : t ⊆ t') :
    (J.tight x d c).raw = (J.tight x' (d.enlarge l) (c.enlarge m)).raw := by
  obtain ⟨_,u,i⟩ := J.cap d
  obtain ⟨_,v,j⟩ := J.cap c
  have hi := congrArg Proj.Hom.raw (J.tight_comp x d c u v i j)
  have hj := congrArg Proj.Hom.raw
    (J.tight_comp x' (d.enlarge l) (c.enlarge m) (u.enlarge l) (v.enlarge m) i j)
  simp only [Proj.Hom.raw_comp, J.e.raw_hereInc, W.raw_hereMul] at hi hj
  exact (cancel_mono (J.e.rawInc (d.boxplus c x).good (u.boxplus v x).good
    (Twist.boxplus_le_boxplus r i j))).mp (hi.trans hj.symm)

end

@[instance_reducible]
def rawMul (d : H.Good D) (c : H.Good E) (disj : Disjoint (D.live r) (E.live r))
    (f : H.Good F) (a : D.boxplus r E ≤ F) :
    X.source d c disj ⟶ X.raw f :=
  (J.tight (.union disj) (H.on_self d) (H.on_self c)).raw ≫
    X.rawMap (H.good_boxplus d c disj) f a

lemma rawMul_eq (x : Forked s t z) (d : H.On s D) (c : H.On t E)
    (f : H.On z F) (a : D.boxplus r E ≤ F) :
    J.rawMul d.good c.good (d.disjoint c x) f.good a =
      (J.tight x d c ≫ X.hereMap _ f a).raw := by
  rw [rawMul, Proj.Hom.raw_comp, X.raw_hereMap,
    J.tight_enlarge (.union (d.disjoint c x)) (H.on_self d.good) (H.on_self c.good) x d.span c.span]

lemma rawMul_iso (d : H.Good D) (c : H.Good E) (disj : Disjoint (D.live r) (E.live r))
    (f : H.Good F) (a : D.boxplus r E ≤ F) (t : D.boxplus r E = F) :
    IsIso (J.rawMul d c disj f a) := by
  subst F
  let m := J.tight (.union disj) (H.on_self d) (H.on_self c)
  rw [rawMul, X.rawMap_id]
  change IsIso ((RawOver.forget _).map m ≫ 𝟙 _)
  infer_instance

@[instance_reducible]
def rawUnit (d : H.Good D) (a : Twist.base r ≤ D) : standard R 1 ⟶ X.raw d :=
  W.rawUnit G.base le_rfl ≫ J.e.symm.rawApp G.base ≫ X.rawMap H.base d a

lemma rawUnit_iso (d : H.Good D) (a : Twist.base r ≤ D) (t : Twist.base r = D) :
    IsIso (J.rawUnit d a) := by
  subst D
  rw [rawUnit, X.rawMap_id]
  infer_instance

@[instance_reducible]
def ops : ScalarOps H L M where
  toScalarCore := X
  rawMul d c i _ := J.rawMul d c i
  rawUnit := J.rawUnit
  rawMul_over x _ _ _ d c f a := by
    rw [J.rawMul_eq x d c f a]
    exact Proj.Hom.raw_over _
  rawUnit_over d a :=
    (W.hereUnit (G.on_base _) le_rfl ≫ J.e.symm.hereApp _ ≫
      X.hereMap (H.on_base _) d a).raw_over

@[reassoc]
lemma mul_inc (x : Forked s t z) (d : H.On s D) (c : H.On t E)
    (f : H.On z F) (a : D.boxplus r E ≤ F)
    {Z} (u : G.On s U) (v : G.On t V) (w : G.On z Z) (b : U.boxplus r V ≤ Z)
    (i : D ≤ U) (j : E ≤ V) (k : F ≤ Z) :
    J.ops.hereMul x d c f a ≫ J.e.hereInc f w k =
      (M.kron x).map (J.e.hereInc d u i) (J.e.hereInc c v j) ≫ W.hereMul x u v w b := by
  have l : J.ops.hereMul x d c f a = J.tight x d c ≫ X.hereMap _ f a :=
    Proj.Hom.raw_ext (J.rawMul_eq x d c f a)
  rw [l, Category.assoc, J.e.hereInc_in,
    ← J.e.hereInc_out _ (u.boxplus v x) w (Twist.boxplus_le_boxplus r i j) b,
    ← Category.assoc, J.tight_comp x d c u v i j, Category.assoc, W.hereMul_map]

@[reassoc]
lemma unit_inc (d : H.On s D) (a : Twist.base r ≤ D)
    (u : G.On s U) (i : D ≤ U) :
    J.ops.hereUnit d a ≫ J.e.hereInc d u i = W.hereUnit u (a.trans i) := by
  have l : J.ops.hereUnit d a = W.hereUnit (G.on_base _) le_rfl ≫
      J.e.symm.hereApp _ ≫ X.hereMap (H.on_base _) d a := Proj.Hom.raw_ext rfl
  rw [l, Category.assoc, Category.assoc, J.e.hereInc_in,
    ← J.e.hereInc_out _ (G.on_base _) u le_rfl (a.trans i), J.e.hereInc_self,
    J.e.hereApp_symm_self_assoc]
  exact W.laws.unit_nat ..

section

variable (x : Forked s t z) (d : H.On s D) (c : H.On t E) (f : H.On z F)
variable (a : D.boxplus r E ≤ F)

lemma mul_nat {D' E' F'} (d' : H.On s D') (c' : H.On t E') (f' : H.On z F')
    (a' : D'.boxplus r E' ≤ F')
    (l : D ≤ D') (m : E ≤ E') (n : F ≤ F') :
    (M.kron x).map (X.hereMap d d' l) (X.hereMap c c' m) ≫ J.ops.hereMul x d' c' f' a' =
      J.ops.hereMul x d c f a ≫ X.hereMap f f' n := by
  obtain ⟨_,u,i⟩ := J.cap d'
  obtain ⟨_,v,j⟩ := J.cap c'
  obtain ⟨_,w,k,b⟩ := J.out f' (u.boxplus v x)
  rw [← cancel_mono (J.e.hereInc f' w k), Category.assoc, Category.assoc,
    J.e.hereInc_in, J.mul_inc x _ _ _ _ u v w b i j,
    J.mul_inc x _ _ _ _ u v w b (l.trans i) (m.trans j),
    ← Category.assoc, ← Kronecker.map_comp, J.e.hereInc_in, J.e.hereInc_in]

lemma unit_nat {D'} (d' : H.On s D') (p : Twist.base r ≤ D) (l : D ≤ D') :
    J.ops.hereUnit d p ≫ X.hereMap d d' l = J.ops.hereUnit d' (p.trans l) := by
  obtain ⟨_,u,i⟩ := J.cap d'
  rw [← cancel_mono (J.e.hereInc d' u i), Category.assoc, J.e.hereInc_in, J.unit_inc, J.unit_inc]

lemma comm (a' : E.boxplus r D ≤ F) :
    ((M.kron x).braid (M.kron x.symm) _ _).hom ≫ J.ops.hereMul x.symm c d f a' =
      J.ops.hereMul x d c f a := by
  obtain ⟨U,u,i⟩ := J.cap d
  obtain ⟨V,v,j⟩ := J.cap c
  obtain ⟨Z,w,k,b⟩ := J.out f (u.boxplus v x)
  have b' : V.boxplus r U ≤ Z := by rw [Twist.boxplus_comm]; exact b
  rw [← cancel_mono (J.e.hereInc f w k), Category.assoc,
    J.mul_inc x _ _ _ _ u v w b i j, J.mul_inc x.symm _ _ _ _ v u w b' j i,
    ← W.laws.comm x u v w b b']
  rw [Kronecker.braid_natural_assoc]
  rfl

lemma enlarge_inc (u : G.On s U) (i : D ≤ U) (l : s ⊆ z) :
    (M.enlarge l).functor.map (J.e.hereInc d u i) =
      J.e.hereInc (d.enlarge l) (u.enlarge l) i := rfl

lemma left (p : Twist.base r ≤ D) (q : E ≤ F) :
    (M.kron x).map (J.ops.hereUnit d p) (𝟙 _) ≫ J.ops.hereMul x d c f a =
      ((M.kron x).lunit (M.enlarge x.right) _).hom ≫ X.hereMap (c.enlarge x.right) f q := by
  obtain ⟨U,u,i⟩ := J.cap d
  obtain ⟨V,v,j⟩ := J.cap c
  obtain ⟨Z,w,k,b⟩ := J.out f (u.boxplus v x)
  have l : V ≤ Z := by
    simpa using (Twist.boxplus_le_boxplus r (p.trans i) (le_refl V)).trans b
  rw [← cancel_mono (J.e.hereInc f w k), Category.assoc, Category.assoc]
  erw [J.e.hereInc_in]
  rw [J.mul_inc x _ _ _ _ u v w b i j, ← Category.assoc, ← Kronecker.map_comp,
    J.unit_inc, Category.id_comp,
    ← Category.id_comp (W.hereUnit ..), ← Category.comp_id (J.e.hereInc c v j),
    Kronecker.map_comp, Category.assoc, W.laws.left x _ _ _ _ _ l,
    Kronecker.lunit_natural_assoc, J.enlarge_inc c v j x.right]
  erw [J.e.hereInc_out]

lemma right (p : Twist.base r ≤ E) (q : D ≤ F) :
    (M.kron x).map (𝟙 _) (J.ops.hereUnit c p) ≫ J.ops.hereMul x d c f a =
      ((M.kron x).runit (M.enlarge x.left) _).hom ≫ X.hereMap (d.enlarge x.left) f q := by
  obtain ⟨U,u,i⟩ := J.cap d
  obtain ⟨V,v,j⟩ := J.cap c
  obtain ⟨Z,w,k,b⟩ := J.out f (u.boxplus v x)
  have l : U ≤ Z := by
    simpa using (Twist.boxplus_le_boxplus r (le_refl U) (p.trans j)).trans b
  rw [← cancel_mono (J.e.hereInc f w k), Category.assoc, Category.assoc]
  erw [J.e.hereInc_in]
  rw [J.mul_inc x _ _ _ _ u v w b i j, ← Category.assoc, ← Kronecker.map_comp,
    J.unit_inc, Category.id_comp,
    ← Category.id_comp (W.hereUnit ..), ← Category.comp_id (J.e.hereInc d u i),
    Kronecker.map_comp, Category.assoc, W.laws.right x _ _ _ _ _ l,
    Kronecker.runit_natural_assoc, J.enlarge_inc d u i x.left]
  erw [J.e.hereInc_out]

end

private lemma swap {C : Type*} [Category* C] {a b : C} (r : a ⟶ b) :
    𝟙 _ ≫ r = r ≫ 𝟙 _ := by rw [Category.id_comp, Category.comp_id]

lemma assoc {s t u st tu z} (x : Forked s t st) (y : Forked st u z)
    (x' : Forked t u tu) (y' : Forked s tu z)
    {D E F B C Z} (d : H.On s D) (e : H.On t E) (f : H.On u F)
    (b : H.On st B) (c : H.On tu C) (g : H.On z Z)
    (h : D.boxplus r E ≤ B) (k : B.boxplus r F ≤ Z)
    (h' : E.boxplus r F ≤ C) (k' : D.boxplus r C ≤ Z) :
    (M.kron y).map (J.ops.hereMul x d e b h) (𝟙 _) ≫ J.ops.hereMul y b f g k =
      ((M.kron x).assoc (M.kron y) (M.kron x') (M.kron y') _ _ _).hom ≫
        (M.kron y').map (𝟙 _) (J.ops.hereMul x' e f c h') ≫ J.ops.hereMul y' d c g k' := by
  obtain ⟨_,d',i⟩ := J.cap d
  obtain ⟨_,e',j⟩ := J.cap e
  obtain ⟨_,f',l⟩ := J.cap f
  obtain ⟨_,b',m,p⟩ := J.out b (d'.boxplus e' x)
  obtain ⟨_,c',n,q⟩ := J.out c (e'.boxplus f' x')
  obtain ⟨_,mid,s,t⟩ := Layout.HasBounds.on J.bounds (b'.boxplus f' y) (d'.boxplus c' y')
  obtain ⟨_,g',o,r⟩ := J.out g mid
  rw [← cancel_mono (J.e.hereInc g g' o), Category.assoc, Category.assoc, Category.assoc,
    J.mul_inc y _ _ _ _ b' f' g' (s.trans r) m l, J.mul_inc y' _ _ _ _ d' c' g' (t.trans r) i n,
    ← Category.assoc, ← Kronecker.map_comp,
    ← Category.assoc _ _ (W.hereMul y' ..), ← Kronecker.map_comp,
    J.mul_inc x _ _ _ _ d' e' b' p i j, J.mul_inc x' _ _ _ _ e' f' c' q j l]
  rw [swap, swap, Kronecker.map_comp, Kronecker.map_comp, Category.assoc,
    Category.assoc, W.laws.assoc x y x' y' d' e' f' b' c' g' p _ q (t.trans r),
    Kronecker.assoc_natural_assoc]
  rfl

lemma laws : J.ops.Laws where
  mul_nat x _ _ _ _ _ _ d e f d' e' f' a := J.mul_nat x d e f a d' e' f'
  unit_nat d := J.unit_nat d
  comm x _ _ _ d := J.comm x d
  left x _ _ _ d := J.left x d
  right x _ _ _ d := J.right x d
  assoc := J.assoc

lemma lift_mul {ι : Type} {b : Budget ι} {s t z : ι → Set A}
    (x : ∀ i, Forked (s i) (t i) (z i)) {D E F}
    (d : H.Fits b s D) (e : H.Fits b t E) (f : H.Fits b z F)
    (a : ∀ i, (D i).boxplus r (E i) ≤ F i) :
    VP.LiftWith ((M.tensor x).obj (X.obj d) (X.obj e)) (X.obj f)
      (fun i => J.rawMul (d.good i) (e.good i) ((d.on i).disjoint (e.on i) (x i)) (f.good i) (a i))
      IsSplitMono := by
  obtain ⟨_,u,i⟩ := J.plan.cofinal d
  obtain ⟨_,v,j⟩ := J.plan.cofinal e
  obtain ⟨_,f',k⟩ := J.plan.cofinal f
  obtain ⟨_,w,l,m⟩ := J.bounds f' (u.fork v x)
  apply VP.lifts_split_of_comp (J.e.inc f w (k.trans l))
    ((M.tensor x).map (J.e.inc d u i) (J.e.inc e v j) ≫ W.mul x u v w m)
  · have := split_biadd (M.tensor x) (J.e.inc d u i) (J.e.inc e v j)
    infer_instance
  · intro n
    rw [← VP.raw_evalOver_map, ← VP.raw_evalOver_map, Functor.map_comp,
      VP.evalOver_tensor_map, W.evalOver_mul, J.e.evalOver_inc, J.e.evalOver_inc, J.e.evalOver_inc]
    exact congrArg Proj.Hom.raw (J.mul_inc (x n) (d.on n) (e.on n) (f.on n) (a n)
      (u.on n) (v.on n) (w.on n) (m n) (i n) (j n) ((k.trans l) n))

lemma lift_unit {ι : Type} {b : Budget ι} {s D} (d : H.Fits b s D)
    (a : ∀ i, Twist.base r ≤ D i) :
    VP.LiftWith (M.vpOne L b s) (X.obj d)
      (fun i => J.rawUnit (d.good i) (a i)) IsSplitMono :=
  VP.Hom.liftWith (W.unit (G.base_fits b s) (fun _ => le_rfl) ≫ J.e.symm.app _ ≫
    X.map (H.base_fits b s) d a) inferInstance

@[instance_reducible]
def scalar : Scalar H L M where
  toScalarOps := J.ops
  laws := J.laws
  lift_mul x _ _ _ d e f a := (J.lift_mul x d e f a).iso_if
    (fun p i => J.rawMul_iso _ _ _ _ _ (p i))
  lift_unit d a := (J.lift_unit d a).iso_if (fun p i => J.rawUnit_iso _ _ (p i))

@[instance_reducible]
def eqv : (J.scalar.restrict h).Eqv W where
  toEqv := J.e
  app_unit d a := by
    have t := J.unit_inc (d.inc h) a d le_rfl
    rw [J.e.hereInc_self] at t
    exact t
  app_mul x _ _ _ d e f a := by
    have t := J.mul_inc x (d.inc h) (e.inc h) (f.inc h) a d e f a le_rfl le_rfl le_rfl
    rw [J.e.hereInc_self, J.e.hereInc_self, J.e.hereInc_self] at t
    exact t

end MulJob
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
