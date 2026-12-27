module

public import Mathlib.Algebra.Module.Hom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Dual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Within

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Ordinary cubical cochains: graded dual, differential unsigned transpose.
Cup via Serre diagonal. -/

namespace Shape
variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

/-- Ordinary cubical cochains. -/
abbrev raw (S : Shape X) (M : Type) [AddCommGroup M] : DG := S.ch.dual M

theorem raw_GE (S : Shape X) (M : Type) [AddCommGroup M] :
    (S.raw M).GE 0 :=
  S.ch_LE.dualOver

theorem raw_ext {a b : S.raw M} (h : ∀ n (c : S.Cube n), a c.gen = b c.gen) : a = b := by
  ext x
  induction x using chain_ind <;> simp [*]

def rPull (hf : S.Map T f) (M : Type) [AddCommGroup M] : (T.raw M).Hom (S.raw M) :=
  (mapCh hf).dualMap M

@[simp] theorem rPull_apply (hf : S.Map T f) (a : T.raw M) (x) :
    rPull hf M a x = a (mapCh hf x) := rfl

def rCoeff (S : Shape X) (u : M →+ N) : (S.raw M).Hom (S.raw N) :=
  S.ch.dualCoeff u

@[simp] theorem rCoeff_apply (u : M →+ N) (a : S.raw M) (x) :
    S.rCoeff u a x = u (a x) := rfl

/-- Constant cochains. -/
def rCnst (S : Shape X) (M : Type) [AddCommGroup M] : M →+ S.raw M where
  toFun m := DG.dual.mk
    { toFun := fun x => aug x • m
      map_zero' := by simp
      map_add' := by simp [add_smul] }
    ⟨{0},fun i hi _ hx => by simp [aug_zero hx (by simpa using hi)]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem rCnst_apply (m : M) (x : S.ch) :
    S.rCnst M m x = aug x • m := rfl

namespace Cup

variable (p : M →+ N →+ L)

def pair (a : S.raw M) (b : S.raw N) : S.Bi L :=
  biHom (fun x y => p (a x) (b y)) (by simp) (by simp)

@[simp] theorem pair_apply (a : S.raw M) (b : S.raw N) (x y) :
    pair p a b x y = p (a x) (b y) := rfl

def product (a : S.raw M) (b : S.raw N) : S.ch →+ L :=
  Δ.flip (pair p a b)

theorem finite (a : S.raw M) (b : S.raw N) :
    S.ch.DegFinite (product p a b) := by
  obtain ⟨s,hs⟩ := DG.dualOver.degFinite a
  obtain ⟨t,ht⟩ := DG.dualOver.degFinite b
  refine ⟨s.biUnion (fun i => t.image (i+·)), fun k hk x hx => ?_⟩
  refine Δ_mem ⊥ hx (pair p a b) ?_
  intro i j y z hy hz e
  by_cases hi : i ∈ s
  · have hj : j ∉ t := fun hj =>
      hk (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨j,hj,e⟩⟩)
    simp [ht j hj z hz]
  · simp [hs i hi y hy]

def mul (a : S.raw M) (b : S.raw N) : S.raw L :=
  DG.dual.mk (product p a b) (finite p a b)

theorem mul_apply (a : S.raw M) (b : S.raw N) (x) :
    mul p a b x = Δ x (pair p a b) := rfl

theorem deg {i j} {a : S.raw M} {b : S.raw N}
    (ha : (S.raw M).Deg i a) (hb : (S.raw N).Deg j b) :
    (S.raw L).Deg (i+j) (mul p a b) := by
  rw [DG.dualOver.deg_iff]
  intro x
  induction x using DG.induction with
  | add => simp only [map_add, *]
  | deg k x hx =>
    by_cases e : -(i+j) = k
    · rw [e,hx.eq]
    rw [hx.eq_zero e,map_zero,mul_apply]
    symm
    refine Δ_mem ⊥ hx _ ?_
    intro i' j' y z hy hz h
    by_cases hi : i' = -i
    · simp [hb.dual_zero hz (by omega)]
    · simp [ha.dual_zero hy hi]

end Cup
open Cup

/-- Cup, with arbitrary biadditive coefficient pairing. -/
def rCupWith (S : Shape X) (p : M →+ N →+ L) :
    DG.Pair (S.raw M) (S.raw N) (S.raw L) := by
  refine .mk' (mul p) ?_ ?_ (fun _ _ _ _ => deg p) ?_
  all_goals
    intros
    ext
    simp only [DG.dualOver.d_apply, DG.dualOver.add_apply, mul_apply, Δ_d]
    rw [← map_add]
    apply congrArg
    ext
    simp [Bi.diff]

theorem rCupWith_apply (p : M →+ N →+ L) (a : S.raw M) (b : S.raw N) (x) :
    S.rCupWith p a b x = Δ x (pair p a b) := rfl

theorem rCupWith_point (p : M →+ N →+ L) (a : S.raw M) (b : S.raw N) (c : S.Cube 0) :
    rCupWith S p a b c.gen = p (a c.gen) (b c.gen) := by
  rw [rCupWith_apply, Δ_point, pair_apply]

/-! Functoriality, products, constants. -/

@[simp] theorem rPull_id (S : Shape X) (M : Type) [AddCommGroup M] :
    rPull .id M = (S.raw M).id := by ext; simp

theorem rPull_rPull (hf : S.Map T f) (hg : T.Map U g) (a : U.raw M) :
    rPull hf M (rPull hg M a) = rPull (hg.comp hf) M a := by
  ext
  simp [mapCh_mapCh]

theorem rPull_comp (hg : T.Map U g) (hf : S.Map T f) (M : Type) [AddCommGroup M] :
    rPull (hg.comp hf) M = (rPull hf M).comp (rPull hg M) :=
  DFunLike.ext _ _ fun _ => (rPull_rPull ..).symm

theorem rPull_congr {f' : X → Y} (hf : S.Map T f) (hf' : S.Map T f')
    (M : Type) [AddCommGroup M] (e : ∀ x, f x = f' x) :
    rPull hf M = rPull hf' M := by cases funext e; rfl

theorem rPull_linear (hf : S.Map T f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (rPull hf M).Linear R :=
  (mapCh hf).dualMap_linear

@[simp] theorem rCoeff_id (S : Shape X) (M : Type) [AddCommGroup M] :
    rCoeff S (.id M) = (S.raw M).id := rfl

theorem rCoeff_rCoeff (u : N →+ L) (v : M →+ N) (a : S.raw M) :
    rCoeff S u (rCoeff S v a) = rCoeff S (u.comp v) a := rfl

@[simp] theorem rCoeff_zero (S : Shape X) :
    rCoeff S (0 : M →+ N) = 0 := rfl

theorem rCoeff_add (S : Shape X) (u v : M →+ N) :
    rCoeff S (u+v) = rCoeff S u + rCoeff S v := rfl

theorem rCoeff_scale [Module R M] (r : R) (a : S.raw M) :
    rCoeff S (AddMonoidHom.smul r) a = r • a := rfl

theorem rCoeff_semilinear [Module R M] [Module R' N] (S : Shape X) (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (rCoeff S u).Semilinear σ :=
  S.ch.dualCoeff_semilinear u h

theorem rCoeff_linear (S : Shape X) (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (rCoeff S u).Linear R :=
  rCoeff_semilinear S u _ h

theorem rPull_rCoeff (hf : S.Map T f) (u : M →+ N) (a : T.raw M) :
    rPull hf N (rCoeff T u a) = rCoeff S u (rPull hf M a) := rfl

@[simp] theorem rPull_rCnst (hf : S.Map T f) (m : M) :
    rPull hf M (rCnst T M m) = rCnst S M m := by ext; simp

@[simp] theorem rCoeff_rCnst (S : Shape X) (u : M →+ N) (m : M) :
    rCoeff S u (rCnst S M m) = rCnst S N (u m) := by ext; simp

@[simp] theorem deg_rCnst (S : Shape X) (m : M) :
    (S.raw M).Deg 0 (rCnst S M m) := by
  rw [DG.dualOver.deg_iff]
  intro x
  induction x using DG.induction with
  | add => simp only [map_add, *]
  | deg i x hx =>
    by_cases hi : i = 0
    · subst i; rw [neg_zero,hx.eq]
    · simp [hx.eq_zero (Ne.symm hi), aug_zero hx hi]

@[simp] theorem cycle_rCnst (S : Shape X) (m : M) :
    (S.raw M).Cycle (rCnst S M m) := by rw [DG.dualOver.cycle_iff]; simp

theorem rPull_rCupWith (hf : S.Map T f) (p : M →+ N →+ L) (a : T.raw M) (b : T.raw N) :
    rPull hf L (rCupWith T p a b) = rCupWith S p (rPull hf M a) (rPull hf N b) := by
  ext
  exact Δ_mapCh ..

theorem rCupWith_rCnst_left (p : M →+ N →+ L) (m : M) (b : S.raw N) :
    rCupWith S p (rCnst S M m) b = rCoeff S (p m) b := by
  ext
  apply Δ_aug_left _ _ ((p m).comp b.val.toAddMonoidHom)
  simp
  intros; rfl

theorem rCupWith_rCnst_right (p : M →+ N →+ L) (a : S.raw M) (t : N) :
    rCupWith S p a (rCnst S N t) = rCoeff S (p.flip t) a := by
  ext
  apply Δ_aug_right _ _ ((p.flip t).comp a.val.toAddMonoidHom)
  simp
  intros; rfl

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem rCoeff_rCupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : S.raw M) (b : S.raw N) :
    rCoeff S w (rCupWith S p a b) =
      rCupWith S p' (rCoeff S u a) (rCoeff S v b) := by
  ext
  apply map_Δ
  exact fun _ _ => h ..

theorem rCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
    (a : S.raw M) (b : S.raw N) (c : S.raw L) :
    rCupWith S r (rCupWith S p a b) c = rCupWith S t a (rCupWith S s b c) := by
  ext x
  refine Δ_assoc x _ _
    (fun z => biHom (fun y y' => r (p (a y) (b y')) (c z)) (by simp) (by simp))
    (fun y => biHom (fun y' z => t (a y) (s (b y') (c z))) (by simp) (by simp))
    ?_ ?_ (fun _ _ _ => h ..)
  · intro y z
    exact map_Δ (r.flip (c z)) (pair p a b) _ (fun _ _ => rfl) _
  · intro y z
    exact map_Δ (t (a y)) (pair s b c) _ (fun _ _ => rfl) _

/-! Derived identities. -/

theorem rCnst_smul [Module R M] (S : Shape X) (r : R) (m : M) :
    rCnst S M (r • m) = r • rCnst S M m := by
  rw [← rCoeff_scale, rCoeff_rCnst]; rfl

theorem rCupWith_rCnst (S : Shape X) (p : M →+ N →+ L) (m : M) (t : N) :
    rCupWith S p (rCnst S M m) (rCnst S N t) = rCnst S L (p m t) := by
  rw [rCupWith_rCnst_left,rCoeff_rCnst]

theorem rCupWith_bilinear (S : Shape X) (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (rCupWith S p).Bilinear R := by
  constructor
  · intro r a b
    rw [← rCoeff_scale, ← rCoeff_scale _ (rCupWith _ _ _ _),
        rCoeff_rCupWith p p (.smul r) (.id N) _ (fun _ _ => (hl r ..).symm),
        rCoeff_id, DG.id_apply]
  · intro r a b
    rw [← rCoeff_scale, ← rCoeff_scale _ (rCupWith _ _ _ _),
        rCoeff_rCupWith p p (.id M) (.smul r) _ (fun _ _ => (hr r ..).symm),
        rCoeff_id, DG.id_apply]

theorem rPull_surjective (hf : S.Map T f) (M : Type) [AddCommGroup M]
    (hi : Function.Injective f) :
    Function.Surjective (rPull hf M) := by
  intro a
  refine ⟨DG.dualOver.pre M (retract hf).toIntLinearMap
    (DG.ofDeg_zero.mpr (retract_graded hf hi)) a, ?_⟩
  ext x
  exact congrArg a (retract_mapCh hf hi x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
