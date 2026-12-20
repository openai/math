module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Noetherian
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Resolution
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open Scaling

variable {p : ℕ} {k : Kit} {s t u v : Face k.ι}

open Cx Function Filter

variable (p) in
abbrev W (s : Face k.ι) := DaggerRing p (k.R s)

open DaggerRing (unit)

/-- Just the scalar extension on each face. -/
structure RawModel (p : ℕ) (X : k.Mod) where
  M (s : Face k.ι) : Type
  [add (s : _) : AddCommGroup (M s)]
  [module_ (s : _) : Module (W p s) (M s)]
  vert (s : _) : X.M s →+ M s
  bc (s : _) : IsBC (unit p (k.R s)) (vert s)

attribute [instance] RawModel.add RawModel.module_

/-- A model of scalar extended diagram. -/
structure Enhanced (p : ℕ) (X : k.Mod) extends RawModel p X where
  res {s t : _} (a : s ≤ t) : M s →ₛₗ[DaggerRing.map p (k.r a)] M t
  res_vert {s t : _} (a : s ≤ t) (x) : res a (vert s x) = vert t (X.res a x)

variable {X Y Z : k.Mod}

namespace RawModel

variable (M : RawModel p X) (N : RawModel p Y)
  {σ : k.R s →+* k.R t} (τ : W p s →+* W p t)
  (e : ∀ x, τ (unit p _ x) = unit p _ (σ x)) (f : X.M s →ₛₗ[σ] Y.M t)

include e in
def lift : M.M s →ₛₗ[τ] N.M t :=
  (M.bc s).liftₛₗ τ
    { toFun := fun x => N.vert t (f x)
      map_add' := by intros; rw [map_add,map_add]
      map_smul' := by
        intros
        rw [LinearMap.map_smulₛₗ,(N.bc t).map_smul, RingHom.comp_apply,e] }

lemma lift_vert (x) : M.lift N τ e f (M.vert s x) = N.vert t (f x) :=
  (M.bc s).liftₛₗ_apply ..

def toEnhanced : Enhanced p X where
  toRawModel := M
  res a := M.lift M _ (DaggerRing.map_unit p _) (X.res a)
  res_vert _ _ := M.lift_vert ..

end RawModel

open scoped TensorProduct in
def standard (p : ℕ) (X : k.Mod) : Enhanced p X :=
  RawModel.toEnhanced {
    M s := W p s ⊗[k.R s] X.M s
    vert _ := (TensorProduct.mk _ _ _ 1).toAddMonoidHom
    bc _ := IsBC.tensor ..
  }

def twist (p : ℕ) (n : ℕ) : Enhanced p (k.twist n) :=
  RawModel.toEnhanced {
    M := W p
    vert s := (unit p (k.R s)).toAddMonoidHom
    bc _ := IsBC.ringHom _
  }

namespace Enhanced

variable (M : Enhanced p X) (N : Enhanced p Y) (P : Enhanced p Z)

def map (f : X.Hom Y none) (s : Face k.ι) : M.M s →ₗ[W p s] N.M s :=
  M.lift N.toRawModel _ (fun _ => rfl) (f.map s)

lemma map_vert (f : X.Hom Y none) (s : Face k.ι) (x) :
    M.map N f s (M.vert s x) = N.vert s (f.map s x) :=
  M.lift_vert ..

lemma res_id (s : Face k.ι) (x) : M.res (le_refl s) x = x := by
  induction x using (M.bc s).induction with
  | add _ _ a b => rw [map_add,a,b]
  | smul =>
    rw [LinearMap.map_smulₛₗ,res_vert,X.id,k.r_id,DaggerRing.map_id]
    rfl

lemma res_comp (a : s ≤ t) (b : t ≤ u) (x) :
    M.res b (M.res a x) = M.res (a.trans b) x := by
  induction x using (M.bc s).induction with
  | add _ _ h g => simp only [map_add,h,g]
  | smul =>
    simp only [LinearMap.map_smulₛₗ,res_vert,X.comp]
    rw [← RingHom.comp_apply,← DaggerRing.map_comp, k.r_comp]

lemma map_nat (f : X.Hom Y none) (a : s ≤ t) (x) :
    N.res a (M.map N f s x) = M.map N f t (M.res a x) := by
  induction x using (M.bc s).induction with
  | add _ _ h g => simp only [map_add,h,g]
  | smul => simp only [map_smul,LinearMap.map_smulₛₗ,res_vert,map_vert,f.nat]

lemma sum_late {ι : Type} {Y : ι → k.Mod} (N : ∀ i, Enhanced p (Y i))
    (head : ∀ i, X.Hom (Y i) none) (j : ∀ i, (Y i).Hom X none)
    {s : _} (e : ∀ x, ∀ᶠ u : Finset ι in atTop, ∑ i ∈ u, (j i).map s ((head i).map s x) = x)
    (x) :
    ∀ᶠ u : Finset ι in atTop, ∑ i ∈ u, (N i).map M (j i) s (M.map (N i) (head i) s x) = x := by
  induction x using (M.bc s).induction with
  | add _ _ a b =>
    filter_upwards [a,b] with u r t
    simp only [map_add,Finset.sum_add_distrib,r,t]

  | smul r x =>
    filter_upwards [e x] with u h
    simp only [LinearMap.map_smulₛₗ,map_vert,← Finset.smul_sum]
    rw [show ∑ i ∈ u, M.vert s ((j i).map s ((head i).map s x)) = M.vert s x from
      (map_sum (M.bc s).linearMap _ _).symm.trans (congrArg (M.vert s) h)]
    rfl

lemma ses (f : X.Hom Y none) (g : Y.Hom Z none)
    (h : Injective (f.map s) ∧ Exact (f.map s) (g.map s) ∧ Surjective (g.map s))
    (flat : (unit p (k.R s)).Flat) :
    Injective (M.map N f s) ∧ Exact (M.map N f s) (N.map P g s) ∧ Surjective (N.map P g s) :=
  ⟨IsBC.map_injective (f.map s) (M.map N f s) (M.bc s) (N.bc s) (M.map_vert N f s) h.1 flat,
    IsBC.map_exact_or (f.map s) (g.map s) (M.map N f s) (N.map P g s)
      (M.bc s) (N.bc s) (P.bc s) (M.map_vert N f s) (N.map_vert P g s) h.2.1 (.inr flat),
    IsBC.map_surjective (g.map s) (N.map P g s) (P.bc s)
      (i₁ := N.vert s) (N.map_vert P g s) h.2.2⟩

/-- Two-term complex over the punctured cube. -/
def box : Box k.ι where
  obj s := Band 0 (M.vert s)
  map a := Band.map _ (X.res a).toAddMonoidHom (M.res a).toAddMonoidHom (M.res_vert a)
  id s := Cx.Hom.ext (fun _ x => Band.ext (X.id (Band.left x)) (M.res_id s (Band.right x)))
  comp a b := Cx.Hom.ext (fun _ x => Band.ext
    (X.comp a b (Band.left x)) (M.res_comp a b (Band.right x)))

def hom (f : X.Hom Y none) : M.box.Hom N.box where
  app s := Band.map _ (f.map s).toAddMonoidHom (M.map N f s).toAddMonoidHom (M.map_vert N f s)
  nat a := Cx.Hom.ext (fun _ x => Band.ext
    (f.nat a (Band.left x)) (M.map_nat N f a (Band.right x)))

lemma short (df : DagFinite p k.O) (f : X.Hom Y none) (g : Y.Hom Z none)
    (h : ∀ s, Injective (f.map s) ∧ Exact (f.map s) (g.map s) ∧ Surjective (g.map s)) :
    ShortExact (M.hom N f).ce (N.hom P g).ce := by
  refine Box.ce_short (fun s => ?_)
  let := (k.τ s).toAlgebra
  have : Algebra.FiniteType k.O (k.R s) := k.finiteType s
  apply ShortExact.fiber_maps
  · apply single.desc_ext; intro x; apply single.ext; exact M.map_vert N f s x
  · apply single.desc_ext; intro x; apply single.ext; exact N.map_vert P g s x
  · apply Band.short_single; exact h s
  · apply Band.short_single; exact M.ses N P f g (h s) (df.flat_unit _)

end Enhanced

lemma box_acyclic {ι J : Type} [Fintype ι] [LinearOrder ι] {B : Box ι}
    (f : J → B.Hom B)
    (e : ∀ s q x, ∀ᶠ u : Finset J in atTop, ∑ j ∈ u, ((f j).app s).f q x = x)
    (z : ∀ j n, (f j).ce.H n = 0) : B.ce.Acyclic := by
  let g : B.Hom B := ⟨fun _ => .id _,fun _ => rfl⟩
  have hg : g.ce = .id _ :=
    Cx.Hom.ext (fun n x => Box.face_ext fun a => Box.face_ce g a n x)
  intro n
  have h := Box.finite_support g f e (fun j => z j n)
  rw [hg,Cx.Hom.id_H] at h
  have hzero (x : B.ce.H n) : x = 0 := DFunLike.congr_fun h x
  exact ⟨fun x y => by rw [hzero x,hzero y]⟩

def TwistsAcyclic (p : ℕ) (k : Kit) : Prop :=
  ∀ n, 0 < n → (twist (k := k) p n).box.ce.Acyclic

lemma cover_acyclic (h : TwistsAcyclic p k) (M : Enhanced p X.cover) :
    M.box.ce.Acyclic := by
  let T (i : X.Gen) := twist (k := k) p i.n
  let f i := M.hom (T i) (X.pr i)
  let g i := (T i).hom M (X.inj i)
  refine box_acyclic (fun i => (g i).comp (f i)) ?_ ?_
  · intro s q x
    filter_upwards [X.split (Band.left x), M.sum_late T X.pr X.inj X.split (Band.right x)]
      with u a b
    apply Band.ext
    · erw [map_sum]; exact a
    · erw [map_sum]; exact b
  intro i n
  have z : (f i).ce.H n = 0 := DFunLike.ext _ _ (fun _ => (h _ i.pos n).elim ..)
  rw [← Box.ce_comp (f := f i) (g := g i) (fun _ => rfl), Cx.Hom.comp_H,z]
  simp

lemma Enhanced.ofTwists (df : DagFinite p k.O) (h : TwistsAcyclic p k)
    (M : Enhanced p X) (q : X.QC) : M.box.ce.Acyclic := by
  intro n
  obtain ⟨d,hd⟩ : ∃ d : ℕ, Fintype.card k.ι < n + (d:ℤ) :=
    ⟨(Fintype.card k.ι + 1 - n).toNat, by omega⟩
  induction d generalizing n X with
  | zero => exact Box.vanish n (fun _ _ _ _ => Band.subsingleton (by omega) (by omega))
  | succ d ih =>
    let A := standard p X.rel
    let B := standard p X.cover
    have ha := ih A q.rel (n+1) (by omega)
    have hb := cover_acyclic h B n
    have z := (A.short B M df X.inc X.aug q.ses).exact_right (i := n) rfl
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := (z x).mp (ha.elim ..)
    obtain ⟨y,rfl⟩ := (z y).mp (ha.elim ..)
    rw [hb.elim x y]

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
