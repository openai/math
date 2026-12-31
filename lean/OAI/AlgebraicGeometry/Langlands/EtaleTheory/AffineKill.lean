module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Stage
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Basis
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Flow.Kill

/-!
# Vanishing criterion on affine systems

If all stalk classes die in the limit, so do all global classes.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Site} {ι : Type} [Preorder ι]
  {s : InvSystem ℤ ι} {L : Spc} {π : ∀ i, L ⟶ s.obj i}

namespace Psh
variable {X U} (A : Psh X) {u : U ⟶ X}

def vanishing (S : Site) (x : A.val u) : Set U.Pt :=
  {z | ∃ (V : Spc) (g : V ⟶ U), S.Chart g ∧ A.r u g x = 0 ∧ z ∈ Set.range (ptMap g)}

variable [S.Spatial]

lemma vanishing_open (x : A.val u) : IsOpen (A.vanishing S x) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro z ⟨V, g, hg, eq, hz⟩
  exact ⟨_, fun _ h => ⟨_,_,hg,eq,h⟩, (S.isOpenMap_ptMap hg).isOpen_range, hz⟩

lemma vanishing_near (x : A.val u) (p : S.Pt U) (h : p.loc ∈ A.vanishing S x) :
    p.Near (fun g => A.r u g x = 0) := by
  obtain ⟨V, g, hg, eq, hz⟩ := h
  exact ⟨V, g, hg, eq, S.map_lift hg p hz⟩

lemma loc_vanishing (hu : S.Chart u) (x : A.val u)
    (p : S.Pt U) {y : S.space p.probe ⟶ X} (e : p.x ≫ u = y) :
    p.loc ∈ A.vanishing S x ↔ A.germ ⟨_,u,hu,p.x,e⟩ x = 0 := by
  subst y
  rw [A.germ_eq_zero]
  constructor
  · intro h
    obtain ⟨V, g, hg, eq, q, rfl⟩ := A.vanishing_near x p h
    exact ⟨⟨V, _, S.comp hg hu, q.x, rfl⟩, ⟨g,rfl,rfl⟩, eq⟩
  · rintro ⟨⟨V,v,hv,q,w⟩, ⟨g,d,c⟩, eq⟩
    change V ⟶ U at g
    change g ≫ u = v at d
    subst v
    let r : S.Pt V := ⟨_,q⟩
    have : r.map g = p := congrArg (Site.Pt.mk _) c
    exact ⟨_,_, S.cancel hu hv, eq, r.loc, by rw [← r.loc_map, this]⟩

end Psh

private lemma compact [AffineLimitLaw] [S.Spatial] [Nonempty ι] [IsDirectedOrder ι]
    (h : s.IsAffineLimit π) (O : ∀ i, Set (s.obj i).Pt) (ho : ∀ i, IsOpen (O i))
    (st : ∀ {i j} (a : i ≤ j) (p : S.Pt (s.obj j)),
      (p.map (s.map a)).loc ∈ O i → p.loc ∈ O j)
    (cov : ∀ p : S.Pt L, ∃ i, (p.map (π i)).loc ∈ O i) :
    ∃ i, ∀ z, z ∈ O i := by
  have := h.law.qcqs
  have hm {i j} (a : i ≤ j) (z) (hz : ptMap (s.map a) z ∈ O i) : z ∈ O j := by
    obtain ⟨p, rfl⟩ := S.loc_surjective _ z
    exact st a p (by rwa [p.loc_map])
  let V i := ptMap (π i) ⁻¹' O i
  have mono : Monotone V := by
    intro i j a z hz
    exact hm a _ (by rw [← ptMap_comp, h.comm]; exact hz)
  have all : Set.univ ⊆ ⋃ i, V i := by
    intro z _
    obtain ⟨p, rfl⟩ := S.loc_surjective _ z
    obtain ⟨i, hi⟩ := cov p
    rw [p.loc_map] at hi
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover V
    (fun i => (ho i).preimage (continuous_ptMap _)) all mono.directed_le
  obtain ⟨j, a, e⟩ := h.law.detectOpen i _ (ho i) (fun z => hi trivial)
  exact ⟨j, fun z => hm a z (e z)⟩

namespace Coeff.Stage

variable (d : Stage s)

def flow : Flow d.A where
  ok := fun {i j} e => ∃ a : i ≤ j, d.step a = e
  next := by
    rintro i j k _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a.trans b, (d.comp a b).symm⟩

variable {i : ι} {U : Spc} {u : U ⟶ s.obj i}
  {n : ℕ} (hu : S.Chart u) (x : ((d.A i).val u).H n) (j : Set.Ici i)

abbrev proj : (s.baseChange u).obj j ⟶ s.obj j.val := pb.fst _ _
abbrev forgetU : (s.baseChange u).obj j ⟶ U := pb.snd _ _

include hu in
lemma proj_chart : S.Chart (proj (u := u) j) :=
  S.base_change (pb.isPullback _ _ ) hu

def arrived : ((d.A j.val).H n).val (proj (u := u) j) :=
  ((d.step j.prop).cross (forgetU j) (pb.condition ..).symm).H n x

def good (S : Site) : Set ((s.baseChange u).obj j).Pt :=
  ((d.A j.val).H n).vanishing S (d.arrived x j)

variable [S.Spatial]

lemma good_iff (r : S.Probe) {z : S.space r ⟶ s.obj i}
    {t : S.space r ⟶ U} (ht : t ≫ u = z)
    {q : S.space r ⟶ (s.baseChange u).obj j} {w : S.space r ⟶ s.obj j.val}
    (h₁ : q ≫ proj j = w) (h₂ : q ≫ forgetU j = t)
    (e : w ≫ s.map j.prop = z) :
    (⟨r,q⟩ : S.Pt _).loc ∈ d.good x j S ↔
      (d.step j.prop).germMap S e n (((d.A i).H n).germ ⟨_,u,hu,t,ht⟩ x) = 0 := by
  rw [(d.step j.prop).germMap_germ e n _ ⟨_,_,proj_chart hu j, q,h₁⟩
    (forgetU j) (pb.condition ..).symm h₂]
  exact (Psh.loc_vanishing _ (proj_chart hu j) _ _ h₁)

include hu in
lemma good_st {k : Set.Ici i} (a : j ≤ k) (p : S.Pt ((s.baseChange u).obj k))
    (hz : (p.map ((s.baseChange u).map a)).loc ∈ d.good x j S) :
    p.loc ∈ d.good x k S := by
  let t := p.x ≫ forgetU k
  let w := p.x ≫ proj k
  have e : w ≫ s.map k.prop = t ≫ u :=
    congrArg (p.x ≫ ·) (pb.condition ..)
  have e' : (w ≫ s.map a) ≫ s.map j.prop = t ≫ u := by
    erw [Category.assoc, s.map_trans]; exact e
  have hj := (d.good_iff hu x j p.probe (t := t) (q := p.x ≫ (s.baseChange u).map a)
    rfl rfl rfl e').mp hz
  apply (d.good_iff hu x k p.probe (t := t) (q := p.x) rfl rfl rfl e).mpr
  have e'' : w ≫ (d.step a).f = w ≫ s.map a := rfl
  have eq := (congrArg ((d.step a).germMap S e'' n) hj).trans (map_zero _)
  erw [Step.germMap_germMap, Step.germMap_congr _ (d.comp j.prop a)] at eq
  exact eq

variable (h : s.IsAffineLimit π)
  (loc : ∀ (p : S.Pt L) n i x, ∃ j, ∃ a : i ≤ j, d.jump h.toIsLimit p n a x = 0)
include loc

include hu in
lemma good_cov (p : S.Pt (pb (π i) u)) :
    ∃ j, (p.map (h.baseChangeProj u j)).loc ∈ d.good x j S := by
  let q := p.map (pb.fst ..)
  have e : (p.x ≫ pb.snd _ _) ≫ u = q.x ≫ π i :=
    congrArg (p.x ≫ ·) (pb.condition ..).symm
  obtain ⟨j, a, hj⟩ := loc q n i (((d.A i).H n).germ ⟨_,_,hu,_,e⟩ x)
  exact ⟨⟨j,a⟩, (d.good_iff hu x ⟨j,a⟩ p.probe (q := p.x ≫ h.baseChangeProj u ⟨j,a⟩)
    e rfl rfl (congrArg (q.x ≫ ·) (h.comm a))).mpr hj⟩

variable [IsDirectedOrder ι]

open InvSystem in
lemma local_kill [AffineLimitLaw] (n : ℕ) :
    d.flow.LocalKill S S.QMap n := by
  intro i U u hu x
  have : Nonempty ι := ⟨i⟩
  have := h.stage i
  have h' := h.law.baseChange u hu.qcqs.scheme
  obtain ⟨j, hj⟩ := compact h' (fun j => d.good x j S)
    (fun _ => Psh.vanishing_open _ _) (fun a => d.good_st hu.chart x _ a)
    (d.good_cov hu.chart x h loc)
  have := h'.stage j
  obtain ⟨Q, fin, cov, test, eq⟩ := S.finite_qCover
    (by intro _ _ _ hz g; rw [← Psh.r_r, hz, map_zero])
    (fun p => Psh.vanishing_near _ (d.arrived x j) p (hj _))
  exact ⟨j.val, _, ⟨j.prop, rfl⟩, _, _, _, (pb.isPullback (s.map j.prop) u).flip, Q,
    ⟨cov, fin, test⟩, eq⟩

public theorem kill [AffineLimitLaw]
    (desc : ∀ i, (d.A i).Descent S) (n : ℕ) (i : ι) (x : (d.A i).Ob.H n) :
    ∃ j, ∃ a : i ≤ j, (d.step a).run.H n x = 0 := by
  obtain ⟨j, _, ⟨a,rfl⟩, hj⟩ :=
    (d.flow.kill (fun i _ u _ _ q => desc i u q.cover) n
      (fun m _ => d.local_kill h loc m)).global i x
  exact ⟨j,a,hj⟩

end Coeff.Stage
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
