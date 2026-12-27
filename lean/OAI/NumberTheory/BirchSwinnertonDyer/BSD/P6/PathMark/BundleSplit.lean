module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ret

/-! # Splitting cover of a line quotient -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section
open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology Function Module
namespace BSD.P6.PathMark.VB

variable {X Y : QP ℚ} {E F G : VB X}

abbrev DualFiber (E : VB X) (x) := Dual ℂ (E.fiber x)

/-- Validity of a field of linear forms: test on valid sections. -/
def Tests (E : VB X) (s : ∀ x, DualFiber E x) (x : X.space.All) :=
  ∀ v, E.Valid v x → AlgAt (fun y => s y (v y)) x

def dualRule (E : VB X) : Rule X (DualFiber E) where
  Valid s x := ∀ᶠ y in 𝓝 x, Tests E s y
  event h := h.eventually_nhds
  cong h e := (h.and e.eventually_nhds).mono fun _ p v hv =>
    (p.1 v hv).congr (p.2.mono fun _ h => by beta_reduce; rw [h])
  zero _ := .of_forall fun _ _ _ => AlgAt.zero
  add h k := (h.and k).mono fun _ p v hv => (p.1 v hv).add (p.2 v hv)
  smul h k := (h.eventually.and k).mono fun _ p v hv => p.1.mul (p.2 v hv)

variable {x : X.space.All}
theorem Tests.pull (u : Y ⟶ X) {s y} (h : Tests E s (u.hom.allApp y)) :
    Tests (E.pull u) (fun z => s (u.hom.allApp z)) y := by
  intro v hv
  rw [E.valid_pull] at hv
  change E.fabric.Lifted u y v at hv
  change (∀ z, E.fabric.fiber (u.hom.allApp z)) at v
  induction hv with
  | germ h' => exact (h _ h').comp u.hom
  | cong _ e ih => exact ih.congr (e.mono fun _ he => by beta_reduce; rw [he])
  | add _ _ i j => exact (i.add j).congr (.of_forall fun _ => map_add _ _ _)
  | smul a _ i => exact (a.mul i).congr (.of_forall fun _ => map_smul _ _ _)

open Classical in
theorem ribbon_dual (E : VB X) : (dualRule E).fabric.Ribbon := by
  intro x
  obtain ⟨J,_,v,h⟩ := E.ribbon x
  let d (i : J) (y) : DualFiber E y :=
    if k : E.fabric.RibbonAt v y then k.basis.dualBasis i else 0
  refine ⟨J,inferInstance,d,?_⟩
  filter_upwards [h.eventually_nhds] with y ky
  have k := ky.self_of_nhds
  refine Fabric.ribbonBasis ⟨?_,?_⟩ k.basis.dualBasis (fun i => by
    simp only [d, _root_.dite_eq_left k]
    rfl)
  · intro i
    filter_upwards [ky.eventually_nhds] with z kz
    intro w hw
    obtain ⟨a,ha,ea⟩ := kz.self_of_nhds.spans hw
    apply (ha i).congr
    filter_upwards [kz,ea] with t kt et
    simp only [← et,d,_root_.dite_eq_left kt]
    refine (kt.basis.dualBasis_apply i _).trans ?_
    simpa only [kt.basis_apply] using! congrFun (kt.basis.repr_sum_self fun j => a j t) i
  · intro s hs
    change (∀ z, DualFiber E z) at s
    change (∀ᶠ z in 𝓝 y, Tests E s z) at hs
    refine ⟨fun i z => s z (v i z),fun i => hs.self_of_nhds _ (k.valid i),?_⟩
    filter_upwards [ky] with z kz
    simpa only [d,_root_.dite_eq_left kz,Basis.dualBasis_repr,kz.basis_apply] using!
      kz.basis.dualBasis.sum_repr (s z)

@[instance_reducible]
def dual (E : VB X) : VB X where
  fiber := DualFiber E
  rule u := dualRule (E.pull u)
  ribbon_rule _ := ribbon_dual _
  change_rule u v _ z h :=
    ((v.hom.continuous_allApp.tendsto z).eventually h).mono fun _ k =>
      Tests.pull (E := E.pull u) v k

theorem valid_dual {s} : E.dual.Valid s x ↔ ∀ᶠ y in 𝓝 x, Tests E s y := Iff.rfl

theorem algAt_dual {s : ∀ z, DualFiber E z} (hs : E.dual.Valid s x)
    {v} (hv : E.Valid v x) : AlgAt (fun y => s y (v y)) x :=
  (valid_dual.mp hs).self_of_nhds v hv

@[simp] theorem rank_dual (E : VB X) (x) : E.dual.rank x = E.rank x :=
  Subspace.dual_finrank_eq

theorem Rank.dual {r} (h : E.Rank r) : E.dual.Rank r :=
  fun _ => (rank_dual ..).trans (h _)

def Hom.dual (f : E ⟶ F) : F.dual ⟶ E.dual where
  atPt x := (f.atPt x).dualMap
  valid' h := (valid_dual.mp h).mono fun _ k _ hv => k _ (f.valid hv)

theorem dual_id (E : VB X) : (𝟙 E : E ⟶ E).dual = 𝟙 E.dual := rfl

theorem dual_comp (f : E ⟶ F) (g : F ⟶ G) : (f ≫ g).dual = g.dual ≫ f.dual := rfl

theorem pull_dual (E : VB X) (u : Y ⟶ X) :
    E.dual.pull u = (E.pull u).dual := rfl

theorem pull_dual_map (f : E ⟶ F) (u : Y ⟶ X) :
    f.dual.pull u = (f.pull u).dual := rfl

instance (f : E ⟶ F) [IsIso f] : IsIso f.dual where
  out := ⟨(inv f).dual, by rw [← dual_comp, IsIso.inv_hom_id, dual_id],
    by rw [← dual_comp, IsIso.hom_inv_id, dual_id]⟩

theorem dual_inv (f : E ⟶ F) [IsIso f] : (inv f).dual = inv f.dual := by
  rw [← cancel_mono f.dual,IsIso.inv_hom_id,← dual_comp,IsIso.hom_inv_id,dual_id]

def bidual (E : VB X) : E ≅ E.dual.dual :=
  isoOfBijective {
    atPt _ := (evalEquiv ℂ _).toLinearMap
    valid' h := (E.fabric.event h).mono fun _ k _ hs => algAt_dual hs k
  } (fun _ => (evalEquiv ℂ _).bijective)

theorem bidual_naturality (f : E ⟶ F) :
    f ≫ (bidual F).hom = (bidual E).hom ≫ f.dual.dual := rfl

theorem pull_bidual (E : VB X) (u : Y ⟶ X) :
    (bidual E).hom.pull u = (bidual (E.pull u)).hom := rfl

end BSD.P6.PathMark.VB

namespace BSD.P6.PathMark.VRep

universe v u
variable {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ}
variable {E F G : VRep X}

theorem pull_inv {S T : QP ℚ} {A B : VB S} (u : T ⟶ S) (f : A ⟶ B) [IsIso f] :
    (inv f).pull u = inv (f.pull u) :=
  (VB.pulling u).map_inv _

@[instance_reducible]
def dual (E : VRep X) : VRep X where
  obj i := (E.obj i).dual
  map f s t w := inv (E.map f s t w).dual
  iso_map f s t w := by exact inferInstanceAs (IsIso (inv (E.map f s t w).dual))
  map_id _ _ := by simp only [E.map_id,VB.dual_id]; exact IsIso.inv_id
  map_comp f g r s t w w' := by
    simp only [E.map_comp f g r s t w w',VB.dual_comp,IsIso.inv_comp]
  map_pull _ _ _ _ _ := by simp only [pull_inv,VB.pull_dual_map,E.map_pull]

theorem Rank.dual {r} (h : E.Rank r) : E.dual.Rank r :=
  fun i => (h i).dual

theorem dual_map (E : VRep X) {i j T} (f : i ⟶ j) (s : T ⟶ X.obj i) t w :
    E.dual.map f s t w = inv (E.map f s t w).dual := rfl

def Hom.dual (a : E ⟶ F) : F.dual ⟶ E.dual where
  app i := (a.app i).dual
  naturality f s t w := by
    rw [dual_map,dual_map,VB.pull_dual_map,VB.pull_dual_map,
      IsIso.inv_comp_eq,← Category.assoc,IsIso.eq_comp_inv,← VB.dual_comp,a.naturality]
    rfl

theorem dual_id (E : VRep X) : (𝟙 E : E ⟶ E).dual = 𝟙 E.dual := rfl

theorem dual_comp (a : E ⟶ F) (b : F ⟶ G) : (a ≫ b).dual = b.dual ≫ a.dual := rfl

theorem pull_dual (E : VRep X) (u : Y ⟶ X) :
    E.dual.pull u = (E.pull u).dual := rfl

/-- Avoid cost of deep defeq. -/
def pullDual (E : VRep X) (u : Y ⟶ X) :
    (E.pull u).dual ≅ E.dual.pull u :=
  mkIso (fun _ => .refl _) (fun _ _ _ _ => rfl)

@[reassoc]
theorem pullDual_naturality (a : E ⟶ F) (u : Y ⟶ X) :
    (a.pull u).dual ≫ (pullDual E u).hom =
      (pullDual F u).hom ≫ a.dual.pull u :=
  hom_ext fun _ => rfl

theorem bidual_map (E : VRep X) {i j T} (f : i ⟶ j) (s : T ⟶ X.obj i) t w :
    E.dual.dual.map f s t w = (E.map f s t w).dual.dual := by
  change inv (inv (E.map f s t w).dual).dual = _
  simp only [VB.dual_inv, IsIso.inv_inv]

def bidual (E : VRep X) : E ≅ E.dual.dual :=
  mkIso (fun i => VB.bidual (E.obj i)) (fun f s t w => by
    rw [bidual_map]
    exact VB.bidual_naturality _)

theorem bidual_naturality (a : E ⟶ F) :
    a ≫ (bidual F).hom = (bidual E).hom ≫ a.dual.dual :=
  hom_ext fun i => VB.bidual_naturality (a.app i)

theorem section_of_dual (a : E ⟶ F) (r : E.dual ⟶ F.dual)
    (hr : a.dual ≫ r = 𝟙 _) : ∃ s, s ≫ a = 𝟙 _ := by
  refine ⟨(bidual F).hom ≫ r.dual ≫ (bidual E).inv, ?_⟩
  rw [← cancel_mono (bidual F).hom,Category.assoc,bidual_naturality,
    Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← dual_comp,hr,dual_id,Category.comp_id,Category.id_comp]
end BSD.P6.PathMark.VRep
end

open BSD.Plate BSD.Common CategoryTheory AlgebraicGeometry
universe v u
namespace BSD.P6.PathMark

namespace VB

variable {X Y : QP ℚ}
namespace Surj
open Limits
variable {E E' F F' : VB X} {p : E ⟶ F} {q : E' ⟶ F'}
variable (h : Surj p) (k : Surj q)

instance : Mono h.inc := h.short.inj.mono

def kerMap (a : E ⟶ E') (b : F ⟶ F') (w : a ≫ q = p ≫ b) : h.ker ⟶ k.ker :=
  k.lift (h.inc ≫ a) (by rw [Category.assoc,w,← Category.assoc,h.short.zero,zero_comp])

theorem kerMap_inc (a : E ⟶ E') (b : F ⟶ F') (w) :
    h.kerMap k a b w ≫ k.inc = h.inc ≫ a := k.lift_inc _ _

theorem kerIso (a : E ⟶ E') (b : F ⟶ F') [IsIso a] [IsIso b] (w) :
    IsIso (h.kerMap k a b w) := by
  refine ⟨k.kerMap h (inv a) (inv b) ?_,?_,?_⟩
  · rw [IsIso.inv_comp_eq,← Category.assoc,w,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  · rw [← cancel_mono h.inc,Category.assoc,kerMap_inc,
      ← Category.assoc,kerMap_inc,Category.assoc,IsIso.hom_inv_id]
    simp
  · rw [← cancel_mono k.inc,Category.assoc,kerMap_inc,
      ← Category.assoc,kerMap_inc,Category.assoc,IsIso.inv_hom_id]
    simp

end Surj

theorem at_eq {E F : VB X} {a b : E ⟶ F} (h : a = b) (x) (v) :
    a.atPt x v = b.atPt x v := by rw [h]

namespace Ret
variable {E L : VB X} {r : ℕ}

/-- Locally produce a frame adapted to a split sub-line. -/
theorem adapted_patch (e : E.Rank (r+1))
    (a : L ⟶ E) (u : Y ⟶ X) (d : L.pull u ≅ one Y)
    (t : E.pull u ⟶ L.pull u) (h : a.pull u ≫ t = 𝟙 _)
    (y : Y.space.All) :
    ∃ c : Y.space.AffChart, y ∈ c.region ∧ Nonempty (Frame a (Y.chartι c ≫ u) (Fin r)) := by
  have k : Surj t := Surj.of_comp (a.pull u) (by rw [h]; exact surj _)
  have := k.short.isIso_prodDesc (a.pull u) h
  let B := asIso (prodDesc k.inc (a.pull u))
  obtain ⟨c,hc,⟨g⟩⟩ := k.ker.local_free y
    (k.Rank_ker (e.pull u) ((one_rank _).iso d.symm) y)
  let v := Y.chartι c
  refine ⟨c,hc,⟨(pullIso B v).symm ≪≫ prodIso g (pullIso d v),pullIso d v,?_⟩⟩
  have w : a.pull (v ≫ u) ≫ (pullIso B v).inv = inr (k.ker.pull v) (L.pull _) := by
    rw [Iso.comp_inv_eq]
    exact congrArg (Hom.pull · v) (inr_prodDesc k.inc (a.pull u)).symm
  rw [Iso.trans_hom,Iso.symm_hom,← Category.assoc,w]
  exact inr_prod g.hom (pullIso d v).hom

open QP

theorem split_locallyProd {a : E ⟶ L} (s : Surj a)
    (e : E.Rank (r+1)) (l : L.Rank 1)
    {ρ : Y ⟶ X} {M : VB Y} {p : E.dual.pull ρ ⟶ M}
    (P : Classifies _ ρ p) :
    LocallyProd ((openPair a.dual a.dual ρ p).ι ≫ ρ) (affine ℚ (Fin r)) := by
  refine locallyProd_test fun x => ?_
  obtain ⟨c,hc,⟨d⟩⟩ := l.dual.trivialize x
  let u := X.chartι c
  obtain ⟨y,rfl⟩ := chart_hit hc
  obtain ⟨t,h⟩ := (s.pull u).section_exists
  obtain ⟨b,hb,⟨B⟩⟩ := adapted_patch e.dual a.dual u d t.dual
    (congrArg Hom.dual h) y
  let v := (X.chart c).chartι b
  obtain ⟨z,rfl⟩ := chart_hit hb
  have : IsOpenImmersion (v ≫ u).hom.scheme.left :=
    by rw [comp_hom,Sch.scheme_comp,Over.comp_left]; infer_instance
  exact patch_single P (v ≫ u) ⟨z,rfl⟩ B
end Ret
end VB

namespace VRep
variable {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ} {E F : VRep X} {p : E ⟶ F}

namespace Surj
variable (hp : Surj p)

@[instance_reducible]
def ker : VRep X where
  obj i := (hp i).ker
  map f s t w :=
    ((hp _).pull s).kerMap ((hp _).pull t) _ _ (p.naturality f s t w)
  iso_map f s t w :=
    ((hp _).pull s).kerIso ((hp _).pull t) _ _ (p.naturality f s t w)
  map_id i s := VB.hom_ext fun x v => Subtype.ext
    (congrArg (fun a => VB.Hom.atPt a x v.1) (E.map_id i s))
  map_comp f g r s t w w' := VB.hom_ext fun x v => Subtype.ext
    (congrArg (fun a => VB.Hom.atPt a x v.1) (E.map_comp f g r s t w w'))
  map_pull f a s t w := VB.hom_ext fun x v => Subtype.ext
    (VB.at_eq (E.map_pull f a s t w) x v.1)

def inc : hp.ker ⟶ E where
  app i := (hp i).inc
  naturality _ _ _ _ := rfl

theorem rank_ker {r s} (e : E.Rank (r+s)) (f : F.Rank s) : hp.ker.Rank r :=
  fun i => (hp i).Rank_ker (e i) (f i)

theorem desc_isIso (a : F ⟶ E) (h : a ≫ p = 𝟙 _) :
    IsIso (prodDesc hp.inc a) :=
  VRep.isIso _ fun i => (hp i).short.isIso_prodDesc (a.app i)
    (congrArg (Hom.app · i) h)

include hp in
theorem split_section {r s} (e : E.Rank (r+s)) (f : F.Rank s) (k : ∃ a, a ≫ p = 𝟙 _) :
    ∃ G : VRep X, G.Rank r ∧ Nonempty (E ≅ G.prod F) := by
  obtain ⟨a,h⟩ := k
  have := hp.desc_isIso a h
  exact ⟨hp.ker,hp.rank_ker e f,⟨(asIso (prodDesc hp.inc a)).symm⟩⟩
end Surj

namespace Ret

theorem retract (a : F ⟶ E) (l : F.Rank 1) :
    ∃ r, a.pull (π a a) ≫ r = 𝟙 _ := by
  have := iso_first a a l
  refine ⟨E.quot.pull (ι a a) ≫ inv (first a a),?_⟩
  rw [← Category.assoc]
  exact IsIso.hom_inv_id (first a a)

theorem locallyProd {r} (s : Surj p) (e : E.Rank (r+1)) (l : F.Rank 1) (i) :
    QP.LocallyProd ((π p.dual p.dual).app i) (QP.affine ℚ (Fin r)) :=
  VB.Ret.split_locallyProd (s i) (e i) (l i) (E.dual.classifies i)
end Ret

theorem section_on (u : Y ⟶ X) (h : ∃ r, p.dual.pull u ≫ r = 𝟙 _) :
    ∃ a, a ≫ p.pull u = 𝟙 _ := by
  obtain ⟨r,k⟩ := h
  apply section_of_dual _ ((pullDual E u).hom ≫ r ≫ (pullDual F u).inv)
  rw [pullDual_naturality_assoc, ← Category.assoc (p.dual.pull u), k, Category.id_comp, Iso.hom_inv_id]

theorem Surj.split_cover {r} (s : Surj p) (e : E.Rank (r+1)) (l : F.Rank 1) :
    ∃ (Y : C ⥤ QP ℚ) (u : Y ⟶ X),
      (∀ i, QP.LocallyProd (u.app i) (QP.affine ℚ (Fin r))) ∧
      ∃ G : VRep Y, G.Rank r ∧ Nonempty (E.pull u ≅ G.prod (F.pull u)) :=
  ⟨_,_,Ret.locallyProd s e l,
    (s.pull _).split_section (e.pull _) (l.pull _)
      (section_on _ (Ret.retract p.dual l.dual))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
