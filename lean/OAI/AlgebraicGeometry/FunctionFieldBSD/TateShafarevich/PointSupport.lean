module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Vanish
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity

import OAI.NumberTheory.Transcendence.Deep.CD.Supports
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Closed-point support

Cohomology of an abelian étale sheaf with vanishing stalks off the closed
points is detected by restrictions to the closed points. Exhaust by
subsheaves supported on finitely many closed points (adapting
`OAI.NumberTheory.Transcendence.Deep.CD.Supports`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry CategoryTheory EtSite TopologicalSpace

universe u

namespace PointSupport

variable {X : Scheme.{0}} (F : AbSh.{1,u} (EtSite X))

def Small : Prop :=
  ∀ q : X.GeomPt, ¬IsClosed ({q.center} : Set X) → Subsingleton (F.stalk q)

lemma finite_proj {Y : Scheme.{0}} [NoetherianSpace Y] (f : Y ⟶ X)
    {S : Set Y} (hS : IsClosed S) (h : ∀ y ∈ S, IsClosed ({f y} : Set X)) :
    (f '' S).Finite := by
  obtain ⟨C,fc,c,i,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  rw [Set.image_sUnion]
  apply (fc.image _).sUnion
  rintro _ ⟨W,w,rfl⟩
  have g := (i W w).isGenericPoint_genericPoint (c W w)
  exact (Set.finite_singleton _).subset (Set.image_subset_iff.mpr fun y hy =>
    ((g.specializes hy).map f.continuous).mem_closed (h _ ⟨W,w,g.mem⟩) rfl)

def part (Z : Set X) : F.Subgroups := fun q => {
  carrier := {a | q.center ∉ Z → a = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun h k z => by rw [h z, k z, add_zero]
  neg_mem' := fun h z => by rw [h z, neg_zero] }

variable [AlgebraicGeometry.IsNoetherian X]

-- As in Supports.shrink
lemma open_part (h : Small F) (Z : Set X) : F.IsOpenSub (part F Z) := by
  intro U s hs q t ht
  by_cases qp : q.center ∈ Z
  swap
  · obtain ⟨V,v,i,e,f⟩ := F.sheets.local_eq hs (F.sheets.good_zero U) t (ht qp)
    exact ⟨V,v,i,e, fun y u _ => f y u⟩
  obtain ⟨V,g,v,_,rfl⟩ := denseCharts X U q t

  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : CompactSpace V.left := QuasiCompact.compactSpace_of_compactSpace V.hom
  have : AlgebraicGeometry.IsNoetherian V.left := ⟨⟩
  obtain ⟨O,e⟩ := EtSite.eq_open (hs.res g) (F.sheets.good_zero V)
  let D := V.hom '' (O : Set V.left)ᶜ
  have c : ∀ x ∈ D, IsClosed ({x} : Set X) := by
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨y,t,rfl⟩ := OverPoint.lift_center_surjective V.hom b
    rw [t.apply_center_up]
    exact by_contra fun hn => hb ((e y t).mp ((h y hn).elim ..))
  have fd : D.Finite := finite_proj _ O.isOpen.isClosed_compl (fun _ hb => c _ ⟨_,hb,rfl⟩)
  have cc : IsClosed (D \ Z) := by
    rw [← Set.biUnion_of_singleton (D \ Z)]
    exact fd.sdiff.isClosed_biUnion (fun _ hx => c _ hx.1)
  let W : X.Opens := ⟨_,cc.isOpen_compl⟩
  obtain ⟨z⟩ := (q.nonempty_lift_open W).mpr (fun h => h.2 qp)
  obtain ⟨T,w,i,j,r,-⟩ := (EtSite X).refine_pair v (V := Scheme.EtChart.of W.ι) z
  refine ⟨T,w,i ≫ g, by rw [Site.map_comp,r], fun y t n => ?_⟩
  rw [Site.map_comp]
  refine (e y (t.res i)).mpr (by_contra fun hn => ?_)
  have : y.center ∈ W := (t.res j).mem
  exact this ⟨⟨_,hn,(t.res i).apply_center_up⟩, n⟩

section
variable {n : ℤ}

omit [AlgebraicGeometry.IsNoetherian X] in
lemma shrinks [EtIntegralBC.{u}] {A B : AbSh.{1,u} (EtSite X)} (f : B.Hom A)
    (v : X) (cv : IsClosed ({v} : Set X))
    (inj : ∀ p, Function.Injective (f.app p))
    (full : ∀ p, p.center ≠ v → Function.Surjective (f.app p))
    (x : A.H n) (h : (map (X.fromSpecResidueField v)).Vanishes x) :
    ∃ y, f.H n y = x := by
  have s : AbSh.ShortExact f f.cokernelπ := ⟨inj, f.cokernelπ_exact, f.cokernelπ_surjective⟩
  refine (s.les.mid n x).mp ((h.map f.cokernelπ).of_compare ?_)
  have : IsClosedImmersion (X.fromSpecResidueField v) :=
    isClosed_singleton_iff_isClosedImmersion.mp cv
  refine CxSh.Arrow.rg_qiso_of_closed_support _ _ rfl
    ((AbSh.single.boundedBelow f.cokernel 0).imp fun _ h p => h _)
    (fun _ => Cx.Hom.qiso_of_bijective _ (fun _ => Function.bijective_id)) ?_
  intro p hp i
  have surj := full p (fun e => hp ⟨default,(X.fromSpecResidueField_apply v _).trans e.symm⟩)
  have : Subsingleton (f.cokernel.stalk p) := by
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨a,rfl⟩ := f.cokernelπ_surjective p y
    exact (f.cokernelπ_exact p a).mpr (surj a)
  change Subsingleton ((Cx.single 0 (f.cokernel.stalk p)).H i)
  have : Subsingleton ((Cx.single 0 (f.cokernel.stalk p)).E i) :=
    ⟨fun _ _ => Cx.single.ext (Subsingleton.elim ..)⟩
  infer_instance

lemma vanish_of {S T : Site} (i : Geom T S) {A B : AbSh S} (f : A.Hom B)
    (bij : ∀ p, Function.Bijective (f.app (i p)))
    (x : A.H n) (h : i.Vanishes (f.H n x)) : i.Vanishes x :=
  .of_arrow ((i.pullAbArrow B).comp f.arrow) bij
    (Geom.id_comp i) (by rw [AbSh.Arrow.comp_H, AbSh.Hom.arrow_H]; exact h)

variable (h : Small F)

abbrev I (X : Scheme.{0}) := {x : X // IsClosed ({x} : Set X)}

def locus (S : Finset (I X)) : Set X := Subtype.val '' (S : Set (I X))
omit [AlgebraicGeometry.IsNoetherian X] in
lemma locus_mono : Monotone (locus (X := X)) := fun _ _ le => Set.image_mono le

abbrev cut (S : Finset (I X)) := F.sub _ (open_part F h (locus S))
abbrev inc (S : Finset (I X)) := F.subtype _ (open_part F h (locus S))

def step {S T : Finset (I X)} (le : S ≤ T) : (cut F h S).Hom (cut F h T) :=
  (inc F h S).liftSub _ (fun _ x hp => x.property (fun m => hp (locus_mono le m)))

variable [EtIntegralBC.{u}]

lemma zero (S : Finset (I X)) (x : (cut F h S).H n)
    (hx : ∀ v : I X, (map (X.fromSpecResidueField v)).Vanishes ((inc F h S).H n x)) :
    (inc F h S).H n x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : inc F h ∅ = 0 :=
      AbSh.Hom.ext (funext fun _ => AddMonoidHom.ext fun x => x.property (by simp [locus]))
    rw [e, AbSh.Hom.zero_H]; rfl
  | @insert v S _ ih =>
    have le : S ≤ insert v S := Finset.subset_insert v S
    refine Exists.elim (shrinks (step F h le) v.val v.property
      (fun _ _ _ e => let h := congrArg Subtype.val e; Subtype.ext h) ?_
      x (vanish_of _ _ ?_ x (hx v))) ?_
    · intro p hp z
      refine ⟨⟨z.val, fun np => z.property ?_⟩, rfl⟩
      rintro ⟨w,m,e⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact hp e.symm
      · exact np ⟨w,m,e⟩
    · intro p
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, fun np => False.elim (np ?_)⟩,rfl⟩⟩
      exact ⟨v, Finset.mem_insert_self .., (X.fromSpecResidueField_apply _ _).symm⟩

    · rintro y rfl
      rw [← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_H] at hx ⊢
      exact ih y hx

end

public theorem detect [EtIntegralBC.{u}] [EtCoherence]
    [SiteTower.Continuity.{1,1,0,u,u}]
    (h : ∀ q : X.GeomPt, ¬IsClosed ({q.center} : Set X) → Subsingleton (F.stalk q))
    {n : ℤ} (x : F.H n)
    (hx : ∀ v : X, IsClosed ({v} : Set X) →
      (map (X.fromSpecResidueField v)).Vanishes x) :
    x = 0 := by
  classical
  have t := Deep.CD.continuous (EtSite.cohCompactSite X)
    (fun _ _ => step F h) (inc F h) (fun q => by
      refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro a
        by_cases c : IsClosed ({q.center} : Set X)
        · exact ⟨{⟨_,c⟩}, ⟨a, fun n => False.elim (n ⟨⟨_,c⟩,Finset.mem_singleton_self _,rfl⟩)⟩,rfl⟩
        · exact ⟨∅, 0, (h _ c).elim ..⟩
      · intro W x y e
        exact ⟨W,le_rfl,Subtype.ext e⟩) n
  obtain ⟨S,y,rfl⟩ := t.surj x
  exact zero F h S y fun v => hx _ v.property

end PointSupport
end OAI.NumberTheory.Transcendence
