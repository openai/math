module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Monodromy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Witness
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
import OAI.NumberTheory.Transcendence.Deep.Et.EtO
import OAI.NumberTheory.Transcendence.Deep.Et.Zar

/-!
# Permutation sheaves as pushforwards

We use the seed representability theorem for finite local systems on affine schemes.
Transitive monodromy yields a connected cover.
Deck transformations give the required equivariance in the regular case.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Monodromy

variable {U V : Scheme.{0}} {X : Type}

private abbrev Fam (U : Scheme.{0}) (X : Type) :=
  Sheets (fun _ : (EtSite U).pt => X)

/-- Label the fibres of g by X. -/
private structure Label (a : Fam U X) (g : V ⟶ U) [Etale g] where
  equiv (x : U.GeomPt) : x.Lift g ≃ X
  good : a.Good (U := Scheme.EtChart.of g) (fun x => equiv x)

private def Represented (a : Fam U X) : Prop :=
  ∃ (V : Scheme.{0}) (g : V ⟶ U) (_ : IsFinite g) (_ : Etale g),
    Nonempty (Label a g)

private lemma represented_spec {R : Type} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)]
    {a : Fam (Sp R) X} (ha : a.Lisse) : Represented a := by
  obtain ⟨A,_,_,_,_,e,h⟩ := ha.represent
  have : Etale (Sp.map (algebraMap R A)) := EtSite.sp_etale
  refine ⟨Sp A, Sp.map (algebraMap R A),
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    EtSite.sp_etale, ⟨⟨fun x => x.liftSol.trans (e x).symm, ?_⟩⟩⟩
  apply h.reflect (fun _ => Equiv.injective _)
  exact EtSite.affGood_sol.congr (fun x t => ((e x).apply_symm_apply _).symm)

private lemma Represented.pull {a : Fam U X} (h : Represented a) (f : V ⟶ U) :
    Represented ((EtSite.map f).pullSheets a) := by
  obtain ⟨W,g,_,_,⟨L⟩⟩ := h
  have pb := IsPullback.of_hasPullback g f
  refine ⟨_,pullback.snd g f,inferInstance,inferInstance,
    ⟨⟨fun x => (OverPoint.Lift.equiv x pb).trans (L.equiv _), ?_⟩⟩⟩
  exact (EtSite.map f).pull_good (D := Scheme.EtChart.of (pullback.snd g f))
    (OverSite.square_good pb.toCommSq) L.good

private lemma represented_iso {a : Fam U X} [ConnectedSpace U]
    {R : Type} [CommRing R] (e : U ≅ Sp R) (ha : a.Lisse) : Represented a := by
  have : ConnectedSpace (PrimeSpectrum R) :=
    show ConnectedSpace (Sp R) from e.hom.homeomorph.connectedSpace_iff.mp ‹_›
  have h := (represented_spec (ha.pull (EtSite.map e.inv))).pull e.hom
  rwa [← Geom.pull_comp, ← EtSite.map_comp, Iso.hom_inv_id, EtSite.map_id, Geom.pull_id] at h

variable {g : V ⟶ U} [Etale g]

private lemma Label.symm {a : Fam U X} (L : Label a g) :
    a.Map ((EtSite U).chart (Scheme.EtChart.of g)) (fun x => (L.equiv x).symm) := by
  intro W s h
  exact L.good.map.reflect (fun _ => Equiv.injective _)
    (h.congr fun _ _ => (Equiv.apply_symm_apply ..).symm)

open Site.FPath

variable {G : Type} [Group G] {m : Monodromy (EtSite U) G} [Finite X] [MulAction G X]

private lemma Label.lc [MulAction.IsPretransitive G X]
    (L : Label (m.sheets X) g) (f : LocallyConstant V (Fin 2))
    (v w : V) : f v = f w := by
  let F (x : U.GeomPt) (t : X) := f ((L.equiv x).symm t).up.center
  have hF : (m.sheets X).Map (Sheets.const (EtSite U) (Fin 2)) F :=
    (EtSite.const_good (Scheme.EtChart.of g) f).map.comp L.symm
  have tr {x y} (p : (EtSite U).FPath x y) (t : X) :
      F x t = F y (m.go p • t) := by
    have h := p.tr_map (m.lisse_sheets X) (Sheets.lisse_const _ _) hF t
    rwa [m.tr_sheets,tr_const, Equiv.refl_apply] at h
  have via (z : V) : ∃ t, f z = F m.base t := by
    obtain ⟨x,l,rfl⟩ := OverPoint.lift_center_surjective g z
    obtain ⟨t,rfl⟩ := (L.equiv x).symm.surjective l
    exact ⟨_, tr (nonempty m.connected x m.base).some t⟩

  obtain ⟨t, ht⟩ := via v
  obtain ⟨s, hs⟩ := via w
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G t s
  obtain ⟨p, rfl⟩ := m.surj a
  rw [ht, hs]
  exact tr p t

private lemma Label.connected [Nonempty X] [MulAction.IsPretransitive G X]
    (L : Label (m.sheets X) g) : ConnectedSpace V := by
  classical
  have : Nonempty V := ⟨((L.equiv m.base).symm (Classical.arbitrary X)).up.center⟩
  have : PreconnectedSpace V := by
    refine preconnectedSpace_iff_clopen.mpr fun S h => or_iff_not_imp_left.mpr fun hn => ?_
    obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hn
    apply Set.eq_univ_of_forall
    intro w
    by_contra hw
    have e := L.lc (LocallyConstant.ofIsClopen h) v w
    simp [LocallyConstant.ofIsClopen,hv,hw] at e
  exact { toPreconnectedSpace := this, toNonempty := ‹_› }

private def Label.key (L : Label (m.sheets X) g) (y : V.GeomPt) : X :=
  L.equiv _ (y.taut g)

private lemma Label.global_key (L : Label (m.sheets X) g) :
    ((EtSite.map g).pullSheets (m.sheets X)).Global L.key := by
  have h : ((EtSite.map g).over (Scheme.EtChart.of g)).Global (fun y => y.taut g) :=
    (EtSite.over_global_iff _).mpr ⟨𝟙 _, Category.id_comp _, fun _ => (Category.comp_id _).symm⟩
  exact fun W => (EtSite.map g).pull_good (h W) L.good

private def Label.arrow (L : Label (m.sheets X) g) (n : ℕ) [NeZero n] :
    (m.obj (FRep.perm G X n)).Arrow (AbSh.const (EtSite V) (ZMod n)) where
  base := EtSite.map g
  app y := Pi.evalAddMonoidHom _ (L.key y)
  map := by
    intro W z hz
    have h := (EtSite.map g).pull_map₂ (m.eval_perm X n)
    rw [Geom.pull_const] at h
    exact h hz (L.global_key W)

private lemma Label.arrow_appAt (L : Label (m.sheets X) g) (n : ℕ) [NeZero n]
    (x : U.GeomPt) (t : x.Lift g) (z : X → ZMod n) :
    (L.arrow n).appAt (y := t.up) t.push_up z = z (L.equiv x t) := by
  induction x,t using OverPoint.Lift.induction with
  | taut => rfl

private def Label.w (L : Label (m.sheets X) g) (n : ℕ) [NeZero n] :
    Witness g (m.obj (FRep.perm G X n)) (ZMod n) where
  ev := L.arrow n
  base := rfl
  bij x := by
    let f := (L.equiv x).symm.arrowCongr (Equiv.refl (ZMod n))
    apply (show ∀ a, a = ⇑f → Bijective a from by rintro _ rfl; exact f.bijective)
    exact funext fun z => funext fun t => L.arrow_appAt n x t z

public theorem witness_perm {U : Scheme.{0}} [IsAffine U] [ConnectedSpace U]
    (m : Monodromy (EtSite U) G) (X : Type) [MulAction G X] [Finite X]
    [Nonempty X] [MulAction.IsPretransitive G X] (n : ℕ) [NeZero n] :
    ∃ (V : Scheme.{0}) (g : V ⟶ U), IsFinite g ∧ Etale g ∧ ConnectedSpace V ∧
      Nonempty (Witness g (m.obj (FRep.perm G X n)) (ZMod n)) := by
  obtain ⟨V,g,f,e,⟨L⟩⟩ := represented_iso U.isoSpec (m.lisse_sheets X)
  exact ⟨V,g,f,e,L.connected,⟨L.w n⟩⟩

private lemma Label.align (L : Label (m.sheets X) g)
    {n k : ℕ} [NeZero n] [NeZero k]
    (f : (m.obj (FRep.perm G X n)).Hom (m.obj (FRep.perm G X k)))
    (d : V ⟶ V) (hd : d ≫ g = g) (ψ : ZMod n →+ ZMod k)
    (h : ∀ (y : V.GeomPt) (z : X → ZMod n),
      f.app (y.push g) z (L.key y) = ψ (z (L.key (y.push d)))) :
    (L.w n).Align (L.w k) f.arrow d ψ := by
  apply AbSh.Arrow.ext
  · change (Geom.id _).comp (EtSite.map g) = (EtSite.map g).comp (EtSite.map d)
    rw [← EtSite.map_comp, hd, Geom.id_comp]
  intro y
  exact heq_of_eq (AddMonoidHom.ext (h y))

private lemma Label.key_up (L : Label (m.sheets X) g) (x : U.GeomPt)
    (t : x.Lift g) : L.key t.up = L.equiv x t := by
  induction x,t using OverPoint.Lift.induction with
  | taut => rfl

variable [Fintype G]

private lemma Label.deck (L : Label (m.sheets G) g) (a : G) :
    ∃ d : V ⟶ V, d ≫ g = g ∧ ∀ y : V.GeomPt, L.key (y.push d) = L.key y * a := by
  have h : (m.sheets G).Map (m.sheets G) (fun _ t => t*a) := by
    apply map_of_tr m.connected (m.lisse_sheets G) (m.lisse_sheets G)
    intro x y p t
    rw [m.tr_sheets, m.tr_sheets]
    exact (mul_assoc ..).symm
  obtain ⟨d,e⟩ := (EtSite.chart_good_iff _).mp (L.symm (h L.good))
  refine ⟨d.left,d.w,fun y => ?_⟩
  let t := (EtSite U).map d (y.push g) (y.taut g)
  have et : (L.equiv (y.push g)).symm (L.key y * a) = t := congrFun₂ e _ (y.taut g)
  exact (L.key_up _ t).trans ((L.equiv _).symm_apply_eq.mp et).symm

public theorem witness_reg [IsAffine U] [ConnectedSpace U]
    (m : Monodromy (EtSite U) G) (a : G) :
    ∃ (V : Scheme.{0}) (g : V ⟶ U) (_ : IsFinite g) (_ : Etale g)
      (d : V ⟶ V)
      (w : ∀ (n : ℕ) [NeZero n], Witness g (m.obj (FRep.reg G n)) (ZMod n)),
      d ≫ g = g ∧
      (∀ (n : ℕ) [NeZero n],
        (w n).Align (w n) (m.map (FRep.right a)).arrow d (.id _)) ∧
      (∀ (n k : ℕ) [NeZero n] [NeZero k]
        (f : (m.obj (FRep.reg G n)).Hom (m.obj (FRep.reg G k)))
        (ψ : ZMod n →+ ZMod k),
        (∀ x z t, f.app x z t = ψ (z t)) →
        (w n).Align (w k) f.arrow (𝟙 _) ψ) := by
  obtain ⟨V,g,hg,he,⟨L⟩⟩ := represented_iso U.isoSpec (m.lisse_sheets G)
  obtain ⟨d,hd,h⟩ := L.deck a
  refine ⟨V,g,hg,he,d,L.w,hd,?_,?_⟩
  · intros n _
    apply L.align _ d hd
    intro y z; rw [h]; rfl
  intro n k _ _ f ψ e
  apply L.align _ _ (Category.id_comp _)
  intro y z; rw [OverPoint.push_id, e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Monodromy
