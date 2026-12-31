module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ContinuousImage
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Edge

/-! # Stalk comparison at a strict localization -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site NumberTheory.Langlands.AG Space

variable {X Y : Spc}

namespace StrictLocalization

variable {K : Type} [Field K] [IsAlgClosed K]
variable {y : spec K ⟶ Y} (L : StrictLocalization y)

@[expose] public def pt : etale.Pt (spec L.R) := ⟨.of K, sp L.q⟩

public lemma split [Concrete] : L.pt.Split := StrictLocal.split_point L.q

private def nhd (i : L.I) : etale.Nhd (L.pt.map L.u).x where
  U := _
  u := L.b i
  chart := etChart (L.et i)
  t := sp L.q ≫ L.π i
  w := by rw [Category.assoc, L.cone]; rfl

variable [Concrete]

private lemma rep [AffineLimitLaw] (P : Psh Y) (x : P.stalk etale (L.pt.map L.u).x) :
    ∃ i z, P.germ (L.nhd i) z = x := by
  obtain ⟨M, a, rfl⟩ := P.exists_germ x
  obtain ⟨i,z,hz,w⟩ := L.refine (Concrete.et M.chart) M.t (M.w.trans L.fac)
  exact ⟨i, _, P.germ_res (N := L.nhd i) ⟨z,w,hz⟩ a⟩

public lemma stalk_base [AffineLimitLaw] (P : Psh Y) (h : P.Continuous) :
    Bijective (P.base etale L.u (y := L.pt.x) rfl) := by
  have c := h L.lim L.b L.u L.comm L.cone
  have s := (P.pull L.u).split_η L.pt L.split
  have eqn (i) (z : P.val (L.b i)) :
      P.base etale L.u (y := L.pt.x) rfl (P.germ (L.nhd i) z) =
      (P.pull L.u).η etale L.pt.x (P.res _ (L.cone i) z) :=
    P.base_germ (y := L.pt.x) L.u rfl (L.nhd i) (.self _ _) _ (L.cone i) rfl z
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i,z,rfl⟩ := L.rep P x
    erw [eqn] at hx
    obtain ⟨j,a,ha⟩ := c.kill z (s.1 (hx.trans (map_zero _).symm))
    let t := leOfHom a
    let f : L.nhd i ⟶ L.nhd j :=
      ⟨_,L.comm t,congrArg (sp L.q ≫ ·) (L.lim.comm t)⟩
    rw [← P.germ_res f]
    exact (congrArg (P.germ (L.nhd j)) ha).trans (map_zero _)
  · intro x
    obtain ⟨z,rfl⟩ := s.2 x
    obtain ⟨i,a,rfl⟩ := c.rep z
    exact ⟨_,eqn i a⟩

variable [AffineSpreadLaw]

public lemma base (A : Sh etale X) {f : X ⟶ Y} (hf : QcqsMap f)
    {V} {v : V ⟶ X} {g : V ⟶ spec L.R} (sq : IsPullback v g f L.u) (n) :
    Bijective ((A.base f L.u v g sq.w n).pt L.pt) := by
  have hl : (A.dpBase f L.u v g sq.w).Local etale := by
    intro q
    apply Coeff.Hom.stalk_qi
    intro M
    exact Cx.Hom.qi_of_bijective _ (A.dpBase_bijective f _ _ _ sq _)
  exact (hl.coh n L.pt).comp (L.stalk_base _ (A.continuous_preImage f hf n))

end StrictLocalization

public lemma Sh.fiber_of_split {S : Site} (A : Sh S X)
    (f : X ⟶ Y) (q : S.Pt Y) (h : q.Split) (i)
    (hp : Bijective (A.pullH (pb.fst f q.x) i)) :
    Bijective (A.fiber f q i) := by
  apply ((A.split_edge_at f q h i).of_comp_iff _).mp
  exact (congrArg Bijective (funext (A.fiber_edge f q i))).mpr hp

public lemma Sh.fiber_of_square {S : Site} (A : Sh S X)
    {f : X ⟶ Y} {X' Y'} {u : Y' ⟶ Y} {v : X' ⟶ X} {g : X' ⟶ Y'}
    (sq : IsPullback v g f u) (q : S.Pt Y') (i)
    (hb : Bijective ((A.base f u v g sq.w i).pt q))
    (hf : Bijective ((A.pull v).fiber g q i)) :
    Bijective (A.fiber f (q.map u) i) := by
  apply ((A.preRes_bijective _ _ _ _
    ((pb.isPullback ..).paste_horiz sq) i).of_comp_iff' _).mp
  exact (congrArg Bijective (funext (A.fiber_base f u v g sq.w q i))).mp (hf.comp hb)


public theorem StrictLocalization.fiber [Concrete] [AffineSpreadLaw]
    (p : etale.Pt Y) (L : StrictLocalization (K := (p.probe : GeoFld)) p.x)
    (A : Sh etale X) {f : X ⟶ Y} (hf : QcqsMap f)
    {V} {v : V ⟶ X} {g : V ⟶ spec L.R} (sq : IsPullback v g f L.u) (n)
    (hc : Bijective ((A.pull v).pullH (pb.fst g (sp L.q)) n)) :
    Bijective (A.fiber f p n) := by
  have h : L.pt.map L.u = p := congrArg (Pt.mk p.probe) L.fac
  rw [← h]
  exact A.fiber_of_square sq L.pt n (L.base A hf sq n)
    ((A.pull v).fiber_of_split g _ L.split n hc)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
