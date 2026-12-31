module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Continuity
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FG
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.ClosedFiber
import OAI.NumberTheory.Langlands.AG.Geom
import Mathlib.RingTheory.Jacobson.Ring
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # A rigidity criterion for extension of algebraically closed fields -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X : Spc}

/-- No kernel when restricting from a strict local ring to
an algebraically closed residue field. -/
@[expose] public def Rigid (P : Psh X) : Prop :=
  ∀ {R K : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
    [Field K] [IsAlgClosed K] (z : R →+* K) [IsLocalHom z],
    Function.Surjective z → ∀ w : spec R ⟶ X,
      Function.Injective (P.r w (sp z))

variable (P : Psh X)
variable (c : P.Continuous)

private lemma res_zero {U V W} {u : U ⟶ X} {v : V ⟶ X} {w : W ⟶ X}
    (f : V ⟶ U) (g : W ⟶ V) (k : W ⟶ U)
    (e : f ≫ u = v) (d : k ≫ u = w) (a : g ≫ f = k) (x)
    (h : P.res f e x = 0) : P.res k d x = 0 := by
  subst k
  rw [← P.res_res f g e (show g ≫ v = w by rw [← e]; exact d), h, map_zero]

include c in
public lemma eventually_zero {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {s : InvSystem ℤ ι} {L} {π : ∀ i, L ⟶ s.obj i} (h : s.IsAffineLimit π)
    {Y} (u : Y ⟶ X) (b : ∀ i, s.obj i ⟶ Y) (l : L ⟶ Y)
    (w : ∀ {i j} (a : i ≤ j), s.map a ≫ b i = b j) (e : ∀ i, π i ≫ b i = l)
    (x) (hx : P.r u l x = 0) :
    ∃ i, P.r u (b i) x = 0 := by
  have comp {V W} (f : V ⟶ Y) (g : W ⟶ V) (k : W ⟶ Y) (a : g ≫ f = k) :
      P.res g (congrArg (· ≫ u) a) (P.r u f x) = P.r u k x := by
    subst k; exact P.r_r ..
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j,a,z⟩ := (c h (fun i => b i ≫ u) (l ≫ u)
    (fun a => congrArg (· ≫ u) (w a)) (fun i => congrArg (· ≫ u) (e i))).kill
    (P.r u (b i) x) ((comp _ _ _ (e i)).trans hx)
  exact ⟨j,(comp _ _ _ (w (leOfHom a))).symm.trans z⟩

variable {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed K] [IsAlgClosed Ω]

include c in
private lemma transfer (rig : P.Rigid) {Y} [IsScheme Y] (b : Y ⟶ spec K)
    (u : Y ⟶ X)
    (p : spec K ⟶ Y) (w : p ≫ b = 𝟙 _)
    (g : spec Ω ⟶ Y)
    (spcl : ∃ a b, ptMap g a ⤳ ptMap p b)
    (x) (h : P.r u p x = 0) :
    P.r u g x = 0 := by
  obtain ⟨L⟩ := StrictLocalization.exists_model p
  have sur : Function.Surjective L.q := by
    obtain ⟨z,e⟩ := spec.sp_surjective (L.u ≫ b)
    have : L.q.comp z = RingHom.id K := spec.sp_injective (by
      rw [sp_id, sp_comp, e, ← Category.assoc,L.fac,w])
    exact fun a => ⟨z a,DFunLike.congr_fun this a⟩
  have z : P.r u L.u x = 0 := by
    apply rig _ sur (L.u ≫ u)
    rw [map_zero, r_r]
    change P.r u (sp L.q ≫ L.u) x = 0
    rw [L.fac,h]
  obtain ⟨i,hi⟩ := P.eventually_zero c L.lim u L.b L.u L.comm L.cone x z
  obtain ⟨a,d,e⟩ := spcl
  have hs := (L.et i).smooth
  obtain ⟨v,hv⟩ := hs.locallyFinitePresentation.locallyFiniteType.exists_lift_geom g a
    (e.mem_open (hs.flat.isOpenMap hs.locallyFinitePresentation).isOpen_range (by
      refine ⟨ptMap (sp L.q ≫ L.π i) d,?_⟩
      rw [← ptMap_comp,Category.assoc,L.cone,L.fac]))
  rw [← hv,← P.r_r,hi,map_zero]

private lemma point {B : Type} [CommRing B] [Nontrivial B] [Algebra K B]
    [Algebra.FiniteType K B] :
    ∃ p, p ≫ sp (algebraMap K B) = 𝟙 _ := by
  obtain ⟨I,h⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ I)
  let z := (IsAlgClosed.lift : (B ⧸ I) →ₐ[K] K).comp (Ideal.Quotient.mkₐ _ I)
  exact ⟨sp z.toRingHom, by rw [← sp_comp, ← sp_id]; exact congrArg sp (RingHom.ext z.commutes)⟩

omit [IsAlgClosed K] [IsAlgClosed Ω] in
private lemma spcl {B : Type} [CommRing B] (z : B →+* Ω) (inj : Function.Injective z)
    (p : spec K ⟶ spec B) :
    ∃ a b, ptMap (sp z) a ⤳ ptMap p b := by
  let E := ptSpec (.of ℤ B)
  have all (a : (spec Ω).Pt) (y : (spec B).Pt) :
      E (ptMap (sp z) a) ⤳ E y := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change _ ≤ (E y).asIdeal
    rw [StrictLocal.ker_sp, (RingHom.injective_iff_ker_eq_bot z).symm.mpr inj]
    exact bot_le
  refine ⟨(ptSpec _).symm ⊥,(ptSpec _).symm ⊥, ?_⟩
  have h := (all ((ptSpec _).symm ⊥) (ptMap p ((ptSpec _).symm ⊥))).map E.symm.continuous
  rw [E.symm_apply_apply,E.symm_apply_apply] at h
  exact h

include c in
private lemma project (rig : P.Rigid)
    {Y} [IsScheme Y] (b : Y ⟶ spec K) (u : spec K ⟶ X)
    (p : spec K ⟶ Y) (w : p ≫ b = 𝟙 _)
    (g : spec Ω ⟶ Y)
    (s : ∃ a b, ptMap g a ⤳ ptMap p b)
    (l : spec Ω ⟶ spec K) (e : g ≫ b = l)
    (x : P.val (b ≫ u)) :
    ∃ y, P.r u l y = P.res g (congrArg (· ≫ u) e) x := by
  subst l
  let h : p ≫ b ≫ u = u := congrArg (· ≫ u) w
  let y := P.res p h x
  have he : P.res p h (P.r u b y) = y :=
    (P.res_res _ _ rfl h _).trans
      (by simp only [w,P.res_id])
  have hg : P.r (b ≫ u) g (P.r u b y - x) = 0 := by
    apply P.transfer c rig b _ p w g s
    exact P.res_zero p (𝟙 _) p h rfl rfl _ (by rw [map_sub,he]; exact sub_self _)
  rw [map_sub, P.r_r, sub_eq_zero] at hg
  exact ⟨y,hg⟩

include c in
public theorem algClosed (rig : P.Rigid)
    [Algebra K Ω] (u : spec K ⟶ X) :
    Function.Bijective (P.r u (sp (algebraMap K Ω))) := by
  have pt (i : FG.Idx K Ω) : ∃ p, p ≫ FG.b i = 𝟙 _ :=
    have := i.val.fg_iff_finiteType.mp i.2
    point (K := K) (B := i.val)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i,h⟩ := P.eventually_zero c (FG.lim ..) u FG.b _
      FG.comm FG.cone _ hx
    obtain ⟨p,w⟩ := pt i
    exact (P.res_id _).symm.trans (P.res_zero _ p (𝟙 _) rfl rfl w _ h)
  · intro x
    obtain ⟨i,y,hy⟩ := (c (FG.lim ..) (fun i => FG.b i ≫ u) (_ ≫ u)
      (fun a => congrArg (· ≫ u) (FG.comm a)) (fun i => congrArg (· ≫ u) (FG.cone i))).rep x
    obtain ⟨p,w⟩ := pt i
    rw [← hy]
    have := (FG.lim ..).stage i
    exact P.project c rig _ u p w _ (spcl i.1.val.toRingHom Subtype.val_injective p)
      _ (FG.cone i) y

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh
