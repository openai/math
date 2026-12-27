module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteIce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AbsoluteEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeSpan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerKummer

/-!
# Global Lie coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

open Hodge
section
variable {p : Nat.Primes} (L : Base p)
  {C : Context} {K : Type} [Field K] [NumberField K]
  (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

def ice : Playback P j (deRham L) (readF L C) where
  tone := frost L P j
  scale := frost_scale L P j
  input := snow L P j
  free := snow_free L P j
  geo f τ := snow_geo L P j τ f
  read V _ τ x u := by
    have h := snow_read L P j τ V x u
    rw [← lie_toFinite] at h
    exact h

theorem ice_complete (h : Nat.card (K →ₐ[ℚ] L) = finrank ℚ K) :
    (ice L P j).Complete := fun V _ => snow_spans L P j V h

end

variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

  {p : Nat.Primes} (L : Base p)

section
variable (C)

abbrev refines (C : Context) {X Y : Pool C → Raw C.R.AQ} (f : ∀ P, X P ⟶ Y P) :=
  C.R.W.plotAQ.Shows (.basic 0) (fun P => C.R.paletteAQ.live P.supp) f

lemma shows_sky (V : GS ℚ) [V.IsSplitSemiAV] (x) :
    refines C (fun P => (sky P j V).col x) := by
  induction x using lie_induction with
  | extend x =>
    simp only [sky_extend]
    exact (shows_lie C _).col x
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | smul z x hx =>
    simp only [← Inlet.smul]
    exact (shows_alphaHom C _).comp hx

lemma shows_window (x) : refines C (fun P => (a.window P j).col x) :=
  (shows_sky C j a.Y (a.u.lie x)).comp (a.shown_jKer C j).p.rational

lemma shows_pane (u) : refines C (fun P => a.pane P j u) := by
  obtain ⟨v,e⟩ := a.extend_row u
  let c := Module.finBasis ℚ a.Y.Lie
  simp only [a.pane_eq _ _ e,skyRow_formula _ _ _ c]
  have r := (shows_lie C a.Y.emptyMotive).row
  exact (a.shown_jKer C j).i.rational.comp
    (Plot.Shows.sum _ (r 0).good.col (r 0).good.row
      (fun _ _ => (r _).comp (shows_alphaHom C _)))

end


open scoped TensorProduct

variable [G.IsSplitSemiAV] [H.IsSplitSemiAV]

theorem arch_strict : (complex P j).Strict a True :=
  (complex P j).strict a (fun _ => complex_complete P j)
    (prism_orth P j) (fun _ => prism_sum P j) (by
      intro X _
      rw [← LinearMap.range_eq_top,eq_top_iff,← X.span_lattice_complex,Submodule.span_le]
      intro x hx
      refine ⟨(1 : ℂ) ⊗ₜ[ℤ] (⟨x,hx⟩ : X.lattice),?_⟩
      change X.lattice.subtype.liftBaseChange ℂ _ = _
      rw [LinearMap.liftBaseChange_tmul,one_smul]
      rfl)

theorem ice_strict : (ice L P j).Strict a (Split K L) :=
  (ice L P j).strict a (ice_complete L P j)
    (fun _ _ h => Timbre.split_orth _ _ _ _ h)
    (frost_total L P j) (fun X _ =>
      (X.lieChart L).surjective.comp (Tangent.mk_surjective _ _))


section
variable (X : GS L) [X.IsSplitSemiAV]

def LogWitness (c : GalAbs L → X.Tp p) (b : Periods p (X.VpRep p))
    (d : DR L (X.VpRep p)) : Prop :=
  Primitive .cris L (X.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) b ∧
  Periods.phi p (X.VpRep p) b = b ∧
  b + d.val ∈ Periods.fil p (X.VpRep p) 0

structure KummerLift (x : X.bounded) : Prop where
  exists_c : ∃ c, X.IsKummer p x.val c
  witness (c) (h : X.IsKummer p x.val c) : ∃ b d, LogWitness L X c b d
  period (c) (h : X.IsKummer p x.val c) (b d) (w : LogWitness L X c b d) :
    (deRham L).period _ d = X.padicLog x

theorem kummerLift (x) : KummerLift L X x where
  exists_c := by
    obtain ⟨c,h⟩ := X.exists_isKummer p x.val; exact ⟨c,h⟩
  witness c h := by
    obtain ⟨b,g,i,d,_,m⟩ := X.hasLog L x c h
    exact ⟨b,d,g,i,m⟩
  period c h b d w := by
    change X.lieChart L (Tangent.mk _ _ d) = _
    apply (X.lieChart L).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact ((X.hasLog L x c h).unique ⟨b,w.1,w.2.1,d,rfl,w.2.2⟩
      (X.lieComparison L).noCrisFixed).symm
end


structure LiftReading (σ : K →ₐ[ℚ] L) (x : (G.bc σ.toRingHom).bounded) : Prop
    extends KummerLift L (G.bc σ.toRingHom) x where
  conclusion (c) (h : (G.bc σ.toRingHom).IsKummer p x.val c) (b d)
      (w : LogWitness L (G.bc σ.toRingHom) c b d) :
    ((ice L P j).bell a σ).col d ≫ (readF L C).map (a.proj P j).rational =
      ((ice L P j).key a σ).col ((G.bc σ.toRingHom).padicLog x)

theorem lift_reading (σ x) : LiftReading a P j L σ x :=
  ⟨kummerLift L _ _, fun c h b d w =>
    ((ice L P j).bell_proj a σ d).trans
      (congrArg _ ((kummerLift L _ _).period c h b d w))⟩

/-! ## Functoriality -/

lemma arch_detect {U : Raw C.R.A} {f g : a.homology P j ⟶ U}
    (h : ∀ σ x, ((complex P j).bell a σ).col x ≫ f.real =
      ((complex P j).bell a σ).col x ≫ g.real) : f = g :=
  (Raw.faithful_baseChange _ C.R.W.aAQ_injective).map_injective
    ((Raw.faithful_baseChange _ C.R.W.archAQ_injective).map_injective
      ((a.arch_strict P j).spans True.intro h))


structure Carries (f : G ⟶ H)
    (d : a.homology P j ⟶ b.homology P j) (q : a.quotient P j ⟶ b.quotient P j) : Prop where
  proj : d ≫ b.proj P j = a.proj P j ≫ q
  lie x : (a.window P j).col x ≫ q.rational = (b.window P j).col (f.lie x)
  arch σ x : ((complex P j).bell a σ).col x ≫ d.real =
    ((complex P j).bell b σ).col (betti.map (f.bc σ.toRingHom) x)
  finite {p : Nat.Primes} (L : Base p) σ x :
    ((ice L P j).bell a σ).col x ≫ (readF L C).map d.rational =
    ((ice L P j).bell b σ).col ((deRham L).map (f.bc σ.toRingHom) x)

lemma carries_res {f : G ⟶ H} {g : a.Y.HomOver b.Y K} (h : a.u ≫ g = f ≫ b.u) :
    Carries a b P j f (a.resD b P j g) (a.resJ b P j g) where
  proj := res_proj ..
  lie := a.window_naturality b P j f g h
  arch σ := (complex P j).natural a b σ f g h
  finite L σ := (ice L P j).natural a b σ f g h

lemma res_factors {f : G ⟶ H} {g : a.Y.HomOver b.Y K} (h : a.u ≫ g = f ≫ b.u) :
    a.resD b P j g ≫ (b.dKer P j).i = (a.dKer P j).i ≫ geoD P j g := by
  apply arch_detect
  exact fun _ _ => congrArg _ ((complex P j).factors a b f g h (complex_complete P j))


lemma carries_id : Carries a a P j (𝟙 _) (𝟙 _) (𝟙 _) where
  proj := by rw [Category.comp_id,Category.id_comp]
  lie x := by unfold Proj.Hom.rational; rw [CategoryTheory.Functor.map_id,Category.comp_id]; rfl
  arch σ x := by
    unfold Proj.Hom.real Proj.Hom.rational Proj.Hom.toReal
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id]
    exact congrArg _ (betti.id _ x).symm
  finite L σ x := by
    unfold Proj.Hom.rational
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id]
    exact congrArg _ ((deRham L).id _ x).symm

section
variable {a b P j}
  {f : G ⟶ H} {d} {q}

lemma Carries.unique (h : Carries a b P j f d q) {d' q'}
    (k : Carries a b P j f d' q') : d = d' ∧ q = q' := by
  have e : d = d' := arch_detect a P j fun σ x => (h.arch σ x).trans (k.arch σ x).symm
  refine ⟨e,?_⟩
  rw [← Category.id_comp q, ← Category.id_comp q', ← a.sec_proj P j, Category.assoc,
      Category.assoc,← h.proj,e,k.proj]

lemma Carries.comp (h : Carries a b P j f d q)
    {T : GS K} [T.IsSplitSemiAV] {c : Ambient ℚ T} {g : H ⟶ T} {d' q'}
    (k : Carries b c P j g d' q') :
    Carries a c P j (f ≫ g) (d ≫ d') (q ≫ q') where
  proj := by rw [Category.assoc,k.proj,← Category.assoc,h.proj,Category.assoc]

  lie x := by rw [rat_comp,← Category.assoc,h.lie,k.lie]; rfl
  arch σ x := by
    have re : (d ≫ d').real = d.real ≫ d'.real :=
      (Raw.baseChange _ ⋙ Raw.baseChange _).map_comp _ _
    rw [re,← Category.assoc,h.arch,k.arch,← Sound.comp]; rfl
  finite L σ x := by
    rw [rat_comp,Functor.map_comp,← Category.assoc,h.finite,k.finite,← Sound.comp]; rfl

end

/-! ## Statement -/

variable (C)

/-- Lie coordinates simultaneously for all split semiabelian varieties. -/
structure Absolute (C : Context) (j : K →ₐ[ℚ] AlgebraicClosure ℚ) : Prop where
  scalar (k) : refines C (fun P => (color P j).scalar k)
  unit (P : Pool C) : (color P j).scalar 1 = 𝟙 _
  coordinates (P : Pool C) (G : GS K) [G.IsSplitSemiAV] :
    ((G.ambient ℚ).window P j).Full
  col (G : GS K) [G.IsSplitSemiAV] (x) :
    refines C (fun P => ((G.ambient ℚ).window P j).col x)
  row (G : GS K) [G.IsSplitSemiAV] (u) :
    refines C (fun P => (G.ambient ℚ).pane P j u)
  split p : ∃ L : Base p, Split K L
  arch (P : Pool C) (G : GS K) [G.IsSplitSemiAV] :
    (complex P j).Strict (G.ambient ℚ) True
  finite (P : Pool C) (G : GS K) [G.IsSplitSemiAV] {p : Nat.Primes} (L : Base p) :
    (ice L P j).Strict (G.ambient ℚ) (Split K L)

  logarithm (P : Pool C) (G : GS K) [G.IsSplitSemiAV] {p : Nat.Primes}
    (L : Base p) σ x : LiftReading (G.ambient ℚ) P j L σ x
  natural {G H : GS K} [G.IsSplitSemiAV] [H.IsSplitSemiAV] (f : G ⟶ H) :
    ∃ d q, Shows C d ∧ Shows C q ∧
      ∀ P, Carries (G.ambient ℚ) (H.ambient ℚ) P j f (d P) (q P)

theorem absolute : Absolute C j where
  scalar _ := shows_alphaHom C _
  unit P := color_one P j
  coordinates _ _ _ := window_full ..
  col _ _ := shows_window _ _ _
  row _ _ := shows_pane _ _ _
  split := exists_split K
  arch _ _ _ := arch_strict ..
  finite _ _ _ _ _ := ice_strict ..
  logarithm _ _ _ _ _ := lift_reading _ _ _ _
  natural f := by
    obtain ⟨g,h⟩ := exists_ambient_map ℚ f
    exact ⟨_,_, shows_resD _ _ C j (g.bc _), shows_resJ _ _ C j (g.bc _),
      fun _ => carries_res _ _ _ _ h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
