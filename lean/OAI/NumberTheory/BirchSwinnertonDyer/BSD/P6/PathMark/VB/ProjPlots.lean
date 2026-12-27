module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProjMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Hyper

/-! # Coordinates on a projective bundle

Given generators indexed by I for E, we get I homogeneous coordinates
on Proj(E). We describe the image of (π,coordinates) functorially by a
condition on complex points. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

namespace BSD.P6.PathMark.VB

variable {I : Type} [Finite I]
variable {X Y : QP ℚ} {E F : VB X}

/-- Read a linear form by evaluation on a list of sections. -/
def row (t : free X I ⟶ E) (x : X.space.All) (ℓ : E.fiber x →ₗ[ℂ] ℂ) (i : I) : ℂ :=
  ℓ ((gen X i ≫ t).value x)

lemma row_comp (t : free X I ⟶ E) (a : E ⟶ F) (x) (ℓ) :
    row (t ≫ a) x ℓ = row t x (ℓ.comp (a.atPt x)) := rfl

lemma row_pull (t : free X I ⟶ E) (u : Y ⟶ X) (y) (ℓ) :
    row (t.pull u) y ℓ = row t (u.hom.allApp y) ℓ := rfl

lemma row_id (I : Type) [Finite I] (x : X.space.All) :
    Function.Bijective (row (𝟙 (free X I)) x) := by
  classical
  have : row (𝟙 (free X I)) x = ⇑((Pi.basisFun ℂ I).constr (M' := ℂ) ℂ).symm :=
    funext fun ℓ => funext fun i => by
      rw [row, Category.comp_id, value_gen]
      rw [Module.Basis.constr_symm_apply,Pi.basisFun_apply]
      rfl
  rw [this]
  exact LinearEquiv.bijective _

lemma row_injective (t : free X I ⟶ E) (x) :
    Function.Injective (row t x) ↔ Function.Surjective (t.atPt x) := by
  rw [← LinearMap.dualMap_injective_iff]
  exact (row_id I x).injective.of_comp_iff (t.atPt x).dualMap

lemma PsShows.coords_iff {t : free X I ⟶ E} {v} (h : PsShows t v) (x) (z) :
    PS.Point.Coords (v.hom.allApp x).pt z ↔
      ∃ e : E.fiber x ≃ₗ[ℂ] ℂ, row t x e = z := by
  constructor
  · rintro ⟨e,d⟩
    refine ⟨(evalIso h.iso x).trans e, funext fun i => ?_⟩
    exact (congrArg e (h.coord x i)).trans (d i)
  · rintro ⟨e,rfl⟩
    exact h.coords x e

lemma coords_iff (x : (QP.ps ℚ I).space.All) (z) :
    PS.Point.Coords x.pt z ↔
      ∃ e : (psHyper I).fiber x ≃ₗ[ℂ] ℂ, row (psQuot I) x e = z :=
  PsShows.coords_iff (v := 𝟙 _) (Carries.refl _) x z

lemma exists_coords (x : (QP.ps ℚ I).space.All) : ∃ z, PS.Point.Coords x.pt z :=
  ⟨_,(coords_iff x _).mpr
    ⟨.ofFinrankEq _ _ ((ps_rank I x).trans (Module.finrank_self ℂ).symm),rfl⟩⟩

lemma range_psQuot (x : (QP.ps ℚ I).space.All) {z} (h : PS.Point.Coords x.pt z)
    (t : I → ℂ) : t ∈ Set.range (row (psQuot I) x) ↔ ∃ c : ℂ, t = c • z := by
  obtain ⟨e,rfl⟩ := (coords_iff x z).mp h
  constructor
  · rintro ⟨ℓ,rfl⟩
    let c := ℓ (e.symm 1)
    have d (v) : ℓ v = c * e v := by
      obtain ⟨a,rfl⟩ := e.symm.surjective v
      rw [e.apply_symm_apply,mul_comm]
      nth_rw 1 [← smul_eq_mul a (ℓ _)]
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    exact ⟨c,funext fun i => d _⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c • e.toLinearMap,rfl⟩

/-- If the projective coordinates lie in the pointwise row spaces,
the universal quotient factors through this bundle. -/
lemma desc_ps {t : free X I ⟶ E} (s : Surj t) (w : X ⟶ QP.ps ℚ I)
    (h : ∀ x z, PS.Point.Coords (w.hom.allApp x).pt z → z ∈ Set.range (row t x)) :
    ∃ p : E ⟶ (psHyper I).pull w, t ≫ p = (psQuot I).pull w := by
  apply s.desc
  intro x v hv
  obtain ⟨z,hz⟩ := exists_coords (w.hom.allApp x)
  obtain ⟨ℓ,g⟩ := h x z hz
  obtain ⟨e,rfl⟩ := (coords_iff _ z).mp hz
  have d : ℓ.comp (t.atPt x) = e.toLinearMap.comp (((psQuot I).pull w).atPt x) :=
    (row_id I x).injective g
  apply e.injective
  rw [map_zero]
  exact (LinearMap.congr_fun d.symm v).trans ((congrArg ℓ hv).trans (map_zero ℓ))

namespace Proj
variable (P : E.Proj) {t : free X I ⟶ E}

lemma exists_display {u : Y ⟶ X} (f : Y ⟶ P.space) (w : f ≫ P.π = u) :
    ∃ (L : VB Y) (p : E.pull u ⟶ L), P.Displays u p f := by
  subst u
  exact ⟨_,_,P.displays_id.pull f⟩

/-- Coordinates given by evaluating the sections t on projective quotients. -/
def Plots (t : free X I ⟶ E) (v : P.space ⟶ QP.ps ℚ I) : Prop :=
  PsShows (t.pull P.π ≫ P.quotient) v

namespace Plots
variable {P} {v : P.space ⟶ QP.ps ℚ I} (h : P.Plots t v)
include h

lemma ps : PsShows (t.pull P.π ≫ P.quotient) v := h

lemma ps_of {u : Y ⟶ X} {L : VB Y} {p : E.pull u ⟶ L} {f : Y ⟶ P.space}
    (d : P.Displays u p f) :
    PsShows (t.pull u ≫ p) (f ≫ v) := by
  obtain ⟨rfl,e,g⟩ := d
  apply PsShows.ofIso e
  rw [Category.assoc,g]
  exact h.ps.pull f

lemma along {Q : F.Proj} {a : E ⟶ F} {f} (g : Q.Along P a f) :
    Q.Plots (t ≫ a) (f ≫ v) :=
  h.ps_of g.shows

lemma over {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) :
    (P.over a ha).Plots (t.pull (X.restrictCounit a ha))
      (P.space.restrictCounit a ha ≫ v) :=
  h.ps_of (P.overShows a ha)

lemma ext (s : Surj t) {f g : Y ⟶ P.space} (w : f ≫ P.π = g ≫ P.π)
    (e : f ≫ v = g ≫ v) : f = g := by
  obtain ⟨L,p,d⟩ := P.exists_display f w
  obtain ⟨M,q,d'⟩ := P.exists_display g rfl
  have a := h.ps_of d
  rw [e] at a
  have b := h.ps_of d'
  refine d.unique P.universal (d'.ofIso (a.iso ≪≫ b.iso.symm) ?_)
  have := (s.pull (g ≫ P.π)).epi
  rw [← cancel_epi (t.pull (g ≫ P.π)), Iso.trans_hom, ← Category.assoc, ← Category.assoc,
    a.iso_comm, Iso.symm_hom, Iso.comp_inv_eq,b.iso_comm]

lemma lift_iff (s : Surj t) (u : Y ⟶ X) (w : Y ⟶ QP.ps ℚ I) :
    (∃ f, f ≫ P.π = u ∧ f ≫ v = w) ↔
      ∀ y z, PS.Point.Coords (w.hom.allApp y).pt z →
        z ∈ Set.range (row t (u.hom.allApp y)) := by
  constructor
  · rintro ⟨f,rfl,rfl⟩ y z g
    obtain ⟨e,rfl⟩ := ((h.ps.pull f).coords_iff y z).mp g
    exact ⟨e.toLinearMap.comp (P.quotient.atPt (f.hom.allApp y)),rfl⟩
  · intro g
    obtain ⟨p,c⟩ := desc_ps (s.pull u) w g
    have sp := Surj.of_comp (t.pull u) (c.symm ▸ (ps_surj I).pull w)
    obtain ⟨f,d⟩ := P.universal.lift u p ((ps_rank I).pull w) sp
    exact ⟨f,d.base,(h.ps_of d).unique (c.symm ▸ Carries.refl _)⟩

end Plots

lemma exists_plots (s : Surj t) : ∃ v, P.Plots t v :=
  ps_lift P.line ((s.pull P.π).comp P.surj)

def plot (s : Surj t) : P.space ⟶ QP.ps ℚ I := (P.exists_plots s).choose

lemma plot_spec (s : Surj t) : P.Plots t (P.plot s) := (P.exists_plots s).choose_spec

end Proj

/-! ### Two blocks of coordinates -/

variable {r s : ℕ} (t : free X (Fin r) ⟶ E) (v : free X (Fin s) ⟶ F)

def blocks : free X (Fin (r+s)) ⟶ E.prod F :=
  write (Fin.append (fun i => gen _ i ≫ t ≫ inl E F) (fun i => gen _ i ≫ v ≫ inr E F))

lemma row_blocks (x) (ℓ : E.fiber x × F.fiber x →ₗ[ℂ] ℂ) :
    row (blocks t v) x ℓ =
      Fin.append (row t x (ℓ.comp (LinearMap.inl ..))) (row v x (ℓ.comp (LinearMap.inr ..))) := by
  funext i
  cases i using Fin.addCases with
  | left => rw [Fin.append_left,row,blocks,gen_write,Fin.append_left]; rfl
  | right => rw [Fin.append_right,row,blocks,gen_write,Fin.append_right]; rfl

lemma append_eq {p p' : Fin r → ℂ} {q q' : Fin s → ℂ} :
    Fin.append p q = Fin.append p' q' ↔ p = p' ∧ q = q' :=
  ⟨fun h => ⟨funext fun i => by simpa using congrFun h (i.castAdd s),
    funext fun i => by simpa using congrFun h (i.natAdd r)⟩, by rintro ⟨rfl,rfl⟩; rfl⟩

variable {t v} in
lemma Surj.blocks (ht : Surj t) (hv : Surj v) : Surj (blocks t v) := by
  intro x
  apply (row_injective ..).mp
  intro ℓ ℓ' h
  rw [row_blocks,row_blocks,append_eq] at h
  exact LinearMap.prod_ext ((row_injective ..).mpr (ht x) h.1) ((row_injective ..).mpr (hv x) h.2)

lemma range_blocks (x) (p q) :
    Fin.append p q ∈ Set.range (row (blocks t v) x) ↔
      p ∈ Set.range (row t x) ∧ q ∈ Set.range (row v x) := by
  constructor
  · rintro ⟨ℓ,h⟩
    rw [row_blocks,append_eq] at h
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    refine ⟨i.coprod j, ?_⟩
    rw [row_blocks, LinearMap.coprod_inl, LinearMap.coprod_inr]

lemma row_blocks_fst (x) (ℓ) :
    row (blocks t v ≫ fst E F) x ℓ = Fin.append (row t x ℓ) 0 := by
  rw [row_comp]
  refine (row_blocks t v x (ℓ.comp (LinearMap.fst ..))).trans ?_
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
    LinearMap.comp_zero]
  rfl

lemma row_blocks_snd (x) (ℓ) :
    row (blocks t v ≫ snd E F) x ℓ = Fin.append 0 (row v x ℓ) := by
  rw [row_comp]
  refine (row_blocks t v x (ℓ.comp (LinearMap.snd ..))).trans ?_
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
    LinearMap.comp_zero]
  rfl

lemma range_blocks_fst (x) (p q) :
    Fin.append p q ∈ Set.range (row (blocks t v ≫ fst E F) x) ↔
      p ∈ Set.range (row t x) ∧ q = 0 := by
  simp only [Set.mem_range,row_blocks_fst,append_eq,exists_and_right]
  rw [eq_comm (a := 0)]

lemma range_blocks_snd (x) (p q) :
    Fin.append p q ∈ Set.range (row (blocks t v ≫ snd E F) x) ↔
      p = 0 ∧ q ∈ Set.range (row v x) := by
  simp only [Set.mem_range,row_blocks_snd,append_eq,exists_and_left]
  rw [eq_comm (a := 0)]

namespace Proj.Plots

variable {P : E.Proj}

/-- Rule for transforming coordinates: check that whenever a linear form
reads to the given coordinates under the first list, it reads to
the desired coordinates under the second. -/
lemma coords_of {J : Type} [Finite J] {t : free X I ⟶ E} {v} (h : P.Plots t v)
    {s : free X J ⟶ E} {w} (g : P.Plots s w)
    (y : P.space.space.All) (p q)
    (d : ∀ ℓ, row t (P.π.hom.allApp y) ℓ = p → row s (P.π.hom.allApp y) ℓ = q)
    (c : PS.Point.Coords (v.hom.allApp y).pt p) :
    PS.Point.Coords (w.hom.allApp y).pt q := by
  obtain ⟨e,b⟩ := (h.ps.coords_iff y p).mp c
  exact (g.ps.coords_iff y q).mpr ⟨e,d (e.toLinearMap.comp (P.quotient.atPt y)) b⟩

lemma lift_blocks {E : VB (QP.ps ℚ I)} {P : E.Proj}
    {t : free _ (Fin (r+s)) ⟶ E} {v} (h : P.Plots t v) (ht : Surj t)
    (u : Y ⟶ QP.ps ℚ I) (w : Y ⟶ QP.ps ℚ (Fin (r+s)))
    {D : (I → ℂ) → (Fin r → ℂ) → (Fin s → ℂ) → Prop}
    (hD : ∀ (x : (QP.ps ℚ I).space.All) z p q, PS.Point.Coords x.pt z →
      (Fin.append p q ∈ Set.range (row t x) ↔ D z p q)) :
    (∃ f, f ≫ P.π = u ∧ f ≫ v = w) ↔
      ∀ y z p q, PS.Point.Coords (u.hom.allApp y).pt z →
        PS.Point.Coords (w.hom.allApp y).pt (Fin.append p q) →
          D z p q := by
  rw [h.lift_iff ht]
  refine ⟨fun g y z p q a b => (hD _ _ _ _ a).mp (g y _ b), ?_⟩
  intro g y a
  obtain ⟨z,hz⟩ := exists_coords (u.hom.allApp y)
  rw [← Fin.append_castAdd_natAdd (f := a), hD _ _ _ _ hz]
  exact g y z _ _ hz

end Proj.Plots

/-! ### Reading across a free block -/

open scoped Matrix

lemma row_matrix {I J : Type} [Fintype I] [Fintype J] (x)
    (a : free X J ⟶ free X I) (M : Matrix J I ℂ)
    (h : ∀ v : J → ℂ, (a.atPt x v : I → ℂ) = Mᵀ *ᵥ v)
    (ℓ : (I → ℂ) →ₗ[ℂ] ℂ) :
    row a x ℓ = M *ᵥ row (𝟙 (free X I)) x ℓ := by
  classical
  funext j
  rw [row, comp_value, value_gen,h,Matrix.mulVec_single_one]
  change ℓ (M j) = ∑ i, M j i * row _ _ _ i
  conv_lhs => rw [← (Pi.basisFun ℂ I).sum_repr (M j), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.basisFun_repr,Pi.basisFun_apply,row,Category.comp_id,value_gen]
  rfl

lemma row_pull_blocks {n : ℕ} (u : Y ⟶ X)
    (a : free Y (Fin n) ⟶ free Y (Fin r)) (y)
    (M : Matrix (Fin n) (Fin r) ℂ)
    (h : ∀ p : Fin n → ℂ, (a.atPt y p : Fin r → ℂ) = Mᵀ *ᵥ p)
    (ℓ : ((Fin r → ℂ) × (F.pull u).fiber y) →ₗ[ℂ] ℂ) (p q)
    (d : row ((blocks (𝟙 (free X (Fin r))) v).pull u) y ℓ = Fin.append p q) :
    row ((blocks (𝟙 (free X (Fin n))) v).pull u ≫ a.prod (𝟙 (F.pull u))) y ℓ =
      Fin.append (M *ᵥ p) q := by
  rw [row_pull, row_blocks, append_eq] at d
  obtain ⟨rfl,rfl⟩ := d
  rw [row_comp, row_pull, row_blocks, append_eq]
  refine ⟨row_matrix y a M h (ℓ.comp (LinearMap.inl ..)), ?_⟩
  refine congrArg (row v _) (LinearMap.ext fun w => ?_)
  exact congrArg (fun z => ℓ (z,w)) ((a.atPt y).map_zero)

end BSD.P6.PathMark.VB

end OAI.NumberTheory.BirchSwinnertonDyer
