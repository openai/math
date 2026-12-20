module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Map
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sections
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Pointwise

/-!
# Maps of associated sheaves

* `Coord.HasMatrix` iff stalkwise; tests for exactness etc.
* `Rep`: correspondence, uniqueness of representations.
* `A.pullSheafMap`, `Hom.sheaf` in coordinates.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix

namespace TB

variable {X Y : Scheme.{0}} {M N P : X.Mod} {i j k : Type}

namespace Coord
variable [Fintype i] {c : Coord i M} {d : Coord j N}
  {F F' : Matrix j i X.R0} {u w : M.Hom N}

lemma HasMatrix.schemeId (h : c.HasMatrix d u F) :
    c.HasMapMatrix d ((ModSh.Map.schemeId M).postcomp u) F := by
  intro s
  rw [r0_id]
  exact h s

lemma hasMatrix_iff :
    c.HasMatrix d u F ↔
      ∀ (p : X.GeomPt) v, d.stalk p (u p.center v) = F.map p.r0 *ᵥ c.stalk p v := by
  constructor
  · intro h p v
    obtain ⟨s,_,rfl⟩ := M.exists_regAt v
    have q := congrArg (fun z ↦ p.r0 ∘ z) (h s)
    rw [eval_raw,rmap_mulVec,eval_raw] at q
    exact q
  · intro h s
    exact R0.vec_ext fun p ↦ by rw [eval_raw,rmap_mulVec,eval_raw]; exact h p _

lemma HasMatrix.stalk (h : c.HasMatrix d u F) (p : X.GeomPt) (v) :
    d.stalk p (u p.center v) = F.map p.r0 *ᵥ c.stalk p v :=
  hasMatrix_iff.mp h p v

lemma HasMatrix.vec (h : c.HasMatrix d u F) (s : M.Sections) :
    d.vec (u.sections s) = F *ᵥ c.vec s := h (fun x ↦ s x ())

lemma HasMatrix.unique_hom (h : c.HasMatrix d u F) (h' : c.HasMatrix d w F)
    (hd : d.IsBC) : u = w := by
  ext x v
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  exact hd.injective p ((h.stalk p v).trans (h'.stalk p v).symm)

lemma IsBC.ext_matrix (hc : c.IsBC)
    (h : ∀ s, F *ᵥ c.raw s = F' *ᵥ c.raw s) : F = F' :=
  hc.ext_map_matrix (𝟙 X) (fun s ↦ by rw [r0_id]; exact h s)

lemma HasMatrix.unique (h : c.HasMatrix d u F) (h' : c.HasMatrix d u F')
    (hc : c.IsBC) : F = F' :=
  h.schemeId.unique h'.schemeId hc

lemma IsBC.exists_matrix (hc : c.IsBC) (d : Coord j N) (u : M.Hom N) :
    ∃ F, c.HasMatrix d u F := by
  obtain ⟨F,h⟩ := hc.exists_map_matrix d ((ModSh.Map.schemeId M).postcomp u)
  refine ⟨F,fun s ↦ ?_⟩
  specialize h s
  rw [r0_id] at h
  exact h

lemma hasMatrix_id [DecidableEq i] (c : Coord i M) : c.HasMatrix c (ModSh.Hom.id M) 1 :=
  fun _ ↦ (one_mulVec _).symm

lemma HasMatrix.comp [Fintype j] {e : Coord k P} {v : N.Hom P} {G}
    (h : d.HasMatrix e v G) (h' : c.HasMatrix d u F) :
    c.HasMatrix e (v.comp u) (G * F) := by
  intro s
  rw [← Matrix.mulVec_mulVec, ← h' s, ← h]
  rfl

namespace HasMatrix

section Local
variable (h : c.HasMatrix d u F) (hc : c.IsBC) (hd : d.IsBC) (p : X.GeomPt)
include h hc hd

lemma stalk_injective_iff :
    Function.Injective (u p.center) ↔ Function.Injective (F.map p.r0).mulVec :=
  ((hc p).ff_injective_iff (hd p) p.faithfullyFlat_ofOs
    (u p.center) (mulVecLin _) (fun v ↦ (h.stalk p v).symm)).symm

lemma stalk_surjective_iff :
    Function.Surjective (u p.center) ↔ Function.Surjective (F.map p.r0).mulVec :=
  ((hc p).ff_surjective_iff (hd p) p.faithfullyFlat_ofOs
    (u p.center) (mulVecLin _) (fun v ↦ (h.stalk p v).symm)).symm

lemma stalk_bijective_iff :
    Function.Bijective (u p.center) ↔ Function.Bijective (F.map p.r0).mulVec :=
  ((hc p).ff_bijective_iff (hd p) p.faithfullyFlat_ofOs
    (u p.center) (mulVecLin _) (fun v ↦ (h.stalk p v).symm)).symm

lemma stalk_range_iff (w : N p.center) :
    (∃ v, u p.center v = w) ↔ ∃ v, F.map p.r0 *ᵥ v = d.stalk p w :=
  ((hc p).ff_range_iff (hd p) p.faithfullyFlat_ofOs
    (u p.center) (mulVecLin _) (fun v ↦ (h.stalk p v).symm) w).symm

end Local

lemma injective_iff (h : c.HasMatrix d u F) (hc : c.IsBC) (hd : d.IsBC) :
    (∀ x : X, Function.Injective (u x)) ↔ Function.Injective F.mulVec := by
  rw [R0.injective_iff, OverPoint.center_surjective.forall]
  exact forall_congr' (h.stalk_injective_iff hc hd)

lemma surjective_iff [Fintype j] (h : c.HasMatrix d u F) (hc : c.IsBC) (hd : d.IsBC) :
    (∀ x : X, Function.Surjective (u x)) ↔ Function.Surjective F.mulVec := by
  rw [R0.surjective_iff, OverPoint.center_surjective.forall]
  exact forall_congr' (h.stalk_surjective_iff hc hd)

lemma bijective_iff [Fintype j] (h : c.HasMatrix d u F) (hc : c.IsBC) (hd : d.IsBC) :
    (∀ x : X, Function.Bijective (u x)) ↔ F.IsEquiv := by
  rw [R0.isEquiv_iff, OverPoint.center_surjective.forall]
  exact forall_congr' (h.stalk_bijective_iff hc hd)

variable [Fintype j] {e : Coord k P} {v : N.Hom P} {G : Matrix k j X.R0}

lemma stalk_exact_iff (h : c.HasMatrix d u F) (h' : d.HasMatrix e v G)
    (hc : c.IsBC) (hd : d.IsBC) (he : e.IsBC) (p : X.GeomPt) :
    Exact (u p.center) (v p.center) ↔ Exact (F.map p.r0).mulVec (G.map p.r0).mulVec :=
  ((hc p).ff_exact_iff (hd p) p.faithfullyFlat_ofOs
    (u p.center) (mulVecLin _) (fun z ↦ (h.stalk p z).symm) (he p)
    (v p.center) (mulVecLin _) (fun z ↦ (h'.stalk p z).symm)).symm

lemma exact_iff (h : c.HasMatrix d u F) (h' : d.HasMatrix e v G)
    (hc : c.IsBC) (hd : d.IsBC) (he : e.IsBC) :
    (∀ x : X, Exact (u x) (v x)) ↔ Exact F.mulVec G.mulVec := by
  rw [R0.exact_iff, OverPoint.center_surjective.forall]
  exact forall_congr' (h.stalk_exact_iff h' hc hd he)

end HasMatrix
end Coord

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  {c : Coord i M} {d : Coord j N} {A : X.TB i} {B : X.TB j} {F : Matrix j i X.R0}

lemma Coord.HasMatrix.hom {u : M.Hom N}
    (h : c.HasMatrix d u F) (ha : A.Rep c) (hb : B.Rep d) :
    A.Hom B F :=
  pull_id A ▸ h.schemeId.hom ha hb

lemma Coord.HasMatrix.iso {e : M.Equiv N}
    (h : c.HasMatrix d e.toHom F) (ha : A.Rep c) (hb : B.Rep d) :
    A.Iso B F :=
  ⟨h.hom ha hb, (h.bijective_iff ha.bc hb.bc).mp fun x ↦ (e x).bijective⟩

lemma Rep.toHom (ha : A.Rep c) (hb : B.Rep d) (h : A.Hom B F) :
    ∃ u : M.Hom N, c.HasMatrix d u F := by
  obtain ⟨v,hv⟩ := ha.toMap hb (f := 𝟙 X) (F := F) (by rwa [pull_id])
  let bc := ModSh.Map.isBC_schemeId M
  refine ⟨bc.lift v,fun s ↦ ?_⟩
  have e : (bc.lift v).rawMap s = v.rawMap s :=
    funext (fun x ↦ bc.lift_apply v x (s x))
  rw [e,hv s,r0_id]; rfl

lemma Rep.toEquiv (ha : A.Rep c) (hb : B.Rep d) (h : A.Iso B F) :
    ∃ e : M.Equiv N, c.HasMatrix d e.toHom F := by
  obtain ⟨u,e⟩ := ha.toHom hb h.hom
  exact ⟨.ofBijective u ((e.bijective_iff ha.bc hb.bc).mpr h.equiv),e⟩

lemma Rep.isomorphic_iff (ha : A.Rep c) (hb : B.Rep d) :
    A.Isomorphic B ↔ Nonempty (M.Equiv N) := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨(ha.toEquiv hb h).choose⟩
  · rintro ⟨e⟩
    obtain ⟨F,h⟩ := ha.bc.exists_matrix d e.toHom
    exact (h.iso ha hb).isomorphic

/-- Compare a representation to the chosen one. -/
def Rep.equiv (ha : A.Rep c) : M.Equiv A.sheaf :=
  (ha.toEquiv ha.neutral.rep A.iso_id).choose

lemma Rep.hasMatrix_equiv (ha : A.Rep c) :
    c.HasMatrix A.coords ha.equiv.toHom 1 :=
  (ha.toEquiv ha.neutral.rep A.iso_id).choose_spec

lemma Rep.coord_equiv (ha : A.Rep c) (s) :
    A.coord (ha.equiv.toHom.rawMap s) = c.raw s :=
  (ha.hasMatrix_equiv s).trans (one_mulVec _)

lemma Neutral.isomorphic_iff (ha : A.Neutral) (hb : B.Neutral) :
    A.Isomorphic B ↔ Nonempty (A.sheaf.Equiv B.sheaf) :=
  ha.rep.isomorphic_iff hb.rep

lemma Hom.hasMatrix (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) :
    A.coords.HasMatrix B.coords h.sheaf F :=
  Classical.epsilon_spec (ha.rep.toHom hb.rep h)

lemma Hom.coord_sheaf (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) (s) :
    B.coord (h.sheaf.rawMap s) = F *ᵥ A.coord s := h.hasMatrix ha hb s

lemma Hom.vec_sheaf (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) (s) :
    B.vec (h.sheaf.sections s) = F *ᵥ A.vec s := (h.hasMatrix ha hb).vec s

lemma Neutral.exists_hom (ha : A.Neutral) (hb : B.Neutral) (u : A.sheaf.Hom B.sheaf) :
    ∃ F, ∃ h : A.Hom B F, h.sheaf = u := by
  obtain ⟨F,e⟩ := ha.bc.exists_matrix B.coords u
  let h := e.hom ha.rep hb.rep
  exact ⟨_,h,(h.hasMatrix ha hb).unique_hom e hb.bc⟩

lemma Neutral.sheaf_inj (ha : A.Neutral) (hb : B.Neutral) {G}
    (h : A.Hom B F) (k : A.Hom B G) (e : h.sheaf = k.sheaf) : F = G :=
  (h.hasMatrix ha hb).unique (e.symm ▸ (k.hasMatrix ha hb)) ha.bc

lemma Neutral.sheaf_id (ha : A.Neutral) :
    A.hom_id.sheaf = ModSh.Hom.id _ :=
  (A.hom_id.hasMatrix ha ha).unique_hom (Coord.hasMatrix_id _) ha.bc

lemma Hom.sheaf_mul [Fintype k] [DecidableEq k] {C : X.TB k} {G}
    (hg : B.Hom C G) (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) (hc : C.Neutral) :
    (hg.mul h).sheaf = hg.sheaf.comp h.sheaf :=
  ((hg.mul h).hasMatrix ha hc).unique_hom ((hg.hasMatrix hb hc).comp (h.hasMatrix ha hb)) hc.bc

lemma Hom.sheaf_injective_iff (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) :
    (∀ x, Function.Injective (h.sheaf x)) ↔ Function.Injective F.mulVec :=
  (h.hasMatrix ha hb).injective_iff ha.bc hb.bc

lemma Hom.sheaf_surjective_iff (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) :
    (∀ x, Function.Surjective (h.sheaf x)) ↔ Function.Surjective F.mulVec :=
  (h.hasMatrix ha hb).surjective_iff ha.bc hb.bc

lemma Hom.sheaf_bijective_iff (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) :
    (∀ x, Function.Bijective (h.sheaf x)) ↔ F.IsEquiv :=
  (h.hasMatrix ha hb).bijective_iff ha.bc hb.bc

lemma Hom.sheaf_exact_iff [Fintype k] [DecidableEq k] {C : X.TB k} {G}
    (h : A.Hom B F) (hg : B.Hom C G) (ha : A.Neutral) (hb : B.Neutral) (hc : C.Neutral) :
    (∀ x, Exact (h.sheaf x) (hg.sheaf x)) ↔ Exact F.mulVec G.mulVec :=
  (h.hasMatrix ha hb).exact_iff (hg.hasMatrix hb hc) ha.bc hb.bc hc.bc

def Iso.equivSheaf (h : A.Iso B F) (ha : A.Neutral) : A.sheaf.Equiv B.sheaf :=
  .ofBijective h.hom.sheaf
    ((h.hom.sheaf_bijective_iff ha (h.isomorphic.neutral ha)).mpr h.equiv)

lemma Iso.equivSheaf_toHom (h : A.Iso B F) (ha : A.Neutral) :
    (h.equivSheaf ha).toHom = h.hom.sheaf := rfl

def Isomorphic.equivSheaf (h : A.Isomorphic B) (ha : A.Neutral) :
    A.sheaf.Equiv B.sheaf :=
  ((ha.isomorphic_iff (h.neutral ha)).mp h).some

namespace Neutral

lemma hasMatrix_pull (ha : A.Neutral) (f : Y ⟶ X) :
    A.coords.HasMapMatrix (A.pull f).coords (A.pullSheafMap f) 1 :=
  Classical.epsilon_spec (ha.rep.toMap (ha.pull f).rep (A.pull f).hom_id)

lemma coord_pull (ha : A.Neutral) (f : Y ⟶ X) (s) :
    (A.pull f).coord ((A.pullSheafMap f).rawMap s) = f.r0 ∘ A.coord s :=
  (ha.hasMatrix_pull f s).trans (one_mulVec _)

lemma isBC_pull (ha : A.Neutral) (f : Y ⟶ X) : (A.pullSheafMap f).IsBC :=
  ((ha.hasMatrix_pull f).isBC_iff ha.bc (ha.pull f).bc).mpr isEquiv_one

/-- Comparison to the canonical pullback. -/
def pb (ha : A.Neutral) (f : Y ⟶ X) :
    (A.sheaf.pb f).Equiv (A.pull f).sheaf :=
  (ha.isBC_pull f).pbEquiv

lemma pb_unit (ha : A.Neutral) (f : Y ⟶ X) (y : Y) (v) :
    ha.pb f y (A.sheaf.unit f y v) = A.pullSheafMap f y v :=
  (ha.isBC_pull f).pbEquiv_unit y v

lemma vec_pull (ha : A.Neutral) (f : Y ⟶ X) (s) :
    (A.pull f).vec ((A.pullSheafMap f).sections s) = f.r0 ∘ A.vec s :=
  ha.coord_pull f (fun x ↦ s x ())

end Neutral

lemma Hom.sheaf_pull (h : A.Hom B F) (ha : A.Neutral) (hb : B.Neutral) (f : Y ⟶ X) :
    (A.pullSheafMap f).postcomp (h.pull f).sheaf = (B.pullSheafMap f).precomp h.sheaf := by
  apply ModSh.Map.ext_raw
  intro s
  apply (hb.pull f).coord_injective
  rw [ModSh.Map.postcomp_rawMap_apply,ModSh.Map.precomp_rawMap_apply,
    (h.pull f).coord_sheaf (ha.pull f) (hb.pull f),ha.coord_pull, hb.coord_pull,
    h.coord_sheaf ha hb,rmap_mulVec]

end TB
end AlgebraicGeometry.Scheme
