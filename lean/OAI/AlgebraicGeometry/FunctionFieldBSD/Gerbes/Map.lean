module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Model

/-!
# Morphisms in coordinates

`c.HasMatrix d u F` and `c.HasMapMatrix d u F` mean that the sheaf
map u (resp. relative map u) has matrix F in coordinates c,d.
For representations `A.Rep c`, `B.Rep d`, this is a one-to-one
correspondence between maps and horizontal matrices.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix Filter

namespace TB

variable {X Y : Scheme.{0}} {M : Y.Mod} {N P : X.Mod} {i j : Type}

namespace Coord

/-- Coordinate map on a stalk over f. -/
def over (c : Coord i M) (f : X ⟶ Y) (p : X.GeomPt) :
    M (f p.center) →ₛₗ[p.ofOs.comp (f.map𝒪 p.center)] (i → p.O) where
  toFun v := p.mapO f ∘ c.stalk (p.push f) v
  map_add' v w := by erw [map_add, vmap_add]
  map_smul' a v := by
    erw [LinearMap.map_smulₛₗ, vmap_smul]
    erw [← RingHom.comp_apply (p.mapO f), p.ofOs_naturality]
    rfl

lemma eval_pull (c : Coord i M) (f : X ⟶ Y) (p : X.GeomPt) (s) :
    p.r0 ∘ (f.r0 ∘ c.raw s) = c.over f p (s (f p.center)) := by
  rw [vmap_sq (eval_r0 p f), eval_raw]
  rfl

variable [Fintype i]

lemma IsBC.bc_over {c : Coord i M} (h : c.IsBC) (f : X ⟶ Y) (p : X.GeomPt) :
    OAI.NumberTheory.Transcendence.IsBC (p.ofOs.comp (f.map𝒪 p.center)) (c.over f p) :=
  ((OAI.NumberTheory.Transcendence.IsBC.piRing i (p.mapO f)).comp (h (p.push f))).congr
    (p.ofOs_naturality f) (fun _ ↦ rfl)

variable {f : X ⟶ Y} {c : Coord i M} {d : Coord j N}
  {u u' : ModSh.Map f.map𝒪 M N} {F F' : Matrix j i X.R0}

lemma hasMapMatrix_iff :
    c.HasMapMatrix d u F ↔
      ∀ (p : X.GeomPt) v, d.stalk p (u p.center v) = F.map p.r0 *ᵥ c.over f p v := by
  constructor
  · intro h p v
    obtain ⟨s,_,rfl⟩ := M.exists_regAt v
    have e := congrArg (fun z ↦ p.r0 ∘ z) (h s)
    rw [eval_raw,rmap_mulVec,eval_pull] at e
    exact e
  · intro h s
    exact R0.vec_ext fun p ↦ by rw [eval_raw,rmap_mulVec,eval_pull]; exact h p _

lemma HasMapMatrix.stalk (h : c.HasMapMatrix d u F) (p : X.GeomPt) (v) :
    d.stalk p (u p.center v) = F.map p.r0 *ᵥ c.over f p v :=
  hasMapMatrix_iff.mp h p v

lemma HasMapMatrix.unique_map (h : c.HasMapMatrix d u F) (h' : c.HasMapMatrix d u' F)
    (hd : d.IsBC) : u = u' :=
  ModSh.Map.ext_raw fun s ↦ hd.raw_injective ((h s).trans (h' s).symm)

lemma IsBC.ext_map_matrix (hc : c.IsBC) (f : X ⟶ Y)
    (h : ∀ s, F *ᵥ (f.r0 ∘ c.raw s) = F' *ᵥ (f.r0 ∘ c.raw s)) : F = F' := by
  classical
  apply R0.mat_ext
  intro p
  apply toLin'.injective
  apply (hc.bc_over f p).ext
  intro v
  obtain ⟨s,_,rfl⟩ := M.exists_regAt v
  rw [toLin'_apply, toLin'_apply, ← eval_pull, ← rmap_mulVec, ← rmap_mulVec, h]

lemma HasMapMatrix.unique (h : c.HasMapMatrix d u F) (h' : c.HasMapMatrix d u F')
    (hc : c.IsBC) : F = F' :=
  hc.ext_map_matrix f (fun s ↦ (h s).symm.trans (h' s))

lemma IsBC.exists_map_matrix (hc : c.IsBC) (d : Coord j N) (u : ModSh.Map f.map𝒪 M N) :
    ∃ F, c.HasMapMatrix d u F := by
  classical
  choose m hm using fun p : X.GeomPt ↦
    letI : RingHomCompTriple (f.map𝒪 p.center) p.ofOs (p.ofOs.comp (f.map𝒪 p.center)) := ⟨rfl⟩
    (hc.bc_over f p).exists_lift ((d.stalk p).comp (u p.center))
  refine ⟨R0.mat (fun p ↦ (m p).toMatrix'), hasMapMatrix_iff.mpr (fun p v ↦ ?_)⟩
  rw [R0.eval_mat, ← toLin'_apply, toLin'_toMatrix']
  exact (hm p v).symm

end Coord

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  {f : X ⟶ Y} {c : Coord i M} {d : Coord j N} {A : Y.TB i} {B : X.TB j}
  {u : ModSh.Map f.map𝒪 M N} {F : Matrix j i X.R0}

namespace Rep

lemma toMap (ha : A.Rep c) (hb : B.Rep d) (h : (A.pull f).Hom B F) :
    ∃ u : ModSh.Map f.map𝒪 M N, c.HasMapMatrix d u F := by
  let v (s : M.Raw) := F *ᵥ (f.r0 ∘ c.raw s)
  have reg (x : X) (s) (hs : M.RegAt (f x) s) : B.RegAt x (v s) :=
    h.regAt ((ha.regAt hs).pull f)
  choose t ht _ using fun s ↦ hb.lift_raw (v s)
  choose s hs e using fun (x : X) (a : M (f x)) ↦ M.exists_regAt a
  let g (x : X) a := t (s x a) x
  have k (p : X.GeomPt) (a) :
      d.stalk p (g p.center a) = F.map p.r0 *ᵥ c.over f p a := by
    unfold g
    rw [← Coord.eval_raw, ht _ p (reg _ _ (hs _ _))]
    unfold v
    rw [rmap_mulVec, Coord.eval_pull, e]
  let m (x : X) : M (f x) →ₛₗ[f.map𝒪 x] N x := {
    toFun := g x
    map_add' := by
      obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
      intro a b
      apply hb.bc.injective p
      rw [map_add,k,k,k,map_add,mulVec_add]
    map_smul' := by
      obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
      intro r a
      apply hb.bc.injective p
      rw [LinearMap.map_smulₛₗ,k,k,LinearMap.map_smulₛₗ,mulVec_smul]
      rfl
  }
  refine ⟨⟨m,Sheets.map_pull_iff.mpr ?_⟩, Coord.hasMapMatrix_iff.mpr k⟩
  intro x z hz
  apply hb.regAt_iff.mp
  have E : d.raw (fun y ↦ m y (z (f y))) = v z := by
    unfold v
    exact R0.vec_ext fun p ↦ by
      rw [Coord.eval_raw,rmap_mulVec,Coord.eval_pull]
      exact k p _
  rw [E]
  exact reg x z hz

end Rep

lemma hom_of_frameAt {D : X.TB i}
    (h : ∀ x, ∃ G, D.IsFrameAt x G ∧ ∀ a, B.RegAt x (F *ᵥ G.col a)) :
    D.Hom B F := by
  apply hom_etale
  apply EtLocally.opens
  intro x
  obtain ⟨G,hG,k⟩ := h x
  obtain ⟨U,hx,g,reg⟩ := ((smallOpens_mem x).and (hG.small.and
    (eventually_all.mpr fun a ↦ (k a).small))).exists
  refine ⟨U,hx,g.hom_mul_right_iff.mp (hom_from_one_col.mpr fun a ↦ ?_)⟩
  rw [← Matrix.map_mul]
  exact reg a

lemma Rep.hom_of_regAt (ha : A.Rep c)
    (h : ∀ x s, M.RegAt (f x) s → B.RegAt x (F *ᵥ (f.r0 ∘ c.raw s))) :
    (A.pull f).Hom B F :=
  hom_of_frameAt (fun x ↦
    let ⟨_,hs,hF⟩ := ha.frame (f x)
    ⟨_,hF.pull f,fun a ↦ h x _ (hs a)⟩)

lemma Coord.HasMapMatrix.hom (h : c.HasMapMatrix d u F) (ha : A.Rep c) (hb : B.Rep d) :
    (A.pull f).Hom B F :=
  ha.hom_of_regAt (fun _ s hs ↦ by rw [← h s]; exact hb.regAt (u.regAt hs))

-- Like BCCancel.cancel_left for fields.
lemma _root_.OAI.NumberTheory.Transcendence.IsBC.ff_cancel
    {R K L : Type*} [CommRing R] [CommRing K] [CommRing L]
    {P Q V : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module K Q]
    [AddCommGroup V] [Module L V]
    {σ : R →+* K} {τ : K →+* L} {g : Q → V} (hg : IsBC τ g) (ff : τ.FaithfullyFlat)
    (f : P →ₛₗ[σ] Q) :
    IsBC (τ.comp σ) (fun x ↦ g (f x)) ↔ IsBC σ f := by
  refine ⟨fun h ↦ ?_,hg.comp⟩
  let := σ.toAlgebra
  have k := IsBC.tensor R K P
  have e := k.of_comp (hg.linearMap.comp (k.lift f))
    (h.congr rfl (fun x => congrArg g (k.lift_apply f x).symm))
  exact (k.iff_lift_bijective f).mpr
    ((e.ff_bijective_iff hg ff (k.lift f) LinearMap.id (fun _ ↦ rfl)).mp bijective_id)

omit [DecidableEq i] [DecidableEq j] in
lemma Coord.HasMapMatrix.isBC_iff (h : c.HasMapMatrix d u F) (hc : c.IsBC) (hd : d.IsBC) :
    u.IsBC ↔ F.IsEquiv := by
  have e (p : X.GeomPt) :
      OAI.NumberTheory.Transcendence.IsBC (f.map𝒪 p.center) (u p.center) ↔ (F.map p.r0).IsEquiv := by
    rw [← (hd p).ff_cancel p.faithfullyFlat_ofOs, funext (h.stalk p)]
    exact ((hc.bc_over f p).comp_iff (mulVecLin (F.map p.r0))).trans
      (OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id _)
  constructor
  · exact fun b ↦ R0.isEquiv_iff.mpr fun p ↦ (e p).mp (b _)
  · intro b x
    obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
    exact (e p).mpr (b.map _)

end TB
end AlgebraicGeometry.Scheme
