module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.IntegralModels
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UniversalLift
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor

/-!
# Lifting to the seed twill via universality
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y : AGp (Sp k)} {s : k →+* R} {t : k →+* S}

namespace Twill

variable {ι : Type} [Fintype ι]
    {B : Biext X Y} {P : Staff Y ι} (W : Twill B P)

variable [IsLocallyNoetherian (Sp k)]

local notation "V" => stdVector (Sp k) ι
local notation "vc" => stdVectorCoords (Sp k) ι

private lemma as_extension :
    ∃ i : V ⟶ W.G, Extension i W.p ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp k).pt R) (x),
        i.pt s x = W.pt 0 ((vc).pt s x) := by
  obtain ⟨i,h⟩ := exists_hom_of_local (fun s x => W.pt 0 ((vc).pt s x)) (by
    intros
    apply W.ext_pt
    · simp
    · simp [W.move, Warp.shift, (vc).naturality]) (by
    intros
    apply W.ext_pt
    · simp
    · simp [W.note_add, Warp.sway_zero])
  refine ⟨i, .of_local ?_ ?_ (fun _ x => ⟨W.pt x 0, by simp⟩), h⟩
  · intro R _ _ s x y e
    apply ((vc).pt s).injective
    simpa only [h, W.note_pt] using congrArg W.note e
  · intro R _ _ s x
    constructor
    · intro hx
      exact ⟨((vc).pt s).symm (W.note x), W.ext_pt (by simp [h,hx]) (by simp [h])⟩
    · rintro ⟨y,rfl⟩; simp [h]

open UVBase

private noncomputable def problem (i : V ⟶ W.G) (h : Extension i W.p) :
    Problem X allTest (.id k) ι where
  Y _ s := W.G.atPt s
  ok _ s x y := W.p.pt (Sp.pt s) y = x
  sub := by intros; rw [map_sub]; congr 1
  dom _ s := VecExt.surj (G := X) ⟨_,_,i,W.p,(vc).isVector,h⟩ (Sp.pt s)
  vec _ s := (i.pt _).comp ((vc).pt (Sp.pt s)).symm.toAddMonoidHom
  inj _ _ := (h.inj _).comp ((vc).pt _).symm.injective
  ker _ s a := by
    rw [h.exact]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(vc).pt _ x, by simp⟩
    · rintro ⟨m,rfl⟩; exact ⟨_,rfl⟩
  map _ _ φ e := W.G.mapPt φ e
  map_vec _ _ φ e w := by
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      ← Hom.pt_mapPt]
    congr 1
    apply ((vc).pt _).injective; funext j
    rw [mapPt, VectorCoords.naturality]
    simp
  map_ok _ _ φ e _ _ eqn := (W.p.pt_mapPt φ e _).trans (by rw [eqn])
  map_map _ _ _ _ _ _ _ _ := W.G.mapPt_mapPt ..

omit [Fintype ι] [IsLocallyNoetherian (Sp k)] in
private lemma onVec_matrix {U : X.UVBase} {P : Problem X allTest (.id k) ι}
    (f : U.Solution P) (s : k →+* R) (w : Fin U.n → R) (i : ι) :
    f.onVec trivial s w i =
      ∑ j, w j * s (f.onVec trivial (.id k) (Pi.single j 1) i) := by
  have hn (v : Fin U.n → k) :
      f.onVec trivial s (s ∘ v) = s ∘ f.onVec trivial (.id k) v := by
    apply P.inj trivial s
    have h := f.naturality (i := .id k) trivial trivial s rfl (U.i _ v)
    rwa [U.mapPt_i, f.val_i, f.val_i, P.map_vec] at h
  have hw : ∑ j, w j • (s ∘ (Pi.single j 1 : Fin U.n → k)) = w := by
    funext i
    simp [Pi.single_apply, apply_ite s]
  conv => lhs; rw [← hw]
  simp [hn]

structure FromUVE (U : X.UVE) where
  fn {R : Type} [CommRing R] (s : k →+* R) : U.E.atPt s →+ W.G.atPt s
  naturality {R S : Type} [CommRing R] [CommRing S] {s : k →+* R} {t : k →+* S}
    (φ : R →+* S) (h : φ.comp s = t) (z : U.E.atPt s) :
    fn t (U.E.mapPt φ h z) = W.G.mapPt φ h (fn s z)
  p_fn {R : Type} [CommRing R] (s : k →+* R) (z : U.E.atPt s) :
    W.p.pt _ (fn s z) = U.p.pt _ z
  Q : Matrix (Fin U.n) ι k
  kernel {R : Type} [CommRing R] [IsLocalRing R] (s : k →+* R)
    (w : Fin U.n → R) (i : ι) :
    W.note (fn s (U.i _ w)) i = ∑ j, w j * s (Q j i)

lemma nonempty_fromUVE (U : X.UVE) : Nonempty (W.FromUVE U) := by
  obtain ⟨g,h,pt⟩ := W.as_extension
  let f := (U.universal (.id k)).solve (W.problem g h)
  refine ⟨⟨f.val trivial, f.naturality trivial trivial, f.ok trivial,
    Matrix.of (fun j => f.onVec trivial (.id k) (Pi.single j 1)), ?_⟩⟩
  intro R _ _ s w i
  have hv : (f.val trivial s (U.i _ w) : W.G.atPt s) =
      g.pt _ (((vc).pt _).symm (f.onVec trivial s w)) :=
    f.val_i trivial s w
  refine (congrArg (fun a => W.note a i) hv).trans ?_
  rw [pt, W.note_pt, AddEquiv.apply_symm_apply]
  exact onVec_matrix ..

end Twill

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
