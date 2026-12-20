module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Note
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.FrameDetect
import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.TangentSplitting

/-!
# Nondegeneracy on the right for the ink note
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y : AGp (Sp k)} {s : k →+* R} {t : k →+* S}

namespace InkNote

variable {B : Biext X Y} {U : X.UVE} (n : InkNote B U)

variable [IsLocalRing R] [IsLocalRing S]

private lemma gap_edge (φ : R →+* S)
    (ψ : R[ε] →+* R) [IsLocalHom ψ] (e : ψ.comp (algebraMap R R[ε]) = .id R)
    (ψ' : S[ε] →+* S) [IsLocalHom ψ']
    (h : ψ'.comp (mapCoeff φ) = φ.comp ψ)
    (x : X.atPt s) (v : Y.TanAt s) :
    Ink.map ψ' (gap B.L (mapCoeff φ) (X.liftDual _ x) v.pt) =
      gap B.L φ x (Y.map ψ (by simp [thick, ← RingHom.comp_assoc,e]) v.pt) := by
  have l := tr_comp B.L (mapCoeff φ) ψ' (pairPt (X.liftDual _ x) v.pt).val
  have hp : (thick (Sp.pt s)).map ψ = Sp.pt s := by simp [thick, ← RingHom.comp_assoc,e]
  rw [h, tr_comp, tr_local _ ψ', tr_local _ ψ, map_zero, zero_add, add_zero,
    ← val_map _ hp, map_pairPt, liftDual, map_map, map_congr (h' := (Sp.pt s).map_id) e, map_id] at l
  exact l.symm

private lemma dart_move (φ : R →+* S) (h : φ.comp s = t)
    (e : U.E.atPt s) (v : Y.TanAt s) :
    Ink.dart (n.val (U.E.mapPt φ h e) (Y.tanMapPt φ h v)) =
      gap B.L (mapCoeff φ) (X.liftDual _ (U.p.pt _ e)) v.pt +
        Ink.map (mapCoeff φ) (Ink.dart (n.val e v)) := by
  refine Ink.dart_desc ?_ (by simp [n.move])
  have eq : (red S).comp (mapCoeff φ) = φ.comp (red R) := rfl
  rw [map_add, Ink.map_map, eq, ← Ink.map_map, Ink.red_dart, gap_edge φ _ rfl _ eq, ← redDual]; simp

variable {L : Type} [Field L] {p : k →+* L}
local notation "ι" => algebraMap L L[ε]

private def squeezeA (i : L[ε] →+* R) : R[ε] →ₐ[R] R :=
  DualNumber.lift ⟨⟨.id R R, i ε⟩, by
    constructor
    · change i ε * i ε = _
      rw [← map_mul]; simp
    · exact fun _ => Commute.all ..⟩

private def squeeze (i : L[ε] →+* R) := (squeezeA i).toRingHom

omit [IsLocalRing R] in
private lemma squeeze_left (i : L[ε] →+* R) :
    (squeeze i).comp (algebraMap R R[ε]) = .id R :=
  RingHom.ext (fun x => (squeezeA i).commutes x)

omit [IsLocalRing R] in
private lemma squeeze_eps (i : L[ε] →+* R) :
    squeeze i ε = i ε := DualNumber.lift_apply_eps _

private instance (i : L[ε] →+* R) : IsLocalHom (squeeze i) :=
  .of_surjective _ fun y => ⟨_, DFunLike.congr_fun (squeeze_left i) y⟩

private lemma map_eps {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    mapCoeff φ ε = ε := by ext <;> simp

omit [IsLocalRing R] [IsLocalRing S] in
private lemma squeeze_nat {i : L[ε] →+* R} {j : L[ε] →+* S}
    (φ : R →+* S) (h : φ.comp i = j) :
    (squeeze j).comp (mapCoeff φ) = φ.comp (squeeze i) := by
  apply DualNumber.ringHom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, mapCoeff_comp_algebraMap,
      squeeze_left, ← RingHom.comp_assoc, squeeze_left]; simp
  · simp [map_eps, squeeze_eps, ← h]

omit [IsLocalRing R] in
private lemma squeeze_comp (i : L[ε] →+* R) :
    (squeeze i).comp (mapCoeff (i.comp ι)) = i := by
  apply DualNumber.ringHom_ext
  · rw [RingHom.comp_assoc, mapCoeff_comp_algebraMap, ← RingHom.comp_assoc, squeeze_left]
    rfl
  · rw [RingHom.comp_apply, map_eps, squeeze_eps]

private def tv (v : Y.TanAt p) (i : L[ε] →+* R) : Y.TanAt (i.comp (thickOver p)) :=
  Y.tanMapPt (i.comp ι) rfl v

omit [IsLocalRing R] in
private lemma tv_pt (v : Y.TanAt p) (i : L[ε] →+* R) (h) :
    Y.map (squeeze i) h (tv v i).pt = Y.mapPt i rfl v.over := by
  apply AGp.pt.ext
  rw [tv, tanMapPt, pt_tanMap, val_map, val_map, Scheme.pt.map_map, squeeze_comp,
    mapPt, val_map, Tan.val_over]

omit [IsLocalRing R] [IsLocalRing S] in
private lemma tv_nat (v : Y.TanAt p) {i : L[ε] →+* R} {j : L[ε] →+* S}
    (φ : R →+* S) (h : φ.comp i = j) (e) :
    Y.tanMapPt φ e (tv v i) = tv v j := by
  subst j; exact tanMapPt_tanMapPt ..

private def liftE (U : X.UVE) (x : X.atPt s) := (U.surj _ x).choose

omit [IsLocalRing R] in
private lemma p_liftE (U : X.UVE) (x : X.atPt s) :
    U.p.pt _ (liftE U x) = x :=
  (U.surj _ x).choose_spec

private lemma exists_frames (v : Y.TanAt p)
    (hv : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
      (i : L →+* R) (eqn : i.comp p = s) (w : Fin U.n → R),
      n.val (U.i _ w) (Y.tanMapPt i eqn v) = 0) :
    Nonempty (RowFrames B v.over) := by
  refine ⟨⟨fun i x => Ink.map (squeeze i) (Ink.dart (n.val (liftE U x) (tv v i))), ?_⟩⟩
  intro R S _ _ _ _ i j φ h x
  have k : φ.comp (i.comp (thickOver p)) = j.comp (thickOver p) := by
    rw [← RingHom.comp_assoc, h]
  obtain ⟨w,hw⟩ := U.exists_add_i
    (x := U.E.mapPt φ k (liftE U x)) (y := liftE U (X.mapPt φ k x)) (by simp [p_liftE])
  have hz : n.val (U.i _ w) (tv v j) = 0 := hv _ _ _
  rw [hw, n.add_vec, hz, add_zero, ← tv_nat v φ h k, n.dart_move, p_liftE, map_add,
    gap_edge φ (squeeze i) (squeeze_left i) _ (squeeze_nat φ h), tv_pt,
    Ink.map_map, Ink.map_map, squeeze_nat φ h]

public lemma right_zero [DualTheory] (dual : DualPair X Y B.pic)
    (v : Y.TanAt p)
    (hv : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
      (i : L →+* R) (eqn : i.comp p = s) (w : Fin U.n → R),
      n.val (U.i _ w) (Y.tanMapPt i eqn v) = 0) :
    v = 0 := by
  have : Module.Finite L L[ε] := inferInstanceAs (Module.Finite L (L × L))
  have : IsScalarTower L L[ε] L[ε] := ⟨fun r x y => by
    apply TrivSqZeroExt.ext
    · exact mul_assoc _ _ _
    · change (r * x.fst) * y.snd + (r * x.snd) * y.fst =
        r * (x.fst * y.snd + x.snd * y.fst)
      ring⟩
  have := IsNoetherianRing.of_finite L L[ε]
  obtain ⟨c⟩ := n.exists_frames v hv
  exact Tan.ext_over ((RowFrames.detect dual p ι v.over c).trans Tan.over_zero.symm)

end InkNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
