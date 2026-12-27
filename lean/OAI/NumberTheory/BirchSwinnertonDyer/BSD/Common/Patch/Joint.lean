module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch.Shared
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch.Closure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadGroup

/-!
# Globalizing good reduction

Two-window argument. First glue the space via common projective
coordinates. Then glue the group law via graph closure.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch
open AlgebraicGeometry CategoryTheory Sch

variable {R A B F : Type} [CommRing R] [CommRing A] [CommRing B] [Field F]
variable {a : R →+* A} {b : R →+* B} {c : A →+* F} {d : B →+* F} (h : Square a b c d)
variable {X : Sch R}

include h in
lemma valid (L : X.GroupLaw)
    (l : (L.bc a).Valid) (r : (L.bc b).Valid) : L.Valid := by
  let o := toTrivial X ≫ L.zero
  let x := prodFst (X.prod X) X ≫ prodFst X X
  let y := prodFst (X.prod X) X ≫ prodSnd X X
  let z := prodSnd (X.prod X) X
  let add {Y : Sch R} (u v : Y ⟶ X) := prodLift u v ≫ L.add
  have unit : add o (𝟙 _) = 𝟙 X := descend_eq h _ _
    (hom_ext fun _ w => l.unit w) (hom_ext fun _ w => r.unit w)
  have inv : add L.neg (𝟙 _) = o := descend_eq h _ _
    (hom_ext fun _ w => l.inverse w) (hom_ext fun _ w => r.inverse w)
  have comm : L.add = add (prodSnd X X) (prodFst X X) := descend_eq h _ _
    (hom_ext fun _ w => l.comm w.1 w.2) (hom_ext fun _ w => r.comm w.1 w.2)
  have assoc : add (add x y) z = add x (add y z) := descend_eq h _ _
    (hom_ext fun _ w => l.assoc w.1.1 w.1.2 w.2) (hom_ext fun _ w => r.assoc w.1.1 w.1.2 w.2)
  constructor
  · intro _ _ s u; exact congr(($unit).app s u)
  · intro _ _ s u; exact congr(($inv).app s u)
  · intro _ _ s u v; exact congr(($comm).app s (u,v))
  · intro _ _ s u v w; exact congr(($assoc).app s ((u,v),w))

section

variable {G : GS A} {H : GS B} (i : H.bc d ≅ G.bc c)
variable (l : G.space ≅ X.bc a) (r : H.space ≅ X.bc b)

open GroupLaw

lemma transfer
    {U V W Z : Type} [AddCommGroup U] [AddCommGroup V]
    (e : U ≃ W) (f : V ≃ Z) (t : V ≃+ U) (p : W → Z)
    (m : ∀ x, p (e (t x)) = f x) :
    f 0 = p (e 0) ∧
    (∀ x, f (- f.symm (p x)) = p (e (- e.symm x))) ∧
    (∀ x y, f (f.symm (p x) + f.symm (p y)) = p (e (e.symm x + e.symm y))) := by
  refine ⟨by simpa using (m 0).symm, ?_, ?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨x,rfl⟩ := t.surjective x
    rw [m,f.symm_apply_apply,e.symm_apply_apply,← map_neg,m]
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨x,rfl⟩ := t.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨y,rfl⟩ := t.surjective y
    rw [m,m,f.symm_apply_apply,f.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply,
        ← map_add,m]

lemma group_law [Flat X.scheme.hom] [IsSeparated X.scheme.hom]
    (m : i.hom.space ≫ l.hom.bc c ≫ (h.step X).hom = r.hom.bc d) :
    ∃ L : X.GroupLaw, L.bc a = (canonical G).transport l.symm ∧
      L.bc b = (canonical H).transport r.symm := by
  let M := (canonical G).transport l.symm
  let N := (canonical H).transport r.symm

  have aux {T : Type} [CommRing T] (s : F →+* T) := transfer
    (U := (G.bc c).pt s) (V := (H.bc d).pt s)
    (isoPt l (s.comp c)) (isoPt r (s.comp d))
    (GS.isoPt i s) ((h.step X).hom.app s) (fun x => congr(($m).app s x))
  have := Sch.trivial_isIso (R := R)
  obtain ⟨z,hz,kz⟩ := glue_hom h (X := Sch.trivial R) M.zero N.zero
    (hom_ext fun s _ => (aux s).1)
  obtain ⟨n,hn,kn⟩ := glue_hom h M.neg N.neg
    (hom_ext fun s x => (aux s).2.1 x)

  have : Flat (X.prod X).scheme.hom := by
    rw [← Over.w (prodFst X X).scheme]
    have : Flat (prodFst X X).scheme.left := prodFst_prop (@Flat) inferInstance
    infer_instance
  obtain ⟨o,ho,ko⟩ := glue_hom h (X := X.prod X) M.add N.add
    (hom_ext fun s x => (congrArg ((N.add.bc d).app s) (step_pair h s x.1 x.2)).trans
      ((aux s).2.2 x.1 x.2))

  refine ⟨⟨z,o,n⟩,?_,?_⟩
  · exact congr(GroupLaw.mk $hz $ho $hn)
  · exact congr(GroupLaw.mk $kz $ko $kn)

lemma group [Flat X.scheme.hom] [IsSeparated X.scheme.hom]
    (m : i.hom.space ≫ l.hom.bc c ≫ (h.step X).hom = r.hom.bc d) :
    ∃ J : GS R, J.space = X ∧ Nonempty (J.bc a ≅ G) ∧ Nonempty (J.bc b ≅ H) := by
  obtain ⟨L,p,q⟩ := group_law h i l r m
  have vl := valid h L (by rw [p]; exact (valid_canonical G).transport _)
    (by rw [q]; exact (valid_canonical H).transport _)
  exact ⟨vl.toGS,rfl,
    compatible (L.bc a) _ _ p (vl.bc _), compatible (L.bc b) _ _ q (vl.bc _)⟩

end

include h in
lemma dimension (J : GS R) {n : ℕ}
    (ha : (J.bc a).AbDim n) (hb : (J.bc b).AbDim n) : J.AbDim n := by
  have := ha.isSmooth
  have := hb.isSmooth
  have := ha.connected
  have := hb.connected

  have : Smooth J.space.scheme.hom := descend_hom h (@Smooth) J.space
    (inferInstance : Smooth (J.bc a).scheme.hom)
    (inferInstance : Smooth (J.bc b).scheme.hom)
  have left := (J.space.dimensionOpen_bc_iff n a).mpr ha.smoothDim
  have right := (J.space.dimensionOpen_bc_iff n b).mpr hb.smoothDim
  have cover (p : J.space.scheme.left) : p ∈ J.space.dimensionOpen n := by
    rcases cover_proj h J.space p with (⟨q,rfl⟩|⟨q,rfl⟩)
    · exact left (show q ∈ _ from True.intro)
    · exact right (show q ∈ _ from True.intro)

  have : IsZariskiLocalAtTarget (@GeometricallyConnected.{0}) :=
    GeometricallyConnected.eq_geometrically ▸ inferInstance
  exact ⟨(J.space.dimensionOpen_bc_iff n (RingHom.id R)).mp (fun _ _ => cover _),
    descend_hom h (@IsProper) J.space ha.proper hb.proper,
    ⟨_,descend_hom h (@GeometricallyConnected) J.space
      (inferInstance : GeometricallyConnected (J.bc a).scheme.hom)
      (inferInstance : GeometricallyConnected (J.bc b).scheme.hom)⟩⟩

lemma properties {S : Type} [CommRing S] {G : GS S} {Y : Sch S} {n}
    (k : G.AbDim n) (e : G.space ≅ Y) :
    Smooth Y.scheme.hom ∧ IsProper Y.scheme.hom := by
  have := k.isSmooth
  have : IsProper G.space.scheme.hom := k.proper
  have := (isIso_scheme_iff e.inv).mpr inferInstance
  rw [← Over.w e.inv.scheme]
  exact ⟨inferInstance,inferInstance⟩

lemma ps_cast (I : Type) {u v : R →+* F} (e : u = v) :
    ((PS R I).bcEq e).hom = 𝟙 (PS F I) := by subst v; rfl

open IsLocalRing

@[expose] def Projective (X : Sch R) : Prop :=
  ∃ (d : ℕ) (i : X ⟶ PS R (Fin (d+1))), IsClosedImmersion i.scheme.left

variable [IsDomain A] [IsPrincipalIdealRing A]
variable [IsDomain B] [IsDiscreteValuationRing B] [Algebra B F] [IsFractionRing B F]
variable [PerfectField (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
local notation "d₀" => algebraMap B F

theorem patch
    (sq : Square a b c d₀) (bal : Balanced c d₀)
    {G : GS A} {H : GS B} (i : H.bc d₀ ≅ G.bc c)
    {n} (g : G.AbDim n) (k : H.AbDim n) (proj : Projective G.space) :
    ∃ J : GS R, J.AbDim n ∧ Projective J.space ∧ Nonempty (J.bc a ≅ G) := by
  let e : H.space.bc d₀ ≅ G.space.bc c := (GS.forgetSpace F).mapIso i
  obtain ⟨_,f,hf⟩ := proj
  obtain ⟨m,u,v,hu,hv,w⟩ := projective bal g k e _ ((PS.isVeryAmpleClosed ..).pull f hf)
  let Y := PS R (Fin (m+1))
  have := k.isSmooth
  have step : (sq.step Y).hom = 𝟙 (PS F (Fin (m+1))) := ps_cast _ _
  obtain ⟨X,l,r,j,eq,hj,-⟩ := glue sq (Y := Y) u v e (by
    rw [step]
    exact (congrArg (e.hom ≫ ·) (Category.comp_id _)).trans w)
  have : Smooth X.scheme.hom := descend_hom sq _ X
    (properties g l).1 (properties k r).1
  have : IsProper X.scheme.hom := descend_hom sq _ X
    (properties g l).2 (properties k r).2
  obtain ⟨J,rfl,⟨i⟩,⟨s⟩⟩ := group sq i l r eq
  exact ⟨J,dimension sq J (g.of_iso i) (k.of_iso s), ⟨m,j,hj⟩,⟨i⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch
