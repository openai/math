module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius

/-!
# Universal logarithmic integration

Given a `D`-fixed base point `s` and any tangent vector `v`, we show
there is a differential-algebra extension (`A`,`E`) and solution
`dlog_E x = v_A` there. In characteristic p the extension can
always be taken split as a ring extension (not differentially).

The derivation `E` is constructed uniquely using a variant of
invariant vector fields. We directly work with dual-number points.
-/

public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Limits DualNumber
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

variable {S Y : Scheme.{0}} {G : AGp S}
  {R A : Type} [CommRing R] [CommRing A] {s : S.pt R}
  {D : Derivation ℤ R R} {i : R →+* A}

private lemma patch_inj (j : Y.pt A) [Mono j.hom] {B : Type} [CommRing B] {f g : A →+* B}
    (h : j.map f = j.map g) : f = g := by
  have e : Sp.map f = Sp.map g := (cancel_mono j.hom).mp (congrArg Scheme.pt.hom h)
  simpa using congrArg Sp.pre e

/-- Any affine subobject of the fiber that is stable on dual-number
lifts gives logarithmic integration. -/
lemma integrate_patch (h : D.Fixed s)
    {π : Y ⟶ G.alg.X} {q : Y ⟶ Sp R}
    (pb : IsPullback π q G.alg.π s.hom)
    (j : Y.pt A) [Mono j.hom] (base : q.pt j = Sp.pt i)
    (stable : ∀ z : Y.pt A[ε], z.map (red A) = j →
      ∃ f : A →+* A[ε], j.map f = z) :
    ∃ x : G.pt (s.map i), ∀ v : G.Tan (s.map i), ∃! E : Derivation ℤ A A,
      ∃ c : ∀ a, E (i a) = i (D a), G.dlogD _ E (h.map i c) x = v := by
  let x : G.pt (s.map i) := G.mkPt (π.pt j) (by rw [pb.pt_comm, base]; rfl)
  refine ⟨x, fun v => ?_⟩
  let y := v.pt + G.liftDual _ x
  let k := (mapCoeff i).comp D.edge
  have eq : G.alg.π.pt y.val = s.hom.pt (Sp.pt k) := by
    rw [pt.property]
    change thick (s.map i) = s.map ((mapCoeff i).comp D.edge)
    unfold Derivation.Fixed at h
    rw [← s.map_map, h, thick_map i rfl]
  let z := pb.ptLift _ _ eq
  have rz : z.map (red A) = j := by
    apply pb.pt_ext
    · rw [Scheme.pt.pt_map, pb.ptLift_fst]
      exact congrArg pt.val (show G.redDual _ y = x by simp [y])
    · rw [base, Scheme.pt.pt_map, pb.ptLift_snd, Sp.pt_map]
      rfl
  obtain ⟨f, hf⟩ := stable z rz
  have red : (DualNumber.red A).comp f = .id A := patch_inj j (by
    rw [← j.map_map, hf, rz, j.map_id])
  obtain ⟨E, rfl⟩ := Derivation.exists_edge f (fun a => DFunLike.congr_fun red a)
  have baseE : E.edge.comp i = k := by
    have eq₁ := congrArg q.pt hf
    rw [pb.ptLift_snd, Scheme.pt.pt_map, base, Sp.pt_map] at eq₁
    simpa using congrArg Scheme.pt.toRingHom eq₁
  have c : ∀ a, E (i a) = i (D a) :=
    fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun baseE a)
  refine ⟨E, ⟨c, Tan.ext ?_⟩, ?_⟩
  · rw [pt_dlogD, sub_eq_iff_eq_add]
    have eq₁ := congrArg π.pt hf
    rw [pb.ptLift_fst, Scheme.pt.pt_map] at eq₁
    exact pt.ext eq₁
  · rintro F ⟨d, hv⟩
    have e : F.edge = E.edge := patch_inj j (by
      rw [hf]
      apply pb.pt_ext
      · rw [Scheme.pt.pt_map, pb.ptLift_fst]
        have hd := congrArg Tan.pt hv
        rw [pt_dlogD, sub_eq_iff_eq_add] at hd
        exact congrArg pt.val hd
      · rw [Scheme.pt.pt_map, pb.ptLift_snd, base, Sp.pt_map, Derivation.edge_map _ d])
    exact Derivation.ext fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e a)

private lemma dual_frob (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (hy : (p : Γ(Y, ⊤)) = 0)
    (x : Y.pt A[ε]) :
    (Y.iterateFrobenius p hy 1).pt x =
    thick ((Y.iterateFrobenius p hy 1).pt (x.map (red A))) := by
  have hpa : (p : A[ε]) = 0 := by rw [← map_natCast (algebraMap A _), hp, map_zero]
  rw [Scheme.iterateFrobenius_pt' _ _ _ _ hpa, Scheme.iterateFrobenius_pt' _ _ _ _ hp]
  unfold thick
  rw [x.map_map, x.map_map]
  refine congrArg _ (RingHom.ext fun z => ?_)
  simp only [Scheme.powMapChar_apply, pow_one, RingHom.comp_apply]
  ext <;> simp [TrivSqZeroExt.snd_pow, hp]
  rfl

/-- The inverse image under Frobenius of any section is affine.
It is a patch in the above sense and contains that section. -/
private lemma split_patch (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0)
    (q : Y ⟶ Sp R) (z : Sp R ⟶ Y) (h : z ≫ q = 𝟙 _) :
    ∃ (A : Type) (_ : CommRing A) (i : R →+* A) (r : A →+* R) (j : Y.pt A),
      Mono j.hom ∧ q.pt j = Sp.pt i ∧ r.comp i = .id R ∧ (∀ a, a ^ p = i (r a) ^ p) ∧
      ∀ x : Y.pt A[ε], x.map (red A) = j → ∃ f : A →+* A[ε], j.map f = x := by
  have hr := Scheme.natCast_zero_Sp p hp
  have hy := q.natCast_zero p hr
  let F := Y.iterateFrobenius p hy 1
  have : Mono z := ⟨fun _ _ e => by simpa [h] using e =≫ q⟩
  have : IsAffineHom F := ⟨fun _ hu => hu⟩
  have := isAffine_of_isAffineHom (pullback.snd F z)
  obtain ⟨A, _, j, l, hm, pb⟩ :
      ∃ (A : Type) (_ : CommRing A) (j : Y.pt A) (l : (Sp R).pt A),
        Mono j.hom ∧ IsPullback j.hom l.hom F z := by
    let e := (pullback F z).isoSpec
    refine ⟨_, _, ⟨e.inv ≫ pullback.fst F z⟩, ⟨e.inv ≫ pullback.snd F z⟩, ?_, ?_⟩
    · change Mono (_ ≫ _)
      infer_instance
    · exact (IsPullback.of_hasPullback F z).of_iso e (.refl _) (.refl _) (.refl _)
        (by simp) (by simp) (by simp) (by simp)
  let a := pb.lift z ((Sp R).iterateFrobenius p hr 1)
    (Scheme.iterateFrobenius_naturality ..)
  let i := (q.pt j).toRingHom
  have base : q.pt j = Sp.pt i := (Sp.pt_toRingHom _).symm
  have hpa : (p : A) = 0 := by rw [← map_natCast i, hp, map_zero]
  have comm : F.pt j = z.pt l := Scheme.pt.ext pb.w
  refine ⟨A, _, i, Sp.pre a, j, hm, base, ?_, ?_, fun x hx => ?_⟩
  · rw [← Sp.pre_map ((Sp.pre a).comp i), Sp.map_comp, Sp.map_pre]
    change Sp.pre (a ≫ Sp.map (Sp.pre (j.hom ≫ q))) = _
    rw [Sp.map_pre, pb.lift_fst_assoc, h, ← Sp.map_id, Sp.pre_map]
  · rw [Scheme.iterateFrobenius_pt' _ _ _ _ hpa] at comm
    have el := congrArg q.pt comm
    rw [Scheme.pt.pt_map, base, Sp.pt_map, ← Scheme.pt.pt_comp, h, Scheme.pt.pt_id] at el
    let fr := Scheme.powMapChar A p hpa 1
    have e : fr = (fr.comp i).comp (Sp.pre a) := patch_inj j (by
      rw [comm, ← el]
      apply Scheme.pt.ext
      simp only [Scheme.pt.hom_pt, Scheme.pt.hom_map, Sp.hom_pt]
      rw [Sp.map_comp _ (Sp.pre a), Sp.map_pre, Category.assoc, pb.lift_fst])
    intro t
    simpa [fr, Scheme.powMapChar_apply] using DFunLike.congr_fun e t
  · have w : F.pt x = z.pt (thick l) := by
      rw [dual_frob p hpa hy x, hx, comm]
      exact (Scheme.pt.pt_map ..).symm
    let b := pb.ptLift _ _ w
    refine ⟨b.toRingHom, ?_⟩
    change j.hom.pt (Sp.pt b.toRingHom) = _
    rw [Sp.pt_toRingHom, pb.ptLift_fst]

/-- Logarithmic integration after split scalar extension. -/
lemma integrate_nil (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (h : D.Fixed s)
    (v : G.Tan s) :
    ∃ (A : Type) (_ : CommRing A) (i : R →+* A) (r : A →+* R) (E : Derivation ℤ A A)
      (c : ∀ a, E (i a) = i (D a)) (x : G.pt (s.map i)),
      r.comp i = .id R ∧ (∀ a, a ^ p = i (r a) ^ p) ∧
      G.dlogD _ E (h.map i c) x = G.tanMap i rfl v := by
  have pb := IsPullback.of_hasPullback G.alg.π s.hom
  let z := pb.lift (0 : G.pt s).val.hom (𝟙 _) (by
    rw [Category.id_comp]; exact congrArg Scheme.pt.hom (0 : G.pt s).property)
  obtain ⟨A, _, i, r, j, _, base, ri, pow, stable⟩ := split_patch p hp _ z (pb.lift_snd ..)
  obtain ⟨x, hx⟩ := integrate_patch h pb j base stable
  obtain ⟨E, ⟨c, hc⟩, -⟩ := hx (G.tanMap i rfl v)
  exact ⟨A, _, i, r, E, c, x, ri, pow, hc⟩

lemma integrate (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (h : D.Fixed s)
    (v : G.Tan s) :
    ∃ (A : Type) (_ : CommRing A) (i : R →+* A) (r : A →+* R) (E : Derivation ℤ A A)
      (c : ∀ a, E (i a) = i (D a)) (x : G.pt (s.map i)),
      r.comp i = .id R ∧ G.dlogD _ E (h.map i c) x = G.tanMap i rfl v := by
  obtain ⟨A, _, i, r, E, c, x, ri, -, hx⟩ := integrate_nil p hp h v
  exact ⟨A, _, i, r, E, c, x, ri, hx⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
