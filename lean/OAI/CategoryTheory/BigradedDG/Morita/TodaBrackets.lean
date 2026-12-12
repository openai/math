import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.CategoryTheory.TwistedComplex.TensorFrames

/-!
Lifts through smoothing triangles give a nonvanishing test for the Toda bracket of a crossing.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory}

namespace Crossing
open TwistedComplex

variable {x y z : S} {p q r : Degree}

def TodaNonzero (p q r : Degree) (a : S.cohomology x y) (b : S.cohomology y z)
    (c : S.cohomology z x) :
    Prop :=
  ∀ (A : Homogeneous.Representative p a) (B : Homogeneous.Representative q b)
    (C : Homogeneous.Representative r c)
    (f : S.homComplex x z) (h : S.homComplex y x), TwistedComplex.Homogeneous (q+p-step) f → ∂₀ f =
      B.val ⊚₀ A.val →
    TwistedComplex.Homogeneous (r+q-step) h → ∂₀ h = C.val ⊚₀ B.val →
    ∀ k : S.homComplex x x, ∂₀ k ≠ h ⊚₀ A.val - sign ℂ r • (C.val ⊚₀ f)

private structure ConePresentation (p : Degree) (a : S.homComplex x y) where
  obj : S
  L : S.homComplex x obj
  R : S.homComplex y obj
  grL : TwistedComplex.Homogeneous (p-step) L
  grR : TwistedComplex.Homogeneous 0 R
  dL : ∂₀ L = R ⊚₀ a
  dR : ∂₀ R = 0
  ext : ∀ {z} {f g : S.homComplex obj z}, f ⊚₀ L = g ⊚₀ L → f ⊚₀ R = g ⊚₀ R → f = g
  row : ∀ {z d} {a : S.homComplex x z} {b : S.homComplex y z},
    TwistedComplex.Homogeneous (d+(p-step)) a → TwistedComplex.Homogeneous d b →
    ∃ f, TwistedComplex.Homogeneous d f ∧ f ⊚₀ L = a ∧ f ⊚₀ R = b

private lemma conePresentation (A : S.homComplex x y) (g : TwistedComplex.Homogeneous p A)
    (d : ∂₀ A = 0) :
    Nonempty (ConePresentation p (inclusionMap A)) := by
  let ob : Bool → S := fun | false => x | true => y
  let shift : Bool → Degree := fun | false => p-step | true => 0
  obtain ⟨z, w, e, n⟩ := pair_envelopeFrame ob shift A (by
    change TwistedComplex.Homogeneous (step + (p-step) - 0) A
    rwa [show step+(p-step)-0 = p by abel]) d
  have zero j i (h : j = false ∨ i = true) : w.twist j i = 0 := by
    rw [← inclusionMap_twist, n _ _ h, map_zero]
  refine ⟨⟨z, w.incl false, w.incl true, w.degree false, w.degree true, ?_, ?_, ?_, ?_⟩⟩
  · erw [w.d_incl false, Fintype.sum_bool, zero false false (.inl rfl), map_zero, add_zero,
      ← inclusionMap_twist, e]
  · erw [w.d_incl true, Fintype.sum_bool, zero true true (.inr rfl), map_zero,
      zero false true (.inr rfl), map_zero, add_zero]
  · intro _ _ _ l r
    apply w.incl_ext
    intro i
    cases i
    · exact l
    · exact r
  · intro z d a b l r
    let t : ∀ i, (twisted S).homComplex (singleton (ob i)) z := fun | false => a | true => b
    refine ⟨w.column t, w.homogeneous_incl_iff.mpr ?_, w.column_incl t false, w.column_incl t true⟩
    intro i
    rw [w.column_incl]
    cases i
    · exact l
    · change TwistedComplex.Homogeneous (d+0) b
      rwa [add_zero]

private lemma ConePresentation.fill {a : S.homComplex x y} (w : ConePresentation p a) {d}
    (v : S.homComplex w.obj z) {l : S.homComplex x z} {r : S.homComplex y z}
    (gl : TwistedComplex.Homogeneous (d+(p-step)) l) (gr : TwistedComplex.Homogeneous d r)
    (dl : ∂₀ l = v ⊚₀ w.L + sign ℂ d • (r ⊚₀ a))
    (dr : ∂₀ r = v ⊚₀ w.R) :
    ∃ f : S.homComplex w.obj z, TwistedComplex.Homogeneous d f ∧ ∂₀ f = v ∧ f ⊚₀ w.L = l ∧
      f ⊚₀ w.R = r := by
  obtain ⟨f, gf, rfl, rfl⟩ := w.row gl gr
  rw [d_mul gf, w.dL, ← assoc] at dl
  rw [d_mul gf, w.dR, map_zero, smul_zero, add_zero] at dr
  exact ⟨f, gf, w.ext (add_right_cancel dl) dr, rfl, rfl⟩

private lemma proj {X : Cochain} {t : X} {d} (g : TwistedComplex.Homogeneous (d+step) t)
    (k : X) (h : ∂₀ k = t) :
    ∃ w, TwistedComplex.Homogeneous d w ∧ ∂₀ w = t := by
  refine ⟨X.cx.proj d k, X.cx.mem_component.mpr (X.cx.proj_idempotent ..), ?_⟩
  subst t
  have e := X.d_proj (d+step) k
  rw [add_sub_cancel_right] at e
  exact e.symm.trans (X.cx.mem_component.mp g)

private lemma ConePresentation.extension {a : S.cohomology x y} {b : S.cohomology y z}
    {c : S.cohomology z x}
    (A : Homogeneous.Representative p a) (B : Homogeneous.Representative q b)
      (C : Homogeneous.Representative r c) (w : ConePresentation p A.val)
    {f : S.homComplex x z} {h : S.homComplex y x} (gf : TwistedComplex.Homogeneous (q+p-step) f)
    (df : ∂₀ f = B.val ⊚₀ A.val) (gh : TwistedComplex.Homogeneous (r+q-step) h)
    (dh : ∂₀ h = C.val ⊚₀ B.val) {k}
    (dk : ∂₀ k = h ⊚₀ A.val - sign ℂ r • (C.val ⊚₀ f)) :
    ∃ (i : S.cohomology y w.obj) (v : S.cohomology w.obj z), Morita.Homogeneous 0 i ∧
      Morita.Homogeneous q v ∧ i ⋄ a = 0 ∧
      v ⋄ i = b ∧ c ⋄ v = 0 := by

  have dl : TwistedComplex.Homogeneous (q+(p-step)) (sign ℂ q • f) :=
    Submodule.smul_mem _ _ (by rwa [← add_sub_assoc])

  obtain ⟨v, gv, dv, vl, vr⟩ := w.fill 0 dl B.degree
    (by rw [map_smul, df, zero_mul, zero_add]) (by rw [zero_mul]; exact B.closed)
  -- Homogeneous higher homotopy.
  obtain ⟨k, gk, dk⟩ := proj (d := (r+q-step)+(p-step)) (by
    rw [show r+q-step+(p-step)+step = r+q-step+p by abel]
    apply Submodule.sub_mem _ (homogeneous_mul gh A.degree)
    rw [show r+q-step+p = r+(q+p-step) by abel]
    exact Submodule.smul_mem _ _ (homogeneous_mul C.degree gf)) k dk
  obtain ⟨u, _, du, _⟩ := w.fill (C.val ⊚₀ v)
    (Submodule.smul_mem _ (sign ℂ (r+q-step)) gk) gh (by
      have sign : sign ℂ (r+q-step) * sign ℂ r = -sign ℂ q := by
        rw [sign_sub, sign_add, sign_step]
        linear_combination - sign ℂ q * sign_sq (k := ℂ) r
      rw [map_smul, dk, assoc, vl, map_smul, smul_sub, smul_smul, sign,
        neg_smul, sub_neg_eq_add, add_comm])
    (by rw [dh, assoc, vr])

  refine ⟨(S.homComplex ..).cl _ w.dR, (S.homComplex ..).cl v dv, (S.homComplex ..).cl_G _ w.grR,
    (S.homComplex ..).cl_G _ gv, ?_, ?_, ?_⟩
  · refine (congrArg ((S.homComplex ..).cl _ w.dR ⋄ ·) A.class_eq.symm).trans ?_
    rw [IndexedCategory.mul, Pairing.H_cl]
    exact ((S.homComplex ..).cl_eq0 _).mpr ⟨w.L, w.dL⟩
  · rw [IndexedCategory.mul, Pairing.H_cl]
    exact ((S.homComplex ..).cl_congr vr).trans B.class_eq

  · rw [← C.class_eq, IndexedCategory.mul, Pairing.H_cl]
    exact ((S.homComplex ..).cl_eq0 _).mpr ⟨u, du⟩

def KernelCovered (b : S.cohomology y z) (c : S.cohomology z x) : Prop :=
  ∀ {u} {v : S.cohomology u z}, c ⋄ v = 0 → ∃ s, b ⋄ s = v

private lemma obstruction {a : S.cohomology x y} {b : S.cohomology y z} {c : S.cohomology z x}
    (exactness : KernelCovered b c) (gb : Morita.Homogeneous q b) (pureY : SimpleDegreeZeroEnd y)
    (na : a ≠ 0) (nb : b ≠ 0)
    {u} {i : S.cohomology y u} {v : S.cohomology u z}
    (gi : Morita.Homogeneous 0 i) (gv : Morita.Homogeneous q v) (ia : i ⋄ a = 0) (vi : v ⋄ i = b)
      (cv : c ⋄ v = 0) : False := by
  obtain ⟨s, gs, rfl⟩ := Homogeneous.exists_lift (r := q) (d := 0) (y := v)
    (S.underlying.mul b) (fun {d _} g => by rw [add_comm]; exact gb.mul g)
    (by simpa using gv) (exactness cv)
  obtain ⟨d, e⟩ := pureY.spans (show Morita.Homogeneous 0 (s ⋄ i) by simpa using gs.mul gi)
  have n : d ≠ 0 := by
    rintro rfl
    rw [cohomComp_assoc, e, zero_smul, map_zero] at vi
    exact nb vi.symm

  have z : (s ⋄ i) ⋄ a = 0 := by rw [cohomComp_assoc,ia,map_zero]
  rw [e, map_smul, LinearMap.smul_apply, id_cohomComp] at z
  exact smul_ne_zero n na z

private def liftRep {a : S.cohomology x y} (A : Homogeneous.Representative p a) :
    Homogeneous.Representative p ((toQuasiFunctor (inclusion S)).mapCohomology a) where
  val := inclusionMap A.val
  degree := homogeneous_inclusionMap A.degree
  closed := by
    have t : ∂₀ A.val = 0 := A.closed
    change ∂₀ (inclusionMap A.val) = 0
    rw [d_inclusionMap, t, map_zero]
  class_eq := by
    refine Eq.trans ?_ (congrArg (toQuasiFunctor (inclusion S)).mapCohomology A.class_eq)
    rw [toQuasiFunctor_cohomology, mapH_cl]; rfl

lemma TodaNonzero.of_exact {a : S.cohomology x y} {b : S.cohomology y z} {c : S.cohomology z x}
    (exactness : KernelCovered (S := twisted S)
      ((toQuasiFunctor (inclusion S)).mapCohomology b) ((toQuasiFunctor (inclusion S)).mapCohomology c))
    (pureY : SimpleDegreeZeroEnd y) (na : a ≠ 0) (nb : b ≠ 0) :
    TodaNonzero p q r a b c := by
  intro A B C f h gf df gh dh k dk
  obtain ⟨w⟩ := conePresentation A.val A.degree A.closed
  obtain ⟨i, v, gi, gv, ia, vi, cv⟩ :=
    ConePresentation.extension (liftRep A) (liftRep B) (liftRep C) w (homogeneous_inclusionMap gf)
      (by rw [d_inclusionMap, df, inclusionMap_mul]; rfl)
      (homogeneous_inclusionMap gh) (by rw [d_inclusionMap, dh, inclusionMap_mul]; rfl)
      (k := inclusionMap k) (by rw [d_inclusionMap, dk, map_sub, map_smul, inclusionMap_mul, inclusionMap_mul]; rfl)
  have ff : (toQuasiFunctor (inclusion S)).FullyFaithful :=
    (toQuasiFunctor_fullyFaithful_iff _).mpr (fun _ _ => bijective_quasi _ inclusionMap_bij)

  have gb : Morita.Homogeneous q b := B.class_eq ▸ (S.homComplex ..).cl_G B.closed B.degree
  exact obstruction exactness ((toQuasiFunctor (inclusion S)).mapCohomology.map_degree gb)
    ((SimpleDegreeZeroEnd.map_iff (inclusion S).toQuasiFunctor (ff y y)).mpr pureY)
    (fun e => na ((ff x y).1 (e.trans (map_zero _).symm)))
    (fun e => nb ((ff y z).1 (e.trans (map_zero _).symm)))
    gi gv ia vi cv

lemma TodaNonzero.scalar {a : S.cohomology x y} {b : S.cohomology y z} {c : S.cohomology z x}
    (t : TodaNonzero p q r a b c) (pureX : SimpleDegreeZeroEnd x) (d : r + q + p = step)
    (A : Homogeneous.Representative p a) (B : Homogeneous.Representative q b)
      (C : Homogeneous.Representative r c)
    {f : S.homComplex x z} {h : S.homComplex y x} (gf : TwistedComplex.Homogeneous (q+p-step) f)
    (df : ∂₀ f = B.val ⊚₀ A.val) (gh : TwistedComplex.Homogeneous (r+q-step) h)
    (dh : ∂₀ h = C.val ⊚₀ B.val) :
    ∃ u : ℂ, u ≠ 0 ∧ ∃ cl,
      (S.homComplex x x).cl (h ⊚₀ A.val - sign ℂ r • (C.val ⊚₀ f)) cl = u • S.underlying.one x := by
  have g : TwistedComplex.Homogeneous 0 (h ⊚₀ A.val - sign ℂ r • (C.val ⊚₀ f)) := by
    apply Submodule.sub_mem
    · rw [show (0 : Degree) = r+q-step+p by rw [← d]; abel]
      exact homogeneous_mul gh A.degree
    · rw [show (0 : Degree) = r+(q+p-step) by rw [← d]; abel]
      exact Submodule.smul_mem _ _ (homogeneous_mul C.degree gf)
  have e : ∂₀ (h ⊚₀ A.val - sign ℂ r • (C.val ⊚₀ f)) = 0 := by
    rw [map_sub, d_mul gh, map_smul, d_mul C.degree, dh, df,
      show ∂₀ A.val = 0 from A.closed, show ∂₀ C.val = 0 from C.closed,
      map_zero, smul_zero, add_zero, zero_mul, zero_add]

    rw [smul_smul, sign_sq, one_smul, assoc, sub_self]
  obtain ⟨u, w⟩ := pureX.spans ((S.homComplex ..).cl_G e g)
  refine ⟨u, ?_, e, w⟩
  rintro rfl
  rw [zero_smul] at w
  obtain ⟨k, dk⟩ := ((S.homComplex ..).cl_eq0 _).mp w
  exact t A B C f h gf df gh dh k dk

/-! Application to the crossing triangles. -/

variable {A B I J : S}

/-- Exact going round the triple. -/
structure KernelExact (a : S.cohomology x y) (b : S.cohomology y z) (c : S.cohomology z x) :
    Prop where
  ab : KernelCovered a b
  bc : KernelCovered b c
  ca : KernelCovered c a

lemma NegativeTriangle.kernelExact {k : S.cohomology J A} {a : S.cohomology A I}
    {s : S.cohomology I J}
    (t : NegativeTriangle k a s) : KernelExact k a s where
  ab := by
    intro u v h
    obtain ⟨_, p, t⟩ := t
    obtain ⟨x, e⟩ := (t.post u).fg.lift h
    exact ⟨p.inv ⋄ x, by rw [← cohomComp_assoc, e]⟩
  bc := by
    intro u v h
    obtain ⟨_, p, t⟩ := t
    exact (t.post u).gh.lift (by rw [cohomComp_assoc, h, map_zero])
  ca := by
    intro u v h
    obtain ⟨_, p, t⟩ := t
    obtain ⟨x, e⟩ :=
      (t.post u).hf.lift (y := p.val ⋄ v) (by rw [cohomComp_assoc, p.crossing_after, h])
    exact ⟨x, by rw [← p.crossing_after v, ← e, cohomComp_assoc p.val, p.crossing_after]⟩

lemma PositiveTriangle.kernelExact {i : S.cohomology I B} {j : S.cohomology B J}
    {t : S.cohomology J I}
    (e : PositiveTriangle i j t) : KernelExact i j t where
  ab := by
    intro u v h
    obtain ⟨_, p, e⟩ := e
    exact (e.post u).fg.lift (by rw [cohomComp_assoc, h, map_zero])
  bc := by
    intro u v h
    obtain ⟨_, p, e⟩ := e
    obtain ⟨x, w⟩ :=
      (e.post u).gh.lift (y := p.val ⋄ v) (by rw [cohomComp_assoc, p.crossing_after, h])
    exact ⟨x, by rw [← p.crossing_after v, ← w, cohomComp_assoc p.val, p.crossing_after]⟩
  ca := by
    intro u v h
    obtain ⟨_, p, e⟩ := e
    obtain ⟨x, w⟩ := (e.post u).hf.lift h
    exact ⟨p.inv ⋄ x, by rw [← cohomComp_assoc, w]⟩

variable (u : S.Crossing A B I J)

lemma negative_toda_nonzero : TodaNonzero smoothingShift 0 saddleDegree u.k u.a u.s :=
  .of_exact (u.minus.map (inclusion S).toQuasiFunctor).kernelExact.bc u.pureA u.k_ne u.a_ne

lemma positive_toda_nonzero : TodaNonzero 0 smoothingShift saddleDegree u.i u.j u.t :=
  .of_exact (u.plus.map (inclusion S).toQuasiFunctor).kernelExact.bc u.pureB u.i_ne u.j_ne

lemma rotated_toda_nonzero : TodaNonzero saddleDegree 0 smoothingShift u.t u.i u.j :=
  .of_exact (u.plus.map (inclusion S).toQuasiFunctor).kernelExact.ab u.pureI u.leadingHom_t.ne
    u.i_ne

end Crossing

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
