import OAI.Geometry.Skein.Projection.ConicalMovies

/-!
Modify the linear parts of an ambient isotopy near the vertices while keeping its endpoints fixed.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinearIsotopy
variable {E D : Type} [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup D][NormedSpace ℝ D][FiniteDimensional ℝ D]

def innerProduct : E→L[ℝ]E→L[ℝ]ℝ :=
  let a : E≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
     .ofFinrankEq (by simp)
  ContinuousLinearMap.precomp ℝ a.toContinuousLinearMap ∘L (innerSL ℝ) ∘L a.toContinuousLinearMap

lemma normSq_pos {v : E} (h : v ≠ 0) : 0 < innerProduct v v := by
 let a : E≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := .ofFinrankEq (by simp)
 exact real_inner_self_pos.mpr (show a v ≠ 0 by simpa using h)

variable (r : E) (f : E→L[ℝ]ℝ) (h : f r = 1)

def projectToKernel := ContinuousLinearMap.id ℝ E - f.smulRight r

def normSq (v : E) : ℝ := innerProduct (projectToKernel r f v) (projectToKernel r f v)

def dual (v : E) :=
  f + ((1-f v)/(normSq r f v)) • (innerProduct (projectToKernel r f v) ∘L projectToKernel r f)

def rankOnePath (s : ℝ) (v : E) : E→L[ℝ]E :=
 ContinuousLinearMap.id .. + s • (dual r f v).smulRight (r-v)

variable {r f v}
include h
omit [FiniteDimensional ℝ E] in
lemma projectToKernel_eq : projectToKernel r f r = 0 := by simp [projectToKernel, h]

lemma dual_ref : dual r f v r = 1 := by simp [dual, projectToKernel_eq h, h]

omit h in
lemma smooth_rankOnePath {v : ℝ→E} (i : ContDiff ℝ ∞ v) (j : ∀t, projectToKernel r f (v t) ≠ 0) :
  ContDiff ℝ ∞ (fun x : TransversePlane => rankOnePath r f x.1 (v x.2)) := by
 have q : ∀x : TransversePlane, normSq r f (v x.2) ≠ 0 := fun x => (normSq_pos (j _)).ne'
 unfold rankOnePath dual normSq
 refine contDiff_const.add (contDiff_fst.smul (ContDiff.smulRight ?_ (by fun_prop)))
 fun_prop (disch := exact q)

variable {v : E}

omit h in
lemma dual_self (j : projectToKernel r f v ≠ 0) : dual r f v v = 1 := by
 simp only [dual, normSq, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
 field_simp [(normSq_pos j).ne']
 ring

lemma rankOnePath_invertible (s : ℝ) (j : projectToKernel r f v ≠ 0) :
 (rankOnePath r f (-s) v) ∘L rankOnePath r f s v = 1 := by
 ext x
 simp only [rankOnePath, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
     ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_apply_eq_self,
   map_add, map_smul, map_sub, dual_self j, dual_ref h]
 simp

omit h in
lemma rankOnePath_end (j : projectToKernel r f v ≠ 0) : rankOnePath r f 1 v v = r := by
  simp [rankOnePath, dual_self j]

omit h
def radialImage (u : ℝ→E) : Set E := range fun z : TransversePlane => z.2 • u z.1

omit [FiniteDimensional ℝ E] in
lemma radialImage_lowerDimensional {u : ℝ→E} (d : 2 < Module.finrank ℝ E) (n : ContDiff ℝ ∞ u) :
    GenericProjection.LowerDimensional (radialImage u):=Or.inr ⟨by omega,
       ((contDiff_snd.smul (n.of_le (by simp)|>.comp contDiff_fst)).differentiable_one.dimH_range_le).trans (by
          rw[Module.finrank_prod, Module.finrank_self];gcongr;omega)⟩

omit [FiniteDimensional ℝ E] in
lemma projectToKernel_ne_zero {u : ℝ→E} (t) (a : r ∉ radialImage u) (e : u t ≠ 0) :
    projectToKernel r f (u t) ≠ 0 := by
 intro m
 have v : u t = f (u t) • r :=
   sub_eq_zero.mp m
 have j:f (u t)≠0:=fun n=>e <| by conv => lhs;rw [v,n,zero_smul]
 exact a ⟨(t, (f (u t))⁻¹), inv_smul_eq_iff₀ j |>.2 v⟩

lemma exists_invertible_path {u w : ℝ→E} (d : 2 < Module.finrank ℝ E) (n : ContDiff ℝ ∞ u)
    (m : ContDiff ℝ ∞ w)
 (v : ∀t, u t ≠ 0)(y : ∀t, w t ≠ 0) :
    ∃F : TransversePlane→E→L[ℝ]E, ContDiff ℝ ∞ F ∧
       (∀q, Function.Injective (F q)) ∧ (∀t, F (0, t) = 1) ∧ (∀t, F (1, t) (u t) = w t) ∧
       (∀q, u q.2 = w q.2 → F q = 1) := by
 obtain ⟨r, a⟩ :=
   ((radialImage_lowerDimensional d n).union (radialImage_lowerDimensional d m)).dense.nonempty

 have j : 0 < innerProduct r r := by
   apply normSq_pos; rintro rfl
   exact a (.inl ⟨(0, 0), zero_smul ..⟩)
 let g : E→L[ℝ]ℝ := (innerProduct r r)⁻¹ • innerProduct r
 have t : g r = 1 := inv_mul_cancel₀ j.ne'
 have p := fun x => projectToKernel_ne_zero (f := g) x (fun e => a (.inl e)) (v x)
 have q := fun x => projectToKernel_ne_zero (f := g) x (fun e => a (.inr e)) (y x)
 have i(k : E)(p : projectToKernel r g k ≠ 0)(s) : Function.Injective (rankOnePath r g s k) :=
     Function.LeftInverse.injective <|
        show Function.LeftInverse (rankOnePath r g (-s) k) _ from fun x => DFunLike.congr_fun
          (rankOnePath_invertible t s p) x
 refine ⟨fun z => rankOnePath r g (-z.1) (w z.2) ∘L rankOnePath r g z.1 (u z.2),
    ((smooth_rankOnePath m q).comp (contDiff_fst.neg.prodMk contDiff_snd)).clm_comp (smooth_rankOnePath n p),
   fun _=> (i _ (q _) _).comp (i _ (p _) _), fun _=>by simp [rankOnePath];rfl,
   fun x => ?_,
   fun z e=> by dsimp;rw[e,rankOnePath_invertible t _ (q _)]⟩
 rw[ContinuousLinearMap.comp_apply, rankOnePath_end (p x)]
 exact (congrArg (rankOnePath r g (-1) (w x) : E→L[ℝ]E) (rankOnePath_end (q x)).symm).trans
   (DFunLike.congr_fun (rankOnePath_invertible t 1 (q x)) (w x))

end LinearIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinearIsotopy
open ContinuousLinearMap

def spatialLift (B : Space→L[ℝ]Space) : SpaceTime→L[ℝ]SpaceTime :=
 (fst ℝ ℝ Space).prod (B ∘L snd ..)

def shear (F : Space→L[ℝ]ℝ) : SpaceTime→L[ℝ]SpaceTime :=
 ((fst ..) - F ∘L snd ..).prod (snd ..)

def timeAxis : SpaceTime := (1, 0)

variable {B : Space→L[ℝ]Space} {A : SpaceTime→L[ℝ]SpaceTime}

lemma smooth_spatialLift {u : TransversePlane→Space→L[ℝ]Space} (d : ContDiff ℝ ∞ u) :
   ContDiff ℝ ∞ (fun z => spatialLift (u z)) := by
  simp_rw [show spatialLift = fun B => inl ℝ ℝ Space ∘L fst ℝ ℝ Space +
    inr ℝ ℝ Space ∘L (B ∘L snd ..) by funext B;ext <;> simp [spatialLift]]
  fun_prop

lemma injective_spatialLift (d : Function.Injective B) : Function.Injective (spatialLift B) := by
 intro x y e;exact Prod.ext (show (spatialLift B x).1 = (spatialLift B y).1 from congrArg Prod.fst e) (d (congrArg Prod.snd e))

lemma shear_inj (F) : Function.Injective (shear F) := by
 rintro ⟨u, v⟩ ⟨z, w⟩ e
 simp [shear] at e
 ext <;>dsimp <;>grind

lemma smooth_shear {u : TransversePlane→Space→L[ℝ]ℝ} (d : ContDiff ℝ ∞ u) :
   ContDiff ℝ ∞ (fun z => shear (u z)) := by
  simp_rw [show shear = fun F => ContinuousLinearMap.id ℝ SpaceTime - inl ℝ ℝ Space ∘L F ∘L snd .. by
    funext B;ext <;> simp [shear]]
  fun_prop

def timeComponent (A : SpaceTime→L[ℝ]SpaceTime) : Space→L[ℝ]ℝ := fst .. ∘L A ∘L inr ..

def spatialComponent (A : SpaceTime→L[ℝ]SpaceTime) : Space→L[ℝ]Space := snd .. ∘L A ∘L inr ..

lemma factor_shear {A : SpaceTime→L[ℝ]SpaceTime} (y : A timeAxis = timeAxis) :
     A ∘L shear (timeComponent A) = spatialLift (spatialComponent A) := by
  refine ContinuousLinearMap.ext (fun x => ?_)

  change A (x.1-(A (0, x.2)).1, x.2) = (x.1, (A (0, x.2)).2)
  rw [show (x.1-_, x.2) = (x.1-(A (0, x.2)).1) • timeAxis +
      (0, x.2) by simp [timeAxis], map_add, map_smul, y]
  ext <;> simp [timeAxis]

lemma spatialComponent_injective (y : A timeAxis = timeAxis) (q : Function.Injective A) :
      Function.Injective (spatialComponent A) := by
   intro x y' e
   have p : Function.Injective (spatialLift (spatialComponent A)) := by
     rw [←factor_shear y]; exact q.comp (shear_inj _)
   exact congrArg Prod.snd (p (a₁ := (0, x)) (a₂ := (0, y')) (Prod.ext rfl e))

lemma spatialLift_id : spatialLift 1 = 1 := rfl

lemma spatialComponent_id : spatialComponent 1 = 1 := rfl

lemma timeComponent_id : timeComponent 1 = 0 := rfl

lemma shear_zero:shear 0=1:=by ext;all_goals simp[shear]

/-- Linear deformation of loops to block form. -/
lemma exists_spatial_path
 {A : ℝ→SpaceTime→L[ℝ]SpaceTime}
 (i : ∀t, Function.Injective (A t))(c : ContDiff ℝ ∞ A) :
 ∃(F : TransversePlane→SpaceTime→L[ℝ]SpaceTime) (R : ℝ→Space→L[ℝ]Space),
    ContDiff ℝ ∞ R ∧ (∀t, Function.Injective (R t)) ∧ (∀t, R t e₃ = e₃)
    ∧ ContDiff ℝ ∞ F ∧ (∀z, Function.Injective (F z))
    ∧ (∀t, F (0, t) = A t) ∧ (∀t, F (1, t) = spatialLift (R t))
    ∧ (∀z, A z.2 = 1→F z = 1) := by
 have g : timeAxis ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
 obtain ⟨D, m, j, p, u, w⟩ :=
   exists_invertible_path (u := fun t => A t timeAxis) (w := fun _ => timeAxis)
   (by simp [SpaceTime, Space, TransversePlane]) (by fun_prop) contDiff_const
   (fun t => fun h => g (i t (by rw[h, map_zero]))) (fun _ => g)

 let B(t) := D (1, t) ∘L A t
 have b:ContDiff ℝ ∞ B:=by unfold B;fun_prop
 let H(t) := spatialComponent (B t)
 have n(t) : Function.Injective (H t) := spatialComponent_injective (u t) ((j _).comp (i _))
 have l:ContDiff ℝ ∞ H:=by unfold H spatialComponent;fun_prop
 have e : e₃ ≠ 0 := fun i => one_ne_zero (congrArg (·.2.2) i)
 obtain ⟨E, d, h, t, k, y⟩ := exists_invertible_path (u := fun t => H t e₃) (w := fun _ => e₃)
    (by simp[Space, TransversePlane]) (l.clm_apply contDiff_const) contDiff_const
    (fun t a => e (n t (by rw [a, map_zero]))) (fun _ => e)

 have s := smooth_shear (u := fun z => z.1 • timeComponent (B z.2)) (by unfold timeComponent;fun_prop)
 refine ⟨fun z => spatialLift (E z) ∘L D z ∘L A z.2 ∘L shear (z.1 • timeComponent (B z.2)),
   fun t => E (1, t) ∘L H t,
   by fun_prop,fun t=>(h _).comp (n _),k,
   (smooth_spatialLift d).clm_comp (m.clm_comp ((c.comp contDiff_snd).clm_comp s)),
   fun z => (injective_spatialLift (h _)).comp ((j _).comp ((i _).comp (shear_inj _))),
   fun a=>by dsimp only; rw[t,p,spatialLift_id,zero_smul,shear_zero];rfl,

   fun a=>by dsimp only; rw [one_smul,show D (1,a) ∘L A a ∘L _=spatialLift (H a) from factor_shear (A:= B a) (u a)];rfl,
   fun z q => ?_⟩
 have bp:B z.2=1:=by unfold B;rw [w (1,z.2) (by dsimp;rw[q];rfl),q];rfl
 have hp:H z.2=1:=by unfold H;rw[bp,spatialComponent_id]
 dsimp only
 rw [y z (by rw [hp];rfl), spatialLift_id, w z (by rw[q];rfl), bp, timeComponent_id, smul_zero, shear_zero, q];rfl

end LinearIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinearIsotopy

private def radialImages {n : ℕ} (y d : Fin n→ℝ→SpaceTime) (i j : Fin n) : Set SpaceTime :=
 range fun z : ℝ×TransversePlane => z.2.2 • ((1-z.2.1) • (y i z.1 - y j z.1)
                           + z.2.1 • (d i z.1 - d j z.1))

lemma exists_injective_homotopy{n : ℕ} {y d : Fin n→ℝ→SpaceTime}
 (sy : ∀i, ContDiff ℝ ∞ (y i))(sd : ∀i, ContDiff ℝ ∞ (d i))
 (ey : ∀p, Function.Injective (fun i => y i p))
 (ed : ∀p, Function.Injective (fun i => d i p))
 {g : ℝ→ℝ}(h : ContDiff ℝ ∞ g)
 (e : ∀p, g p = 0→∀i, y i p = d i p) :
 ∃c : Fin n→TransversePlane→SpaceTime, (∀i, ContDiff ℝ ∞ (c i)) ∧
   (∀p, Function.Injective (fun i => c i p))
    ∧ (∀p i, c i (0, p) = y i p) ∧ (∀p i, c i (1, p) = d i p)
    ∧ ∀q i, g q.2 = 0→c i q = y i q.2 := by

 have h0(i j) : GenericProjection.LowerDimensional (radialImages y d i j) :=
     Or.inr ⟨by simp [SpaceTime,Space,TransversePlane],
        (Differentiable.dimH_range_le (ContDiff.differentiable (n:=∞) (by fun_prop) (by simp))).trans (by simp [SpaceTime,Space,TransversePlane])⟩
 obtain ⟨r, k⟩ :=
   (GenericProjection.LowerDimensional.all fun i => GenericProjection.LowerDimensional.all
       (h0 i)).dense.nonempty

 let l(p)(s : ℝ)(i) := (1-s) • y i p+s • d i p
 let f(q : TransversePlane) := g q.2*q.1*(1-q.1)
 let c(i)(q : TransversePlane) := l q.2 q.1 i + (f q * (i.val : ℝ)) • r
 have a:∀p i, c i (0,p)=y i p:=by simp [c,l,f]
 have b:∀p i,c i (1,p)=d i p:=by simp [c,l,f]

 have u : ∀q i, g q.2 = 0→ c i q = y i q.2 := by
   intro q i t;simp [c, l, f, t, ←e _ t, ←add_smul]
 refine ⟨c, fun _ => by unfold c l f;fun_prop, ?_, a, b, u⟩
 rintro ⟨s, p⟩ i j z
 by_cases m : f (s, p) = 0
 · have eq : g p=0 ∨ s=0 ∨ 1-s=0:=by simpa [f,mul_assoc] using m
   dsimp only at z;rcases eq with m|m|m
   · rw[u (s, p) i m, u (s, p) j m] at z
     exact ey _ z
   · subst s;rw[a, a] at z; exact ey _ z
   rw[←sub_eq_zero.mp m, b, b] at z;exact ed _ z
 by_contra t
 let v := f (s, p)*j.val - f (s, p)*i.val
 have n : v ≠ 0 := by
    rw[show v = _ from (mul_sub _ _ _).symm]
    refine mul_ne_zero m (sub_ne_zero.mpr ?_)
    exact_mod_cast Fin.val_ne_of_ne (Ne.symm t)

 apply k (mem_iUnion_of_mem i (mem_iUnion_of_mem j (show r ∈ radialImages y d i j from ?_)))
 exact ⟨(p, s, v⁻¹), show v⁻¹ • _ = _ from (inv_smul_eq_iff₀ n).mpr (by
    unfold v;rw[sub_smul (f (s, p)*j.val)]
    simp only [smul_sub]
    unfold c l at z
    dsimp at z

    refine sub_eq_zero.mp (Eq.trans ?_ (sub_eq_zero.mpr z)); abel)⟩

end LinearIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

/-- Useful with `IsotopyExtension`. -/
lemma DiffeomorphismFamily.locallyInvertible_act {E J : Type}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup J][NormedSpace ℝ J][FiniteDimensional ℝ J]
 {f : J→E→E}{x : J×E}
 (a : SmoothNear (Function.uncurry f) x) (b : Function.Injective (fderiv ℝ (f x.1) x.2)) :
    LocallyInvertible (DiffeomorphismFamily.act f) x := by
 refine ⟨a.mono fun _ h => contDiffAt_fst.prodMk h, ?_⟩
 rw [show DiffeomorphismFamily.act f = fun z => (z.1, Function.uncurry f z) from rfl,
    (hasFDerivAt_fst.prodMk (a.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]

 have c := fiberDeriv_eq (a.self_of_nhds.differentiableAt (by simp))
 have s : Function.Surjective (fderiv ℝ (f x.1) x.2) :=
   LinearMap.surjective_of_injective (f := (fderiv ℝ (f x.1) x.2).toLinearMap) b
 rintro ⟨w, y⟩
 let m := fderiv ℝ (Function.uncurry f) x
 obtain ⟨k, j⟩ := s (y-m (w, 0))
 have d : m (0, k) = y-m (w, 0) := (DFunLike.congr_fun c k).symm.trans j
 refine ⟨(w, k), Prod.ext rfl ?_⟩
 change m _ = _
 rw[show (w, k) = (w, 0)+(0, k) by simp, map_add, d, add_sub_cancel]

namespace LinearIsotopy
open IsotopyExtension
open ContinuousLinearMap

def isEndpoint (p : ℝ) : Prop := p = 0 ∨ p = 1

lemma pinned_closed: IsClosed {p|isEndpoint p}:= isClosed_eq continuous_id continuous_const
    |>.union (isClosed_eq continuous_id continuous_const)

variable {n : ℕ} {O : Fin n→SpaceTime}

def vertexConstraints (O : Fin n→SpaceTime) : Constraints (Fin n) ℝ SpaceTime where
 compactSets i := unitSegment ×ˢ {O i}
 compact _ := isCompact_Icc.prod isCompact_singleton
 region := univ
 isOpen := isOpen_univ
 directions j := if isEndpoint j then ⊥ else ⊤

lemma pinned_near (x : ℝ) : ∀ᶠ z in 𝓝 x, isEndpoint z→isEndpoint x ∧ z = x := by
   by_cases y : isEndpoint x
   · rcases y with y|y
     · subst x
       exact (gt_mem_nhds zero_lt_one : ∀ᶠ z : ℝ in 𝓝 0, z < 1).mono fun z e a =>
           ⟨.inl rfl, a.resolve_right e.ne⟩
     subst x
     exact (lt_mem_nhds zero_lt_one : ∀ᶠ z : ℝ in 𝓝 1, 0 < z).mono fun z e a =>
           ⟨.inr rfl, a.resolve_left e.ne'⟩
   exact (pinned_closed.isOpen_compl.eventually_mem y).mono fun z e a => (e a).elim

lemma ambientlyRelated
 {C : ℝ→Fin n→ℝ→SpaceTime→SpaceTime}
 (d : ∀i, ContDiff ℝ ∞ (fun z : ℝ×ℝ×SpaceTime => C z.1 i z.2.1 z.2.2))
 (k : ∀s i p, Function.Injective (fderiv ℝ (C s i p) (O i)))
 (q : ∀s p, Function.Injective (fun i => C s i p (O i)))
 (j : ∀i, ∀p, isEndpoint p→∀ᶠ x in 𝓝 (O i), ∀s, C s i p x = C 0 i p x) :
     AmbientlyRelated (vertexConstraints O) (C 0) (C 1) := by
   refine connect isPreconnected_Icc ?_ zero_mem_unitSegment one_mem_unitSegment
   intro s _
   refine ⟨⟨?_, ?_, fun _ => subset_univ _, ?_⟩, fun i _ _ => Eventually.of_forall
       fun _ => (d i).contDiffAt, ?_⟩

   · rintro i ⟨p, x⟩ ⟨_, h⟩
     change x = O i at h;subst x
     exact DiffeomorphismFamily.locallyInvertible_act
        (Eventually.of_forall fun _ => ((d i).comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
        (k s i p)
   · rintro i ⟨p, x⟩ ⟨_, h⟩ ⟨v, y⟩ ⟨_, l⟩ e
     exact Prod.ext (congrArg Prod.fst e : p = v) (Eq.trans h (Eq.symm l))
   · intro i b h
     apply disjoint_left.mpr
     rintro a ⟨⟨p, x⟩, ⟨_, y⟩, u⟩ ⟨⟨r, z⟩, ⟨_, t⟩, v⟩
     have w : p = r := congrArg Prod.fst (u.trans v.symm);subst p
     exact h (q _ r (by
       change x = _ at y;change z = _ at t
       subst x;subst z
       exact congrArg Prod.snd (u.trans v.symm)))
   rintro i ⟨p, x⟩ ⟨_, y⟩
   change x = O i at y;subst x
   filter_upwards [
    continuousAt_snd.fst.eventually (pinned_near p),
    continuousAt_snd.snd.eventually (eventually_all.mpr fun h => j i p h)] with z e u
   simp only [vertexConstraints]
   split
   · rename_i l
     have ⟨a, x⟩ := e l
     rw[x, u a, u a s, sub_self]
     exact Submodule.zero_mem _
   trivial

end LinearIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinearIsotopy
open ContinuousLinearMap

variable {n : ℕ} {O : Fin n→SpaceTime} {f : ℝ→SpaceTime→SpaceTime} {c : Fin n→ℝ→ℝ}

def jet (O : Fin n→SpaceTime) (f : ℝ→SpaceTime→SpaceTime) (i : Fin n) (p) :=
 fderiv ℝ (f p) (O i)

def affine (A : SpaceTime→L[ℝ]SpaceTime) (b c : SpaceTime) : SpaceTime→SpaceTime :=
  fun x => A (x-b)+c

lemma hasFDerivAt_affine (A : SpaceTime→L[ℝ]SpaceTime) (b c x) : HasFDerivAt (affine A b c) A x :=
 ((A.hasFDerivAt.comp _ ((hasFDerivAt_id x).sub_const b)).add_const c)

lemma smooth_rescaledJet (g : DiffeomorphismFamily f)
 (k : ∀i, ContDiff ℝ ∞ (c i))(v : ∀i p, 0 < c i p) :
 ∀i, ContDiff ℝ ∞ (fun p => (c i p)⁻¹ • jet O f i p) := by
 intro i
 apply ContDiff.smul ((k i).inv (fun p => (v i p).ne'))
 unfold jet
 exact g.smooth.fderiv contDiff_const (by simp)

structure AdaptedIsotopy {n : ℕ} (O : Fin n→SpaceTime) (c : Fin n→ℝ→ℝ) (R : Fin n→ℝ→Space→L[ℝ]Space)
    (f : ℝ→SpaceTime→SpaceTime) :
    Prop where
 flow : DiffeomorphismFamily f
 fixedAtInfinity : ∀ᶠ x in cocompact SpaceTime, ∀p, f p x = x
 smooth_frame : ∀i, ContDiff ℝ ∞ (R i)
 inj : ∀i p, Function.Injective (R i p)
 upright : ∀i p, R i p e₃ = e₃
 fixedEndpoints : ∀p, isEndpoint p →∀i, R i p = 1
 localForm : ∀p ∈ unitSegment, ∀i, ∀ᶠ z in 𝓝 (p, O i),
     f z.1 z.2 = affine (c i z.1 • spatialLift (R i z.1)) (O i) (O i) z.2
 positive_scale : ∀i p, 0 < c i p

lemma interpolate
 (t : Function.Injective O)
 (a : DiffeomorphismFamily f)
 (u : ∀ᶠ x in cocompact SpaceTime, ∀p, f p x = x)
 (d : ∀i, ContDiff ℝ ∞ (c i))(r : ∀i p, 0 < c i p)
 (y : ∀p, isEndpoint p→∀i, f p=ᶠ[𝓝 (O i)]
     affine (c i p • 1) (O i) (O i)) :
   ∃ F R, AdaptedIsotopy O c R F ∧ ∀p, isEndpoint p → F p = f p := by
 let j := jet O f
 have m(p)(v : isEndpoint p)(i) : f p (O i) = O i := by
    rw[(y p v i).self_of_nhds];simp [affine]

 have l(p)(v : isEndpoint p)(i) : j i p = c i p • 1 :=
   (y p v i).fderiv_eq.trans (hasFDerivAt_affine ..).fderiv

 obtain ⟨g, o, x, b, e, n⟩ :=
   exists_injective_homotopy (n := n) (y := fun i p => f p (O i)) (d := fun i _ => O i)
     (fun _ => a.smooth.comp (contDiff_id.prodMk contDiff_const)) (fun _ => contDiff_const)
     (fun _ => (a.invertible _).bijective.1.comp t) (fun _ => t)
     (g := fun p => p*(p-1)) (by fun_prop)
     (fun p h => m p (by simpa [sub_eq_zero, isEndpoint] using h))
 let A := fun i p => (c i p)⁻¹ • j i p
 have i0(i p) : Function.Injective (A i p) := by
    intro q s y
    exact (LinearMap.injective_iff_surjective (f := (j i p).toLinearMap)).mpr
       (a.invertible p|>.surjective_fderiv _)
       ((smul_right_injective SpaceTime (inv_ne_zero (r i p).ne')) y)
 choose H R fR inj upright fH Hq H0 H1 stay
    using fun i => exists_spatial_path (i0 i) (smooth_rescaledJet a d r i)
 have z0(i p)(h:isEndpoint p):A i p=1:=by unfold A;rw[l p h i,inv_smul_smul₀ (r i p).ne']

 let w : ℝ→Fin _→ℝ→SpaceTime→SpaceTime := fun s i p y =>
    affine (c i p • H i (s, p)) (O i) (g i (s, p)) y +
     (1-s) • (f p y - affine (j i p) (O i) (f p (O i)) y)

 have orig (i p x) : w 0 i p x = f p x := by
    unfold w; rw[H0, show A i p = _ from rfl];unfold A
    rw[smul_inv_smul₀ (r _ _).ne', b, sub_zero, one_smul, add_sub_cancel]
 have z : IsotopyExtension.AmbientlyRelated (vertexConstraints O) (w 0) (w 1) := by
   apply ambientlyRelated
   · intro i;unfold w affine
     have h : ContDiff ℝ ∞ (j i) := a.smooth.fderiv contDiff_const (by simp)
     have u := a.smooth
     fun_prop
   · intro s i p
     have g : HasFDerivAt (w s i p) (c i p • H i (s, p)) (O i) := by
         convert ((hasFDerivAt_affine _ _ _ _).add (((((a.invertible p).smooth.differentiable (by simp) (O i)).hasFDerivAt).sub
             (hasFDerivAt_affine (j i p) (O i) (f p (O i)) (O i))).const_smul (1-s))) using 1; try rfl
         change _ = _ + _ • (j i p - j i p)
         simp
     rw [g.fderiv]
     intro y v q
     exact Hq i (s, p) ((smul_right_injective SpaceTime (r i p).ne') q)
   · intro s p i v h
     exact x (s, p) (by simpa [w, affine] using h)
   intro i p k
   filter_upwards [y p k i] with v h s
   rw[orig]
   have n' : g i (s, p) = O i :=
     (n _ _ (by simpa [sub_eq_zero, isEndpoint] using k)).trans (m p k i)
   show _ + _ = _
   rw [n', stay _ _ (z0 _ p k), l p k, m p k, h, sub_self, smul_zero, add_zero]

 obtain ⟨l, ⟨U, k, _, o, m, n⟩, j⟩ := z
 refine ⟨fun p x => l p (f p x), R, ⟨m.mul a, ?_, fR, inj, upright, ?_, ?_, r⟩, ?_⟩
 · exact (u.and ((k.image continuous_snd).compl_mem_cocompact : ∀ᶠ v in cocompact SpaceTime,
         v ∉ _)).mono
     (fun x g p => by rw[g.1]; exact o (p, x) fun h => g.2 (mem_image_of_mem _ h))
 · intro p u i
   have v := stay i (1, p) (z0 i p u)
   rw[H1] at v
   exact ContinuousLinearMap.ext fun x => congrArg Prod.snd (DFunLike.congr_fun v (0, x))
 · intro p q i
   filter_upwards [show ∀ᶠ _ in 𝓝 (p, O i), _ from nhds_le_nhdsSet
      (show (p, O i) ∈ (vertexConstraints O).compactSets i from ⟨q, rfl⟩) (j i)] with y u
   rw[←orig i, u]
   simp [w, H1, e]
 intro p u; funext v
 have h := n p (f p v)
 simp only [vertexConstraints, ite_eq_left u] at h
 exact sub_eq_zero.mp h

end LinearIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma FramedSurface.eq_of_agreeAt {W Z : FramedSurface} (h : ∀x, W.AgreeAt Z x) : W = Z := by
  cases W;cases Z
  exact congr (congrArg FramedSurface.mk (Set.ext fun _ => (h _).1)) (funext fun _ => (h _).2)

lemma FramedSurface.pullback_eq_self {f : SpaceTime→SpaceTime} {W : FramedSurface}
 (z : W.ZeroOffSupport)
 (i : Function.Injective f)
 (k : ∀x ∈ W.support, f=ᶠ[𝓝 x]id) :
   W.pullback f = W := by
 apply FramedSurface.eq_of_agreeAt; intro x
 by_cases n : x ∈ W.support
 · exact (FramedSurface.AgreeAt.etch (FramedSurface.AgreeAt.refl ..) (k x n)).trans
       (by rw [show W.pullback id = W from W.pullback_id]; exact FramedSurface.AgreeAt.refl ..)
 exact (((z.etch f).copy (fun h => n ((i ((k _ h).self_of_nhds : f (f x) = f x)) ▸ h : x ∈
         W.support)))).trans (z.copy n).symm

namespace LinearIsotopy

lemma invertible_translation(p : SpaceTime) : SmoothInvertible (fun x => x+p) :=
 ⟨contDiff_id.add contDiff_const,
 ⟨fun _ _ => add_right_cancel, fun x => ⟨x-p, sub_add_cancel x p⟩⟩,
 fun _=>by change Function.Surjective (fderiv ℝ (fun x:SpaceTime=>id x+p) _); rw [((hasFDerivAt_id _).add_const p).fderiv];exact Function.surjective_id⟩

variable {n : ℕ} {C : LinkFamily n} {W : FramedSurface} {N : GenericLink}

def base (C : LinkFamily n) := GenericLink.vertex ∘ C.centers

lemma base_inj (C : LinkFamily n) : Function.Injective (base C) :=
   fun _ _ e => C.distinct_x (congrArg (·.2.1) e)

theorem exists_adaptedIsotopy {f : SpaceTime→SpaceTime} (v : C.PositiveConicalMovie N W)
  (d : SmoothInvertible f)(s : f =ᶠ[cocompact SpaceTime] id)
  (z : ∀i, ∃k, 0 < k ∧ f=ᶠ[𝓝 (base C i)]GenericLink.zoom (C.centers i) (C.centers i) k) :
 ∃c g R, AdaptedIsotopy (base C) c R g ∧ g 1 = f ∧ W.pullback (g 0) = W := by
 obtain ⟨K, h, m⟩ := mem_cocompact.mp s
 obtain ⟨a, l⟩ := (h.image continuous_fst).bddAbove
 let x : SpaceTime := (a+1, 0)
 let r := Real.smoothTransition
 have sm : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff
 have rng(p) : r p ∈ unitSegment := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
 let F := fun p (y : SpaceTime) => f (y+(1-r p) • x) + -(1-r p) • x
 have n : DiffeomorphismFamily F :=
   ⟨fun p => (invertible_translation _).mul (d.mul (invertible_translation _)), by have := d.smooth; unfold F;fun_prop⟩
 have i{p y}(b : y+(1-r p) • x ∉ K) : F p y = y := by
   unfold F
   rw [show f _ = _ from m b, id_eq, neg_smul, add_neg_cancel_right]
 have j(y : SpaceTime)(u : 0 ≤ y.1) : F 0=ᶠ[𝓝 y] id := by
   filter_upwards [continuousAt_fst.eventually (lt_mem_nhds
         ((show (-1 : ℝ) < 0 by norm_num).trans_le u) : ∀ᶠ z in 𝓝 y.1, -1 < z)] with w e

   apply i
   simp [r]
   exact fun g => by
     have k : (w+x).1 ≤ a := l (mem_image_of_mem _ g)
     simp [x] at k;linarith
 have endF:F 1=f:=by funext; simp [F,r]
 choose k g u using z
 let c := fun i p => Real.exp (p* Real.log (k i))
 obtain ⟨H, R, t, y⟩ := interpolate (f := F) (c := c) (base_inj C) n
    (by
      filter_upwards [(show IsCompact ((fun z : SpaceTime×ℝ => z.1-(1-z.2) • x) '' (K×ˢunitSegment))
       from (h.prod isCompact_Icc).image (by fun_prop)).compl_mem_cocompact] with z v p
      exact i fun u => v ⟨(_, r p), ⟨u, rng _⟩, add_sub_cancel_right ..⟩)
     (fun i => by unfold c;fun_prop) (fun _ _ => Real.exp_pos _) (fun p y h => by
        rcases y with rfl|rfl
        · exact (j _ le_rfl).mono fun x e=>by rw[e];simp[c,affine]
        · rw [endF]
          rw[show c h 1 = k h by simp[c, Real.exp_log (g h)]]
          exact u h)
 exact ⟨_, _, _, t, (y _ (.inr rfl)).trans endF, by
   rw [y 0 (.inl rfl)]
   exact FramedSurface.pullback_eq_self v.zeroOffSupport (n.invertible 0).bijective.1 (fun _ m => j _ (v.positive _ m).le)⟩

end LinearIsotopy

end

end OAI.Geometry.Skein.Projection
