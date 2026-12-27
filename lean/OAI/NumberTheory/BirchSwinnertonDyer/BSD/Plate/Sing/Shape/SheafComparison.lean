module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.SheafCo
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Algebra.Exact.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Comparison with sections and constant sheaf. -/

open Filter Topology TopologicalSpace

namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X}

/-- Choose labels locally from finite sets. -/
private theorem label_choice [MetrizableSpace X] {ι : Type} [Nonempty ι]
    (v : ι → Set X) (hv : ∀ i, IsOpen (v i)) :
    ∃ p : X → ι, ∀ y ∈ ⋃ i, v i,
      ∃ t : Set ι, t.Finite ∧ (∀ i ∈ t, y ∈ v i) ∧ ∀ᶠ z in 𝓝 y, p z ∈ t := by
  let := metrizableSpaceMetric X
  let U := ⋃ i, v i
  classical
  choose j hj using fun y : U => Set.mem_iUnion.mp y.property
  choose k kn kc kv using fun y : U =>
    exists_mem_nhds_isClosed_subset (((hv (j y)).preimage continuous_subtype_val).mem_nhds (x := y) (hj y))
  obtain ⟨w,_,wc,wf,wk⟩ := precise_refinement (fun y => interior (k y)) (fun _ => isOpen_interior)
    (Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (kn y)⟩)
  choose l hl using fun y : U => Set.mem_iUnion.mp (wc.symm ▸ Set.mem_univ y : y ∈ ⋃ z, w z)
  let p : X → ι := fun y => if h : y ∈ U then j (l ⟨y,h⟩) else Classical.ofNonempty
  refine ⟨p,?_⟩
  suffices ∀ y : U, ∃ t : Set ι, t.Finite ∧ (∀ i ∈ t, y.val ∈ v i) ∧
      ∀ᶠ z in 𝓝 y.val, p z ∈ t from fun y hy => this ⟨y,hy⟩
  intro y
  refine ⟨_,(wf.closure.point_finite y).image j, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact kv z (closure_minimal ((wk z).trans interior_subset) (kc z) hz)
  rw [← (isOpen_iUnion hv).isOpenEmbedding_subtypeVal.map_nhds_eq y,eventually_map]
  filter_upwards [wf.closure.eventually_subset (fun _ => isClosed_closure) y] with z e
  exact ⟨l z,e (subset_closure (hl z)),by dsimp [p]; rw [_root_.dite_eq_left z.property]⟩

private theorem patch_raw {ι : Type} (p : X → ι) (a : ι → S.raw M) {j : ℤ}
    (ha : ∀ i, (S.raw M).Deg j (a i)) :
    ∃ b : S.raw M, ∀ x b' (t : Set ι), t.Finite → (∀ᶠ y in 𝓝 x, p y ∈ t) →
      (∀ i ∈ t, rZeroNear x (a i - b')) → rZeroNear x (b-b') := by
  let φ n (c : S.Cube n) := a (p (c 0)) c.gen
  have h n (c : S.Cube n) (hc : Degen c) : φ n c = 0 := by
    simp [φ,c.gen_zero hc]
  refine ⟨rawOf φ ?_, ?_⟩
  · refine ⟨{j.toNat},fun n hn c => ?_⟩
    simp at hn
    dsimp [φ]
    rw [← (DG.dualOver.deg_iff _).mp (ha _) _,c.deg_gen.eq_zero (by omega),map_zero]
  intro x b t ht hp he
  choose! v hv van using he
  refine ⟨_, inter_mem hp ((biInter_mem ht).mpr hv), rZeroOn_iff.mpr (fun n c hc => ?_)⟩
  have hi := (hc (Set.mem_range_self 0)).1
  have sub : Set.range c ⊆ v (p (c 0)) := fun _ hy => Set.mem_iInter₂.mp (hc hy).2 _ hi
  rw [DG.dualOver.sub_apply,rawOf_gen _ _ c (h n c)]
  exact (van _ hi).gen c sub

abbrev toΓOn (S : Shape X) (M : Type) [AddCommGroup M] (v : Set X) :
    (S.co M).Hom ((S.sheaf M).ΓOn v) :=
  ((S.sheaf M).res v).comp (S.toΓ M)

/-- Every section (even on an arbitrary subset) is represented by a cochain. -/
theorem toΓOn_surjective [MetrizableSpace X] (S : Shape X) (M : Type) [AddCommGroup M]
    (v : Set X) :
    Function.Surjective (S.toΓOn M v) := by
  refine DG.Hom.surjective_of_deg _ (fun j s hs => ?_)
  cases isEmpty_or_nonempty v
  · exact ⟨0, DFunLike.ext _ _ fun y => isEmptyElim y⟩
  let g (x : X) := (S.germ M x).comp (S.cq M)
  have iff (x : X) (b c) : g x b = g x c ↔ rZeroNear x (b-c) := by
    simp only [g,DG.Hom.comp_apply,germ_eq,← map_sub,cZeroNear_cq]
  have hx (y : v) : ∃ a, (S.raw M).Deg j a ∧ g y a = s y :=
    (g y).lift_deg₀ (((_ : Sheaf v).eval y).deg₀ hs)
      (((S.germ_surjective M y.val).comp (S.cq_surjective M)) _)
  choose a ha ea using hx
  have he (y : v) : ∀ᶠ z : v in 𝓝 y, g z (a y) = s z :=
    ((S.toΓOn M v (S.cq M (a y))).good y).eq (s.good y) (ea y)
  choose w hw wo yw using fun y => mem_nhds_iff.mp (Sheaf.eventually_subtype.mp (he y))
  obtain ⟨p,hp⟩ := label_choice w wo
  obtain ⟨b,hb⟩ := patch_raw p a ha
  refine ⟨S.cq M b, DFunLike.ext _ _ fun y => ?_⟩
  obtain ⟨t,ht,hyt,htp⟩ := hp y (Set.mem_iUnion.mpr ⟨y,yw y⟩)
  refine ((iff _ _ _).mpr (hb y (a y) t ht htp (fun i hi => (iff _ _ _).mp ?_))).trans (ea y)
  exact (hw i (hyt i hi) y.property).trans (ea y).symm

section
variable [MetrizableSpace X] (S M)

theorem toΓ_bijective : Function.Bijective (S.toΓ M) := by
  refine ⟨S.toΓ_injective M, fun s => ?_⟩
  obtain ⟨a,ha⟩ := S.toΓOn_surjective M Set.univ ((S.sheaf M).res _ s)
  exact ⟨a,(S.sheaf M).res_univ_bijective.1 ha⟩

theorem sheaf_res_surjective (v : Set X) :
    Function.Surjective ((S.sheaf M).res v) := by
  intro s
  obtain ⟨a,ha⟩ := S.toΓOn_surjective M v s
  exact ⟨_,ha⟩

theorem sheaf_resOn_surjective {v w : Set X} (h : v ⊆ w) :
    Function.Surjective ((S.sheaf M).resOn h) := by
  intro s
  obtain ⟨t,rfl⟩ := S.sheaf_res_surjective M v s
  exact ⟨(S.sheaf M).res w t, rfl⟩

end

/-! Local comparison with constant sheaf. -/

private theorem qi_quot {A B C : DG} (f : A.Hom B) (g : B.Hom C)
    (hg : Function.Surjective g)
    (approx : ∀ a, g a = 0 → ∃ D : DG, ∃ p : B.Hom D,
      p a = 0 ∧ Function.Surjective p ∧ (∀ b, p b = 0 → g b = 0) ∧ (p.comp f).QI) :
    (g.comp f).QI := by
  rw [DG.Hom.qi_iff,DG.Hom.H_injective_iff,DG.Hom.H_surjective_iff]
  constructor
  · rintro x hx ⟨y,e⟩
    obtain ⟨b,rfl⟩ := hg y
    obtain ⟨D,p,hp,_,_,qi⟩ := approx (B.d b - f x)
      (by rw [map_sub,← DG.Hom.d_apply₀,e]; exact sub_self _)
    rw [map_sub,← DG.Hom.d_apply₀] at hp
    exact (DG.Hom.H_injective_iff _).mp qi.1 x hx ⟨_,sub_eq_zero.mp hp⟩
  · intro y hy
    obtain ⟨b,rfl⟩ := hg y
    obtain ⟨D,p,hp,s,z,qi⟩ := approx (B.d b)
      (by rw [← DG.Hom.d_apply₀]; exact hy)
    obtain ⟨x,hx,d,e⟩ := (DG.Hom.H_surjective_iff _).mp qi.2 (p b)
      ((p.d_apply₀ b).trans hp)
    obtain ⟨a,rfl⟩ := s d
    replace h := z (B.d a - (b - f x))
      (by rw [map_sub,← DG.Hom.d_apply₀,e,map_sub]; exact sub_self _)
    rw [map_sub,← DG.Hom.d_apply₀,map_sub] at h
    exact ⟨x,hx,_,sub_eq_zero.mp h⟩

theorem cPull_comp_cCnstDG (hf : S.CMap T f) (M : Type) [AddCommGroup M] :
    (cPull hf M).comp (T.cCnstDG M) = S.cCnstDG M :=
  DFunLike.ext _ _ fun _ => cPull_cCnst hf _

theorem sCnst_qi_of_basis
    (basis : ∀ v ∈ 𝓝 x, ∃ (W : Type) (_ : TopologicalSpace W) (V : Shape W)
        (i : W → X) (_ : V.CMap S i),
      Set.range i ⊆ v ∧ Set.range i ∈ 𝓝 x ∧ IsEmbedding i ∧ V.Reflects S i ∧ (V.cCnstDG M).QI) :
    (sCnst S M x).QI := by
  refine qi_quot (S.cCnstDG M) (S.germ M x) (S.germ_surjective M x) ?_
  intro a ha
  have h : {y | cZeroNear y a} ∈ 𝓝 x := (germ_eq_zero.mp ha).eventually
  obtain ⟨W,top,V,i,hi,sub,nh,oe,hr,qi⟩ := basis _ h
  obtain ⟨w,rfl⟩ := mem_of_mem_nhds nh
  have lift : CubeLiftAt hi w := hr.cubeLiftAt hi (fun _ ht => by
    rw [← oe.isInducing.map_nhds_of_mem w nh]; exact image_mem_map ht)
  refine ⟨_, cPull hi M, forall_cZeroNear.mp
      (fun y => cZeroNear.pull hi (sub (Set.mem_range_self y))),
    cPull_surjective hi M oe.injective,
    fun b hb => germ_eq_zero.mpr ((cZeroNear_cPull hi lift).mp (by rw [hb]; exact .zero)),
    ?_⟩
  rwa [cPull_comp_cCnstDG]

open scoped unitInterval

theorem cCnstDG_qi
    (hS : S.Map (space X) id) (y : X) (hy : ∀ n, S.good (fun _ : Box n => y))
    (h : X → I → X) (hh : S.Map S.path h)
    (h₀ : ∀ z, h z 0 = z) (h₁ : ∀ z, h z 1 = y)
    (M : Type) [AddCommGroup M] :
    (S.cCnstDG M).QI := by
  have f : S.CMap (space Unit) (fun _ => ()) :=
    ⟨continuous_const,fun _ _ _ => continuous_const⟩
  have g : (space Unit).CMap S (fun _ => y) :=
    ⟨continuous_const,fun _ _ _ => hy _⟩
  rw [← cPull_comp_cCnstDG f]
  refine DG.Hom.QI.comp ?_ (DG.Hom.qi_of_bijective _
    ⟨cnst_injective Unit M,cnst_surjective Unit M⟩)
  constructor
  · apply Function.LeftInverse.injective (g := (cPull g M).H)
    intro z
    rw [← DG.Hom.comp_apply,← DG.Hom.H_comp,← cPull_comp,
      cPull_congr (f.comp g) .id M (fun _ => rfl),cPull_id,DG.Hom.H_id,DG.id_apply]
  · intro z
    refine ⟨(cPull g M).H z,?_⟩
    rw [← DG.Hom.comp_apply,← DG.Hom.H_comp,← cPull_comp,
      ← cPull_H_homotopy hS .id (g.comp f) h hh h₀ h₁ M,
      cPull_id,DG.Hom.H_id,DG.id_apply]

theorem sPull_qi (hf : S.CMap T f)
    (hs : (sCnst S M x).QI) (ht : (sCnst T M (f x)).QI) :
    (sPull hf M x).QI := by
  apply ht.comp_right_iff.mp
  have e : (sPull hf M x).comp (sCnst T M (f x)) = sCnst S M x :=
    DFunLike.ext _ _ fun _ => sPull_sCnst ..
  rw [e]
  exact hs

/-! Stalkwise exactness. -/

section
variable (S)

theorem sCoeff_surjective (u : M →+ N) (hu : Function.Surjective u) :
    (sCoeff S u).Surjective := by
  intro x b
  obtain ⟨c,rfl⟩ := S.germ_surjective N x b
  obtain ⟨a,rfl⟩ := S.cCoeff_surjective u hu c
  exact ⟨_,sCoeff_germ u x a⟩

theorem sCoeff_injective (u : M →+ N) (hu : Function.Injective u) :
    (sCoeff S u).Injective := by
  intro x
  rw [injective_iff_map_eq_zero]
  intro a
  obtain ⟨b,rfl⟩ := S.germ_surjective M x a
  obtain ⟨c,rfl⟩ := S.cq_surjective M b
  rw [sCoeff_germ,cCoeff_cq,germ_eq_zero,cZeroNear_cq,germ_eq_zero,cZeroNear_cq]
  rintro ⟨w,hw,h⟩
  rw [rZeroOn,rPull_rCoeff] at h
  exact ⟨w,hw,rCoeff_injective _ u hu (h.trans (map_zero _).symm)⟩

theorem sCoeff_exact (u : M →+ N) (v : N →+ L) (h : Function.Exact u v) (x : X) :
    Function.Exact (sCoeff S u x) (sCoeff S v x) := by
  intro b
  constructor
  · obtain ⟨c,rfl⟩ := S.germ_surjective N x b
    obtain ⟨d,rfl⟩ := S.cq_surjective N c
    rw [sCoeff_germ,cCoeff_cq,germ_eq_zero,cZeroNear_cq]
    rintro ⟨w,hw,k⟩
    rw [rZeroOn,rPull_rCoeff] at k
    obtain ⟨e,he⟩ := (rCoeff_exact _ u v h _).mp k
    obtain ⟨a,rfl⟩ := rPull_surjective (S.within_map w) M Function.injective_id e
    refine ⟨S.germ M x (S.cq M a),?_⟩
    rw [sCoeff_germ,cCoeff_cq,germ_eq,← map_sub,cZeroNear_cq]
    exact ⟨w,hw,by rw [rZeroOn,map_sub,rPull_rCoeff,he,sub_self]⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨c,rfl⟩ := S.germ_surjective M x a
    rw [sCoeff_germ,sCoeff_germ,(cCoeff_exact S u v h _).mpr ⟨c,rfl⟩,map_zero]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
