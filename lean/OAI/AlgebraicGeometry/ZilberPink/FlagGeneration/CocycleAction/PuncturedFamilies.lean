module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.SquareLift
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
import OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity.Roots

/-!
# Square lifts in two families of punctured planes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology

theorem SquareLift.loopExact {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(Y,X)} [Finite A] (D : SquareLift p A) : LoopExact p :=
  fun _ q h => D.correct q (.refl _) h

theorem wheels {s : Set ℂ} (hs : s.Finite) : LoopExact (configFst s) := by
  obtain ⟨b,hb⟩ := (hs.image norm).bddAbove
  let v (x : ℂ) := max b ‖x‖ + 1
  have sp (x) : (v x : ℂ) ∉ insert x s := by
    have hi : max b ‖x‖ < ‖(v x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (lt_add_one _).trans_le (le_abs_self _)
    rintro (e|m)
    · exact hi.not_ge ((congrArg norm e).le.trans (le_max_right _ _))
    · exact hi.not_ge ((hb ⟨_,m,rfl⟩).trans (le_max_left _ _))
  let := hs.fintype
  refine SquareLift.loopExact (A := Option s) {
    z := ⟨fun p => p.val.2, continuous_subtype_val.snd⟩
    emp := ?_
    bad := fun x => insert x.val s
    avoid := fun p => not_or.mpr ⟨p.property.2.2.symm, p.property.2.1⟩
    make := fun x w h => ⟨⟨(x.val,w),x.property,fun m => h (.inr m),
      fun e => h (.inl e.symm)⟩,rfl,rfl⟩
    seat := ⟨fun x => v x, by unfold v; fun_prop⟩
    safe := fun x => sp x
    label := ?_
  }
  · apply IsEmbedding.of_comp (g := fun p => (p.1.val,p.2))
      ((configFst s).continuous.prodMk continuous_subtype_val.snd) (by fun_prop)
    exact IsEmbedding.subtypeVal
  intro f
  refine ⟨⟨fun t i => i.elim (f t).val Subtype.val, continuous_pi (by
    rintro (_|a); exact continuous_subtype_val.comp f.continuous; exact continuous_const)⟩,
    fun t => ⟨?_, Set.ext fun z => ?_⟩⟩
  · have h (a : s) : (f t).val ≠ a.val := fun e => (f t).property (e.symm ▸ a.property)
    rintro (_|a) (_|b) e
    · rfl
    · exact (h _ e).elim
    · exact (h _ e.symm).elim
    · exact congrArg some (Subtype.ext e)
  · constructor
    · rintro ⟨_|a,rfl⟩; exact .inl rfl; exact .inr a.property
    · rintro (rfl|m); exact ⟨none,rfl⟩; exact ⟨some ⟨_,m⟩,rfl⟩

open OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity Polynomial
open OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity.Fibers

private theorem labelAux {e} (V : Vertical Box e)
    (sep : ∀ u z, (V.p u).eval z = 0 → (derivative (V.p u)).eval z ≠ 0) :
    ∃ g : C(Box,Fin e → ℂ),
      ∀ u, Function.Injective (g u) ∧ range (g u) = {z | (V.p u).eval z = 0} := by
  let P (_ : Unit) := V
  let z (x : Fibers.graph P) (i) := x.val.2 ⟨(),i⟩
  have c (i) : Continuous (fun x => z x i) :=
    (continuous_apply _).comp continuous_subtype_val.snd
  have ord (x) : V.Ordered (proj P x) (z x) := x.property ()
  have inj (x) : Function.Injective (z x) := by
    have no : (V.p (proj P x)).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro a
      rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot (V.ne _)]
      exact fun h => sep _ _ h.1 h.2
    rw [V.ordered_iff _ _ |>.mp (ord x)] at no
    exact fun i j => Multiset.inj_on_of_nodup_map no i (Finset.mem_univ i) j (Finset.mem_univ j)
  have : CompactSpace (Fibers.graph P) := ⟨(proper P).isCompact_preimage isCompact_univ⟩
  have co : IsCoveringMap (proj P) := by
    apply isLocalHomeomorph_iff_isCoveringMap.mp
    intro x
    have : Nonempty (Fibers.graph P) := ⟨x⟩
    have dif : ∀ᶠ p in 𝓝 (x,x), ∀ i j, i ≠ j → z p.1 i ≠ z p.2 j :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h =>
        (isOpen_ne_fun ((c i).comp continuous_fst) ((c j).comp continuous_snd)).mem_nhds
          ((inj x).ne h)
    rw [nhds_prod_eq] at dif
    obtain ⟨a,ha,b,hb,g⟩ := mem_prod_iff.mp dif
    have hi : (interior (a ∩ b)).InjOn (proj P) := by
      intro s hs t ht eq
      obtain ⟨l,r⟩ := V.reindex (ord s) (eq.symm ▸ ord t : V.Ordered (proj P s) (z t))
      apply Subtype.ext
      refine Prod.ext eq (funext fun ⟨⟨⟩,i⟩ => ?_)
      have en : z s (l i) = z t i := (congrFun r i).symm
      have : l i = i := by
        by_contra ne
        exact @g (s,t) ⟨(interior_subset hs).1,(interior_subset ht).2⟩ _ _ ne en
      rw [this] at en
      exact en
    exact ⟨.ofContinuousOpen (hi.toPartialEquiv _ _) (proper P).continuous.continuousOn
      (op P) isOpen_interior, mem_interior_iff_mem_nhds.mpr (inter_mem ha hb), rfl⟩
  obtain ⟨x,hx⟩ := onto P (0,0)
  let q : C(unitInterval,Box) := ⟨fun t => (0,t), continuous_const.prodMk continuous_id⟩
  let f := co.liftPath q x hx.symm
  have e0 (t) : (0,t) = proj P (f t) := (congrFun (co.liftPath_lifts q x hx.symm) t).symm
  let F := co.liftHomotopy (.id Box) f e0
  have hf := co.liftHomotopy_lifts (.id Box) f e0
  refine ⟨⟨z ∘ F,(continuous_pi c).comp F.continuous⟩, fun u => ⟨inj _,Set.ext fun w => ?_⟩⟩
  have hu := ord (F u)
  rw [show proj P (F u) = u from congrFun hf u] at hu
  change w ∈ range (z (F u)) ↔ (V.p u).IsRoot w
  rw [← mem_roots (V.ne _), (V.ordered_iff _ _).mp hu, Multiset.mem_map]
  simp [mem_range]

open PeriodBounds MarkedSystems

theorem crisp {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι} {s : P.Strip} {e}
    (h : Crisp s e) : Nonempty (SquareLift s.base.pt (Fin e)) := by
  let V : Vertical P.H.Pt e := {
    p := s.eval
    ne := fun x => (h.monic.map x.toRingHom).ne_zero
    deg := fun x => (h.monic.natDegree_map _).trans h.degree
    cont := fun i => by
      simp_rw [Plain.Strip.eval, coeff_map]
      exact Sol.continuous_apply _
  }
  have cz : Continuous (fun x : s.total.H.Pt => x s.z) := Sol.continuous_apply _
  refine ⟨{
    z := ⟨_,cz⟩
    emp := ?_
    bad := fun x => {z | (s.eval x).eval z = 0}
    avoid := s.good_coord
    make := fun x w hw => ⟨s.make x w hw, s.make_base .., s.make_z ..⟩
    seat := ⟨_,Complex.continuous_ofReal.comp V.bound⟩
    safe := ?_
    label := fun f => labelAux (V.pull f f.continuous) (fun u => h.simple (f u))
  }⟩
  · apply IsEmbedding.of_comp (g := fun u => Plain.splice (P.coord u.1) u.2)
      (s.base.pt.continuous.prodMk cz)
      (continuous_pi (by
        rintro (_|i)
        · exact continuous_snd
        · exact (continuous_apply i).comp (P.continuous_coord.comp continuous_fst)))
    change IsEmbedding (fun x => Plain.splice (P.coord (s.base.pt x)) (s.total.coord x none))
    simp_rw [s.base_coord, Plain.splice_eta]
    exact s.total.isOpenEmbedding_coord.isEmbedding
  · intro x hx
    change (V.p x).IsRoot (((V.p x).cauchyBound : ℝ) : ℂ) at hx
    have b := NNReal.coe_lt_coe.mpr (hx.norm_lt_cauchyBound (V.ne x))
    change ‖_‖ < _ at b
    simp at b
