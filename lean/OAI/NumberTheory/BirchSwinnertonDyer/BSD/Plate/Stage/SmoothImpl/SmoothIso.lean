module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl.SmoothLim

/-!
# Compact support smooth period is an isomorphism

A form defined on a cocompact open U extends globally on restriction
to a smaller cocompact open V, using a smooth cutoff. This allows us to
chase cycles and boundaries of the relative complex by supported forms,
at the cost of shrinking U.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl

open Function Set Topology TopologicalSpace Filter Sing

variable {X : Type} [TopologicalSpace X]
  (A : Stage X) {U V : Opens X}

abbrev res (U : Opens X) :=
  (A.cut U).dRPull A (A.smooth_cut U)

abbrev up (h : V ≤ U) (x : V) : U := ⟨x.1,h x.2⟩

lemma smooth_up (h : V ≤ U) : (A.cut V).Smooth (A.cut U) (up h) :=
  (smooth_toCut_iff ..).mpr (A.smooth_cut V)

abbrev restr (h : V ≤ U) :=
  (A.cut V).dRPull (A.cut U) (smooth_up A h)

lemma restr_res (h : V ≤ U) (a) :
    restr A h (res A U a) = res A V a :=
  dRPull_dRPull ..

lemma away_mem (a : A.dR) (h : res A U a = 0) : a ∈ A.dRKSub (away U) := by
  have e := (A.window_cut U).supp_pull a.val
  change (A.cut U).supp (res A U a).val = _ at e
  rw [h,dR_zero_val,supp_zero] at e
  exact eventually_principal.mpr fun x hx ht => e.symm.subset (show
    (⟨x,hx⟩ : U) ∈ _ from ht)

lemma extend_form (g : cocompact X ≤ away U) (b : (A.cut U).dR) :
    ∃ V, cocompact X ≤ away V ∧ ∃ h : V ≤ U, ∃ a, res A V a = restr A h b := by
  have := A.t2
  have := A.locallyCompactSpace
  obtain ⟨K,hK,hKU⟩ := mem_cocompact.mp (le_principal_iff.mp g)
  obtain ⟨S,hS,hKS⟩ := exists_compact_superset hK
  have e : (interior S)ᶜ ⊆ U := (compl_subset_compl.mpr hKS).trans hKU
  let V : Opens X := ⟨_,hS.isClosed.isOpen_compl⟩
  have hv : (V : Set X) ⊆ (interior S)ᶜ := compl_subset_compl.mpr interior_subset
  have h : V ≤ U := hv.trans e
  obtain ⟨f,hf,_,hs,h1⟩ := A.cutoff isOpen_interior.isClosed_compl
    (fun _ hx => U.2.mem_nhds (e hx))
  let z := (A.window_cut U).push b.val
  have good (x) : A.Good (f • z) x := by
    refine A.good_of_supp fun hx => Good.weight ?_ (hf x)
    let y : U := ⟨x,hs (A.supp_weight _ _ hx).1⟩
    exact ((A.window_cut U).good_push _ y).mpr (b.2 y)
  refine ⟨V,le_principal_iff.mpr (mem_cocompact.mpr ⟨S,hS,subset_rfl⟩),h,
     ⟨_,good⟩, ?_⟩
  apply (A.cut V).dR_ext
  have ef : (fun x : V => f x.val) = 1 :=
    funext fun x => (h1 _ (hv x.2)).self_of_nhds
  change (A.cut V).pull A _ (f • z) = (A.cut V).pull _ _ b.val
  rw [pull_weight,ef,one_smul]
  have ez := (smooth_up A h).pull_pull (A.smooth_cut U) z
  rw [(A.window_cut U).pull_push] at ez
  exact ez.symm

abbrev shrinkD (h : V ≤ U) : (res A U).Fiber.Hom (res A V).Fiber :=
  dRRelPull _ _ _ _ (A.smooth_cut V) (A.smooth_cut U)
    (smooth_up A h) A.smooth_id (fun _ => rfl)

lemma shrinkD_apply (h : V ≤ U) (b) : shrinkD A h b = (b.1, restr A h b.2) := by
  simp [shrinkD,dRRelPull,restr]

/-- A relative primitive b for a supported class a can be replaced by
a supported primitive p, up to boundary, after shrinking U. -/
lemma shrink (g : cocompact X ≤ away U)
    (a : A.dRK (away U)) (b : (res A U).Fiber)
    (e : (res A U).Fiber.d b = waD A U a) :
    ∃ V, cocompact X ≤ away V ∧ ∃ h : V ≤ U, ∃ p q,
      (A.dRK (away V)).d p = A.dRKIncl (away_mono h) a ∧
      (res A V).Fiber.d q = shrinkD A h b - waD A V p := by
  obtain ⟨V,w,h,c,hc⟩ := extend_form A g b.2
  have e₂ : res A U b.1 = (A.cut U).dR.d b.2 := sub_eq_zero.mp (congrArg Prod.snd e)
  refine ⟨V,w,h,⟨b.1 - A.dR.d c, away_mem A _ ?_⟩,(c,0),?_,?_⟩
  · rw [map_sub, ← DG.Hom.d_apply₀, hc, DG.Hom.d_apply₀, ← e₂, restr_res, sub_self]
  · apply Subtype.ext; simp
    exact congrArg Prod.fst e
  · rw [shrinkD_apply]
    apply Prod.ext <;> simp [waD,dRKRel_apply,hc]

lemma killLoc (g : cocompact X ≤ away U) (x) (hx : loc A U x = 0) :
    (A.dRKIncl g).H x = 0 := by
  have e : (waD A U).H x = 0 := (waPer_bijective A U).1 (by rw [← waB_loc,hx]; simp)
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl,DG.cl_eq_zero] at e
  obtain ⟨b,hb⟩ := e
  obtain ⟨V,w,h,p,_,dp,_⟩ := shrink A g a b hb
  rw [DG.Hom.H_cl,DG.cl_eq_zero]
  exact ⟨A.dRKIncl w p, by rw [DG.Hom.d_apply₀,dp]; rfl⟩

lemma liftShrink (g : cocompact X ≤ away U) (b : (res A U).Fiber.H) :
    ∃ V, cocompact X ≤ away V ∧ ∃ h : V ≤ U, ∃ x,
      (shrinkD A h).H b = (waD A V).H x := by
  obtain ⟨b,hb,rfl⟩ := DG.exists_cl _ b
  obtain ⟨V,w,h,p,q,dp,dq⟩ := shrink A g 0 b (by rw [map_zero]; exact hb)
  rw [map_zero] at dp
  exact ⟨V,w,h, DG.cl _ p dp, by rw [DG.Hom.H_cl,DG.Hom.H_cl,DG.cl_eq]; exact ⟨q,dq⟩⟩

lemma pass_compact : Bijective (pass A (cocompact X)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨U,g,x,rfl⟩ := liftD A x
    rw [pass_incl]
    intro hx
    obtain ⟨V,w,k,h⟩ := killB g _ hx
    rw [← loc_incl] at h
    rw [← joinD A w k]
    exact killLoc A w _ h
  · intro y
    obtain ⟨U,g,y,rfl⟩ := liftB y
    obtain ⟨b,hb⟩ := (waPer_bijective A U).2 ((waB U).H y)
    obtain ⟨V,w,h,x,e⟩ := liftShrink A g b
    suffices loc A V x = (kIncl (away_mono h) ℂ).H y from
      ⟨_, by rw [pass_incl A w x,this,kIncl_kIncl_H]⟩
    apply (waB_qi V).injective
    rw [waB_loc, ← e, perRel_pull, hb,
      ← kPull_lambda]
    exact bRelPull_kRel ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl
