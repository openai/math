module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Shut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.FleetInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.FamilySplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LaunchInk

/-!
# Real support in the local kernels

Lift closure SES and splittings at star level. Support of the
twisted kernel steps follows *via* this closure sequence;
shrink splittings are separate, from the full Laurent spot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open P5.Delta OpenPort _root_.CategoryTheory CategoryTheory Depth P2 Wide Shore Laurent

section
variable (C : Context)

private theorem edge {X : L C.R} (h : selvage C X) (i j) :
    (Mat.id X.seq i j).over (block C) := by
  by_cases e : i = j
  · subst j; rw [Mat.id_self]; exact h i
  rw [Mat.id_ne e]; exact .zero

variable (A : Sea C.R) (hA : A.frame.Over (block C))

include hA in
private theorem tail_in (v i) :
    Ink C ((A.LA v).tail i) (A.LA v) (tailIn A v i) :=
  .litMap (fun _ _ => edge C (selvage_LA C A hA v) _ _)

include hA in
private theorem tail_out (v i) :
    Ink C (A.LA v) ((A.LA v).tail i) (tailOut A v i) :=
  .litMap (fun _ _ => edge C (selvage_LA C A hA v) _ _)

variable {S T : Finset Nat.Primes} (e : S ⊆ T)

private abbrev inc (q : New S T) :=
  tailIn A (.finite q.p) 0 ≫ litProj A _ 0 (arch_mem_opens T) (opened q)

include hA in
private theorem intro_ink (q : New S T) :
    Ink C ((A.LA (.finite q.p)).tail 0) (A.Y _ 0 (arch_mem_opens T))
      (inc C A q) :=
  (tail_in C A hA _ _).comp (.litMap (proj_over C A hA _ _ _ _))

private theorem family_lit :
    let ses := A.closeYSES (arch_mem_opens S) (closing_of e)
    FamilyLaws (fun q => inc C A q) (litClose A (arch_mem_opens S) (closing_of e))
      (fun q => (lit C.R.W).map (ses.r ≫ RCat.σπ _ (newEquiv S T q)))
      ((lit C.R.W).map ses.s) := by
  intro ses
  let X := A.tailSlices (opens S) (opens T) 0
  let i := A.tailsIn (opens S) (opens T) 0 ≫ A.proj _ 0 (arch_mem_opens T)
  have eq (q : New S T) :
      inc C A q = (lit C.R.W).map (RCat.σι X (newEquiv S T q) ≫ i) := by
    unfold inc tailIn litProj i
    rw [A.σι_tailsIn_assoc,← Functor.map_comp]
    rfl
  conv => arg 1; ext q; rw [eq q]
  apply FamilyLaws.map
  change FamilyLaws (fun q => RCat.σι X (newEquiv S T q) ≫ i) _
    (fun q => ses.r ≫ RCat.σπ X (newEquiv S T q)) _
  refine ⟨?_,?_,?_,ses.s_p,?_⟩
  · intro q
    rw [Category.assoc,ses.zero,Limits.comp_zero]
  · intro q
    rw [Category.assoc,ses.i_r_assoc,RCat.σι_σπ]
  · intro q q' h
    rw [Category.assoc,ses.i_r_assoc,
      RCat.σι_σπ_ne _ ((newEquiv S T).injective.ne h)]
  · classical
    let := Fintype.ofFinite (Closings (opens S) (opens T))
    simp_rw [Category.assoc, ← Category.assoc (RCat.σπ X _),
      ← Preadditive.comp_sum, ← Preadditive.sum_comp]
    rw [(newEquiv S T).sum_comp (fun v => RCat.σπ X v ≫ RCat.σι X v),
      RCat.sigma_total,Category.id_comp]
    exact ses.total

include hA in
private theorem family_ink :
    ∃ r s, FamilyLaws (fun q => inc C A q) (litClose A (arch_mem_opens S) (closing_of e)) r s ∧
      (∀ q : New S T, Ink C (A.Y _ 0 (arch_mem_opens T)) ((A.LA (.finite q.p)).tail 0) (r q)) ∧
      Ink C (A.Y _ 0 (arch_mem_opens S)) (A.Y _ 0 (arch_mem_opens T)) s := by
  have t := (model_tame C A hA _ 0 (arch_mem_opens S)).closeYSES
    (model_tame C A hA _ 0 (arch_mem_opens T)) hA.tame (fun _ => closing_of e)
  refine ⟨_,_,family_lit C A e,fun q => .litMap ?_,.litMap (hem_of_tame C t.s)⟩
  intro i j
  erw [RCat.comp_σπ_apply]
  exact hem_of_tame C t.r ⟨newEquiv S T q,i⟩ j

end

variable {B : Basin} (c : Cove B) {a b : c.Test}

abbrev water (U : Entries c.S) (a : c.Test) :=
  (B.buoy U.obj (c.bay a)).sea 0

abbrev colL (p : Nat.Primes) (U : Entries c.S) (a : c.Test) :=
  (water c U a).LA (.finite p)

abbrev colK (p : Nat.Primes) (U : Entries c.S) (a : c.Test) :=
  (colL c p U a).tail 0

theorem colK_over (p : Nat.Primes) (U : Entries c.S) (a : c.Test) :
    selvage B.toContext (colK c p U a) :=
  fun i => selvage_LA B.toContext _ (frame_over _ _ _ _) _ i.val

section
variable {T : Finset Nat.Primes} (e : c.S ⊆ T) (U : Entries c.S) (a : c.Test)

abbrev colOpen (e : c.S ⊆ T) (U : Entries c.S) (a : c.Test) :=
  seatTag (c.enlarge e) (enlarging e U) a

theorem pmIntro_ink (q : New c.S T) :
    PMInk B.toContext (colK c q.p U a) (colOpen c e U a) ((c.pmIntro e q U).app a) :=
  PMInk.staticMap (intro_ink B.toContext _ (frame_over _ _ _ _) q)

theorem pmClose_ink :
    PMInk B.toContext (colOpen c e U a) (seatTag c U a) ((c.pmClose e U).app a) :=
  PMInk.staticMap (.litMap (close_over B.toContext _ (frame_over _ _ _ _) _ _))

theorem pmFamily_ink :
    ∃ r s, FamilyLaws (fun q => (c.pmIntro e q U).app a) ((c.pmClose e U).app a) r s ∧
      (∀ q : New c.S T, PMInk B.toContext (colOpen c e U a) (colK c q.p U a) (r q)) ∧
      PMInk B.toContext (seatTag c U a) (colOpen c e U a) s :=
  let ⟨_,_,h,r,s⟩ := family_ink B.toContext (water c U a) (frame_over _ _ _ _) e
  ⟨_,_,h.map (mist B.R),fun q => PMInk.staticMap (r q),PMInk.staticMap s⟩

end

variable {p : Nat.Primes} (hp : p ∉ c.S) (U : Entries c.S)

theorem pmK_ink (f : c.Step a b) :
    PMInk B.toContext (colK c p U a) (colK c p U b) ((c.pmK hp U).step f) := by
  let q : New c.S (insert p c.S) := ⟨p,Finset.mem_insert_self ..,hp⟩
  let e := Finset.subset_insert p c.S
  obtain ⟨_,_,h,r,_⟩ := pmFamily_ink c e U b
  rw [← Category.comp_id ((c.pmK hp U).step f), ← h.self q,
      (c.pmIntro e q U).naturality_assoc f]
  exact (pmIntro_ink c e U a q).comp ((pmY_ink (c.enlarge e) (enlarging e U) f).comp (r q))

theorem pmKCoeff_ink {U V : Entries c.S} (f : U ⟶ V) (a) :
    PMInk B.toContext (colK c p U a) (colK c p V a) ((c.pmKCoeff hp f).app a) := by
  let q : New c.S (insert p c.S) := ⟨p,Finset.mem_insert_self ..,hp⟩
  let e := Finset.subset_insert p c.S
  obtain ⟨_,_,h,r,_⟩ := pmFamily_ink c e V a
  have eq : (c.pmKCoeff hp f).app a ≫ (c.pmIntro e q V).app a =
      (c.pmIntro e q U).app a ≫ (c.pmOpenCoeff e f).app a :=
    congrArg (fun g => g.app a) (c.pmIntro_natural e q f)
  rw [← Category.comp_id ((c.pmKCoeff hp f).app a), ← h.self q,← Category.assoc,
      eq,Category.assoc]
  exact (pmIntro_ink c e U a q).comp
    ((pmYCoeff_ink (c.enlarge e) (enlargingHom e f) a).comp (r q))

open P3.Stars in
theorem pmK_cut_ink (a) (s) :
    PMInk B.toContext (colK c p U a) (colK c p U a) ((c.pmK hp U).cut a s) := by
  by_cases h : IsSector a.face s
  · exact pmK_ink c hp U (.cut s h)
  have eq : (c.pmK hp U).cut a s = 0 := by
    change (mist B.R).map (archKMap p 0 0 ((B.pond U.obj).cut (c.bay a) s)) = _
    rw [B.pond_cut_junk _ h,archKMap_zero,Functor.map_zero]
  rw [eq]
  exact PMInk.zero

theorem region_incl_ink (a) :
    PMInk B.toContext (colK c p U a) (colL c p U a) (c.region hp U a).incl :=
  PMInk.staticMap (tail_in B.toContext _ (frame_over _ _ _ _) _ _)

theorem region_proj_ink (a) :
    PMInk B.toContext (colL c p U a) (colK c p U a) (c.region hp U a).proj :=
  PMInk.staticMap (tail_out B.toContext _ (frame_over _ _ _ _) _ _)

/-! ## Shrink splittings -/

theorem pmK_shrink (h : a.Shrink b) :
    ∃ e : SplitEpi ((c.pmK hp U).arr h.le),
      PMInk B.toContext (colK c p U b) (colK c p U a) e.section_ ∧
      e.section_.mat.Nondec := by
  obtain ⟨e,r,s⟩ := pmL_shrink c U.obj (.finite p) h
  let A := c.region hp U a
  let D := c.region hp U b
  refine ⟨⟨D.lift A e.section_,?_⟩,(region_incl_ink c hp U b).comp
    (r.comp (region_proj_ink c hp U a)),(c.region_incl hp U b).nondec.comp
      (s.comp (c.region_proj hp U a).nondec)⟩
  change _ ≫ (c.pmK hp U).step (.arr h.le) = _
  rw [A.recover D (c.region_step_incl hp U _),Gallery.Region.lift_comp _ _ _
      (((c.logbook_flush _ _ _).nondec_iff (c.logbook_flush _ _ _)).mp s 0),
      Pond.step,e.id,Gallery.Region.lift_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
