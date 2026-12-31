module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Speed
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapLimit

/-!
# Short exact sequences of completed slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Studio.Fabric

variable (S)

def capUpBy (K) (h : a ≤ b) : CapBy (F.capUp S K h) where
  stage _ _ := F.up _ h
  eval := F.capEval_up S K h

def capResBy (h : K ⊆ L) (d) : CapBy (F.capRes S h d) where
  stage t _ := F.res (panes_mono S h t) d
  eval := F.capEval_res S h d

theorem capRes_surj (h : K ⊆ L) (d) : Surjective (F.capRes S h d).f := by
  refine (F.capResBy S h d).surj (fun t _ => F.res_surj (panes_mono S h t) d) ?_
  intro s t hs i x hx
  have j := F.to_res (panes_mono S h s) d
  have k := F.to_res (panes_mono S h t) d
  let P x := ∃ y, k.map.f y = 0 ∧ (F.panesTo S K d hs i).map.f y = x
  have zero : P 0 := ⟨0,by simp⟩
  refine j.ker_induction P ?_ zero ?_ x hx
  · intro c hc hn y
    rcases mem_panes.mp hc with hc|he
    · obtain ⟨y,rfl⟩ := (F.panesTo S K (d-c) hs i).same_surj y
      exact ⟨_, k.ker_gen (subset_panes S L t hc) hn y,
        (F.to_up _ (sub_le_self d hn)).diamond (F.panesTo S K d hs i)
          (F.panesTo S K (d-c) hs i) (F.to_up _ (sub_le_self d hn)) y⟩
    · have cg : c ∈ panes S K s := mem_panes.mpr (.inr he)
      rw [(F.guard_mem cg hn).zero _ (by simp)]
      exact zero
  · rintro _ _ ⟨x,g,hx⟩ ⟨y,h,hy⟩
    exact ⟨x+y,by simp [g,h,hx,hy]⟩

/-- Regular relative to the completion: increasing by the cut is pro-injective. -/
structure CapRegular (K : Set D) (c : D) : Prop where
  nn : 0 ≤ c
  pro (d : D) : (F.capUpBy S K (sub_le_self d nn)).ProInj

theorem capRegular_of_panes (h : ∀ t, 0 ≤ t → F.Monic (panes S K t) c) :
    F.CapRegular S K c :=
  ⟨(h 0 le_rfl).nonneg,fun d => CapBy.proInj _ (fun t ht => (h t ht).inj d)⟩

theorem CapRegular.ses {F : Fabric R D} {S} (h : F.CapRegular S K c) (d) :
    SES (F.capUp S K (sub_le_self d h.nn)).f (F.capRes S (Set.subset_insert c K) d).f := by
  refine CapBy.ses _ (F.capResBy S (Set.subset_insert c K) d)
    (h.pro d) ?_ (fun t _ => F.res_surj (panes_mono S (Set.subset_insert c K) t) _)
  intro t _
  change Exact (F.up (panes S K t) (sub_le_self d h.nn)).f
    (F.res (panes_mono S (Set.subset_insert c K) t) d).f
  suffices ∀ L (hle : panes S K t ⊆ L), L = insert c (panes S K t) →
      Exact (F.up _ (sub_le_self d h.nn)).f (F.res hle d).f from
    this _ (panes_mono S (Set.subset_insert c K) t) (panes_insert ..)
  rintro _ _ rfl
  exact F.exact_cut _ h.nn d

theorem capSucc (h : ∀ t, 0 ≤ t → F.Monic (panes S K t) c) (d) :
    SES (F.capUp S K (sub_le_self d (h 0 le_rfl).nonneg)).f
      (F.capRes S (Set.subset_insert c K) d).f :=
  (F.capRegular_of_panes S h).ses d

/-- Some panes swallow the new cut: their cost guards it. -/
theorem capRegular_of_guards
    (sub : ∀ e ∈ T, e ∈ S)
    (h : ∀ t, 0 ≤ t → F.Monic (panes T K t) c)
    {u : ℝ} (hu : 0 ≤ u)
    (g : ∀ e ∈ S, e ∉ T → F.Guard (insert c K) (e u)) :
    F.CapRegular S K c := by
  have nn := (h _ hu).nonneg
  refine ⟨nn,fun d s hs => ?_⟩
  have i : s ≤ s+u := le_add_of_nonneg_right hu
  have incl : panes T K s ⊆ panes S K s := by
    intro z hz
    rcases mem_panes.mp hz with h|⟨e,he,rfl⟩
    · exact subset_panes S K s h
    · exact mem_panes.mpr (.inr ⟨e,sub e he,rfl⟩)
  have split : F.den (panes S K (s+u)) d ≤
      F.den (panes T K s) d ⊔ F.den (panes S K s) (d-c) := by
    refine F.den_le ?_
    intro z hz hn
    rcases mem_panes.mp hz with hz|⟨e,he,rfl⟩
    · exact le_sup_of_le_left (F.le_den (subset_panes T K s hz) hn d)
    have es := map_nonneg e hs
    by_cases hm : e ∈ T
    · refine le_sup_of_le_left ((F.mono (sub_le_sub_left (e.monotone' i) d)).trans
        (F.le_den ?_ es d))
      exact mem_panes.mpr (.inr ⟨e,hm,rfl⟩)
    rw [map_add,← sub_sub]
    apply ((g e he hm).le _).trans
    rw [sub_add_cancel,F.den_insert nn,sub_right_comm d]
    exact sup_le
      (le_sup_of_le_right (F.le_den (mem_panes.mpr (.inr ⟨e,he,rfl⟩)) es _))
      (le_sup_of_le_left ((F.den_mono K (sub_le_self d es)).trans
        (F.den_subset (subset_panes T K s) _)))
  refine ⟨s+u,i,fun x hx => ?_⟩
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  change (F.up _ (sub_le_self d nn)).f _ = 0 at hx
  rw [up_rf,rf_zero] at hx
  obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp (split hx)
  change y+z = (x : F.A) at eq
  rw [To.map_rf,rf_zero]
  change (x : F.A) ∈ _
  rw [← eq]
  refine Submodule.add_mem _ (F.den_subset incl _ ?_) hz
  refine (F.monic_iff nn _).mp (h s hs) d ⟨?_,hy⟩
  rw [← add_sub_cancel_right y z,eq]
  exact Submodule.sub_mem _ x.2 (F.den_le_w _ _ hz)

theorem capRes_eq (h : K ⊆ L) (ht : 0 ≤ t) (j : F.To (panes S K t) d L d)
    (x : F.cap S K d) :
    (F.capRes S h d).f x = (F.slotCap S L d).f (j.map.f ((F.capEval S K d t ht).f x)) := by
  ext s hs
  rw [capEval_res, capEval_slot, res, res, To.map_trans]
  exact F.cap_via hs ht (F.to_res (panes_mono S h s) d)
    (j.trans (F.to_res (subset_panes ..) d)) x

theorem slotCap_bij (ht : 0 ≤ t) (j : F.To (panes S K t) d K d) :
    Bijective (F.slotCap S K d).f := by
  let r := j.map.comp (F.capEval S K d t ht)
  refine ⟨LeftInverse.injective (g:=r.f) ?_,?_⟩
  · intro x
    unfold r
    rw [Hom.comp_f,LinearMap.comp_apply,capEval_slot,res,To.map_trans,To.map_self]
  · intro x
    exact ⟨_, (F.capRes_eq S (Set.Subset.refl K) ht j x).symm.trans
      ((F.capResTo S (Set.Subset.refl K) d).map_self x)⟩

omit [IsOrderedAddMonoid D] in
/-- Forgetting redundant panes: if guards fire at `t`, the slot is already complete. -/
theorem panesTo_of_guards (h : K ⊆ L) (g : ∀ e ∈ S, F.Guard L (e t)) (d) :
    F.To (panes S K t) d L d := by
  refine ⟨le_rfl,F.den_le ?_⟩
  intro z hz hn
  rcases mem_panes.mp hz with hz|⟨e,he,rfl⟩
  · exact F.le_den (h hz) hn d
  · simpa using (g e he).le (d - e t)

theorem capShort_via (h : F.Monic K c) (ht : 0 ≤ t)
    (g : ∀ e ∈ S, F.Guard (insert c K) (e t))
    (j : F.To (panes S K t) d (insert c K) d) :
    SES (F.capUp S K (sub_le_self d h.nonneg)).f
      (j.map.comp (F.capEval S K d t ht)).f := by
  have reg := F.capRegular_of_guards S (T:=[]) (by simp)
    (K:=K) (c:=c) (fun _ _ => h) ht (fun e he _ => g e he)
  have inj := (F.slotCap_bij S ht
    (F.panesTo_of_guards S (Set.Subset.refl _) g d)).1
  refine ⟨(reg.ses d).inj,?_,?_⟩
  · intro x
    rw [← (reg.ses d).ex x, F.capRes_eq S _ ht j,Hom.comp_f,LinearMap.comp_apply]
    exact ⟨fun hx => by rw [hx,map_zero],fun hx => inj (hx.trans (map_zero _).symm)⟩
  · intro x
    obtain ⟨x,rfl⟩ := j.same_surj x
    obtain ⟨x,rfl⟩ := F.capEval_surj S K d t ht x
    exact ⟨x,by rw [Hom.comp_f,LinearMap.comp_apply]⟩

theorem capShort (reg : F.RadReg e K) (d) (ht : 0 ≤ t) :
    SES (F.capUp [e] K (sub_le_self d (map_nonneg e ht))).f
      (F.capEval [e] K d t ht).f := by
  have g : ∀ f ∈ [e], F.Guard (insert (e t) K) (f t) := by
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact F.guard_mem (Set.mem_insert ..) (map_nonneg e ht)
  have j : F.To (panes [e] K t) d (insert (e t) K) d := .refl ..
  have eq : (j.map.comp (F.capEval [e] K d t ht)).f = (F.capEval [e] K d t ht).f := by
    apply LinearMap.ext
    intro x
    rw [Hom.comp_f,LinearMap.comp_apply]
    exact (To.refl F _ _).map_self _
  have h := F.capShort_via [e] (reg.monic ht) ht g j
  rw [eq] at h
  exact h
