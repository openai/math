module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InAway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI

/-! # Away keys via boards -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps : List (Cut (STw p I))} {V : Set I} {pl : Place ℚ}

private lemma pins (hp : pl ≠ .finite (ratPlace p)) (h : S.ListensAway ps pl V) :
    ∃ l : List (I × Place ℚ × Cut Pole),
      (l.map Prod.fst).Nodup ∧
      (∀ ⦃i v q⦄, (i,v,q) ∈ l → (WZone.pin i v q).WFAt p) ∧
      (∀ ⦃i v q⦄, (i,v,q) ∈ l → S.Killed ps (STw.ordPin p i q)) ∧
      (∀ i ∈ l.map Prod.fst, i ∈ V) ∧
      (∀ i ∈ V, ∃ q, (i,pl,q) ∈ l) := by
  classical
  let := Fintype.ofFinite I
  choose! s hs using h
  let q (i) := WKey.duration pl (s i)
  refine ⟨V.toFinset.toList.map fun i => (i,pl,q i), ?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def] using V.toFinset.nodup_toList
  · intro i v a ha
    obtain ⟨j,_,e⟩ := List.mem_map.mp ha
    cases e
    exact ⟨hp,_,le_rfl⟩
  · intro i v a ha
    obtain ⟨j,hj,e⟩ := List.mem_map.mp ha
    cases e
    exact (hs i (by simpa using hj)).killed (List.mem_singleton_self _)
  · simp [Function.comp_def]
  · intro i hi
    exact ⟨_,List.mem_map_of_mem (by simpa using hi)⟩

lemma accurate_away (hp : pl ≠ .finite (ratPlace p)) (h : S.ListensAway ps pl V) :
    S.Accurate (WKey.InAway pl V) ps (fun _ => True) := by
  obtain ⟨l,nd,w,k,_,covers⟩ := pins S hp h
  let B : WBoard I := ⟨l,[]⟩
  have wf : B.WFAt p := ⟨fun h => w h, by simp [B], by simpa [B], .star (by simp [B])⟩
  have r : S.Restr (B.scuts p) ps := by
    rw [restr_iff, WBoard.forall_scuts]
    exact ⟨k,by simp [B]⟩
  refine (S.accurate_board wf r).mono ?_ (by simp)
  rintro _ (rfl|⟨i,hi,s,rfl⟩)
  · exact .glob
  · exact .pin (covers i hi).choose_spec

lemma accurate_away_edge {x y : I} {e : Cut Seam}
    (hp : pl ≠ .finite (ratPlace p)) (h : S.ListensAway ps pl V)
    (he : S.Listens ps (.edge x y e))
    (_hx : x ∈ V) (hy : y ∈ V) (hw : (WKey.edge x y e).WF) :
    S.Accurate (WKey.InAwayEdge pl V x y e) ps (WKey.edge x y e).Labels := by
  have ne := hw.1
  obtain ⟨l,nd,w,k,sub,covers⟩ := pins S hp (h.mono (Set.sdiff_subset (t := {x})))
  have nx : x ∉ l.map Prod.fst := fun hx => (sub x hx).2 rfl
  let B : WBoard I := ⟨l,[(x,y,e)]⟩
  have xy : (x,y,e) ∈ B.edges := List.mem_singleton_self _
  have wf : B.WFAt p := by
    refine ⟨fun h => w h,?_,?_,.star ?_⟩
    · intro _ _ _ hn
      cases List.mem_singleton.mp hn
      exact hw.2
    · exact List.nodup_append_comm.mpr ((List.nodup_cons).mpr ⟨nx,nd⟩)
    · intro _ _ _ hn
      cases List.mem_singleton.mp hn
      simpa [B] using ne.symm
  have r : S.Restr (B.scuts p) ps := by
    rw [restr_iff, WBoard.forall_scuts]
    refine ⟨k,?_⟩
    intro _ _ _ hn
    cases List.mem_singleton.mp hn
    exact he.choose_spec.killed (List.mem_singleton_self _)
  have fit : B.Fits (.edge x y e) := .spoke xy le_rfl
  refine (S.accurate_board wf r).mono ?_ (fun _ hg => hg.2 xy)
  rintro _ ((rfl|⟨i,hi,s,rfl⟩)|rfl|rfl)
  · exact .glob
  · by_cases hx : i = x
    · subst i
      exact .leaf xy (covers y ⟨hy,ne.symm⟩).choose_spec
    · exact .pin (covers i ⟨hi,hx⟩).choose_spec
  · exact fit
  · exact fit.rev

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
