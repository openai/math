module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Helpers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev

/-!
# Componentwise effacement

A chase for lifting cohomology of diagrams. Given various candidate
lifts (maps on theories), and that vertex by vertex one can kill
relative classes by changing candidate, every class lifts.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open CategoryTheory Function

universe v u

variable {C : Type u} [Category.{v} C]

private lemma get_d_of (D : Dia C) (T : Theory C)
    (x : D.eval T) (i : D.I)
    (h : ∀ j, D.deg j < D.deg i → D.get T x j = 0) :
    D.get T ((D.eval T).d x) i = tw (D.deg i) ((T.obj _).d (D.get T x i)) := by
  rw [Dia.get_d,(D.δ_deg' i).run_zero _,add_zero]
  intro a ha
  rw [h a.1 (by omega),map_zero]

theorem efface {J : Type*} (D : Dia C) (T : J → Theory C) (U : Theory C)
    (f : ∀ j, (T j).Hom U)
    (j₀ : J)
    (surj : ∀ i, Surjective ((f j₀).app (D.X i)))
    (die : ∀ j i a, RelCycle ((f j).app (D.X i)) a →
      ∃ k g, (∀ X x, (f k).app X ((g : (T j).Hom (T k)).app X x) = (f j).app X x) ∧
        RelBoundary ((f k).app (D.X i)) (g.app (D.X i) a))
    (x : D.ev U) :
    ∃ j y, (f j).ev D y = x := by
  classical
  let : Fintype D.I := Fintype.ofFinite _
  obtain ⟨x,hx,rfl⟩ := (D.eval U).exists_cl x
  suffices ∀ s : Finset D.I, (∀ i ∈ s, ∀ j, D.deg j < D.deg i → j ∈ s) →
      ∃ j y, (f j).eval D y = x ∧
        ∀ i ∈ s, D.get (T j) ((D.eval (T j)).d y) i = 0 by
    obtain ⟨j,y,rfl,h⟩ := this Finset.univ (by simp)
    have : (D.eval (T j)).Cycle y := Dia.eval_ext fun i => by simp [h]
    exact ⟨j,_,(f j).ev_cl D y this⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · obtain ⟨y,hy⟩ := (f j₀).eval_surjective D surj x
      exact ⟨j₀,y,hy,by simp⟩
    obtain ⟨i,hi,max⟩ := Finset.exists_max_image s D.deg hs'
    have mem (l) (h : D.deg l < D.deg i) : l ∈ s.erase i :=
      Finset.mem_erase.mpr ⟨ne_of_apply_ne _ h.ne,hs i hi _ h⟩
    obtain ⟨j,y,hy,low⟩ := ih _ (Finset.erase_ssubset hi)
      (fun l hl _ h => mem _ (h.trans_le (max _ (Finset.mem_of_mem_erase hl))))
    let o := D.get (T j) ((D.eval (T j)).d y) i
    have co : RelCycle ((f j).app (D.X i)) o := by
      constructor
      · simpa [DG.Cycle,o] using
          (get_d_of D _ _ i (fun l h => low l (mem l h))).symm
      · rw [show o = _ from rfl,← Theory.Hom.get_eval₀,← DG.Hom.d_apply₀,hy,hx.eq,map_zero]
        rfl
    obtain ⟨k,g,hg,z,dz,hz⟩ := die j i _ co
    let w := D.pack (T k) (Pi.single i (tw (D.deg i) z))
    have wi : D.get (T k) w i = tw (D.deg i) z := by simp [w]
    have wl l (ne : l ≠ i) : D.get (T k) w l = 0 := by simp [w,ne]
    refine ⟨k,g.eval D y - w,Dia.eval_ext ?_,fun l hl => ?_⟩
    · intro l
      rw [← hy,Theory.Hom.get_eval₀,map_sub,Pi.sub_apply,Theory.Hom.get_eval₀,map_sub,hg,
        Theory.Hom.get_eval₀]
      by_cases h : l = i
      · rw [h,wi,map_tw,hz,tw_zero,sub_zero]
      · rw [wl _ h,map_zero,sub_zero]
    · rw [map_sub,DG.Hom.d_apply₀,map_sub,Pi.sub_apply,Theory.Hom.get_eval₀,get_d_of D _ w l
        (fun m h => wl m (ne_of_apply_ne _ (h.trans_le (max l hl)).ne))]
      by_cases h : l = i
      · rw [h,wi,map_tw,tw_tw,dz]
        exact sub_self _
      · rw [wl _ h,low _ (Finset.mem_erase.mpr ⟨h,hl⟩)]
        simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
