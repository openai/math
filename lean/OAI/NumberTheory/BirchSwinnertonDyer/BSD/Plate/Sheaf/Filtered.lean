module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CountableRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES.RClosed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Slice

/-!
# Pass comparison and countability through the stupid filtration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf

open Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : CMap Y X} {A : Sheaf X} {B : Sheaf Y} {i j : ℤ}

/-! ## Low and high tails -/

lemma GE.tail_ι_RΓ_qi (h : A.GE i) : (A.tail i).ι.RΓ.QI := by
  apply DG.Hom.qi_of_bijective
  apply Map.Bijective.RΓ
  rw [Map.bijective_iff, ← Map.range_eq_top, Sub.range_ι, tail_eq_top]
  exact ⟨Sub.injective_ι _, h⟩

lemma exists_ge_pair (A : Sheaf X) (B : Sheaf Y) :
    ∃ i, A.GE i ∧ B.GE i :=
  let ⟨_,a⟩ := A.exists_ge
  let ⟨_,b⟩ := B.exists_ge
  ⟨_, a.mono (min_le_left ..), b.mono (min_le_right ..)⟩

lemma Map.tail_ι_RΓ (u : A.Map f B) (i) :
    (B.tail i).ι.RΓ.comp (u.tail i).RΓ = u.RΓ.comp (A.tail i).ι.RΓ := by
  rw [← Map.RΓ_comp, ← Map.RΓ_comp]; rfl

private lemma bot_RΓ_zero :
    Subsingleton (⊥ : A.Sub).sheaf.RΓ := by
  have e : (⊥ : A.Sub).sheaf.id = 0 := by
    ext x z
    exact z.prop
  have h := congrArg Map.RΓ e
  rw [Map.RΓ_id, Map.RΓ_zero] at h
  have h' (x : (⊥ : A.Sub).sheaf.RΓ) : x = 0 := congr(($h) x)
  exact ⟨fun x y => (h' x).trans (h' y).symm⟩

lemma LE.tail_RΓ_zero (h : A.LE i) (lt : i < j) : Subsingleton (A.tail j).sheaf.RΓ := by
  rw [tail_eq_bot.mpr (h.mono (by omega))]
  exact bot_RΓ_zero

lemma tail_triangle (A : Sheaf X) (i) :
    DG.Triangle (A.tailStep i).RΓ (A.tailSlice i).RΓ :=
  (A.tail_slice_closedSES i).RΓZero.triangle

private lemma down {P : ℤ → Prop} (i) (hi : ∀ j, i < j → P j)
    (step : ∀ j, P (j+1) → P j) (j) : P j := by
  induction hn : (i+1-j).toNat using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases lt : i < j
    · exact hi j lt
    · exact step j (ih _ (by omega) _ rfl)

/-! ## Countability -/

section
variable (k : Type) [Field k] [∀ x, Module k (A.stalk x)] [A.Linear k]

lemma count_RΓ_tails (le : A.LE i) :
    (∀ j, CountableRank k (A.tail j).sheaf.RΓ.H) ↔
      ∀ j, CountableRank k (A.slice j).RΓ.H := by
  constructor
  · exact fun h j => (A.tail_triangle j).countableRank_right
      (A.tailStep_linear k j).RΓ (A.tailSlice_linear k j).RΓ (h _) (h _)
  · intro h
    refine down i ?_ ?_
    · intro j lt
      have := le.tail_RΓ_zero lt
      exact CountableRank.H CountableRank.of_finite
    · exact fun j ih => (A.tail_triangle j).countableRank_middle
        (A.tailStep_linear k j).RΓ (A.tailSlice_linear k j).RΓ ih (h j)

lemma count_RΓ (h : ∀ j, CountableRank k (A.tail j).sheaf.RΓ.H) :
    CountableRank k A.RΓ.H :=
  let ⟨i,ge⟩ := A.exists_ge
  (CountableRank.iff_QI ((A.tail i).ι_linear k).RΓ ge.tail_ι_RΓ_qi).mp (h i)

lemma count_RΓ_asGraded (le : A.LE i)
    (h : ∀ j, CountableRank k (A.tail j).sheaf.RΓ.H) :
    CountableRank k A.asGraded.RΓ.H := by
  apply count_RΓ
  rw [count_RΓ_tails k (show A.asGraded.LE i from le)]
  exact (count_RΓ_tails k le).mp h
end

/-! ## Comparison -/

namespace Map

variable {u : A.Map f B}

lemma qi_RΓ_of_tail (h : ∀ i, (u.tail i).RΓ.QI) : u.RΓ.QI := by
  obtain ⟨i,a,b⟩ := exists_ge_pair A B
  apply a.tail_ι_RΓ_qi.comp_right_iff.mp
  rw [← tail_ι_RΓ]
  exact b.tail_ι_RΓ_qi.comp (h i)

lemma qi_tail_RΓ_of_slice (a : A.LE i) (b : B.LE j)
    (h : ∀ i, (u.slice i).RΓ.QI) :
    ∀ i, (u.tail i).RΓ.QI := by
  refine down (max i j) ?_ ?_
  · intro p lt
    have := a.tail_RΓ_zero ((le_max_left ..).trans_lt lt)
    have := b.tail_RΓ_zero ((le_max_right ..).trans_lt lt)
    exact DG.Hom.qi_of_bijective _ ⟨fun _ => fun _ _ => Subsingleton.elim ..,
      fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · intro p ih
    exact (A.tail_triangle p).qi_middle (B.tail_triangle p) (u.tail (p+1)).RΓ _ (u.slice p).RΓ
      (RΓ_square (fun _ _ => rfl))
      (RΓ_square (fun y t => congr($(u.tailSlice_natural p) y t)))
      ih (h p)

private lemma retract {V V' W W' : Type} {s : V → W} {t : V' → W'}
    {a : V → V'} {p : V' → V} {b : W → W'} {q : W' → W}
    (l : LeftInverse p a) (r : LeftInverse q b)
    (inc : ∀ x, b (s x) = t (a x)) (proj : ∀ x, q (t x) = s (p x))
    (h : Function.Bijective t) : Function.Bijective s := by
  constructor
  · intro x y e
    apply l.injective
    apply h.injective
    rw [← inc, ← inc, e]
  · intro y
    obtain ⟨x,e⟩ := h.surjective (b y)
    exact ⟨p x, by rw [← proj,e,r]⟩

private lemma inv (A : Sheaf X) (i) :
    LeftInverse (A.sliceProj i).RΓ.H (A.sliceIn i).RΓ.H := by
  have h := congrArg (fun g => g.RΓ.H) (A.sliceProj_sliceIn i)
  simp only [RΓ_comp,RΓ_id,DG.Hom.H_comp,DG.Hom.H_id] at h
  exact fun x => congr(($h) x)

lemma qi_slice_RΓ (h : u.asGraded.RΓ.QI) (i) : (u.slice i).RΓ.QI :=
  retract (inv A i) (inv B i)
    (DG.Hom.H_comm <| RΓ_square (fun _ _ => rfl))
    (DG.Hom.H_comm <| RΓ_square (fun y t => congr($(u.sliceProj_natural i) y t)))
    h

end Map
end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
