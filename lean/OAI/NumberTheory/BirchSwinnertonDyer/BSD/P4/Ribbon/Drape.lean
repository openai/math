module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Photo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ColorGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon


open P3.Stars

variable {C : Context} {X : Ribbon} (hx : X.Valid C)
  {p : Nat.Primes} (hp : X.ShortAt p) (k l : ℝ)

/-- One spoke shrink. -/
structure Side (X : Ribbon) (i : X.leaves) where
  w : Spoke
  valid : w.Valid
  le : w ≤ X.star.spoke i

namespace Side
variable {i : X.leaves} (a b : Side X i)

instance : Preorder (Side X i) := Preorder.lift w

abbrev Apart (a b : Side X i) := Disjoint a.w.times b.w.times

/-- Sum when projected times are disjoint. -/
private def plus (a b : Side X i) (d : Disjoint a.w.times b.w.times) : Side X i where
  w := a.w + b.w
  valid := a.valid.add b.valid
  le z t := by
    change a.w z t + b.w z t ≤ _
    rcases le_or_gt (a.w z t) 0 with h|h
    · exact (add_le_of_nonpos_left h).trans (b.le z t)
    have k : b.w z t ≤ 0 := le_of_not_gt fun p =>
      Set.disjoint_left.mp d (show t ∈ a.w.times from ⟨z,h⟩) ⟨z,p⟩
    exact (add_le_of_nonpos_right k).trans (a.le z t)


private lemma left (h : a.Apart b) : a ≤ a.plus b h :=
  fun _ _ => le_add_of_nonneg_right ((b.w _).nonneg _)
private lemma right (h : a.Apart b) : b ≤ a.plus b h :=
  fun _ _ => le_add_of_nonneg_left ((a.w _).nonneg _)


private lemma times_plus (h : a.Apart b) :
    (a.plus b h).w.times ⊆ a.w.times ∪ b.w.times := by
  rintro t ⟨z,h⟩
  rcases le_or_gt (a.w z t) 0 with e|e
  · exact .inr ⟨_,lt_of_lt_of_le h (add_le_of_nonpos_left e)⟩
  · exact .inl ⟨_,e⟩

private lemma other {J : Type*} (w : J → Side X i)
    (d : Pairwise (fun j j' => (w j).Apart (w j')))
    (s : Finset J) : ∃ b, (∀ j ∈ s, w j ≤ b) ∧ ∀ j ∉ s, (w j).Apart b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let b : Side X i := ⟨0,.const _,fun _ _ => ((X.star.spoke _ _).nonneg _)⟩
    exact ⟨b,by simp,by simp [Apart,b]⟩
  | @insert j s n ih =>
    obtain ⟨b,le,apart⟩ := ih
    refine ⟨(w j).plus b (apart j n), ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact left _ _ _
      · exact le_trans (le m hm) (right _ _ _)
    · intro m hm
      simpa only [Apart] using
        (Set.disjoint_union_right.mpr ⟨d (fun e => hm (by rw [e]; simp)),
          apart _ (fun h => hm (by simp [h]))⟩).mono_right (times_plus ..)

section
open P2 Guard Rx
variable {a b}
  (d : Disjoint a.w.times b.w.times)

include d

private lemma side_cost {F : Level} (p : FPlace F)
    (short : ShortWind (Real.log p.p.val) (X.star.spoke i)) :
    cost F (.finite p) (ofSeam a.w.seam) (ofSeam b.w.seam) = 0 := by
  rw [Spoke.seam_toProfile, Spoke.seam_toProfile]
  apply cost_fin_zero
  intro x y hx hy r
  change 0 < a.w.profile (F.liftTime x) at hx
  change 0 < b.w.profile (F.liftTime y) at hy
  rw [a.valid.apply] at hx
  rw [b.valid.apply] at hy
  obtain ⟨_,_,lt,h⟩ := short
  obtain ⟨xl,xu⟩ := h _ x.t (hx.trans_le (a.le ..))
  obtain ⟨yl,yu⟩ := h _ y.t (hy.trans_le (b.le ..))
  have e : x.t = y.t := r.t_eq ((abs_le.mpr (by constructor <;> linarith)).trans_lt lt)
  exact Set.disjoint_left.mp d (show x.t ∈ a.w.times from ⟨_,hx⟩)
    (by rw [e]; exact ⟨_,hy⟩)

private lemma side_apart : apart a.w.seam b.w.seam := by
  rw [Seam.apart_def]
  intro z
  rw [Spoke.seam_toProfile, Spoke.seam_toProfile, a.valid.apply, b.valid.apply]
  by_contra! e
  exact Set.disjoint_left.mp d
    (show z.t ∈ a.w.times from ⟨_,lt_of_le_of_ne ((a.w _).nonneg _) e.1.symm⟩)
    ⟨_,lt_of_le_of_ne ((b.w _).nonneg _) e.2.symm⟩

-- Same guard technique as the [Gaussian cut](../../Gauss.lean).
private lemma side_guard {p : Nat.Primes}
    (short : ShortWind (Real.log p.val) (X.star.spoke i)) :
    ∃ g, Guards (ofSeam a.w.seam) (ofSeam b.w.seam) g ∧
      apart g (Pole.atBase (.finite p)) := by
  obtain ⟨E,e⟩ := a.valid
  obtain ⟨K,k⟩ := b.valid
  let F := E ⊔ K
  have guard := (finiteCosts_apart (F := F) (Spoke.seam_nonneg _) (Spoke.seam_nonneg _)
    (side_apart d) (Spoke.compact _) (Spoke.compact _)).guardsAt
      ⟨(e.mono le_sup_left).profile, .zero _, .zero _⟩
      ⟨(k.mono le_sup_right).profile, .zero _, .zero _⟩
  refine ⟨_, guard.guards, Pole.apart_def.mpr ?_⟩
  rintro (x|x)
  · rw [Pole.atBase_inl]
    split
    next hx =>
      left
      rw [← guard.level.down_res]
      apply leastGuard_zero
      rw [← x.below F] at hx
      generalize x.res F = v at *
      cases v with
      | infinite => cases hx
      | finite z =>
        have eq : z.p = p := by
          simpa using! congrArg FPlace.p
            (show FPlace.below ℚ z = ratPlace p from Place.finite.inj hx)
        exact side_cost d z (eq.symm ▸ short)
    · right; rfl
  · right; simp



end
end Side

/-- A table of shrinks, one per leaf. -/
abbrev Drape (X : Ribbon) := ∀ i : X.leaves, Side X i

namespace Drape
variable (a b : Drape X)

@[instance_reducible] def view : Ribbon :=
  { X with star := { X.star with wind i :=
    if hi : i ∈ X.leaves then (a ⟨i,hi⟩).w else X.star.wind i } }

lemma spoke (i : X.leaves) : a.view.star.spoke i = (a i).w := dite_eq_left i.2

lemma shrink : X.Shrink a.view :=
  ⟨rfl,rfl,rfl,rfl,rfl, fun i h => (a.spoke ⟨i,h⟩).le.trans (a _).le⟩

include hx in lemma valid : a.view.Valid C :=
  a.shrink.good hx (fun _ hi => a.spoke ⟨_,X.mem_leaves.mpr hi⟩ ▸ (a _).valid)

lemma sub (e : a ≤ b) : b.view.Shrink a.view :=
  ⟨rfl,rfl,rfl,rfl,rfl, fun i h => by rw [a.spoke ⟨i,h⟩, b.spoke ⟨i,h⟩]; exact e _⟩

abbrev trim (p : Nat.Primes) (k l : ℝ) (a : Drape X) :=
  hx.bandTrim (a.valid hx) p k l a.shrink


section
variable (d : ∀ i, (a i).Apart (b i))

private def state (s : Finset X.leaves) : Drape X :=
  fun i => if i ∈ s then (a i).plus (b i) (d i) else a i

private lemma in_state (s : Finset X.leaves) : a ≤ state a b d s := by
  intro i
  unfold state
  split
  · exact Side.left _ _ _
  · exact le_rfl

variable {i : X.leaves} {s : Finset X.leaves} (n : i ∉ s)

private lemma less : state a b d s ≤ state a b d (insert i s) := by
  intro j
  simp only [state, Finset.mem_insert]
  by_cases h : j ∈ s
  · simp [h]
  · simp only [ite_eq_right h]
    split
    · exact Side.left _ _ _
    · exact le_rfl

private def loser (i : X.leaves) (s : Finset X.leaves) : Drape X :=
  fun j => if j = i then b j else state a b d s j

private lemma loser_le : loser a b d i s ≤ state a b d (insert i s) := by
  intro j
  simp only [loser,state, Finset.mem_insert]
  by_cases h : j = i
  · subst j
    simpa using Side.right _ _ (d i)
  · simp [h]


include hp n in
private lemma halves :
    ∃ g, (state a b d (insert i s)).view.Halves
      (state a b d s).view (loser a b d i s).view i g (.finite p) := by
  obtain ⟨g,gu,aw⟩ := Side.side_guard (d i) (hp _ i.property)
  refine ⟨g,i.property,sub _ _ (less _ _ _), sub _ _ (loser_le _ _ _), ?_, ?_, ?_, ?_, aw⟩
  · intro j hj ne
    change j ∈ X.leaves at hj
    refine (spoke _ ⟨j,hj⟩).trans (Eq.trans ?_ (spoke _ ⟨j,hj⟩).symm)
    have : (⟨j,hj⟩ : X.leaves) ≠ i := fun e => ne (Subtype.ext_iff.mp e)
    simp [state, this]
  · intro j hj ne
    change j ∈ X.leaves at hj
    refine (spoke _ ⟨j,hj⟩).trans (Eq.trans ?_ (spoke _ ⟨j,hj⟩).symm)
    have : (⟨j,hj⟩ : X.leaves) ≠ i := fun e => ne (Subtype.ext_iff.mp e)
    simp [loser,state, this]
  · rw [spoke,spoke,spoke]
    simp only [loser,state, Finset.mem_insert, _root_.ite_true, true_or, ite_eq_right n]
    ext z
    exact congrArg (fun f : P2.Profile => f z) (Spoke.profile_add (a i).valid (b i).valid)
  rw [spoke,spoke]
  simpa [loser,state,n]


open Limits
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private abbrev π {T V : Drape X} (p : Nat.Primes) (k l : ℝ) (e : T ≤ V) :=
  (V.valid hx).bandTrim (T.valid hx) p k l (sub _ _ e)

private lemma π_trans {S T V : Drape X} (e : T ≤ V) (f : S ≤ T) :
    π hx p k l e ≫ π hx p k l f = π hx p k l (f.trans e) :=
  Valid.bandTrim_trans ..

private lemma trim_trans {S T : Drape X} (e : S ≤ T) :
    T.trim hx p k l ≫ π hx p k l e = S.trim hx p k l :=
  Valid.bandTrim_trans ..

include hp n in
private lemma halve (e := less (i:=i) (s:=s) a b d) (f := loser_le (i:=i) (s:=s) a b d) :
    ∃ h, h ≫ π hx p k l e = 𝟙 _ ∧ h ≫ π hx p k l f = 0 := by
  obtain ⟨_,g⟩ := halves hp a b d n
  let φ := biprod.lift (π hx p k l e) (π hx p k l f)
  have : IsIso φ := by
    have eq {S T : Drape X} (le : S ≤ T) :
        π hx p k l le = Ribbon.paintBand C T.view S.view (.finite p) k l :=
      (sub _ _ le).restrict.res_app (T.valid hx) (S.valid hx) ..
    unfold φ; rw [eq,eq]
    exact g.isIso (valid hx _) (valid hx _) (valid hx _) _ _
  refine ⟨biprod.inl ≫ inv φ,?_,?_⟩
  · rw [← biprod.lift_fst (π hx p k l e) (π hx p k l f),Category.assoc,
      IsIso.inv_hom_id_assoc φ,biprod.inl_fst]
  · rw [← biprod.lift_snd (π hx p k l e) (π hx p k l f),Category.assoc,
      IsIso.inv_hom_id_assoc φ,biprod.inl_snd]

/- Given winner a and loser b, elect a section onto the winner
killing any restriction which is subordinate to at least
one of a or b at each leaf, including to b at some leaf.
Induct on remaining choices s. -/

private def Tags (Y : Drape X) := ∀ i, Y i ≤ a i ∨ Y i ≤ b i

private lemma tagged {Y} (u : Y ≤ state a b d (insert i s)) (wi : Y i ≤ a i) :
    Y ≤ state a b d s := by
  intro j
  by_cases eq : j = i
  · subst j; exact wi.trans (in_state a b d s i)
  · simpa [state,eq] using u j

private lemma marked {Y} (u : Y ≤ state a b d (insert i s)) (lo : Y i ≤ b i) :
    Y ≤ loser a b d i s := by
  intro j
  by_cases eq : j = i
  · subst j; simpa [loser] using lo
  · simpa [loser,state,eq] using u j

include hp in
private lemma election (s : Finset X.leaves) :
    ∃ h, h ≫ π hx p k l (in_state a b d s) = 𝟙 _ ∧
      ∀ Y (u : Y ≤ state a b d s), Tags a b Y → (∃ j ∈ s, Y j ≤ b j) →
        h ≫ π hx p k l u = 0 := by
  induction s using Finset.induction with
  | empty =>
    have t : state a b d ∅ ≤ a := by intro i; simp [state]
    refine ⟨π hx p k l t,?_,by simp⟩
    rw [π_trans]; exact Valid.bandTrim_refl ..
  | @insert i s n ih =>
    obtain ⟨h,j,z⟩ := ih
    obtain ⟨g,j',z'⟩ := halve hx hp k l a b d n
    refine ⟨h ≫ g,?_,?_⟩
    · rw [← π_trans hx k l (less a b d) (in_state a b d s),Category.assoc,
        ← Category.assoc g,j',Category.id_comp,j]
    intro Y u t e
    by_cases lo : Y i ≤ b i
    · rw [← π_trans hx k l (loser_le a b d) (marked a b d u lo),Category.assoc,
        ← Category.assoc g,z',zero_comp,comp_zero]
    rw [← π_trans hx k l (less a b d) (tagged a b d u ((t i).resolve_right lo)),
      Category.assoc, ← Category.assoc g,j',Category.id_comp]
    obtain ⟨j,m,p⟩ := e
    exact z _ _ t ⟨j,(Finset.mem_insert.mp m).resolve_left (fun h => lo (h ▸ p)),p⟩

include hp d in
private lemma cast_vote :
    ∃ h, h ≫ a.trim hx p k l = 𝟙 _ ∧
      ∀ Y, Tags a b Y → (∃ j, Y j ≤ b j) → h ≫ Y.trim hx p k l = 0 := by
  obtain ⟨h,w,z⟩ := election hx hp k l a b d Finset.univ
  let Y := state a b d Finset.univ
  have : IsSplitEpi (Y.trim hx p k l) := hx.bandTrim_split ..
  refine ⟨h ≫ section_ (Y.trim hx p k l),?_,?_⟩
  · rw [← trim_trans hx k l (in_state a b d Finset.univ),Category.assoc,
      IsSplitEpi.id_assoc,w]
  rintro Z t ⟨j,n⟩
  have e : Z ≤ Y := by
    intro i
    simpa [Y,state] using (t i).elim (·.trans (Side.left _ _ (d i))) (·.trans (Side.right _ _ (d i)))
  rw [← trim_trans hx k l e,Category.assoc,IsSplitEpi.id_assoc,z _ e t ⟨j,by simp,n⟩]

end

section
variable {J : Type*} (t : ∀ i : X.leaves, J → Side X i)
  (d : ∀ i, Pairwise (fun j j' => (t i j).Apart (t i j')))

abbrev select (a : X.leaves → J) : Drape X := fun i => t i (a i)

include hp d in
/-- On a short band, restriction to the array is split epic
(biorthogonal form). -/
lemma ballots (s : Finset (X.leaves → J)) (a : X.leaves → J) :
    ∃ h, h ≫ (select t a).trim hx p k l = 𝟙 _ ∧
      ∀ b ∈ s, b ≠ a → h ≫ (select t b).trim hx p k l = 0 := by
  classical
  choose y u n using fun i => Side.other (t i) (d i) ((s.image (· i)).erase (a i))
  obtain ⟨h,r,z⟩ := cast_vote hx hp k l (select t a) y (fun i => n i (a i) (by simp))
  refine ⟨h,r,fun b m ne => z _ ?_ ?_⟩
  · intro i
    rcases eq_or_ne (b i) (a i) with e|e
    · left; simp [select,e]
    · exact .inr (u i _ (Finset.mem_erase.mpr ⟨e,Finset.mem_image_of_mem _ m⟩))
  obtain ⟨i,e⟩ := Function.ne_iff.mp ne
  exact ⟨i, u i _ (Finset.mem_erase.mpr ⟨e,Finset.mem_image_of_mem _ m⟩)⟩

end
end Drape
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
