module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Omission
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Low

/-!
# Join transfers through a common test

Based on Synthetic II simplex comparison. `Arch` attaches rows indexed by
target faces to a source complex; the construction generalizes to depth-cut
systems. `Bridge` is used for area tests. Active bridges give a cohomological
transfer natural in the system and compatible with formal cohomology.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

abbrev Play (I s : Finset ℕ) := Live I s

structure Board (U : Type) [Preorder U] (I : Finset ℕ) where
  area (s) : Play I s → U
  anti {s t} (hs : Play I s) (ht : Play I t) : s ⊆ t → area t ht ≤ area s hs

variable {U : Type} [Preorder U] {I K σ s : Finset ℕ}

abbrev Board.scene (B : Board U I) : Strip U ℕ where
  live := Play I
  mid hs ht a b := ⟨hs.1.mono a, fun _ i ↦ ht.2 (b i)⟩
  area := B.area
  anti := B.anti

theorem Board.here (B : Board U I) : B.scene.On I := ⟨fun _ ↦ .rfl⟩

abbrev board (P : Plan I) : Board Area I where
  area := P.area
  anti := P.anti

theorem Play.sub (l : Play I s) : s ⊆ I := l.2

theorem Play.left (l : Play I s) (K) : Play (I ∪ K) s :=
  ⟨l.1,l.sub.trans subset_union_left⟩

theorem Play.right (l : Play K σ) (I) : Play (I ∪ K) σ :=
  ⟨l.1,l.sub.trans subset_union_right⟩

theorem play_one {i : ℕ} (hi : i ∈ I) : Play I {i} :=
  ⟨singleton_nonempty _,singleton_subset_iff.mpr hi⟩

theorem Play.mix (l : Play K σ) (h : s ⊆ I) : Play (I ∪ K) (σ ∪ s) :=
  (l.right I).union (h.trans subset_union_left)

/-- A chart for attaching rows to a board. `nest` just compares areas at
the same source face; `land` compares with the source. -/
structure Arch (B : Board U I) (K : Finset ℕ) where
  disj : Disjoint I K
  row (σ : _) : Play K σ → Cube U I
  nest {σ τ : Finset ℕ} (l : Play K σ) (m : Play K τ) (h : σ ⊂ τ)
    (s : _) (hs) : (row τ m).area s hs ≤ (row σ l).area s hs
  land {σ : _} (l : Play K σ) (s : _) (p : Play I s) :
    (row σ l).area s p.sub ≤ B.area s p

namespace Arch

variable {B : Board U I} (A : Arch B K)

theorem cornerPlay (l : Play (I ∪ K) s) (n : ¬ s ⊆ I) : Play K (s ∩ K) := by
  obtain ⟨i,hi,h⟩ := not_subset.mp n
  exact ⟨⟨i,mem_inter.mpr ⟨hi,(mem_union.mp (l.sub hi)).resolve_left h⟩⟩,inter_subset_right⟩

def area (t) (p : Play (I ∪ K) t) : U :=
  if h : t ⊆ I then B.area t ⟨p.1,h⟩
  else (A.row _ (cornerPlay p h)).area (t ∩ I) inter_subset_right

theorem left (l : Play I s) : A.area s (l.left K) = B.area s l :=
  by rw [area,dite_eq_left l.sub]

theorem mix (l : Play K σ) (h : s ⊆ I) :
    A.area (σ ∪ s) (l.mix h) = (A.row σ l).area s h := by
  obtain ⟨i,hi⟩ := l.1
  have n : ¬ σ ∪ s ⊆ I := fun e ↦
    disjoint_left.mp A.disj (e (mem_union_left s hi)) (l.sub hi)
  have a : (σ ∪ s) ∩ K = σ := by
    rw [union_inter_distrib_right, inter_eq_left.mpr l.sub,
      disjoint_iff_inter_eq_empty.mp (A.disj.mono_left h), union_empty]
  have b : (σ ∪ s) ∩ I = s := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h,
      disjoint_iff_inter_eq_empty.mp (A.disj.symm.mono_left l.sub), empty_union]
  rw [area, dite_eq_right n]
  exact (show ∀ τ t, τ = σ → t = s → ∀ m k,
      (A.row τ m).area t k = (A.row σ l).area s h by rintro _ _ rfl rfl; intros; rfl)
    _ _ a b _ _

theorem corner (l : Play K σ) :
    A.area σ (l.right I) = (A.row σ l).area ∅ (empty_subset _) := by
  rw [← A.mix l (empty_subset I)]
  congr
  simp

theorem nested {τ} (l : Play K σ) (m : Play K τ) (sub : σ ⊆ τ) (s hs) :
    (A.row τ m).area s hs ≤ (A.row σ l).area s hs := by
  rcases eq_or_ssubset_of_subset sub with rfl|h
  · exact le_rfl
  exact A.nest l m h _ _

theorem anti {t} (p : Play (I ∪ K) s) (q : Play (I ∪ K) t) (h : s ⊆ t) :
    A.area t q ≤ A.area s p := by
  unfold area
  split
  next k =>
    rw [dite_eq_left (h.trans k)]
    exact B.anti _ _ h
  next k =>
    let m := cornerPlay q k
    split
    next g =>
      exact le_trans ((A.row _ m).anti g inter_subset_right (subset_inter h g))
        (A.land m s ⟨p.1,g⟩)
    next g =>
      exact le_trans ((A.row _ m).anti inter_subset_right inter_subset_right
        (inter_subset_inter h (Subset.refl I)))
        (A.nested _ m (inter_subset_inter h Subset.rfl) _ _)

abbrev total : Board U (I ∪ K) where
  area := A.area
  anti := A.anti

theorem arrow : A.total.scene.Arrow B.scene where
  sub p := Play.left p K
  down p q h := ⟨p.1,h.trans (Play.sub q)⟩
  le p := (A.left p).ge

def Active (X : Sys R U) : Prop := ∀ σ l, X.Sharp (A.row σ l)

theorem through {X : Sys R U} (a : A.Active X) :
    (X.arr A.arrow).total.Through I.card := by
  apply X.through_live _ A.total.here subset_union_left B.here
    (fun _ _ ht ↦ (A.left ht).le)
  intro σ l d
  have m : Play K σ := ⟨l.1, fun i hi ↦
    (mem_union.mp (l.2 hi)).resolve_left (disjoint_left.mp d hi)⟩
  exact (a σ m).of (fun _ ↦ .rfl)
    (fun _ _ ht ↦ ⟨(A.mix m ht).le,(A.mix m ht).ge⟩)

end Arch

theorem both {P : ∀ t, Play (I ∪ K) t → Prop}
    (left : ∀ t (p : Play I t), P t (p.left K))
    (mix : ∀ τ (l : Play K τ) s (h : s ⊆ I), P (τ ∪ s) (l.mix h)) :
    ∀ t p, P t p := by
  intro t p
  by_cases k : t ⊆ I
  · exact left t ⟨p.1,k⟩
  have e : (t ∩ K) ∪ (t ∩ I) = t := by
    rw [union_comm, ← inter_union_distrib_left, inter_eq_left.mpr p.sub]
  exact (show ∀ u q, u = t → P u q → P t p by rintro u q rfl; exact fun h ↦ h)
    _ _ e (mix _ (Arch.cornerPlay p k) _ inter_subset_right)

structure Bridge (P : Plan I) (Q : Plan K) extends Arch (board P) K where
  base (τ : Finset ℕ) (l) : (row τ l).area ∅ (empty_subset _) = Q.area τ l
  bound (τ : Finset ℕ) (l) (u hu) : (row τ l).area u hu ≤ Area.full (τ ∪ u)

namespace Bridge
variable {P : Plan I} {Q : Plan K}
  {X Y : Sys R Area} {d : ℤ} (A : Bridge P Q)

theorem right (l : Play K σ) :
    A.area σ (l.right I) = Q.area σ l :=
  (A.corner l).trans (A.base _ l)

abbrev plan : Plan (↑(I ∪ K : Finset ℕ)) where
  area := A.area
  anti := A.anti
  bound := by
    apply both
    · intro t p
      exact (A.left p).le.trans (P.bound p)
    · intro τ l u hu
      exact (A.mix l hu).le.trans (A.bound τ l u hu)

theorem toLeft : A.plan.Arrow P where
  sub := subset_union_left
  le _ p := (A.left p).ge

theorem toRight : A.plan.Arrow Q where
  sub := subset_union_right
  le _ p := (A.right p).ge

theorem bij (a : A.Active X) (h : d < I.card) :
    Bijective ((X.restrict A.toLeft).H d) :=
  (A.through a).bij _ h

def transfer (a : A.Active X) (h : d < I.card) :
    (X.cx P).H d →ₗ[R] (X.cx Q).H d :=
  ((X.restrict A.toRight).H d).comp
    (LinearEquiv.ofBijective _ (A.bij a h)).symm.toLinearMap

theorem eval (a : A.Active X) (h : d < I.card) (x) :
    A.transfer a h ((X.restrict A.toLeft).H d x) =
      (X.restrict A.toRight).H d x :=
  congrArg ((X.restrict A.toRight).H d)
    ((LinearEquiv.ofBijective _ (A.bij a h)).symm_apply_apply x)

theorem proj (a : A.Active X) (h : d < I.card) (x) :
    A.transfer a h ((X.project P).H d x) = (X.project Q).H d x := by
  rw [← X.restrict_project A.toLeft, ← X.restrict_project A.toRight]
  simp only [Hom.comp_H, LinearMap.comp_apply,eval]

theorem natural (f : X.Hom Y) (a : A.Active X) (b : A.Active Y)
    (h : d < I.card) (x) :
    A.transfer b h ((f.cx P).H d x) = (f.cx Q).H d (A.transfer a h x) := by
  obtain ⟨y,rfl⟩ := (A.bij a h).2 x
  rw [eval, ← LinearMap.comp_apply ((f.cx P).H d), ← Hom.comp_H, f.cx_restrict,
    Hom.comp_H, LinearMap.comp_apply, eval]
  rw [← LinearMap.comp_apply ((f.cx Q).H d), ← Hom.comp_H, f.cx_restrict, Hom.comp_H]
  rfl

theorem agree (B : Bridge P Q)
    (le : ∀ τ l u h, (B.row τ l).area u h ≤ (A.row τ l).area u h)
    (a : A.Active X) (b : B.Active X) (h : d < I.card) :
    A.transfer a h = B.transfer b h := by
  have p : ∀ t l, B.area t l ≤ A.area t l := by
    apply both
    · intro t l; rw [A.left l,B.left l]
    · intro τ l u hu; rw [A.mix l hu,B.mix l hu]; apply le
  have r : A.plan.Arrow B.plan := ⟨le_rfl,fun l _ ↦ p _ l⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (A.bij a h).2 x
  rw [eval, ← X.restrict_comp B.toLeft r, ← X.restrict_comp B.toRight r]
  rw [Hom.comp_H, Hom.comp_H, LinearMap.comp_apply, LinearMap.comp_apply, eval]

/-- Joint restrictions detect source vertex values using a target vertex. -/
def Spies (X : Sys R Area) : Prop := ∀ i, ∀ hi : i ∈ I, ∃ j, ∃ hj : j ∈ K,
  ∃ r : ((A.row {j} (play_one hj)).area {i} (singleton_subset_iff.mpr hi)) ≤
    P.area {i} (play_one hi), Injective (X.res r)

private theorem match_edge {J : Set ℕ} (S : Plan J)
    (x : X.cx S) (closed : (X.cx S).d x = 0)
    {i j} (pi : Live J {i}) (pj : Live J {j}) (ne : i ≠ j) :
    ∀ t (p : Live J t), t = {i,j} → ∀ a b,
      X.res (S.anti pi p a) (x {i} ⟨pi⟩) = X.res (S.anti pj p b) (x {j} ⟨pj⟩) := by
  rcases lt_or_gt_of_ne ne with k|k
  · rintro _ p rfl a b
    symm
    rw [← sub_eq_zero, ← X.d_pair S.scene x k pi pj ⟨p⟩, closed]
    rfl
  · rw [pair_comm]
    rintro _ p rfl a b
    rw [← sub_eq_zero, ← X.d_pair S.scene x k pj pi ⟨p⟩, closed]
    rfl

theorem injective (sp : A.Spies X) (a : A.Active X) (h : 1 < (I.card : ℤ)) :
    Injective (A.transfer a h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  obtain ⟨z,rfl⟩ := (A.bij a h).2 x

  obtain ⟨y,p,c,rfl⟩ := (X.cx A.plan).exists_cls z
  rw [eval, Hom.H_cls _ _ c] at e
  have k : (X.restrict A.toRight).f y = 0 :=
    X.cls_one Q.scene (fun n ↦ not_nonempty_empty n.1) _
      ((X.restrict A.toRight).homog p) ((X.restrict A.toRight).cycle c) e
  suffices v : (X.restrict A.toLeft).f y = 0 by rw [Hom.H_cls _ _ c, v, cls_zero]
  apply X.ext_one P.scene _ _ ((X.restrict A.toLeft).homog p) (map_zero _)
  rintro i ⟨pi⟩
  have hi := singleton_subset_iff.mp (Play.sub pi)
  obtain ⟨j,hj,r,inj⟩ := sp i hi
  have n : i ≠ j := by rintro rfl; exact disjoint_left.mp A.disj hi hj
  let pj := play_one hj
  let l := Play.left pi K
  let m := pj.right I
  have zero : y {j} ⟨m⟩ = 0 := by
    apply (X.bijective_res (A.right pj).ge (A.right pj).le).1
    rw [map_zero, ← X.restrict_apply A.toRight y {j} ⟨pj⟩, k]
    rfl
  let q := pj.mix (Play.sub pi)
  have match_ := match_edge A.plan y c l m n _ q (by simp [pair_comm])
    subset_union_right subset_union_left
  rw [zero, map_zero] at match_
  apply inj
  rw [X.restrict_apply, X.res_res]
  change _ = X.res r 0
  rw [map_zero]
  exact (X.res_res (A.mix pj (Play.sub pi)).ge _ _).symm.trans
    ((congrArg _ match_).trans (map_zero _))

end Bridge

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
