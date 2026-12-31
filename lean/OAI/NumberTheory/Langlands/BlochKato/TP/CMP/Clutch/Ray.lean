module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Sew

/-! # Interval cubes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

/--
Template for an interval cube of slots, either inserting or trimming cuts or both.
Besides fixed cuts `k`, start with indices `paid` cut, at widths `b`.
Move along indices in `I`: cutting (or shrinking an existing cut) to width `a`.
-/
structure Ray (D : Type) where
  k : Set D
  d : D
  paid : Finset ℕ
  a : ℕ → D
  b : ℕ → D

namespace Ray
open Studio

variable {D : Type} [AddCommGroup D] (r : Ray D)

def width (t s : Finset ℕ) (i : ℕ) : D :=
  if i ∈ s then r.a i else if i ∈ t then r.b i - r.a i else r.b i

/-- Mixed address. At `s`: moved. At `t`: joint kernel of moves. -/
def atMix (t s : Finset ℕ) : Post D where
  cut := r.k ∪ r.width t s '' ↑(r.paid ∪ s)
  twist := r.d - ∑ i ∈ t, r.a i

/-- All the other cuts. -/
def hole (t s : Finset ℕ) (i : ℕ) : Set D :=
  r.k ∪ r.width t s '' ↑((r.paid ∪ s).erase i)

variable (t s : Finset ℕ) (i : ℕ)

lemma hole_joint : r.hole (insert i t) s i = r.hole t s i := by
  unfold hole
  congr 1
  apply Set.EqOn.image_eq
  intro j hj
  simp [width, (Finset.mem_erase.mp hj).1]

lemma hole_move : r.hole t (insert i s) i = r.hole t s i := by
  unfold hole
  rw [Finset.union_insert, Finset.erase_insert_eq_erase]
  congr 1
  apply Set.EqOn.image_eq
  intro j hj
  simp [width, (Finset.mem_erase.mp hj).1]

lemma cut_of_mem (h : i ∈ r.paid ∪ s) :
    (r.atMix t s).cut = insert (r.width t s i) (r.hole t s i) := by
  simp only [atMix,hole]
  rw [← Set.union_insert, ← Set.image_insert_eq, ← Finset.coe_insert, Finset.insert_erase h]

lemma cut_of_not_mem (h : i ∉ r.paid ∪ s) : (r.atMix t s).cut = r.hole t s i := by
  unfold hole
  rw [Finset.erase_eq_of_notMem h]
  rfl

lemma at_move :
    r.atMix t (insert i s) = ⟨insert (r.a i) (r.hole t s i), (r.atMix t s).twist⟩ := by
  refine Post.ext ?_ rfl
  rw [r.cut_of_mem _ _ i (by simp), hole_move]
  simp [width]

lemma twist_joint (h : i ∉ t) :
    (r.atMix (insert i t) s).twist = (r.atMix t s).twist - r.a i := by
  simp [atMix, h, sub_sub, add_comm]

variable {t s i r} {R : Type} [Ring R]
  [PartialOrder D] [IsOrderedAddMonoid D] {F : Fabric R D}

variable (r) in
structure Fresh (F : Fabric R D) (I : Finset ℕ) : Prop where
  le (i : ℕ) : i ∈ I → i ∈ r.paid → r.a i ≤ r.b i
  mono {s : Finset ℕ} (hs : s ⊆ I) (t : Finset ℕ) (i : ℕ) : i ∈ I → F.Monic (r.hole t s i) (r.a i)

variable {I : Finset ℕ}

lemma Fresh.pinch (p : r.Fresh F I)
    (hi : i ∈ I) (hs : s ⊆ I) (it : i ∉ t) (ns : i ∉ s) :
    Pinch F (r.atMix (insert i t) s) (r.atMix t s) (r.atMix t (insert i s)) := by
  rw [at_move]
  let d := (r.atMix t s).twist
  have h := p.mono hs t i hi
  by_cases paid : i ∈ r.paid
  · have iP : i ∈ r.paid ∪ s := Finset.mem_union_left _ paid
    have q := pinch_pair h (sub_nonneg.mpr (p.le i hi paid)) d
    rw [add_sub_cancel] at q
    have e : r.atMix t s = ⟨insert (r.b i) (r.hole t s i), d⟩ :=
      Post.ext (by simpa [width, ns, it] using r.cut_of_mem t s i iP) rfl
    have f : r.atMix (insert i t) s =
        ⟨insert (r.b i - r.a i) (r.hole t s i), d - r.a i⟩ :=
      Post.ext (by rw [r.cut_of_mem _ _ i iP, hole_joint]; simp [width,ns])
        (r.twist_joint _ _ _ it)
    rw [f,e]; exact q
  · have iP : i ∉ r.paid ∪ s := by simp [paid,ns]
    have e : r.atMix t s = ⟨r.hole t s i, d⟩ :=
      Post.ext (r.cut_of_not_mem t s i iP) rfl
    have f : r.atMix (insert i t) s = ⟨r.hole t s i, d - r.a i⟩ :=
      Post.ext ((r.cut_of_not_mem (insert i t) s i iP).trans (r.hole_joint ..))
        (r.twist_joint _ _ _ it)
    rw [f,e]; exact pinch_cut h d

lemma walk (P : Finset ℕ → Prop) (hs : s ⊆ t) (base : P s)
    (step : ∀ i ∈ t, ∀ u, s ⊆ u → u ⊆ t → i ∉ u → P u → P (insert i u)) :
    P t := by
  rw [← Finset.union_sdiff_of_subset hs]
  refine Finset.induction_on' (motive := fun v => P (s ∪ v)) _ (by simpa) ?_
  intro i u it ut iu ih
  rw [Finset.union_insert]
  exact step i (by grind) _ (by grind) (by grind) (by grind) ih

variable (r) in
def panel (t J : Finset ℕ) : Posts D J := fun s _ => r.atMix t s

lemma Fresh.sheet (p : r.Fresh F I) {J} (h : J ⊆ I) (d : Disjoint J t) :
    Sheet F (r.panel t J) := by
  constructor
  intro s u a _ hu
  refine walk (fun v => Inc F (r.atMix t s) (r.atMix t v)) a (Fabric.To.refl ..) ?_
  intro i iu v _ vu iv e
  exact e.trans (p.pinch (h (hu iu)) (vu.trans (hu.trans h))
    (Finset.disjoint_left.mp d (hu iu)) iv).snd

lemma Fresh.sew_panel (p : r.Fresh F I) (J) (e : t ∪ J = I) (d : Disjoint J t) :
    Sew F (r.panel t J) (r.atMix I ∅) := by
  induction J using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.union_empty] at e
    subst t; exact sew_empty rfl rfl
  | insert i J iJ ih =>
    have h : insert i J ⊆ I := e ▸ Finset.subset_union_right
    have q := ih (t := insert i t) (by simpa using e) (by simpa [iJ] using
      (Finset.disjoint_insert_left.mp d).2)
    have m := Finset.mem_insert_self i J
    refine sew_step (p.sheet h d) q m (by simp [iJ]) ?_
    intro s a b
    exact p.pinch (h m) (b.trans h) (Finset.disjoint_left.mp d m) (fun n => iJ (a n))

theorem Fresh.sew (p : r.Fresh F I) {X : Posts D I} {z : Post D}
    (x : ∀ s h, X s h = r.atMix ∅ s) (y : z = r.atMix I ∅) : Sew F X z := by
  have : X = r.panel ∅ I := funext fun s => funext (x s)
  rw [this,y]
  exact p.sew_panel _ (Finset.empty_union _) (by simp)

end Ray
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
