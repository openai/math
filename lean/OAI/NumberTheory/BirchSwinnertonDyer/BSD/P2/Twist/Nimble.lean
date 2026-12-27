module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Map
public import Mathlib.Data.Set.Finite.Lattice

/-!
# One cheap axis

`D.Nimble x m e`: on all axes other than x the widths less m can pay,
with x paying at most e (regardless of the width there).

Also `WideWith.boxplus_inflate`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist

open scoped Classical
open Function

variable {I J K P S W : Type*}
  [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S]
  [AddCommGroup W] [PartialOrder W] [SeamFlip S] [Apart S] [Nulls S]
  [Mass P W] [Mass S W]

def Nimble (x : I) (m : I → W) (e : W) (D : Twist I P S) : Prop :=
  D.WideWith (update m x (D.width x - e))

variable [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]

section Stack
variable {D : Twist I P S} {E : Twist J P S} {r : P}
    (f : I ↪ K) (g : J ↪ K)
    (hd : Disjoint (Set.range f) (Set.range g))

omit [Apart S] [Nulls S] [IsOrderedAddMonoid S] [IsOrderedAddMonoid W] in
include hd in
theorem width_boxplus_inflate (x : I) :
    ((D.inflate r f).boxplus r (E.inflate r g)).width (f x) = D.width x := by
  rw [boxplus_width_of_notMem_right, width_inflate]
  exact fun h => Set.disjoint_left.mp hd ⟨x,rfl⟩ (E.live_inflate_subset r g h)

include hd in
theorem WideWith.boxplus_inflate (m : K → W)
    (hD : D.WideWith (m ∘ f))
    (hE : E.WideWith (m ∘ g))
    (ho : ∀ a, a ∉ Set.range f → a ∉ Set.range g → m a ≤ mass r) :
    ((D.inflate r f).boxplus r (E.inflate r g)).WideWith m := by
  have out (a) (ha : a ∈ Set.range f) : a ∉ (E.inflate r g).live r :=
    fun h => Set.disjoint_left.mp hd ha (E.live_inflate_subset r g h)
  have off (a) (ha : a ∉ Set.range f) : a ∉ (D.inflate r f).live r :=
    fun h => ha (D.live_inflate_subset r f h)
  have hl : (D.inflate r f).BigOn (Set.range f) m :=
    (bigOn_inflate_iff ..).mpr ⟨hD.bigOn _, fun _ ha h => (h ha).elim⟩
  have hr : (E.inflate r g).BigOn (Set.range f)ᶜ m :=
    (bigOn_inflate_iff ..).mpr ⟨hE.bigOn _, ho⟩
  rw [WideWith, ← Set.union_compl_self (Set.range f)]
  apply BigOn.union
  · exact hl.mono_width
      (fun a ha _ _ => by rw [boxplus_seam_of_notMem_right (out a ha), sub_self]; simp)
      (fun a ha => (boxplus_width_of_notMem_right (out a ha)).ge)
  · exact hr.mono_width
      (fun a ha _ _ => by rw [boxplus_seam_of_notMem_left (off a ha), sub_self]; simp)
      (fun a ha => (boxplus_width_of_notMem_left (off a ha)).ge)
  · exact disjoint_compl_right
  · intro a ha b hb
    rw [boxplus_seam_of_notMem_right (out a ha), seam_of_notMem_live' (off b hb)]

omit [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] in
private theorem re_update (m : K → W) (x : I) (v : W) :
    update m (f x) v ∘ f = update (m ∘ f) x v := by
  funext y
  by_cases hy : y = x
  · simp [hy]
  simp [hy]

include hd in
theorem Nimble.boxplus_inflate (m : K → W) {x : I} {e : W}
    (hD : D.Nimble x (m ∘ f) e)
    (hE : E.WideWith (m ∘ g))
    (ho : ∀ a, a ∉ Set.range f → a ∉ Set.range g → m a ≤ mass r) :
    ((D.inflate r f).boxplus r (E.inflate r g)).Nimble (f x) m e := by
  rw [Nimble, width_boxplus_inflate f g hd]
  apply WideWith.boxplus_inflate f g hd
  · rw [re_update]
    exact hD
  · exact hE.mono fun a => (update_of_ne (show g a ≠ f x from fun h =>
      Set.disjoint_left.mp hd ⟨_,rfl⟩ ⟨a,h⟩) _ _).le
  · intro a ha hb
    rw [update_of_ne (show a ≠ f x from fun h => ha ⟨_,h.symm⟩)]
    exact ho _ ha hb

theorem Nimble.inflate (m : K → W) {x : I} {e : W}
    (hD : D.Nimble x (m ∘ f) e)
    (ho : ∀ a, a ∉ Set.range f → m a ≤ mass r) :
    (D.inflate r f).Nimble (f x) m e := by
  rw [Nimble, width_inflate, wideWith_inflate_iff, re_update]
  refine ⟨hD, fun a ha => ?_⟩
  rw [update_of_ne (show a ≠ f x from fun h => ha ⟨_,h.symm⟩)]
  exact ho _ ha

end Stack

namespace Nimble

variable {D E : Twist I P S} {x : I} {m n : I → W} {e e' : W}

theorem wide (h : D.Nimble x m e) (hx : m x + e ≤ D.width x) :
    D.WideWith m := by
  apply WideWith.mono h
  intro y
  by_cases hy : y = x
  · simpa [hy] using le_sub_iff_add_le.mpr hx
  simp [hy]

theorem change (h : D.Nimble x m e) (hn : (E-D).Null) (he : e ≤ e')
    (hw : ∀ y, y ≠ x → D.width y - m y ≤ E.width y - n y) :
    E.Nimble x n e' := by
  apply BigOn.change h (fun _ _ _ _ => hn _ _)
  intro y _
  by_cases hy : y = x
  · simpa [hy] using he
  simpa [hy] using hw y hy

theorem mono (h : D.Nimble x m e) (hn : ∀ y, y ≠ x → n y ≤ m y) (he : e ≤ e') :
    D.Nimble x n e' :=
  h.change (by simp) he (fun y hy => sub_le_sub le_rfl (hn y hy))

variable [Finite I]

theorem add_null (h : D.Nimble x m e) (hn : E.Null)
    (hw : ∀ y, y ≠ x → 0 ≤ E.width y) :
    (D+E).Nimble x m e :=
  h.change (by simpa) le_rfl fun y hy => by simpa using hw y hy

theorem add_here (h : D.Nimble x m e) (p : P) :
    (D + unary x p).Nimble x m e :=
  h.add_null (by simp) (fun y hy => by simp [hy])

theorem sub_here (h : D.Nimble x m e) (p : P) :
    (D - unary x p).Nimble x m e := by
  simpa [sub_eq_add_neg] using h.add_here (-p)

omit [IsOrderedAddMonoid S] [IsOrderedAddMonoid W] in
theorem map {P' S' W' : Type*}
    [AddCommGroup S'] [PartialOrder S'] [SeamFlip S'] [Apart S'] [Nulls S']
    [AddCommGroup P'] [PartialOrder P']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    (h : D.Nimble x m e) (φ : GeoMap P S P' S') :
    (φ.twist D).Nimble x (φ.scale ∘ m) (φ.scale e) := by
  have he : φ.scale ∘ update m x (D.width x - e) =
      update (φ.scale ∘ m) x ((φ.twist D).width x - φ.scale e) := by
    funext y
    by_cases hy : y = x <;> simp [hy]
  rw [Nimble, ← he]
  exact WideWith.map φ h

open SeamTuple (due)

/-- The ability to have the designated axis pay at most e. -/
def Cheap (I S W : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [Apart S] [Nulls S] [AddCommGroup W] [PartialOrder W] [Mass S W] (e : W) : Prop :=
  ∀ (s : SeamTuple I S) (x : I),
    ∃ c, s.Bill Set.univ c ∧ due Set.univ c x ≤ e

theorem Cheap.of_allowance [SeamSite S] (d : W) (hd : 0 ≤ d)
    (he : Nat.card I • d ≤ e)
    (ha : ∀ s : S, ∃ a b, Allowance s a b ∧ a ≤ d) :
    Cheap I S W e := by
  intro s x
  have : s.Fits {x} 0 := by simp
  obtain ⟨c,hc,h⟩ := this.enlarge d hd (fun _ _ _ _ => ha _)
  exact ⟨c,hc, (by simpa using h x (by simp) : _ ≤ Nat.card I • d).trans he⟩

variable [IsDirectedOrder W]

omit [IsOrderedAddMonoid S] in
theorem Cheap.gain_bill (cheap : Cheap I S W e) (D : Twist I P S) (x : I)
    (m : I → W) :
    ∃ w : W, 0 ≤ w ∧ ∃ c, D.seam.Bill Set.univ c ∧ due Set.univ c x ≤ e ∧
      ∀ i, due Set.univ c i + m i ≤ D.width i + w := by
  obtain ⟨c,hc,h⟩ := cheap D.seam x
  obtain ⟨w,hw⟩ := ((Set.finite_range (due Set.univ c + m - D.width)).insert 0).bddAbove
  exact ⟨w,hw (Set.mem_insert _ _),c,hc,h,
    fun i => sub_le_iff_le_add'.mp (hw (Set.mem_insert_of_mem _ ⟨i,rfl⟩))⟩

theorem Cheap.gain (cheap : Cheap I S W e) (D : Twist I P S) (x : I)
    (m : I → W) :
    ∃ w : W, 0 ≤ w ∧ ∀ E : Twist I P S, E.Null →
      (∀ i, i ≠ x → w ≤ E.width i) →
      (D+E).Nimble x m e := by
  obtain ⟨w,hw,c,hc,h,k⟩ := cheap.gain_bill D x m
  refine ⟨w,hw,fun E hn he => wideWith_iff.mpr ⟨c,hc.add_null hn,?_⟩⟩
  intro i
  rw [Pi.add_apply]
  by_cases hi : i = x
  · rw [hi,update_self]
    exact (add_le_add_left h _).trans (by simp)
  rw [update_of_ne hi, width_add, Pi.add_apply]
  exact (k i).trans (add_le_add_right (he i hi) _)

theorem Cheap.gain_big (cheap : Cheap I S W e) (D : Twist I P S) (x : I)
    (m : I → W) :
    ∃ w : W, 0 ≤ w ∧ ∀ (E : Twist I P S) (U : Set I), E.Null →
      (∀ i ∈ U, i ≠ x → w ≤ E.width i) →
      m x + e ≤ (D+E).width x →
      (D+E).BigOn U m := by
  obtain ⟨w,hw,c,hc,h,k⟩ := cheap.gain_bill D x m
  refine ⟨w,hw,fun E U hn he hx =>
    bigOn_iff.mpr ⟨c,(hc.add_null hn).subset (Set.subset_univ _),?_⟩⟩
  intro i hi
  apply (add_le_add_left (hc.due_subset (Set.mem_univ i) (Set.subset_univ U)) _).trans
  by_cases hi' : i = x
  · subst i
    rw [add_comm]
    exact (add_le_add_right h _).trans hx
  rw [width_add,Pi.add_apply]
  exact (k i).trans (add_le_add_right (he i hi hi') _)

theorem Cheap.pair (cheap : Cheap I S W e) (D : Twist I P S) (m : I → W)
    (hx : m x + e ≤ D.width x) {y : I} (hxy : x ≠ y) :
    ∃ w : W, 0 ≤ w ∧ ∀ p, w ≤ mass p →
      (D + unary y p).BigOn {x,y} m := by
  obtain ⟨w,hw,h⟩ := cheap.gain_big D x m
  refine ⟨w,hw,fun p hp => h _ _ (by simp) ?_ (by simpa [hxy])⟩
  intro i hi hix
  have : i = y := by simpa [hix] using hi
  simpa [this]

end Nimble
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
