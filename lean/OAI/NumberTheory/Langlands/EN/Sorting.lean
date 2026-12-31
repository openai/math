module

public import OAI.NumberTheory.Langlands.EN.World.CostGrade
public import OAI.NumberTheory.Langlands.ALab.Flag.Difference
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Sorting references

`Wv:pressure:sorting`. We give the general inequality for inputs whose
references sort by heating, along with metric criteria for such sorting.
In particular `SortHeat.diamond` is a version to use on profiles. For
an isometric image of the bounded nonnegative functions in L² as in
the manuscript, to sort the pair corresponding to functions f and g:
use m = min(f,g), F = 2f - m, G = 2g - m (all bounded nonnegative).
F and G dominate m and (F-m)(G-m) = 0, so
d(F,G)² = d(F,m)² + d(m,G)². `diamond` for F, G, m now sorts f and g
into (F+G)/2 = max(f,g) and m (isometries preserve metric midpoints).
Or use the `mix` lemma directly with two pairs by restricting as in
the manuscript restriction argument. No particular profile domain needed.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter ALab.Flag

variable {K : LabelKit} {G : Geo K} {A : ALab K}

/-- Sorting by heating a difference quotient. -/
@[expose]
def SortHeat (A : ALab K) (x y hi lo : State G A.lab) : Prop :=
  ∀ᶠ t in atTop,
    push (diff A).coord (heat (diff A).piece (x ⊗ₑ y) t) = warm lo t ⊗ₑ hi

namespace SortHeat

variable {x y hi lo : State G A.lab}

lemma grades (h : SortHeat A x y hi lo) :
    (diff A).quot (x ⊗ₑ y) = lo ∧ (diff A).ker (x ⊗ₑ y) = hi := by
  obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop (0:ℝ)).and h).exists
  rw [push_coord_heat] at he
  have k := grade_eq_of_heat _ _ _ ht he
  rw [grade_coord, Prod.mk.injEq] at k
  exact k

lemma of_arrow (h : Emits A x y) : SortHeat A x y x y := by
  have e : (diff A).coord = (shear A (.id _)).symm.trans (.swap ..) :=
    Gate.ext fun _ => by rw [diff_coord_apply, Gate.trans_apply, shear_symm_apply]; rfl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [push_coord_heat, e, push_trans, h.carries.symm.eq, push_swap, heat_fst _ _ ht]

lemma reverse (h : Emits A y x) (he : IsEven A x) {l u : ℝ}
    (hx : Low A (.id _) x l) (hy : High (.reg A) y u) :
    SortHeat A x y y x := by
  let g := (((Gate.swap ..).trans (shear A (.id _)).symm).trans (.swap ..)).trans
    ((negGate A).prod (.refl _))
  have ge : Carries g (x ⊗ₑ y) (x ⊗ₑ y) :=
    (((Carries.swap ..).trans h.carries.symm).trans (.swap ..)).trans
      (he.carries.prod (.refl _))
  have ga (a b : A) : g (a,b) = (b-a,b) := by simp [g]
  have e : (diff A).coord = g.trans (shear A (.id _)).symm :=
    Gate.ext (by rintro ⟨a,b⟩; simp [ga])
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (u-l)] with t ht ht'
  rw [e, push_trans, push_heat _ _ (.fst ..), ge.eq, heat_fst _ _ ht]
  · exact ((hx.warm t).emit_of hy (sub_le_iff_le_add'.mp ht')).carries.symm.eq
  · rintro ⟨_,_⟩ ⟨_,_⟩
    simp [ga]

private lemma heat_interp {X B : Lab K} (p : Piece X B) (x y : State G X) (s : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : dist (heat p x s) (heat p y s) = dist x y) :
    heat p (interp x y t) s = interp (heat p x s) (heat p y s) t := by
  apply eq_interp ht ht'
  · rw [h]
    exact (dist_heat_le ..).trans_eq (dist_interp_left _ _ ht ht')
  · rw [h]
    exact (dist_heat_le ..).trans_eq (dist_interp_right _ _ ht ht')

lemma mix {x' y' hi' lo' : State G A.lab}
    (h : SortHeat A x y hi lo) (h' : SortHeat A x' y' hi' lo')
    (hd : dist hi hi' ^ 2 + dist lo lo' ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    SortHeat A (interp x x' t) (interp y y' t) (interp hi hi' t) (interp lo lo' t) := by
  filter_upwards [h, h'] with s e e'
  rw [← interp_tens, heat_interp _ _ _ _ ht ht', push_interp, e, e', interp_tens, warm_interp]
  rw [← dist_push (diff A).coord, e, e', ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_tens_sq,
    dist_warm, dist_tens_sq, add_comm, hd]

lemma diamond (hx : Emits A x lo) (hy : Emits A y lo) (he : IsEven A lo)
    (hlo : Capped A lo) (hy' : Capped A y)
    (hd : dist x y ^ 2 = dist x lo ^ 2 + dist lo y ^ 2) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    SortHeat A (interp x lo t) (interp lo y t) (interp x y t) lo := by
  obtain ⟨_,_,hl⟩ := hlo
  obtain ⟨_,_,hu⟩ := hy'
  simpa only [interp_self] using
    (of_arrow hx).mix (reverse hy he hl.low hu.high) (by simpa using hd) ht ht'

end SortHeat

namespace World

variable {V : Type} (W : World K V) [WorldLaw W] [SplitCost W] {S : RefSpec V}

lemma cost_sort (hs : S.Valid W.wt) (a b hi lo : W.Refs S A.lab)
    (h : ∀ i, SortHeat A (a i) (b i) (hi i) (lo i)) (x y : State W.gen A.lab) :
    W.cost S hi ((diff A).ker (x ⊗ₑ y)) + W.cost S lo ((diff A).quot (x ⊗ₑ y)) ≤
      W.cost S a x + W.cost S b y := by
  rw [add_comm, ← W.cost_tens S a b]
  exact W.cost_flag_of_heat hs (diff A) _ lo hi
    (fun i => ((eventually_ge_atTop (0:ℝ)).and (h i)).exists) _

lemma height_sort (A : ALab K) (x y : State W.gen A.lab) :
    W.height ((diff A).ker (x ⊗ₑ y)) + W.height ((diff A).quot (x ⊗ₑ y)) ≤
      W.height x + W.height y := by
  rw [add_comm, ← WorldLaw.height_tens x y]
  exact W.height_flag _ _

end World
end OAI.NumberTheory.Langlands.EN
