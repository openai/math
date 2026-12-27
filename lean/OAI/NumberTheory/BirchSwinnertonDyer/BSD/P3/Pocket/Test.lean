module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Tile

/-!
Cell slots and detection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

/-!
Readiness of the principal slots of a cell, including offsets,
and depth bounds.
-/
section

namespace Yard
variable (Y : Yard)

def fielding (f : ℝ) : Fielding where
  V := Y.V
  b := Y.b
  L := Y.T + 10
  fee := f
  pool := Y.pool

end Yard

theorem Pack.d_mem {Y : Yard} (A : Pack Y) : A.d ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> linarith only [A.spans,Y.gaps]

namespace Tile

variable {Y : Yard}

/-- Principal test. -/
abbrev slot (z : Tile Y) (A : Pack Y) (s : Finset ℝ) : Shape :=
  ⟨s,A.r,fun i => (z i).window A.d⟩

/-- Offsets for a set of free leaves. -/
def offsets (z : Tile Y) (A : Pack Y) (free : Finset ℝ) (i : ℝ) : Window :=
  if i ∈ free then 0 else (z i).offset A.d

def price (z : Tile Y) (A : Pack Y) (f Z : ℝ) : ℝ :=
  Knob.base A Z - Y.chip f * z.charge

variable {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ}
  {k k' : Dial Y} {u v : Knob} {f : ℝ}
  {w z : Tile Y} {i : ℝ} {Z : Pack Y → ℝ}

theorem short (z : Tile Y) (A : Pack Y) (s : Finset ℝ) :
    (z.slot A s).Short (Y.T+10) := fun i _ => (z i).window_short _

theorem offsets_le (z : Tile Y) (A : Pack Y) (free : Finset ℝ) (i : ℝ) :
    z.offsets A free i ≤ (z i).window A.d := by
  unfold offsets
  split
  · exact Window.zero_le _
  · exact (z i).offset_le _

theorem depth_price (z : Tile Y) (A : Pack Y) (m : k.Measured f Z) :
    z.depth A (k A) f = ↑(z.price A f (Z A)) :=
  Knob.pay_coe (m.finite A) ..

namespace Play

variable (p : z.Play A (k A)) (g : k.Good f)
include p g

theorem price_bounds (m : k.Measured f Z) :
    Knob.base A (Z A) - Y.pad f ≤ z.price A f (Z A) ∧
      z.price A f (Z A) ≤ Knob.base A (Z A) :=
  Knob.pay_bounds g.fee A _ (p.bounded g (m.tight A))

theorem fee : (f : WithTop ℝ) ≤ z.depth A (k A) f := by
  rcases g.mode with full|⟨Z,m⟩
  · rw [depth_top (full A)]
    exact le_top
  · rw [depth_price z A m, WithTop.coe_le_coe]
    exact (Knob.base_pad g.fee A (m.large A)).trans (p.price_bounds g m).1

theorem ink (tight : (k A).Tight Y) (hi : i ∈ Y.V.erase A.r) :
    (z i).window A.d ∈ Y.ink :=
  ⟨_, p.down_book g tight hi, _, A.d_mem, rfl⟩

/-- If read non-full, any subsum is in range for short tests. -/
theorem pool (fin : z.depth A (k A) f ≠ ⊤)
    (hi : i ∈ Y.V.erase A.r) {F : Finset (Stamp Y)} (sub : F ⊆ (z i).down) :
    ∑ j ∈ F, j.leaf A.d ∈ Y.pool := by
  rcases g.mode with full|⟨Z,m⟩
  · exact (fin (depth_top (full A))).elim
  exact Y.ink_pool ⟨_, sub.trans (p.down_book g (m.tight A) hi), _, A.d_mem, rfl⟩

theorem ready (hs : s ⊆ Y.V) (hr : A.r ∈ s) :
    (Y.fielding f).Ready (z.slot A s) (z.depth A (k A) f) :=
  ⟨hs,hr,p.fee g,z.short A s,fun fin _ hi => p.pool g fin (erase_subset_erase _ hs hi) (by rfl)⟩

theorem layer (hs : s ⊆ Y.V) (hr : A.r ∈ s) (free : Finset ℝ) :
    (Y.fielding f).Layer (z.slot A s) (z.offsets A free) (z.depth A (k A) f) := by
  refine (p.ready g hs hr).layer (fun i _ => z.offsets_le A free i) ?_
  intro fin i hi
  unfold offsets
  split
  · exact Y.pool_zero
  · exact p.pool g fin (erase_subset_erase _ hs hi) (z i).before_sub

omit p in
theorem depth_jump (lt : w.charge < z.charge) :
    z.depth A (k A) f + ↑(Y.chip f) ≤ w.depth A (k A) f := by
  rcases g.mode with full|⟨Z,m⟩
  · rw [depth_top (z := w) (full A)]
    exact le_top
  · rw [depth_price z A m, depth_price w A m, ← WithTop.coe_add, WithTop.coe_le_coe]
    have l : (w.charge : ℝ) + 1 ≤ z.charge := by exact_mod_cast lt
    unfold price
    linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ Y.chip f by unfold Yard.chip; positivity)]

end Play
end Tile

end

section

open _root_.CategoryTheory CategoryTheory
universe v u

namespace Stamp

variable {Y : Yard}

/-- Incomparable indices have disjoint closed support. -/
theorem apart {u v : Stamp Y} (uv : ¬ u ≤ v) (vu : ¬ v ≤ u) (d : ℝ) :
    Disjoint (tsupport (u.leaf d)) (tsupport (v.leaf d)) := by
  rw [Set.disjoint_left]
  intro t hu hv
  rw [leaf_tsupp] at hu hv
  exact (compare hu hv).elim uv vu

theorem maximal_cases {F : Finset (Stamp Y)} (ne : F.Nonempty) :
    (∃ c ∈ F, F ⊆ c.down) ∨
    ∃ u ∈ F, ∃ v ∈ F, Maximal (· ∈ F) u ∧ Maximal (· ∈ F) v ∧ ¬ u ≤ v ∧ ¬ v ≤ u := by
  obtain ⟨u,hu,maxu⟩ := Finset.exists_maximal ne
  by_cases le : F ⊆ u.down
  · exact .inl ⟨u,hu,le⟩
  obtain ⟨c,hc,nc⟩ := not_subset.mp le
  obtain ⟨v,cv,hv,maxv⟩ := Finset.exists_le_maximal F hc
  have n : ¬ v ≤ u := fun vu => nc (mem_down.mpr (cv.trans vu))
  exact .inr ⟨u,hu,v,hv,⟨hu,maxu⟩,⟨hv,maxv⟩,fun l => n (maxu hv l),n⟩

end Stamp

namespace Arena

section
variable {Y : Yard} (T : Shape) (i d : ℝ)

private abbrev replacements (F : Finset (Stamp Y)) : ℝ → Window :=
  Function.update T.w i (∑ j ∈ F, j.leaf d)

private theorem split_stamps (hi : i ∈ T.leaves) {F : Finset (Stamp Y)}
    {u v : Stamp Y} (hu : u ∈ F) (hv : v ∈ F) (uv : ¬ u ≤ v) (vu : ¬ v ≤ u) :
    Split T.leaves (replacements T i d F)
      (replacements T i d (F.erase v))
      (replacements T i d (F.erase u))
      (replacements T i d ((F.erase v).erase u)) := by
  refine ⟨i,hi,?_,u.leaf d,v.leaf d,Stamp.apart uv vu d,?_⟩
  · intro j hj
    simp [replacements,(mem_erase.mp hj).1]
  have ne : u ≠ v := fun e => uv e.le
  simp only [replacements, Function.update_self]
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨ne,hu⟩),sum_erase_add _ _ hv,
    erase_right_comm,sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,hv⟩)]
  exact ⟨rfl,rfl,rfl⟩

end

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N]
variable {Y : Yard} {k : Dial Y} {f : ℝ} (a : Arena N (Y.fielding f))
  {A : Pack Y} {s : Finset ℝ} {z : Tile Y} {i : ℝ}

/-- Final-increment drop zero from strict predecessor readings zero. -/
theorem offset_zero (p : z.Play A (k A)) (g : k.Good f)
    (sub : s ⊆ Y.V) (hr : A.r ∈ s) (hi : i ∈ s.erase A.r)
    (x : a.E s) (pred : ∀ c, c < z i →
      a.read ((z.set i c).slot A s) ((z.set i c).depth A (k A) f) x = 0) :
    a.read ((z.slot A s).set i ((z i).offset A.d)) (z.depth A (k A) f) x = 0 := by
  let T := z.slot A s
  let S (F : Finset (Stamp Y)) : Shape := ⟨s,A.r,replacements T i A.d F⟩
  let D := z.depth A (k A) f
  let dst (c : Stamp Y) := (z.set i c).depth A (k A) f
  have hi' : i ∈ Y.V.erase A.r := erase_subset_erase _ sub hi
  have f0 : 0 ≤ f := by linarith only [g.fee]
  have ready {F : Finset (Stamp Y)} (hF : F ⊆ (z i).before) :
      (Y.fielding f).Ready (S F) D :=
    (p.ready g sub hr).set
      (sum_le_sum_of_subset_of_nonneg (hF.trans (z i).before_sub)
        (fun _ _ _ => Window.zero_le _))
      (fun fin => p.pool g fin hi' (hF.trans (z i).before_sub))
  suffices detect : ∀ F, F ⊆ (z i).before → ∀ d, D ≤ d →
      (∀ c, c < z i → d ≤ dst c) →
      (0 < (z i).lev → ∀ c, c < z i → d + ↑((F.card : ℝ) * f) ≤ dst c) →
      a.read (S F) d x = 0 by
    refine detect _ (by rfl) _ le_rfl
      (fun c lt => (Tile.resize_set A lt.le).depth_ge) ?_
    intro pos c lt
    rcases g.mode with full|⟨_,m⟩
    · have t : dst c = ⊤ := Tile.depth_top (full A)
      rw [t]; exact le_top
    · refine le_trans ?_ (Tile.Play.depth_jump g (Tile.set_charge_lt (sub
        (mem_of_mem_erase hi)) pos lt))
      refine add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ f0) (Y.chip_cost f)
      refine le_trans ?_ (Y.toll_book.trans Y.toll_le_size)
      exact_mod_cast card_le_card ((z i).before_sub.trans
        (p.down_book g (m.tight A) hi'))
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
  intro hF d hd gap room
  have ok := (ready hF).rise hd
  have strict : ∀ c ∈ F, c < z i := fun _ hc => Stamp.mem_before.mp (hF hc)
  obtain emp|ne := F.eq_empty_or_nonempty
  · exact a.dead_leaf ok.ok hi (by simp [S,replacements,emp]) x
  rcases Stamp.maximal_cases ne with ⟨c,hc,le⟩ | ⟨u,hu,v,hv,_,_,uv,vu⟩
  · have lt := strict c hc
    refine a.read_shrink ((p.set g hi' lt.le).ready g sub hr).ok ok.ok (gap c lt) ?_ (pred c lt)
    intro j _
    obtain rfl|ne := eq_or_ne j i
    · rw [Tile.set_self]
      simp only [replacements, Function.update_self]
      exact sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => Window.zero_le _)
    · simp [replacements,ne,z.set_ne ne]
      exact le_rfl
  have pos : 0 < (z i).lev := by
    by_contra! zero
    have l := Stamp.lev_mono (strict u hu).le
    have l' := Stamp.lev_mono (strict v hv).le
    exact (Stamp.free_compare (by omega) (by omega)).elim uv vu
  have h' : D ≤ d + ↑f :=
    hd.trans (le_add_of_nonneg_right (WithTop.coe_nonneg.mpr f0))
  have next (G) (le : G ⊆ F) := ((ready (le.trans hF)).rise h').ok
  have nul (G) (lt : G ⊂ F) : a.read (S G) (d + ↑f) x = 0 := by
    have spare c (hc : c < z i) :
        (d + ↑f) + ↑((G.card : ℝ) * f) ≤ dst c := by
      rw [add_assoc,← WithTop.coe_add]
      apply le_trans _ (room pos c hc)
      refine add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_)
      have l : (G.card : ℝ) + 1 ≤ F.card := by exact_mod_cast card_lt_card lt
      linarith only [mul_le_mul_of_nonneg_right l f0]
    refine ih G lt (lt.1.trans hF) _ h' (fun c hc => ?_) (fun _ => spare)
    apply le_trans _ (spare c hc)
    exact le_add_of_nonneg_right (WithTop.coe_nonneg.mpr (by positivity))
  exact a.split_depth ok.ok (next _ (erase_subset _ _)) (next _ (erase_subset _ _))
    (next _ ((erase_subset _ _).trans (erase_subset _ _))) rfl
    (split_stamps T i _ hi hu hv uv vu) x (nul _ (erase_ssubset hv)) (nul _ (erase_ssubset hu))

end Arena

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
