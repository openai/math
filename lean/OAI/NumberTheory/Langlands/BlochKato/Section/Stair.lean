module

public import OAI.NumberTheory.Langlands.BlochKato.Section.ExternalFrame
public import OAI.NumberTheory.Langlands.RankedGrid

/-!
# External coefficient staircases

Unpolarized scalar steps. Two finite staircases on a common grid:
meet and (unsaturated) join are the staircases of the minimum and maximum,
by comparing measures. This device computes thermal cross costs (SW D1)
without needing common refinement of two coefficient splittings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open ArithmeticIntersections.Packet Set MeasureTheory

variable {D : DivSys} {F : Fam D}

namespace Fam

/-- Size at one width. Used on small families. -/
def bulk (F : Fam D) (w : Width) (x : F) : ℝ := (F.ell w x ⊥).toReal

variable {x y : F}

@[simp] lemma bulk_bot (w) : F.bulk w ⊥ = 0 := by simp [bulk]

lemma bulk_add (w) (hx : F.Small x) (hy : F.Small y) :
    F.bulk w (x⊔y) + F.bulk w (x⊓y) = F.bulk w x + F.bulk w y := by
  rw [bulk,bulk,bulk,bulk,← ENNReal.toReal_add ((hx.sup hy).finite ..).ne
    ((hx.mono inf_le_left).finite ..).ne, ← ENNReal.toReal_add (hx.finite ..).ne (hy.finite ..).ne,
    ← (F.ell w).add (show y ≤ x⊔y from le_sup_right) bot_le, (F.ell w).sup,
    ← (F.ell w).inf, add_right_comm, (F.ell w).add inf_le_left bot_le]

lemma bulk_mono (w) (hy : F.Small y) (h : x ≤ y) :
    F.bulk w x ≤ F.bulk w y :=
  ENNReal.toReal_mono (hy.finite ..).ne ((F.ell w).mono_left h)

lemma bulk_ext (hy : F.Small y) (h : x ≤ y) (e : ∀ w, F.bulk w y ≤ F.bulk w x) : x = y := by
  refine le_antisymm h (F.reflect fun w => ?_)
  have z := congrArg ENNReal.toReal ((F.ell w).add h bot_le)
  rw [ENNReal.toReal_add (hy.finite ..).ne ((hy.mono h).finite ..).ne] at z
  rw [← ENNReal.ofReal_toReal (hy.finite w x).ne, ENNReal.ofReal_eq_zero]
  exact add_le_iff_nonpos_left.mp (z.trans_le (e w))

lemma Small.fin_sup {ι : Type*} (s : Finset ι) {x : ι → F} (h : ∀ i, F.Small (x i)) :
    F.Small (s.sup x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,bot_le⟩
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact (h _).sup ih

end Fam

variable [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]
namespace External

variable (X : External F E) (H : Standard E)

def block (d : D) (a : E) : F := (F.line d).val ⊓ X.inc a

lemma small_block (d a) : F.Small (X.block d a) :=
  (F.line _).small.mono inf_le_left

lemma block_mono (d) : Monotone (X.block d) :=
  fun _ _ h => inf_le_inf_left _ (OrderHomClass.monotone X.inc h)

@[simp] lemma block_bot (d) : X.block d ⊥ = ⊥ := by simp [block]

lemma block_le {d e} (h : d ≤ e) (a) : X.block d a ≤ X.block e a :=
  inf_le_inf (show (F.line d).val ≤ _ from F.line_mono h) le_rfl

lemma block_inf (d a b) : X.block d (a⊓b) = X.block d a ⊓ X.block d b := by
  simp only [block,map_inf]
  rw [inf_inf_inf_comm,inf_idem]

include H

lemma bulk_block (w d a) : F.bulk w (X.block d a) = rk a * F.bulk w (F.line d).val := by
  unfold Fam.bulk block
  rw [X.length w (F.line d).small (H.apart_scalar _ _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (H.nonneg a)]

lemma block_sup (d a b) : X.block d (a⊔b) = X.block d a ⊔ X.block d b := by
  refine (Fam.bulk_ext (X.small_block ..) (sup_le (X.block_mono d le_sup_left)
    (X.block_mono d le_sup_right)) fun w => le_of_eq ?_).symm
  apply add_right_cancel (b:=F.bulk w (X.block d (a⊓b)))
  rw [block_inf,Fam.bulk_add w (X.small_block ..) (X.small_block ..),←block_inf]
  simp only [X.bulk_block H, ←add_mul, rk_sup_add_rk_inf]

omit H

variable {Ω : Type} [PartialOrder Ω] [Fintype Ω] [MeasurableSpace Ω]
variable (G : Grid Ω E)

def row (f : Ω → D) (a : Ω) := X.block (f a) (G.cut (Ici a))

/-- Raw staircase on a finite (partially ordered) grid, for arbitrary
isotone divisors. -/
def stair (f : Ω → D) := Finset.univ.sup (X.row G f)

lemma small_stair (f) : F.Small (X.stair G f) :=
  Fam.Small.fin_sup _ fun _ => X.small_block ..

lemma stair_le {f y} : X.stair G f ≤ y ↔ ∀ a, X.block (f a) (G.cut (Ici a)) ≤ y := by
  simp [stair,row,Finset.sup_le_iff]

lemma stair_mono : Monotone (X.stair G) :=
  fun _ _ h => Finset.sup_mono_fun fun a _ => X.block_le (h a) _

variable [CutOK E] [MeasurableSingletonClass Ω]

private lemma upper (a : Ω) : UpperEvent (Ici a) := ⟨.of_discrete, isUpperSet_Ici a⟩

include H

lemma block_cut_le {s} (hs : UpperEvent s) {d y}
    (h : ∀ a ∈ s, X.block d (G.cut (Ici a)) ≤ y) :
    X.block d (G.cut s) ≤ y := by
  classical
  rw [show s = ⋃ a ∈ s.toFinset, Ici a from
    Subset.antisymm (fun a ha => mem_iUnion₂_of_mem (mem_toFinset.mpr ha) le_rfl)
      (iUnion₂_subset fun _ ha => hs.upper.Ici_subset (mem_toFinset.mp ha))]
  suffices ∀ t : Finset Ω, ↑t ⊆ s →
      UpperEvent (⋃ a ∈ t, Ici a) ∧ X.block d (G.cut (⋃ a ∈ t, Ici a)) ≤ y by
    exact (this _ (by simp)).2
  intro t
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.coe_insert,insert_subset_iff,Finset.set_biUnion_insert]
    rintro ⟨ha,ht⟩
    obtain ⟨u,k⟩ := ih ht
    rw [G.cut_union (upper a) u, X.block_sup H]
    exact ⟨(upper a).union u,sup_le (h _ ha) k⟩

lemma bulk_stair (w) {f : Ω → D} (h : Monotone f) :
    F.bulk w (X.stair G f) = ∑ a, G.law.real {a} * F.bulk w (F.line (f a)).val := by
  classical
  suffices ∀ s : Finset Ω, UpperEvent (↑s : Set Ω) →
      F.bulk w (s.sup (X.row G f)) = ∑ a∈s,G.law.real {a} * F.bulk w (F.line (f a)).val by
    exact this _ (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨a,ha⟩ := Finset.exists_minimal hs
    obtain ⟨t,hnot,rfl⟩ : ∃ t : Finset Ω, a ∉ t ∧ s = insert a t :=
      ⟨_,Finset.notMem_erase _ _,(Finset.insert_erase ha.prop).symm⟩
    intro hu
    have tail : UpperEvent (↑t : Set Ω) := by
      refine ⟨.of_discrete,?_⟩
      intro x y xy hx
      have hx' : x ∈ insert a t := Finset.mem_insert_of_mem hx
      rcases Finset.mem_insert.mp (hu.upper xy hx') with rfl|hy
      · exact ((ne_of_mem_of_not_mem hx hnot) (xy.antisymm (ha.2 hx' xy))).elim
      exact hy
    have le : t.sup (X.row G f) ≤ X.inc (G.cut t) :=
      Finset.sup_le fun x hx => inf_le_right.trans
        (OrderHomClass.monotone X.inc (G.cut_mono (upper x) tail (tail.upper.Ici_subset hx)))
    have sub := (upper a).inter tail
    have meet : X.row G f a ⊓ t.sup (X.row G f) = X.block (f a) (G.cut (Ici a ∩ t)) := by
      apply le_antisymm
      · rw [G.cut_inter (upper a) tail]
        simpa only [block,row,map_inf,← inf_assoc] using inf_le_inf_left (X.row G f a) le
      · exact le_inf (X.block_mono _ (G.cut_mono sub (upper a) inter_subset_left))
          (X.block_cut_le H G sub fun x hx => (X.block_le (h hx.1) _).trans
            (Finset.le_sup (f:=X.row G f) hx.2))
    rw [Finset.sum_insert hnot,Finset.sup_insert]
    have hsize : G.law.real {a} + G.law.real (Ici a ∩ t) = G.law.real (Ici a) := by
      rw [show {a} = Ici a \ t from ?_, measureReal_sdiff_add_inter tail.meas]
      refine Subset.antisymm (singleton_subset_iff.mpr ⟨le_rfl,hnot⟩) fun x hx =>
        (Finset.mem_insert.mp (hu.upper hx.1 ha.prop)).resolve_right hx.2
    have small x : F.Small (X.row G f x) := X.small_block ..
    apply add_right_cancel (b:=F.bulk w (X.row G f a ⊓ t.sup (X.row G f)))
    rw [Fam.bulk_add w (small _) (Fam.Small.fin_sup _ small),
      ih _ (Finset.ssubset_insert hnot) tail, meet, row,
      X.bulk_block H,X.bulk_block H,G.rk_cut sub,G.rk_cut (upper a),← hsize,add_mul,
      add_right_comm]

omit H [CutOK E] [MeasurableSingletonClass Ω] in
lemma stair_sup {f g : Ω → D} (h : ∀ a, f a ≤ g a ∨ g a ≤ f a) :
    X.stair G (f⊔g) = X.stair G f ⊔ X.stair G g := by
  refine le_antisymm ((X.stair_le _).mpr fun a => ?_)
    (sup_le (X.stair_mono G le_sup_left) (X.stair_mono G le_sup_right))
  rw [Pi.sup_apply]
  rcases h a with r|r
  · rw [sup_eq_right.mpr r]; exact (X.stair_le _).mp le_sup_right a
  · rw [sup_eq_left.mpr r]; exact (X.stair_le _).mp le_sup_left a

lemma stair_inf {f g : Ω → D} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a, f a ≤ g a ∨ g a ≤ f a) :
    X.stair G (f⊓g) = X.stair G f ⊓ X.stair G g := by
  refine Fam.bulk_ext ((X.small_stair ..).mono inf_le_left)
    (le_inf (X.stair_mono G inf_le_left) (X.stair_mono G inf_le_right)) fun w => ?_
  apply le_of_eq
  apply add_left_cancel (a:=F.bulk w (X.stair G f ⊔ X.stair G g))
  rw [Fam.bulk_add w (X.small_stair ..) (X.small_stair ..), ← X.stair_sup G h,
    X.bulk_stair H _ _ hf,X.bulk_stair H _ _ hg,
    X.bulk_stair H _ _ (hf.sup hg),X.bulk_stair H _ _ (hf.inf hg),
    ←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.sup_apply,Pi.inf_apply]
  rcases h a with k|k
  · rw [sup_eq_right.mpr k,inf_eq_left.mpr k,add_comm]
  · rw [sup_eq_left.mpr k,inf_eq_right.mpr k]

lemma stair_ge {f : Ω → ℝ} (hf : Monotone f) {d : ℝ → D} (hd : Monotone d) :
    X.stair G (d ∘ f) = ⨆ t, X.block (d t) (G.cut {a | t ≤ f a}) := by
  have u (t) : UpperEvent {a | t ≤ f a} :=
    ⟨.of_discrete, fun _ _ h hx => le_trans hx (hf h)⟩
  refine le_antisymm ((X.stair_le G).mpr fun a =>
    le_iSup_of_le (f a) (X.block_mono _ (G.cut_mono (upper a) (u _) (fun _ h => hf h)))) ?_
  exact iSup_le fun t => X.block_cut_le H G (u t) fun a ha =>
    (X.block_le (hd ha) _).trans ((X.stair_le G (f:=d ∘ f)).mp le_rfl a)

end External
end Section
end OAI.NumberTheory.Langlands.BlochKato
