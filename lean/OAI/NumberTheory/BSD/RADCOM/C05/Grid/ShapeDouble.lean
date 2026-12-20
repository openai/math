module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Doubling and scaling faces; point exchange

Doubling one wall in a face doubles capacity. Every point can reach
arbitrarily high cost by such moves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open C05 Shape
open scoped Classical

namespace Face

/-- Doubling the thickness of one member of a face. -/
structure Double (F : Face) (w : Wall ℤ) (G : Face) : Prop where
  mem : w ∈ F
  nonneg : 0 ≤ w.t
  fresh : w + w ∉ F.erase w
  eq : G = insert (w + w) (F.erase w)

/-- A sequence of doubling steps. -/
def Doubles : Face → Face → Prop :=
  Relation.ReflTransGen (fun F G => ∃ w, Double F w G)

/-- Scale all walls in a face. -/
def scale (F : Face) (n : ℕ) : Face :=
  F.image (fun w => n • w)

variable {F G H : Face} {w : Wall ℤ} {k : Kinds} {s : Shape k}

namespace Double

theorem mem' (h : F.Double w G) : w + w ∈ G := by
  rw [h.eq]
  exact Finset.mem_insert_self ..

theorem card (h : F.Double w G) : G.card = F.card := by
  rw [h.eq, Finset.card_insert_of_notMem h.fresh, Finset.card_erase_add_one h.mem]

theorem cost (h : F.Double w G) : G.cost = F.cost + w.wt := by
  rw [h.eq, cost_insert h.fresh, Wall.wt_add rfl, add_assoc,
    ← cost_insert (Finset.notMem_erase _ _), Finset.insert_erase h.mem, add_comm]

theorem cost_le (h : F.Double w G) : F.cost ≤ G.cost := by
  rw [h.cost]
  exact le_add_of_nonneg_right (smul_nonneg h.nonneg w.v.sq_nonneg)

theorem thinner (h : F.Double w G) : w.Thinner (w + w) :=
  ⟨rfl, rfl, le_add_of_nonneg_right h.nonneg⟩

theorem refines (h : F.Double w G) : F.Refines G := by
  have := (Refines.refl (F.erase w)).insert h.thinner
  rwa [Finset.insert_erase h.mem, ← h.eq] at this

private theorem face_aux (hf : s.IsFace F) (hm : w ∈ F) :
    w + w ∉ F.erase w ∧ s.IsFace (insert (w + w) (F.erase w)) := by
  have hw := hf.step' hm
  have hp := hf.pos hm
  have hz : s.Step false (w + w) :=
    ⟨hw.ray, (wall_closed ..).add hw.scalar hw.scalar, add_nonneg hp.le hp.le⟩
  have hi : s.IsFace (insert w (F.erase w)) := by rwa [Finset.insert_erase hm]
  exact hi.replace (Finset.notMem_erase _ _) hz (add_pos hp hp) rfl

theorem mk_of_face (hf : s.IsFace F) (hm : w ∈ F) :
    F.Double w (insert (w + w) (F.erase w)) :=
  ⟨hm, (hf.pos hm).le, (face_aux hf hm).1, rfl⟩

theorem face (h : F.Double w G) (hf : s.IsFace F) : s.IsFace G :=
  h.eq ▸ (face_aux hf h.mem).2

theorem point (h : F.Double w G) (hf : s.Point F) : s.Point G :=
  ⟨h.face hf.face, h.card.trans hf.card⟩

theorem union (h : F.Double w G) (du : Disjoint F H) (hf : s.IsFace (F ∪ H)) :
    (F ∪ H).Double w (G ∪ H) := by
  have nh := Finset.disjoint_left.mp du h.mem
  have hd := mk_of_face hf (Finset.mem_union_left H h.mem)
  rwa [Finset.erase_union_distrib, Finset.erase_eq_of_notMem nh, ← Finset.insert_union,
    ← h.eq] at hd

theorem disjoint (h : F.Double w G) (du : Disjoint F H) (hf : s.IsFace (F ∪ H)) :
    Disjoint G H := by
  rw [← Finset.card_union_eq_card_add_card, (h.union du hf).card,
    Finset.card_union_of_disjoint du, h.card]

theorem doubles (h : F.Double w G) : F.Doubles G :=
  Relation.ReflTransGen.single ⟨w, h⟩

theorem cap [HMat.RegionTheory] (h : F.Double w G) (hf : s.IsFace F) (A) :
    s.cap G A = 2 * s.cap F A := by
  have ht := hf.pos h.mem
  have hv := (hf.step h.mem).ray.rowLE
  have hn := hf.not_rowLE_erase h.mem
  have e := (hf.erase w).isCost
  have fc : F.cost = Face.cost (F.erase w) + w.wt := by
    rw [add_comm, ← cost_insert (Finset.notMem_erase _ _), Finset.insert_erase h.mem]
  unfold Shape.cap
  rw [h.cost, fc, add_assoc, Wall.wt, ← add_smul,
    e.capacity_add_ray_cost A hv hn (add_pos ht ht), e.capacity_add_ray_cost A hv hn ht]
  ring

end Double

namespace Doubles

theorem refl (F : Face) : F.Doubles F := Relation.ReflTransGen.refl

theorem trans (h : F.Doubles G) (g : G.Doubles H) : F.Doubles H :=
  Relation.ReflTransGen.trans h g

@[elab_as_elim] theorem induction (h : F.Doubles G) {P : Face → Prop} (refl : P F)
    (tail : ∀ {G w H}, F.Doubles G → G.Double w H → P G → P H) : P G := by
  induction h with
  | refl => exact refl
  | tail hg gh ih =>
    obtain ⟨w, hw⟩ := gh
    exact tail hg hw ih

theorem card (h : F.Doubles G) : G.card = F.card :=
  h.induction rfl fun _ hw => hw.card.trans

theorem refines (h : F.Doubles G) : F.Refines G :=
  h.induction (.refl _) fun _ hw ih => ih.trans hw.refines

theorem cost_le (h : F.Doubles G) : F.cost ≤ G.cost :=
  h.induction le_rfl fun _ hw ih => ih.trans hw.cost_le

theorem face (h : F.Doubles G) (hf : s.IsFace F) : s.IsFace G :=
  h.induction hf fun _ hw => hw.face

theorem point (h : F.Doubles G) (hf : s.Point F) : s.Point G :=
  ⟨h.face hf.face, h.card.trans hf.card⟩

theorem union_disjoint (h : F.Doubles G) (du : Disjoint F H) (hf : s.IsFace (F ∪ H)) :
    (F ∪ H).Doubles (G ∪ H) ∧ Disjoint G H :=
  h.induction ⟨.refl _, du⟩ fun _ hw ⟨ih, di⟩ =>
    ⟨ih.trans (hw.union di (ih.face hf)).doubles, hw.disjoint di (ih.face hf)⟩

end Doubles

variable {n : ℕ}

@[simp] theorem scale_one (F : Face) : F.scale 1 = F := by
  have hw (w : Wall ℤ) : (1 : ℕ) • w = w := Wall.ext rfl rfl (one_nsmul _)
  simp [scale, hw]

@[simp] theorem scale_empty (n : ℕ) : (∅ : Face).scale n = ∅ := by simp [scale]

theorem scale_mul (F : Face) (m n : ℕ) : F.scale (m * n) = (F.scale n).scale m := by
  rw [scale, scale, scale, Finset.image_image]
  refine Finset.image_congr fun w _ => ?_
  exact Wall.ext rfl rfl (mul_smul m n _)

theorem scale_union (F G : Face) (n : ℕ) : (F ∪ G).scale n = F.scale n ∪ G.scale n :=
  Finset.image_union ..

theorem scale_insert (F : Face) (w : Wall ℤ) (n : ℕ) :
    scale (insert w F) n = insert (n • w) (F.scale n) :=
  Finset.image_insert ..

theorem scale_injective (hn : 0 < n) : Function.Injective (fun w : Wall ℤ => n • w) :=
  fun _ _ h => Wall.ext (by simpa using congrArg Wall.v h)
    (by simpa using congrArg Wall.j h)
    (nsmul_right_injective hn.ne' (congrArg Wall.t h))

theorem card_scale (F : Face) (hn : 0 < n) : (F.scale n).card = F.card :=
  Finset.card_image_of_injective _ (scale_injective hn)

theorem cost_scale (F : Face) (hn : 0 < n) :
    (F.scale n).cost = (n : ℝ) • F.cost := by
  unfold cost scale
  rw [Finset.sum_image (scale_injective hn).injOn, Finset.smul_sum]
  simp [Nat.cast_smul_eq_nsmul]

end Face

namespace C05.Shape

variable {k : Kinds} {s : Shape k} {F G : Face}

theorem IsFace.doubles_scale_two (h : s.IsFace F) : F.Doubles (F.scale 2) := by
  induction F using Finset.induction_on with
  | empty => rw [Face.scale_empty]; exact .refl _
  | @insert w F hw ih =>
    have d : Disjoint F {w} := Finset.disjoint_singleton_right.mpr hw
    have hf : s.IsFace (F ∪ {w}) := by simpa using h
    obtain ⟨hn, dd⟩ := (ih h.of_insert).union_disjoint d hf
    simp only [Finset.union_singleton] at hn
    have hw' := Face.Double.mk_of_face (hn.face h) (Finset.mem_insert_self ..)
    rw [Finset.erase_insert (Finset.disjoint_singleton_right.mp dd)] at hw'
    have e : (2 : ℕ) • w = w + w := Wall.ext rfl rfl (two_nsmul _)
    rw [Face.scale_insert, e]
    exact hn.trans hw'.doubles

theorem IsFace.doubles_scale (h : s.IsFace F) (i : ℕ) : F.Doubles (F.scale (2^i)) := by
  induction i with
  | zero => rw [pow_zero, Face.scale_one]; exact .refl _
  | succ i ih =>
    rw [pow_succ', Face.scale_mul]
    exact ih.trans ((ih.face h).doubles_scale_two)

theorem IsFace.cap_scale [HMat.RegionTheory] (h : s.IsFace (F ∪ G))
    (d : Disjoint F G) (i : ℕ) (A) :
    s.cap (F.scale (2^i) ∪ G) A = ((2:ℝ)^i)^F.card * s.cap (F ∪ G) A := by
  have hf := h.subset Finset.subset_union_left
  have hg := h.subset Finset.subset_union_right
  have ds := ((hf.doubles_scale i).union_disjoint d h).2
  unfold Shape.cap
  rw [Face.cost_union d, Face.cost_union ds, Face.cost_scale _ (by positivity),
    Nat.cast_pow, Nat.cast_ofNat, add_comm (_ • F.cost) G.cost,
    hg.isCost.capacity_add_smul_cost hf.isCost (h.disjoint_of_union d).symm A (by positivity),
    hf.rank, add_comm F.cost G.cost]

theorem Point.exists_doubles (h : s.Point F) {rw : Bool} {A} (ha : s.Valid rw A) :
    ∃ G, F.Doubles G ∧ A ≤ G.cost := by
  obtain ⟨r, _, le⟩ :=
    HMat.exists_le_smul_of_rowLE h.face.cost_nonneg (ha.rowLE.trans h.rowLE)
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt r (show (1:ℝ) < 2 by norm_num)
  refine ⟨_, h.face.doubles_scale i, le.trans ?_⟩
  rw [Face.cost_scale _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  exact smul_le_smul_of_nonneg_right hi.le h.face.cost_nonneg

/-! ## Basis exchange geometry for paths through the face poset -/

variable {P Q : Face}

theorem IsFace.exists_extension (h : s.IsFace F) (g : s.IsFace G) (lt : F.card < G.card) :
    ∃ w ∈ G, w ∉ F ∧ s.IsFace (Insert.insert w F) := by
  have hn : ¬ G.cost.mat.RowLE F.cost.mat :=
    fun hr => lt.not_ge ((g.rank.ge.trans hr.rank_le).trans h.rank.le)
  rw [g.rowLE_iff] at hn
  push Not at hn
  obtain ⟨w, wm, hv⟩ := hn
  exact ⟨w, wm, h.notMem hv, h.insert (g.step wm) (g.pos wm) hv⟩

/-- A refinement factors through an exact extension, with the same resulting
dimension. -/
theorem IsFace.exists_exact (h : s.IsFace F) (g : s.IsFace G) (r : G.Refines F) :
    ∃ H, s.IsFace H ∧ F ⊆ H ∧ G.Refines H ∧ H.card = G.card := by
  induction e : G.card - F.card generalizing F with
  | zero =>
    exact ⟨F, h, le_rfl, r, (h.refines_card g r).antisymm (Nat.sub_eq_zero_iff_le.mp e)⟩
  | succ n ih =>
    obtain ⟨w, wm, wn, hw⟩ := h.exists_extension g (by omega)
    have rr : G.Refines (Insert.insert w F) := by
      simpa only [Finset.insert_eq_of_mem wm] using r.insert (Wall.Thinner.refl w)
    obtain ⟨H, g', le, r', c⟩ := ih hw rr (by rw [Finset.card_insert_of_notMem wn]; omega)
    exact ⟨H, g', (Finset.subset_insert ..).trans le, r', c⟩

/-- Point bases extending a face are connected through elementary exchanges. -/
theorem Point.exchange (hp : s.Point P) (hq : s.Point Q) (fp : F ⊆ P) (fq : F ⊆ Q)
    {R : Face → Prop} (base : R P)
    (swap : ∀ {G} {v w}, s.Curve G → F ⊆ G →
      v ∉ G → w ∉ G → s.Point (insert v G) → s.Point (insert w G) →
      R (insert v G) → R (insert w G)) :
    R Q := by
  induction e : (Q \ P).card using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hs : Q ⊆ P
    · rwa [Finset.eq_of_subset_of_card_le hs (hp.card.trans hq.card.symm).le]
    obtain ⟨w, wq, np⟩ := Finset.not_subset.mp hs
    let G := Q.erase w
    have fg : F ⊆ G := Finset.subset_erase.mpr ⟨fq, fun h => np (fp h)⟩
    have nw : w ∉ G := Finset.notMem_erase _ _
    have eq : insert w G = Q := Finset.insert_erase wq
    have hg : s.Curve G := hq.erase wq
    obtain ⟨v, vm, vn, hv⟩ := hg.face.exists_extension hp.face (by
      rw [hp.card, ← hg.card]
      exact Nat.lt_succ_self _)
    have hpt := hg.node.point_insert hv vn
    have lt : (insert v G \ P).card < n := by
      rw [← e]
      apply Finset.card_lt_card
      constructor
      · intro x hx
        obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact (hn vm).elim
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hn⟩
      · intro ge
        have hx := (Finset.mem_sdiff.mp (ge (Finset.mem_sdiff.mpr ⟨wq, np⟩))).1
        exact np ((Finset.mem_insert.mp hx).resolve_right nw ▸ vm)
    rw [← eq]
    exact swap hg fg vn nw hpt (eq.symm ▸ hq)
      (ih _ lt hpt (fg.trans (Finset.subset_insert ..)) rfl)

end C05.Shape
end OAI.NumberTheory.BSD.RADCOM
