module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Axis pullbacks of symbols; further `Fits` lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {P : Gauge} {k : ℕ∞} {x : ℋ E}
  {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {s : ℋ ℝ}
  {m : Mask ι} {n : Mask κ}

namespace Gauge

variable {f g : ℋ (E → F)}

theorem Fits.add (hf : P.Fits k f x c d m) (hg : P.Fits k g x c d m) :
    P.Fits k (fun y => f y + g y) x c d m :=
  .of_scaled (hf.uc.add hg.uc) fun j => by
    simp_rw [map_add, mul_add]
    exact (hf.scaled j).add (hg.scaled j)

theorem Fits.neg (hf : P.Fits k f x c d m) : P.Fits k (fun y => -f y) x c d m :=
  .of_scaled hf.uc.neg fun j => by
    simp_rw [map_neg, mul_neg]
    exact (hf.scaled j).neg

theorem Fits.sub (hf : P.Fits k f x c d m) (hg : P.Fits k g x c d m) :
    P.Fits k (fun y => f y - g y) x c d m := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Fits.drift_one [Fintype κ] (hf : P.Fits k f x c (fun _ => 1) m) :
    P.Drift k f x c 1 m :=
  .of_coord fun j => by simpa only [one_mul] using hf.scaled j

theorem Drift.id : P.Drift k (fun y => y) x (fun _ => 1) 1 m :=
  .of_linear (.id ℝ E) fun i => by simpa using Dom.const (axis E i)

end Gauge

/-- A smooth map (usually affine) identifying axes or killing them. -/
structure AxisMap (σ : ι → Option κ) (A : E → F) : Prop where
  smooth : COn ⊤ A Set.univ
  axis_eq (i : ι) (y : E) : pd i A y = (σ i).elim 0 (axis F)

namespace AxisMap

variable {σ : ι → Option κ} {A : E → F}

theorem cat (hA : AxisMap σ A) {k : ℕ∞} (x : E) : CAt k A x :=
  (hA.smooth x (Set.mem_univ _)).lower le_top

theorem diff (hA : AxisMap σ A) (x : E) : DifferentiableAt ℝ A x :=
  (hA.cat x).diff le_rfl

open Classical in
theorem pds_eq (hA : AxisMap σ A) {g : F → G} {x : E} (w : List ι)
    (hg : CAt w.length g (A x)) :
    pds w (fun y => g (A y)) x =
      if ∀ i ∈ w, σ i ≠ none then pds (w.filterMap σ) g (A x) else 0 :=
  pds_partial_axes _ hA.diff hA.axis_eq w hg

theorem of_linear (L : E →L[ℝ] F)
    (hL : ∀ i, L (axis E i) = (σ i).elim 0 (axis F)) :
    AxisMap σ (fun y => L y) :=
  ⟨fun _ _ => L.contDiff.contDiffAt, fun i _ => by simpa [pd] using hL i⟩

theorem add_const (hA : AxisMap σ A) (v : F) :
    AxisMap σ (fun y => A y + v) :=
  ⟨fun y _ => (hA.cat y).add contDiffAt_const, fun i y => by
    simpa [pd] using hA.axis_eq i y⟩

theorem translate (v : E) : AxisMap some (fun y => y + v) :=
  (of_linear (.id ℝ E) (fun _ => rfl)).add_const v

theorem fst :
    AxisMap (Sum.elim some (fun _ => none)) (Prod.fst : E × F → E) :=
  of_linear (.fst ℝ E F) (by rintro (i|i) <;> rfl)

theorem snd :
    AxisMap (Sum.elim (fun _ => none) some) (Prod.snd : E × F → F) :=
  of_linear (.snd ℝ E F) (by rintro (i|i) <;> rfl)

theorem left (b : F) : AxisMap (some ∘ Sum.inl) (fun y : E => (y, b)) := by
  simpa using (of_linear (.inl ℝ E F) (σ := some ∘ Sum.inl) (fun _ => rfl)).add_const (0, b)

theorem right (a : E) : AxisMap (some ∘ Sum.inr) (fun y : F => (a, y)) := by
  simpa using (of_linear (.inr ℝ E F) (σ := some ∘ Sum.inr) (fun _ => rfl)).add_const (a, 0)

end AxisMap

namespace Gauge

variable {g : ℋ (F → G)} {A : ℋ (E → F)}

private theorem pullCost {σ : ι → Option κ} (w : List ι)
    (hw : ∀ i ∈ w, σ i ≠ none)
    (hc : ∀ i j, σ i = some j → P.Dom (d j) (c i)) :
    (w.filterMap σ).length = w.length ∧
    P.Dom (((w.filterMap σ).map d).prod) (w.map c).prod := by
  induction w with
  | nil => exact ⟨rfl, Dom.refl⟩
  | cons i w ih =>
    obtain ⟨el, h⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    obtain ⟨j, e⟩ := Option.ne_none_iff_exists.mp (hw i (by simp))
    simpa [← e, el] using (hc i j e.symm).mul h

theorem Drift.pullAxes (hg : P.Drift k g (A x) d s n) (σ : ι → Option κ)
    (ha : Ev (AxisMap σ A))
    (hc : ∀ i j, σ i = some j → P.Dom (d j) (c i))
    (hm : ∀ w ∈ m, (∀ i ∈ w, σ i ≠ none) → w.filterMap σ ∈ n) :
    P.Drift k (fun y => g (A y)) x c s m := by
  classical
  have hu : UCAt k A x := UCAt.of_ev (ha.mono fun h => h.cat x)
  refine ⟨hg.uc.comp hu, fun w hn hw hm' => ?_⟩
  by_cases he : ∀ i ∈ w, σ i ≠ none
  · obtain ⟨el, hb⟩ := pullCost w he hc
    refine ((hg.bound _ (by simpa only [ne_eq, ← List.length_eq_zero_iff, el] using hn)
      (by rwa [el]) (hm _ hm' he)).trans (hb.mul_left _)).congr ?_
    evt [ha, hg.uc _ hw] with ha hu'
    rw [ha.pds_eq w hu', ite_eq_left he]
  · refine Dom.zero.congr ?_
    evt [ha, hg.uc _ hw] with ha hu'
    rw [ha.pds_eq w hu', ite_eq_right he]

theorem Sym.pullAxes (hg : P.Sym k g (A x) d s n) (σ : ι → Option κ)
    (ha : Ev (AxisMap σ A))
    (hc : ∀ i j, σ i = some j → P.Dom (d j) (c i))
    (hm : ∀ w ∈ m, (∀ i ∈ w, σ i ≠ none) → w.filterMap σ ∈ n) :
    P.Sym k (fun y => g (A y)) x c s m :=
  (hg.drift.pullAxes σ ha hc hm).sym hg.val

variable {f : ℋ (E → G)} {y : ℋ F} {h : ℋ (E × F → G)}
  {p : Mask (ι ⊕ κ)}

theorem Drift.translate {v : ℋ E} (hf : P.Drift k f (x + v) c s m) :
    P.Drift k (fun z => f (z + v)) x c s m :=
  hf.pullAxes (A := fun z => z + v) (x := x) some (Ev.all (AxisMap.translate v))
    (by rintro i j he; cases he; exact Dom.refl)
    (fun w hw _ => by rwa [List.filterMap_some])

theorem Drift.liftLeft (hf : P.Drift k f x c s m) :
    P.Drift k (fun z => f z.1) (x, y) (Sum.elim c d) s m.left :=
  hf.pullAxes (A := Prod.fst) (x := (x, y)) _ (Ev.all AxisMap.fst)
    (by rintro (i|i) j he <;> cases he; exact Dom.refl) (fun _ hw _ => hw)

theorem Drift.liftRight (hg : P.Drift k g y d s n) :
    P.Drift k (fun z => g z.2) (x, y) (Sum.elim c d) s n.right :=
  hg.pullAxes (A := Prod.snd) (x := (x, y)) _ (Ev.all AxisMap.snd)
    (by rintro (i|i) j he <;> cases he; exact Dom.refl) (fun _ hw _ => hw)

theorem Drift.curryLeft (hh : P.Drift k h (x, y) (Sum.elim c d) s p)
    (hm : ∀ w ∈ m, w.map Sum.inl ∈ p) :
    P.Drift k (fun z => h (z, y)) x c s m :=
  hh.pullAxes (A := fun z => (z, y)) _ (Ev.all (AxisMap.left y))
    (by rintro i j he; cases he; exact Dom.refl)
    (fun w hw _ => by rw [List.filterMap_eq_map]; exact hm w hw)

theorem Drift.curryRight (hh : P.Drift k h (x, y) (Sum.elim c d) s p)
    (hn : ∀ w ∈ n, w.map Sum.inr ∈ p) :
    P.Drift k (fun z => h (x, z)) y d s n :=
  hh.pullAxes (A := fun z => (x, z)) _ (Ev.all (AxisMap.right x))
    (by rintro i j he; cases he; exact Dom.refl)
    (fun w hw _ => by rw [List.filterMap_eq_map]; exact hn w hw)

theorem Sym.translate {v : ℋ E} (hf : P.Sym k f (x + v) c s m) :
    P.Sym k (fun z => f (z + v)) x c s m :=
  hf.drift.translate.sym hf.val

theorem Sym.liftLeft (hf : P.Sym k f x c s m) :
    P.Sym k (fun z => f z.1) (x, y) (Sum.elim c d) s m.left :=
  hf.drift.liftLeft.sym hf.val

theorem Sym.liftRight (hg : P.Sym k g y d s n) :
    P.Sym k (fun z => g z.2) (x, y) (Sum.elim c d) s n.right :=
  hg.drift.liftRight.sym hg.val

theorem Sym.curryLeft (hh : P.Sym k h (x, y) (Sum.elim c d) s p)
    (hm : ∀ w ∈ m, w.map Sum.inl ∈ p) :
    P.Sym k (fun z => h (z, y)) x c s m :=
  (hh.drift.curryLeft hm).sym hh.val

theorem Sym.curryRight (hh : P.Sym k h (x, y) (Sum.elim c d) s p)
    (hn : ∀ w ∈ n, w.map Sum.inr ∈ p) :
    P.Sym k (fun z => h (x, z)) y d s n :=
  (hh.drift.curryRight hn).sym hh.val

variable {e : ℋ (ι ⊕ κ → ℝ)}

private theorem sym_elim (hh : P.Sym k h (x, y) e s) :
    P.Sym k h (x, y) (Sum.elim (fun i => e (.inl i)) (fun j => e (.inr j))) s :=
  hh.cost (by rintro (_ | _) <;> exact Dom.refl)

/-- Keep left factor (freeze right), full masks, arbitrary costs. -/
theorem Sym.curryL (hh : P.Sym k h (x, y) e s) :
    P.Sym k (fun z => h (z, y)) x (fun i => e (.inl i)) s :=
  (sym_elim hh).curryLeft fun _ _ => trivial

/-- Keep right factor (freeze left), full masks, arbitrary costs. -/
theorem Sym.curryR (hh : P.Sym k h (x, y) e s) :
    P.Sym k (fun z => h (x, z)) y (fun j => e (.inr j)) s :=
  (sym_elim hh).curryRight fun _ _ => trivial

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
