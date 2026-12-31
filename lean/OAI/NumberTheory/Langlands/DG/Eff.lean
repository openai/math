module

public import OAI.NumberTheory.Langlands.DG.CpxMatrix

/-!
# Effaceability

`Eff A k` means arrows into A from a generator at shift k (degree -k)
are killed on precomposing with an epimorphism. `Acyclic A` means this
in all degrees. Suitable even before specializing to abelian categories.

Also explicit `Cycle` and `Boundary` versions (see `eff_iff`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.cpx

open _root_.CategoryTheory Preadditive Limits
universe u v
variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {A B T : (cpx C).Obj}

variable (A) (k : ℤ) (x : C)

/-- Cycles supported on layer k. -/
structure Cycle (f : ∀ i, x ⟶ A.cell i) : Prop where
  zero (i) : A.shift i ≠ k → f i = 0
  sum (j) : ∑ i, f i ≫ A.d i j = 0

/-- Columns that are boundaries from layer k+1. -/
def Boundary (f : ∀ i, x ⟶ A.cell i) : Prop :=
  ∃ g : ∀ i, x ⟶ A.cell i,
    (∀ i, A.shift i ≠ k + 1 → g i = 0) ∧
    (∀ j, (∑ i, g i ≫ A.d i j) = f j)

/-- Object in a single degree. -/
@[instance_reducible] def dotObj : (cpx C).Obj :=
  tw.Frame.trivial ⟨.one, fun _ => x, fun _ => k⟩

theorem cycle_iff (f : ∀ i, x ⟶ A.cell i) :
    Cycle A k x f ↔ ChainMap (dotObj k x) A (fun _ => f) := by
  have h (j) : (∑ _ : Unit, (0 : x ⟶ x) ≫ f j) = 0 := by simp
  exact ⟨fun p => ⟨fun _ i w => p.zero i w.symm, fun _ j => (p.sum j).trans (h j).symm⟩,
    fun p => ⟨fun i w => p.grade () i w.symm, fun j => (p.comm () j).trans (h j)⟩⟩

variable {x} {y : C}

def dotZ (f : x ⟶ y) : (cpx C).Z (dotObj k x) (dotObj k y) :=
  z _ _ (fun _ _ => f) ⟨fun _ _ w => (w rfl).elim, fun _ _ => by
    change (∑ _ : Unit, f ≫ (0 : y ⟶ y)) = ∑ _ : Unit, 0 ≫ f
    simp⟩

variable (C)

/-- The spot functor at shift k. -/
@[instance_reducible] def spot : C ⥤ (cpx C).Obj where
  obj := dotObj k
  map f := (cpx C).π (dotZ k f)
  map_id x := by
    rw [← DGCat.π_zid]
    congr 1
    refine ent_ext fun i j => ?_
    cases i; cases j
    exact (ent_zid (A := dotObj k x) ()).symm
  map_comp f g := by
    rw [← DGCat.π_zcomp]
    congr 1
    refine ent_ext fun _ _ => ?_
    change f ≫ g = ∑ _ : Unit, f ≫ g
    simp

lemma spot_zero : spot C 0 = ι C := rfl

instance : (spot C k).Additive where
  map_add {_ _} f g := map_add (cpx C).π (dotZ k f) (dotZ k g)

variable {C}

/-- Effaceability at shift k. -/
def Eff : Prop :=
  ∀ (x : C) (f : (spot C k).obj x ⟶ A), ∃ (y : C) (g : y ⟶ x), Epi g ∧ (spot C k).map g ≫ f = 0

def Acyclic : Prop := ∀ k, Eff A k

variable {A k}

/-- Homotopy between chain maps. -/
theorem π_eq_iff (f g : (cpx C).Z A B) :
    (cpx C).π f = (cpx C).π g ↔
    ∃ t : cmat A B,
      (∀ i j, B.shift j ≠ A.shift i + 1 → t i j = 0) ∧
      ∀ i j, (∑ l, t i l ≫ B.d l j) + (∑ l, A.d i l ≫ t l j) =
        ent f i j - ent g i j := by
  rw [DGCat.π_eq_iff]
  refine exists_congr fun t => ?_
  refine (and_congr_right ?_).trans (and_congr_left' ?_)
  · intro h
    rw [tw.d_eq_diff h, tw.diff, baseD_eq_zero, zero_add, sign_neg, sign_one,
      neg_one_smul, sub_neg_eq_add]
    exact ⟨fun w i j => congrFun (congrFun w i) j, fun w => funext fun i => funext (w i)⟩
  · erw [tw.deg, deg_iff]
    exact ⟨fun p i j w => p i j (by omega), fun p i j w => p i j (by omega)⟩

theorem π_zero_dot (f : (cpx C).Z (dotObj k x) A) :
    (cpx C).π f = 0 ↔ Boundary A k x (ent f ()) := by
  have h (t : cmat (dotObj k x) A) (i j) : ∑ l, (dotObj k x).d i l ≫ t l j = 0 :=
    Finset.sum_eq_zero fun _ _ => zero_comp
  rw [← map_zero (cpx C).π, π_eq_iff]
  simp only [h, add_zero, ent_zero, sub_zero]
  constructor
  · rintro ⟨t,p,q⟩; exact ⟨t (), p (), q ()⟩
  · rintro ⟨t,p,q⟩; exact ⟨fun _ => t, fun _ => p, fun _ => q⟩

def Cycle.cls {f} (h : Cycle A k x f) : (spot C k).obj x ⟶ A :=
  cl (dotObj k x) A _ ((cycle_iff ..).mp h)

theorem Cycle.cls_zero {f} (h : Cycle A k x f) :
    h.cls = 0 ↔ Boundary A k x f := π_zero_dot _

theorem exists_cycle (k' : (spot C k).obj x ⟶ A) :
    ∃ f, ∃ h : Cycle A k x f, h.cls = k' := by
  obtain ⟨v,rfl⟩ := (cpx C).π_surjective k'
  exact ⟨ent v (), (cycle_iff ..).mpr (chain_ent v), rfl⟩

lemma Cycle.pre {f} (h : Cycle A k x f) (g : y ⟶ x) :
    Cycle A k y (fun i => g ≫ f i) where
  zero i w := by rw [h.zero i w, comp_zero]
  sum j := by simp only [Category.assoc, ← comp_sum, h.sum, comp_zero]

lemma Cycle.pre_cls {f} (h : Cycle A k x f) (g : y ⟶ x) :
    (h.pre g).cls = (spot C k).map g ≫ h.cls := by
  change (cpx C).π _ = (cpx C).π (dotZ k g) ≫ (cpx C).π _
  rw [← DGCat.π_zcomp]
  congr 1
  refine ent_ext fun i j => ?_
  change g ≫ f j = ∑ _ : Unit, g ≫ f j
  simp

theorem eff_iff : Eff A k ↔
    ∀ x f, Cycle A k x f →
      ∃ (y : C) (g : y ⟶ x), Epi g ∧ Boundary A k y (fun i => g ≫ f i) := by
  constructor
  · intro e x f h
    obtain ⟨y,g,hg,t⟩ := e x h.cls
    exact ⟨y,g,hg, (h.pre g).cls_zero.mp ((h.pre_cls g).trans t)⟩
  · intro e x a
    obtain ⟨f,h,rfl⟩ := exists_cycle a
    obtain ⟨y,g,hg,t⟩ := e x f h
    exact ⟨y,g,hg,by simpa only [← h.pre_cls, Cycle.cls_zero]⟩

lemma column_sh (n : ℤ) (f : ∀ i, x ⟶ A.cell i) (j) :
    (∑ i, f i ≫ (tw.sh A n).d i j) = sign n • ∑ i, f i ≫ A.d i j := by
  change (∑ i, f i ≫ (sign n • A.d i j)) = _
  simp only [Linear.comp_smul, Finset.smul_sum]

lemma cycle_sh (n : ℤ) (f : ∀ i, x ⟶ A.cell i) :
    Cycle (tw.sh A n) k x f ↔ Cycle A (k-n) x f := by
  have sh (i) : (tw.sh A n).shift i ≠ k ↔ A.shift i ≠ k - n :=
    (eq_sub_iff_add_eq (a := A.shift i)).symm.not
  constructor
  · intro h
    refine ⟨fun i w => h.zero i ((sh i).mpr w), fun j => ?_⟩
    have t : sign n • (∑ i, f i ≫ A.d i j) = 0 :=
      (column_sh n f j).symm.trans (h.sum j)
    exact (smul_eq_zero.mp t).resolve_left (left_ne_zero_of_mul_eq_one (sign_sq _))
  · intro h
    refine ⟨fun i w => h.zero i ((sh i).mp w), fun j => ?_⟩
    refine (column_sh n f j).trans ?_
    exact (congrArg _ (h.sum j)).trans (smul_zero _)

lemma boundary_sh (n : ℤ) (f : ∀ i, x ⟶ A.cell i) :
    Boundary (tw.sh A n) k x f ↔ Boundary A (k-n) x f := by
  have sh (i) : (tw.sh A n).shift i ≠ k + 1 ↔ A.shift i ≠ k - n + 1 := by
    change A.shift i + n ≠ _ ↔ _
    omega
  constructor
  · rintro ⟨(g : ∀ i, x ⟶ A.cell i), p, q⟩
    refine ⟨fun i => sign n • g i, fun i w =>
      (congrArg _ (p i ((sh i).mpr w))).trans (smul_zero _), fun j => ?_⟩
    simp only [Linear.smul_comp, ← Finset.smul_sum]
    exact (column_sh n g j).symm.trans (q j)
  · rintro ⟨g,p,q⟩
    refine ⟨fun i => sign n • g i, fun i w =>
      (congrArg _ (p i ((sh i).mp w))).trans (smul_zero _), fun j => ?_⟩
    refine (column_sh n (fun i => sign n • g i) j).trans ?_
    simp only [Linear.smul_comp, ← Finset.smul_sum, smul_smul, sign_sq, one_smul]
    exact q j

lemma eff_sh (n : ℤ) : Eff (tw.sh A n) k ↔ Eff A (k - n) := by
  rw [eff_iff, eff_iff]
  exact forall_congr' fun x => forall_congr' fun f =>
    imp_congr (cycle_sh (A := A) n f) <| exists_congr fun y => exists_congr fun g =>
      and_congr_right' (boundary_sh (A := A) n (fun i => g ≫ f i))

lemma Eff.of_retract (h : Eff A k) (i : B ⟶ A) (p : A ⟶ B) (ip : i ≫ p = 𝟙 _) : Eff B k := by
  intro x f
  obtain ⟨y,g,hg,w⟩ := h x (f ≫ i)
  refine ⟨y,g,hg, ?_⟩
  rw [← Category.comp_id f, ← ip, ← Category.assoc f, ← Category.assoc, w, zero_comp]

lemma Eff.of_iso (h : Eff A k) (e : A ≅ B) : Eff B k := h.of_retract e.inv e.hom e.inv_hom_id

lemma eq_zero_of_gap (h : ∀ i, A.shift i ≠ k) (f : (spot C k).obj x ⟶ A) : f = 0 := by
  obtain ⟨g,hg,rfl⟩ := exists_cycle f
  refine hg.cls_zero.mpr ⟨fun _ => 0, fun _ _ => rfl, fun j => ?_⟩
  rw [hg.zero j (h j)]
  simp

lemma eff_of_gap (h : ∀ i, A.shift i ≠ k) : Eff A k :=
  fun x f => ⟨x, 𝟙 _, inferInstance, eq_zero_of_gap h (_ ≫ f)⟩

end OAI.NumberTheory.Langlands.DG.cpx
