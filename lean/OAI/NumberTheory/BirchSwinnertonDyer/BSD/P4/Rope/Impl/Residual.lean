module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Meaning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan.Evaluations

/-! # Transfer of the residual and coordinates for transferred matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl


open CategoryTheory Limits SharedCat Relay

variable {P : Config} {C : Type*} [Category* C] [Preadditive C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)

variable {k : ℕ} {n : ℤ}

lemma probe_epi (he : F.Epic) (k n r) : Epi (F.probe k n r) := he _

/-- Zoned probe. -/
def pin (k : ℕ) (n : ℤ) (r : Center n) : F.desk n ⟶ X.cell k n r :=
  F.probe k n r ≫ X.zone k n r

@[reassoc] lemma root_probe (k n r) :
    F.clipped.root (initial n) r.val ≫ F.probe k n r = pin F k n r :=
  clipped_root_eval F _ _ _ _

@[reassoc] lemma pin_zone (k n r) : pin F k n r ≫ X.zone k n r = pin F k n r := by
  rw [pin,Category.assoc,l.zone_idem]

@[reassoc] lemma root_pin (k n r) :
    F.clipped.root (initial n) r.val ≫ pin F k n r = pin F k n r :=
  (root_probe_assoc ..).trans (pin_zone ..)

@[reassoc] lemma root_pin_zero (k : ℕ) {i j : Center n} (ne : i ≠ j) :
    F.clipped.root (initial n) i ≫ pin F k n j = 0 := by
  rw [← root_probe, F.clipped.root_root_zero_assoc (fun e => ne (Subtype.ext e)),
      zero_comp]

@[reassoc] lemma unit_pin (k n r) :
    F.clipped.unit (initial n) ≫ pin F k n r = pin F k n r := by
  rw [← root_probe, F.clipped.unit_root_assoc]


lemma leaf_pin {I : Face} {j} (e : Adds j I (initial n)) (r : Center n)
    (hr : r.val ∈ I) :
    F.clipped.leaf e ≫ pin F k n r =
      F.diagram.map e.hom ≫ pin F k n r := by
  rw [← root_probe, F.clipped.leaf_root_assoc e hr, clipped_ins,
      Category.assoc, F.clipped.unit_root_assoc]

lemma leaf_pin_zero {I : Face} (r : Center n) (e : Adds r.val I (initial n)) :
    F.clipped.leaf e ≫ pin F k n r = 0 := by
  rw [← root_probe,F.clipped.leaf_root_zero_assoc,zero_comp]


lemma rm_leaf_pin {I : Face} {j} (e : Adds j I (initial n)) (r : Center n)
    (hr : r.val ∈ I) {a : Test P} (h : a.Rem (P.cell k n r) j)
    (sa : I ⊆ a.face) :
    F.clipped.rm e ≫ F.clipped.leaf e ≫ pin F k n r =
      F.probe k n r ≫ X.tab h ≫ X.zone k n r := by
  rw [← root_probe, ← F.clipped.root_leaf_assoc e hr,
      clipped_anchor_assoc F e hr, F.clipped.root_leaf_assoc e hr,
      root_probe, leaf_pin F e r hr]
  have cen : a.center = r := h.center.symm
  rw [pin, Expansion.probe, F.map_eval_assoc, ← F.eval_arr sa h.le,
      Category.assoc, anchor_rem_assoc F e hr _ cen h, Sys.tab]
  simp only [Category.assoc]


lemma factor_pin (k : ℕ) (r : Center n) {j} (hj : j ∈ initial n) :
    (F.clipped.unit (initial n) -
      F.clipped.rm (Adds.of_mem hj) ≫ F.clipped.leaf (Adds.of_mem hj)) ≫ pin F k n r =
        pin F k n r ≫ X.factor k n r j ≫ X.zone k n r := by
  rw [Preadditive.sub_comp, unit_pin, Category.assoc, pin, Category.assoc,
      l.zone_factor_zone]
  obtain rfl|ne := eq_or_ne j r.val
  · have h : ¬ (P.cell k n r).Leaf r := fun h => h.2 rfl
    rw [Sys.factor, _root_.dite_eq_right h, Category.id_comp]
    change _ - (_ ≫ _ ≫ pin F k n r) = _
    rw [leaf_pin_zero, comp_zero, sub_zero]
  · have h : (P.cell k n r).Leaf j := ⟨hj,ne⟩
    rw [Sys.Laws.factor_eq h, Preadditive.sub_comp, Category.id_comp,
        Preadditive.comp_sub]
    congr 1
    exact rm_leaf_pin F (Adds.of_mem hj) r (Finset.mem_erase.mpr ⟨ne.symm,r.2⟩)
      (Test.erase_rem h (P.F_window k)) Finset.Subset.rfl

lemma prefix_pin (k : ℕ) (r : Center n) (p : ℕ) (h : p ≤ n.toNat) :
    (prefixProj (initial n) p).eval F.clipped ≫ pin F k n r =
      F.probe k n r ≫ X.factors k n r p ≫ X.zone k n r := by
  induction p with
  | zero =>
    rw [prefixProj, Fan.eval_unitFan, unit_pin, Sys.factors, Category.id_comp]; rfl
  | succ p ih =>
    have mem : p ∈ initial n := Finset.mem_range.mpr h
    rw [prefixProj,_root_.dite_eq_left mem]
    simp only [Fan.eval_comp, Fan.eval_sub, Fan.eval_unitFan, Fan.eval_rm, Fan.eval_leaf]
    rw [Category.assoc, factor_pin _ _ _ mem, Sys.factors, ← Category.assoc,
        ih (by omega)]
    simp only [Category.assoc, l.zone_factor_zone]

@[reassoc] lemma residual_pin (k n r) :
    F.clipped.residual n ≫ pin F k n r = F.probe k n r ≫ X.active k n r :=
  prefix_pin F k r n.toNat le_rfl

@[reassoc] lemma residual_pin' (k n r) :
    F.clipped.residual n ≫ pin F k n r = pin F k n r ≫ X.active k n r := by
  rw [residual_pin,pin,Category.assoc,l.zone_active]

/-! ## Coordinates -/

variable {o : ℕ} {m' : ℤ} {A : C}


lemma pin_ext (he : F.Epic) (r : Center n) {x y : X.cell k n r ⟶ A}
    (h : pin F k n r ≫ x = pin F k n r ≫ y) :
    X.zone k n r ≫ x = X.zone k n r ≫ y := by
  have := probe_epi F he k n r
  rw [← cancel_epi (F.probe k n r), ← Category.assoc, ← Category.assoc]
  exact h

@[reassoc] lemma root_sum_pin (r : Center n) (x : ∀ i, X.cell k n i ⟶ A) :
    F.clipped.root (initial n) r ≫ (∑ i, pin F k n i ≫ x i) =
      pin F k n r ≫ x r := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single r]
  · rw [root_pin_assoc]
  · intro i _ ne
    rw [root_pin_zero_assoc F k ne.symm, zero_comp]
  · simp

lemma sum_pin_ext (he : F.Epic) {x y : ∀ i, X.cell k n i ⟶ A}
    (h : ∑ i, pin F k n i ≫ x i = ∑ i, pin F k n i ≫ y i)
    (i : Center n) :
    X.zone k n i ≫ x i = X.zone k n i ≫ y i := by
  apply pin_ext F he
  rw [← root_sum_pin F i x, ← root_sum_pin F i y, h]


/-- Coordinates of φ as read from input/output tiers. -/
structure Reads (φ : F.desk n ⟶ F.desk m') (f : Grid P k n o m') : Prop where
  epic : F.Epic
  zone_left (i j) : X.zone k n i ≫ X.run f i j = X.run f i j
  read (j) : φ ≫ pin F o m' j = ∑ i, pin F k n i ≫ X.run f i j

namespace Reads
attribute [reassoc] zone_left read
variable {F}


lemma of_fan (he : F.Epic) (u : Piece n m') {f : Grid P k n o m'}
    (localEq : ∀ i j, F.probe k n i ≫ X.run f i j =
      u.atRoot F.clipped i j ≫ F.probe o m' j) :
    Reads F (u.eval F.clipped) f := by
  have eq (i j) : pin F k n i ≫ X.run f i j =
      u.atRoot F.clipped i j ≫ F.probe o m' j := by
    rw [← root_probe, Category.assoc, localEq, Fan.root_atRoot_assoc]
  refine ⟨he,fun i j => ?_,fun j => ?_⟩
  · have := probe_epi F he k n i
    rw [← cancel_epi (F.probe k n i),← Category.assoc,localEq]
    exact eq i j
  · rw [← root_probe, Fan.eval_root_assoc, Preadditive.sum_comp]
    exact Finset.sum_congr rfl (fun i _ => (eq i j).symm)

variable {φ : F.desk n ⟶ F.desk m'} {f : Grid P k n o m'}
variable (r : Reads F φ f)
include r

@[reassoc] lemma probe_left (i j) :
    F.probe k n i ≫ X.run f i j = pin F k n i ≫ X.run f i j := by
  rw [pin,Category.assoc,r.zone_left]

@[reassoc] lemma local_pin (i j) :
    F.clipped.root (initial n) i.val ≫ φ ≫ pin F o m' j =
      pin F k n i ≫ X.run f i j := by
  rw [r.read, root_sum_pin]


lemma localEq (u : Piece n m') (eq : u.eval F.clipped = φ) (i j) :
    F.probe k n i ≫ X.run f i j =
      u.atRoot F.clipped i j ≫ F.probe o m' j := by
  rw [r.probe_left,← r.local_pin,← eq,← root_probe,
      ← Category.assoc (u.eval _), ← Category.assoc,Fan.project]

@[reassoc] lemma zone_right (i j) : X.run f i j ≫ X.zone o m' j = X.run f i j := by
  have := probe_epi F r.epic k n i
  rw [← cancel_epi (F.probe k n i), r.probe_left_assoc, r.probe_left,
      ← r.local_pin_assoc, ← r.local_pin, pin_zone]

@[reassoc] lemma active_right (post : φ ≫ F.clipped.residual m' = φ) (i j) :
    X.run f i j ≫ X.active o m' j = X.run f i j := by
  have := probe_epi F r.epic k n i
  rw [← cancel_epi (F.probe k n i), r.probe_left_assoc, r.probe_left,
      ← r.local_pin_assoc, ← r.local_pin, ← residual_pin', ← Category.assoc φ, post]

@[reassoc] lemma active_left (pre : F.clipped.residual n ≫ φ = φ) (i j) :
    X.active k n i ≫ X.run f i j = X.run f i j := by
  have eq : ∑ i, pin F k n i ≫ X.active k n i ≫ X.run f i j =
      ∑ i, pin F k n i ≫ X.run f i j := by
    simp_rw [← residual_pin'_assoc]
    rw [← Preadditive.comp_sum, ← r.read, ← Category.assoc, pre]
  have := sum_pin_ext F r.epic eq i
  rwa [l.zone_active_assoc, r.zone_left] at this

end Reads


/-! ## Projection onto lanes -/

variable {R : ℤ → C}

def ferry (L : Lines X R) (n : ℤ) : F.desk n ⟶ R n :=
  ∑ i, pin F 0 n i ≫ X.active 0 n i ≫ L.give n i

@[reassoc] lemma residual_ferry (L : Lines X R) (n : ℤ) :
    F.clipped.residual n ≫ ferry F L n = ferry F L n := by
  simp only [ferry,Preadditive.comp_sum,residual_pin'_assoc,l.active_idem_assoc]

lemma ferry_onto (he : F.Epic) (L : Lines X R) (n : ℤ)
    (x y : R n ⟶ A)
    (h : ferry F L n ≫ x = ferry F L n ≫ y) :
    L.active n ≫ x = L.active n ≫ y := by
  simp only [ferry,Preadditive.sum_comp,Category.assoc] at h
  simp only [Lines.active,Preadditive.sum_comp,Category.assoc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have eq := sum_pin_ext F he h i
  rw [l.zone_active_assoc,l.zone_active_assoc] at eq
  rw [eq]


variable {L : Lines X R} (fit : L.Fits)
include fit

lemma extract (x : ∀ i, A ⟶ X.cell 0 n i) (i : Center n) :
    (∑ j, x j ≫ L.give n j) ≫ L.take n i ≫ X.active 0 n i =
      x i ≫ X.active 0 n i := by
  rw [Preadditive.sum_comp,Finset.sum_eq_single i]
  · rw [Category.assoc,fit.diag]
  · intro j _ ne
    rw [Category.assoc,fit.off ne,comp_zero]
  · simp


@[reassoc] lemma ferry_take (i : Center n) :
    ferry F L n ≫ L.take n i ≫ X.active 0 n i =
      pin F 0 n i ≫ X.active 0 n i := by
  simpa only [Category.assoc,l.active_idem,ferry] using
    extract fit (fun i => pin F 0 n i ≫ X.active 0 n i) i

@[reassoc] lemma ferry_active (n : ℤ) :
    ferry F L n ≫ L.active n = ferry F L n := by
  simp only [Lines.active,Preadditive.comp_sum, ferry_take_assoc F fit]
  rfl

@[reassoc] lemma lane_take (i : Center n) {x : X.cell 0 n i ⟶ A}
    (h : X.active 0 n i ≫ x = x) :
    L.active n ≫ L.take n i ≫ x = L.take n i ≫ x := by
  simpa only [Category.assoc,h,Lines.active] using congrArg (· ≫ x)
    (extract fit (fun i => L.take n i ≫ X.active 0 n i) i)

namespace Reads

variable {F} {φ : F.desk n ⟶ F.desk m'}
section Left
variable {f : Grid P 0 n o m'}
variable (r : Reads F φ f) (pre : F.clipped.residual n ≫ φ = φ)
include r pre

@[reassoc] lemma lane_run (i j) :
    L.active n ≫ L.take n i ≫ X.run f i j =
      L.take n i ≫ X.run f i j :=
  lane_take fit i (r.active_left pre i j)

@[reassoc] lemma ferry_run (i j) :
    ferry F L n ≫ L.take n i ≫ X.run f i j =
      pin F 0 n i ≫ X.run f i j := by
  rw [← r.active_left pre i j,ferry_take_assoc F fit]

@[reassoc] lemma from_lane (j) :
    φ ≫ pin F o m' j =
      ferry F L n ≫ ∑ i, L.take n i ≫ X.run f i j := by
  simp_rw [r.read,Preadditive.comp_sum,r.ferry_run fit pre]

end Left

omit fit in
lemma to_lane {f : Grid P k n 0 m'} (r : Reads F φ f) (L : Lines X R)
    (post : φ ≫ F.clipped.residual m' = φ) :
    φ ≫ ferry F L m' =
      ∑ i, ∑ j, pin F k n i ≫ X.run f i j ≫ L.give m' j := by
  rw [Finset.sum_comm]
  simp only [ferry, Preadditive.comp_sum,r.read_assoc, Preadditive.sum_comp,
    Category.assoc, r.active_right_assoc post]

omit fit in
lemma to_lane_probe {f : Grid P k n 0 m'} (r : Reads F φ f) (L : Lines X R)
    (post : φ ≫ F.clipped.residual m' = φ) :
    φ ≫ ferry F L m' =
      ∑ i, F.probe k n i ≫ ∑ j, X.run f i j ≫ L.give m' j := by
  simp_rw [r.to_lane L post, Preadditive.comp_sum,r.probe_left_assoc]

lemma lane_square {f : Grid P 0 n 0 m'} (r : Reads F φ f)
    (pre : F.clipped.residual n ≫ φ = φ)
    (post : φ ≫ F.clipped.residual m' = φ) :
    ferry F L n ≫ (∑ i, ∑ j, L.take n i ≫ X.run f i j ≫ L.give m' j) =
      φ ≫ ferry F L m' := by
  simp only [Preadditive.comp_sum,r.ferry_run_assoc fit pre,
    r.to_lane L post]

end Reads
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl
