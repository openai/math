module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.Latch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RelayClip

/-!
# Functorial latch characterization

The latch on the top of a layer picks out, simultaneously,
an image (residual kernel) and a quotient (by insertions).
This gives a flexible naturality statement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet

open SharedCat CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C]
variable (R : Packet C) (s : Scale) {T : C} {n : ℤ} {I J : Relay.Face} {i j k : ℕ}

@[reassoc] lemma latch_rm (e : Adds j I (initial n)) (hj : (j : ℤ) < n-1) :
    R.latch s n ≫ R.rm e = 0 := by
  rw [← R.latch_pre, Category.assoc, pre, R.zip_rm_zero e (by omega), comp_zero]

/-- On a map killed by given removals, the zip acts by identity. -/
lemma comp_zip (v : T ⟶ R.X J) (uv : v ≫ R.unit J = v)
    (hk : Finset.range k ⊆ J)
    (h : ∀ {i I} (e : Adds i I J), i < k → v ≫ R.rm e = 0) :
    v ≫ R.split.zip k J = v := by
  induction k with
  | zero => rw [SplitCube.zip_zero]; exact uv
  | succ k ih =>
    specialize ih ((Finset.range_mono (Nat.le_succ _)).trans hk)
      (fun e hi => h e (Nat.lt_succ_of_lt hi))
    let e := Adds.of_mem (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    rw [SplitCube.zip_succ, ← Category.assoc, ih, R.button_eq e]
    rw [Preadditive.comp_sub, uv, ← Category.assoc, h _ (Nat.lt_succ_self k), zero_comp, sub_zero]

lemma comp_latch (v : T ⟶ R.lane n) (uv : v ≫ R.unit (initial n) = v)
    (h : ∀ {i I} (e : Adds i I (initial n)), (i : ℤ) < n-1 → v ≫ R.rm e = 0) :
    v ≫ R.latch s n = v := by
  have b : v ≫ R.pre n = v := R.comp_zip v uv (subtop n) fun e hi => h e (by omega)
  rw [← b, Category.assoc, R.pre_latch]

/-- Chamber commute with prefix residual projections. -/
@[reassoc] lemma root_zip (hi : i ∈ J) (k) :
    R.root J i ≫ R.split.zip k J = R.split.zip k J ≫ R.root J i := by
  induction k with
  | zero =>
    rw [SplitCube.zip_zero]
    exact (R.root_unit ..).trans (R.unit_root ..).symm
  | succ k ih =>
    rw [SplitCube.zip_succ, ← Category.assoc, ih, Category.assoc, Category.assoc]
    congr 1
    by_cases hk : k ∈ J
    · let e := Adds.of_mem hk
      rw [R.button_eq e, Preadditive.comp_sub, Preadditive.sub_comp,
        R.root_unit, R.unit_root, Category.assoc]
      rcases e.mem_iff.mp hi with rfl|hi'
      · rw [R.root_rm_zero_assoc, R.leaf_root_zero, zero_comp, comp_zero]
      · rw [R.root_rm_assoc _ hi', R.root_leaf _ hi']
    · rw [R.split.button_zero hk, comp_zero, zero_comp]

lemma deltaP_block (hn : 0 ≤ n) (i j : initial n) :
    (Recipe.deltaP s n).atRoot R i j =
      (Recipe.residual n).eval R ≫
        R.root (initial n) i ≫
          R.swap (Recipe.adds n hn) ≫
            R.latch s (n+1) ≫
              R.rm (Recipe.adds n hn) ≫ R.root (initial n) j := by
  rw [← Fan.project, Recipe.deltaP, Fan.eval_neg, Recipe.w, Fan.eval_comp, Recipe.wRaw,
    Fan.eval_neg, Preadditive.comp_neg, neg_neg, Fan.eval_comp, Recipe.swap, _root_.dite_eq_left hn,
    Fan.eval_swap, Recipe.projOld, Fan.eval_comp, Recipe.rm, _root_.dite_eq_left hn, Fan.eval_rm,
    Recipe.residual, R.eval_prefixProj]
  simp only [Category.assoc, R.root_zip_assoc i.property]
  rfl

/-- Morphism on the subdiagram with one vertex retained. -/
structure Tether (S : Packet C) (k : ℕ) where
  f {I : Relay.Face} : k ∈ I → (R.X I ⟶ S.X I)
  cut_f {I : Relay.Face} (hk : k ∈ I) {s : _} : IsSector I s → R.cut I s ≫ f hk = f hk ≫ S.cut I s
  ins_f {I J : Relay.Face} {j : ℕ} (hk : k ∈ I) (e : Adds j I J) :
    R.ins e ≫ f (e.subset hk) = f hk ≫ S.ins e
  rm_f {I J : Relay.Face} {j : ℕ} (hk : k ∈ I) (e : Adds j I J) :
    R.rm e ≫ f hk = f (e.subset hk) ≫ S.rm e

namespace Tether
attribute [reassoc] cut_f ins_f rm_f

variable {R} {S : Packet C} (u : R.Tether S k)

@[reassoc] lemma unit_f (hk : k ∈ I) :
    R.unit I ≫ u.f hk = u.f hk ≫ S.unit I := u.cut_f hk .univ

@[reassoc] lemma span_f (hk : k ∈ I) (H : ℝ) :
    R.spanProj H I ≫ u.f hk = u.f hk ≫ S.spanProj H I :=
  u.cut_f hk (sector_spanCut ..)

/-- Clipping both sides at a smaller horizon. -/
@[instance_reducible]
def clip (w : R.Window s.lo s.hi) (v : S.Window s.lo s.hi) :
    (R.clip s w).Tether (S.clip s v) k where
  f := u.f
  cut_f hk _ hs := by
    rw [clip_cut, clip_cut, Category.assoc, u.span_f, u.cut_f_assoc hk hs]
  ins_f hk e := by
    rw [clip_ins, clip_ins, Category.assoc, u.span_f, u.ins_f_assoc hk]
  rm_f hk e := by
    rw [clip_rm, clip_rm, Category.assoc, u.span_f, u.rm_f_assoc]

variable {s} {b : Scale}

/-- Naturality at the top layer ending in k, allowing different bounds. -/
@[reassoc] lemma latch_f (f : R.FitsRange s) (g : S.FitsRange b)
    (hk : k ∈ initial n) (eq : (k : ℤ) = n-1) :
    R.latch s n ≫ u.f hk = u.f hk ≫ S.latch b n := by
  have stays {I j} (e : Adds j I (initial n)) (hj : (j : ℤ) < n-1) :=
    (e.pred_mem_iff (x := k)).mpr ⟨by omega,hk⟩
  calc
    _ = (R.latch s n ≫ u.f hk) ≫ S.latch b n := by
      refine (S.comp_latch b _ ?_ ?_).symm
      · rw [Category.assoc, ← u.unit_f, R.latch_unit_assoc]
      · intro j I e hj
        rw [Category.assoc, ← u.rm_f (stays e hj), R.latch_rm_assoc _ _ hj, zero_comp]
    _ = _ := by
      rw [Category.assoc]
      refine R.latch_universal f _ ?_ ?_
      · rw [u.unit_f_assoc, S.unit_latch]
      · intro I j e hj
        rw [u.ins_f_assoc (stays e hj), S.ins_latch g _ hj, comp_zero]

end Tether

variable {R s} {b : Scale} {S : Packet C}

@[instance_reducible] def Map.tether (u : R.Map S) (k) : R.Tether S k where
  f _ := u.f _
  cut_f _ _ hs := u.cut_f hs
  ins_f _ := u.ins_f
  rm_f _ := u.rm_f

/-- With full map. -/
@[reassoc] lemma Map.latch_flex (u : R.Map S) (f : R.FitsRange s) (g : S.FitsRange b)
    (hn : 0 < n) :
    R.latch s n ≫ u.f _ = u.f _ ≫ S.latch b n :=
  (u.tether (n.toNat-1)).latch_f f g (mem_initial.mpr (by omega)) (by omega)

lemma latch_clip (f : R.FitsRange s) (w : R.Window b.lo b.hi) (hn : 0 < n) :
    R.latch s n ≫ R.spanProj b.horizon (initial n) = (R.clip b w).latch b n := by
  have h := (R.clipMap b w).latch_flex f (R.clip_fits b w) hn
  exact h.trans ((congrArg (· ≫ _) (R.clip_unit b w _).symm).trans
    ((R.clip b w).unit_latch n b))

/-- A postcomposition supported in a smaller horizon remains supported
after precomposing with the latch. -/
lemma span_latch (f : R.FitsRange s) (w : R.Window b.lo b.hi) (hn : 0 < n)
    {B : R.lane n ⟶ T} (hB : R.spanProj b.horizon (initial n) ≫ B = B) :
    R.spanProj b.horizon (initial n) ≫ R.latch s n ≫ B = R.latch s n ≫ B := by
  rw [← hB, ← Category.assoc (R.latch s n), latch_clip f w hn,
    ← clip_unit R b w, unit_latch_assoc]

lemma Tether.latch_clip (u : R.Tether S k) (g : S.FitsRange b)
    (w : R.Window s.lo s.hi) (v : S.Window s.lo s.hi)
    (hk : k ∈ initial n) (eq : (k : ℤ) = n-1)
    {B : S.lane n ⟶ T} (hB : S.spanProj s.horizon (initial n) ≫ B = B) :
    (R.clip s w).latch s n ≫ u.f hk ≫ B = u.f hk ≫ S.latch b n ≫ B := by
  rw [← Category.assoc]
  have h := (u.clip s w v).latch_f (R.clip_fits ..) (S.clip_fits ..) hk eq
  change _ ≫ u.f hk = u.f hk ≫ _ at h
  rw [h, Category.assoc, ← S.latch_clip g v (by omega),
    Category.assoc _ (S.spanProj ..), hB]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
