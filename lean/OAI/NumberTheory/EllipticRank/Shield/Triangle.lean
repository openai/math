module

public import OAI.NumberTheory.EllipticRank.Shield.Stencil

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj} {f : X.End} {V : X.Sub}

lemma invariant_set (h : f.Bijective) (r : f.image V ≤ V) :
    f.image V = V :=
  Obj.Sub.eq_of_le_of_dim_ge r (h.1.dim_image _).ge

lemma mem_invariant (h : f.Bijective) (r : f.image V ≤ V) {x : X.El ⊤} :
    f x ∈ₕ V ↔ x ∈ₕ V := by
  simpa only [invariant_set h r] using (h.1.apply_mem_image (x := x) (U := V))

end

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev W := (t.w : ℤˢ) • (1 : zMat z.L)

lemma front_W : z.front t.W = z.natMat t.w := by
  unfold W
  standardize
  ext
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

variable [Pages z] {s : Slot} {m : Mode} (hs : z.Live s) (hm : z.Valid m)
include hs hm

lemma W_lane (A) :
    (t.lane s m t.W).comp (t.lane s m A) = (t.lane s m A).comp (t.lane s m t.W) := by
  rw [← t.lane_mul hs hm, ← t.lane_mul hs hm]
  congr 1
  unfold W
  standardize
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

lemma W_bij : (t.lane s m t.W).Bijective := by
  rw [lane,t.front_W]
  exact z.natY_bij_of_digit hs t.has hm t.positive (by trop [t.charge])

lemma FE :
    (t.lane s m t.F).comp (t.lane s m t.E) = t.lane s m t.W := by
  rw [← t.lane_mul hs hm, t.undo]

lemma F_bij : (t.lane s m t.F).Bijective :=
  Hom.Bijective.of_comp_outer (g := t.lane s m t.E)
    (by rw [t.FE hs hm]; exact t.W_bij hs hm)

lemma E_bij : (t.lane s m t.E).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.lane s m t.F)
    (by rw [t.FE hs hm]; exact t.W_bij hs hm)

lemma NB :
    (t.lane s m t.N).comp (t.lane s m t.B) = t.lane s m t.W := by
  rw [← t.lane_mul hs hm, t.inverse]

lemma N_bij : (t.lane s m t.N).Bijective :=
  Hom.Bijective.of_comp_outer (g := t.lane s m t.B)
    (by rw [t.NB hs hm]; exact t.W_bij hs hm)

lemma B_bij : (t.lane s m t.B).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.lane s m t.N)
    (by rw [t.NB hs hm]; exact t.W_bij hs hm)

lemma EU :
    (t.lane s m t.E).comp (t.lane s m t.U) = t.lane s m t.N := by
  rw [← t.lane_mul hs hm, t.factor]

lemma U_bij : (t.lane s m t.U).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.lane s m t.E)
    (by rw [t.EU hs hm]; exact t.N_bij hs hm)

lemma BN :
    (t.lane s m t.B).comp (t.lane s m t.N) = t.lane s m t.W := by
  ext x
  apply (t.N_bij hs hm).1
  rw [← Hom.comp_apply, ← Hom.comp_apply (t.lane s m t.N) (t.lane s m t.W),
    ← Hom.comp_assoc, t.NB hs hm, t.W_lane hs hm]

variable (a : Stencil)

lemma U_zero {i j : a.I} (h : hval j < hval i) :
    (t.P a s m i).comp ((t.lane s m t.U).comp (t.P a s m j)) = 0 := by
  unfold P proj
  rw [← t.lane_mul hs hm, ← t.lane_mul hs hm, ← t.lane_zero hs hm]
  congr 1
  have tri := t.upper
  have mono : ∀ u v, u ≤ v → a.bucket u ≤ a.bucket v := fun _ _ e => a.bucket_mono e
  standardize with h tri mono
  ext k l; simp; intro _ _; by_contra e
  have := mono _ _ (tri k l e); omega

lemma N_zero {i j : a.I} (h : hval i < hval j) :
    (t.P a s m i).comp ((t.lane s m t.N).comp (t.P a s m j)) = 0 := by
  unfold P proj
  rw [← t.lane_mul hs hm, ← t.lane_mul hs hm, ← t.lane_zero hs hm]
  congr 1
  have tri := t.lower
  have mono : ∀ u v, u ≤ v → a.bucket u ≤ a.bucket v := fun _ _ e => a.bucket_mono e
  standardize with h tri mono
  ext k l; simp; intro _ _; by_contra e
  have := mono _ _ (tri k l e); omega

variable [z.G.Small a.I]

lemma N_past (k : ℕˢ) :
    (t.lane s m t.N).image (past (t.P a s m) k) ≤ past (t.P a s m) k := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [mem_past (by legal) (by legal)] at hx ⊢
  intro i hi
  rw [← Hom.comp_apply, ← Obj.Sub.mem_bot]
  apply t.map_mem_of_P a hs hm
  intro j
  rw [Obj.Sub.mem_bot]
  rcases lt_or_ge (hval i) (hval j) with h | h
  · rw [← Hom.comp_apply, Hom.comp_assoc, t.N_zero hs hm a h]; simp
  · rw [hx j (h.trans_lt hi), Hom.apply_zero]

lemma W_past (k : ℕˢ) :
    (t.lane s m t.W).image (past (t.P a s m) k) ≤ past (t.P a s m) k := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [mem_past (by legal) (by legal)] at hx ⊢
  intro i hi
  rw [← Hom.comp_apply, ← t.W_lane hs hm, Hom.comp_apply, hx i hi, Hom.apply_zero]

lemma B_past (k : ℕˢ) (x : (t.Y s m).El ⊤) :
    (∀ i, hval i < k → t.P a s m i (t.lane s m t.B x) = 0) ↔
    ∀ i, hval i < k → t.P a s m i x = 0 := by
  rw [← mem_past (by legal) (by legal), ← mem_past (by legal) (by legal),
    ← mem_invariant (t.N_bij hs hm) (t.N_past hs hm a k),
    ← Hom.comp_apply, t.NB hs hm]
  exact mem_invariant (t.W_bij hs hm) (t.W_past hs hm a k)

lemma B_diag (i : a.I) {x : (t.Y s m).El ⊤}
    (h : ∀ j, hval j < hval i → t.P a s m j x = 0) :
    t.P a s m i (t.lane s m t.B x) = 0 ↔ t.P a s m i x = 0 := by
  have g := (t.B_past hs hm a (hval i) x).mpr h
  simpa only [show ∀ j : a.I, hval j < hval i + 1 ↔ hval j < hval i ∨ j = i by
      standardize; intro; omega,
    or_imp, forall_and, and_iff_right g, and_iff_right h, forall_eq] using t.B_past hs hm a (hval i+1) x
