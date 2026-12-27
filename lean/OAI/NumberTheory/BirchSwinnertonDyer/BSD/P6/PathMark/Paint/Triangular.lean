module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Parcel

/-!
# Off-diagonal invariance of vertical homology

If the sequence of functors F → G → H splits pointwise, `triangular` shows
that G and the direct sum of F and H induce the same map on vertical homology.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

open Preadditive

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
variable [Preadditive D] {X : C} {n : ℕ}

/-- Relative displacement of homogeneous coordinates. -/
def gap (g h : Coin X) : Coin X := inv g ≫ h

@[simp] theorem gap_self (g : Coin X) : gap g g = 𝟙 _ := IsIso.inv_hom_id g
theorem gap_span (g h j : Coin X) : gap g h ≫ gap h j = gap g j := by simp [gap]
theorem gap_pre (g h j : Coin X) : gap (g ≫ h) (g ≫ j) = gap h j := by simp [gap]

/-- Pointwise split exact sequence of group representations. -/
structure Seam (F G H : Table X ⥤ D) where
  i : F.obj (chair X) ⟶ G.obj (chair X)
  p : G.obj (chair X) ⟶ H.obj (chair X)
  r : G.obj (chair X) ⟶ F.obj (chair X)
  s : H.obj (chair X) ⟶ G.obj (chair X)
  pair : Pairing i p r s
  first (g) : i ≫ G.map g = F.map g ≫ i
  last (g) : G.map g ≫ p = p ≫ H.map g

namespace Seam

variable {F G H : Table X ⥤ D} (w : Seam F G H)

def off (g : Coin X) := w.s ≫ G.map g ≫ w.r

@[simp] theorem off_id : w.off (𝟙 _) = 0 := by simp [off, w.pair.sr]


theorem front (g) : G.map g ≫ w.r = w.r ≫ F.map g + w.p ≫ w.off g := by
  apply w.pair.coext
  · rw [comp_add, ← Category.assoc, w.first, Category.assoc, w.pair.ir,
      ← Category.assoc, w.pair.ir, ← Category.assoc w.i, w.pair.ip]
    simp
  · rw [comp_add, ← Category.assoc w.s w.r, w.pair.sr,
      ← Category.assoc w.s w.p, w.pair.sp]
    simp [off]

theorem off_comp (g h) :
    w.off (g ≫ h) = w.off g ≫ F.map h + H.map g ≫ w.off h := by
  rw [off, G.map_comp, Category.assoc, front, comp_add, comp_add]
  congr 1
  · simp [off]
  · rw [← Category.assoc (G.map _), w.last, Category.assoc, ← Category.assoc, w.pair.sp,
      Category.id_comp]

variable [NeZero n]

/-- Off-diagonal from the displacement on coordinate j, transported
back to coordinate zero. -/
def stitch (u v : Pile X n) (j : Fin n) :=
  H.map (gap (u.atI 0) (u.atI j)) ≫
    w.off (gap (u.atI j) (v.atI j)) ≫
    F.map (gap (v.atI j) (v.atI 0))

theorem stitch_comp (u v z : Pile X n) (j : Fin n) :
    w.stitch u z j =
    w.stitch u v j ≫ F.map (gap (v.atI 0) (z.atI 0)) +
    H.map (gap (u.atI 0) (v.atI 0)) ≫ w.stitch v z j := by
  unfold stitch
  rw [← gap_span (u.atI j) (v.atI j) (z.atI j), off_comp, add_comp, comp_add]
  congr 1
  · simp only [Category.assoc, ← F.map_comp, gap_span]
  · simp only [← Category.assoc, ← H.map_comp, gap_span]

def block (t : Finset (Fin n)) (u v : Pile X n) :=
  w.pair.fill
    (w.r ≫ F.map (gap (u.atI 0) (v.atI 0)) + w.p ≫ ∑ j ∈ t, w.stitch u v j)
    (w.p ≫ H.map (gap (u.atI 0) (v.atI 0)))

theorem block_comp (t : Finset (Fin n)) (u v z) :
    w.block t u v ≫ w.block t v z = w.block t u z := by
  have e : ∑ j ∈ t, w.stitch u z j =
      (∑ j ∈ t, w.stitch u v j) ≫ F.map (gap (v.atI 0) (z.atI 0)) +
      H.map (gap (u.atI 0) (v.atI 0)) ≫ ∑ j ∈ t, w.stitch v z j := by
    rw [sum_comp, comp_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => w.stitch_comp ..
  unfold block
  apply w.pair.ext
  · rw [Category.assoc, Pairing.fill_r, Pairing.fill_r, comp_add, Pairing.fill_r_assoc,
      Pairing.fill_p_assoc, add_comp, e]
    simp only [Category.assoc, ← F.map_comp, gap_span, comp_add, add_assoc]
  · rw [Category.assoc, Pairing.fill_p, Pairing.fill_p, Pairing.fill_p_assoc,
      Category.assoc, ← H.map_comp, gap_span]

def patch : Patch X n D where
  Y := G.obj (chair X)
  go := w.block
  refl t u := by
    unfold block; apply w.pair.ext
    · simp [Pairing.fill_r, stitch]
    · simp [Pairing.fill_p]
  comp := w.block_comp
  stable t g u v := by
    have e (v : Pile X n) (i) : ((prepend g).obj v).atI i = g ≫ v.atI i := rfl
    simp only [block, stitch, e, gap_pre]
  skip t j u v h := by
    by_cases hj : j ∈ t
    · rw [Finset.insert_eq_of_mem hj]
    · have e : w.stitch u v j = 0 := by simp [stitch, h]
      rw [block, block, Finset.sum_insert hj, e, zero_add]

def actor (t : Finset (Fin n)) (g : Coin X) :
    G.obj (chair X) ⟶ G.obj (chair X) :=
  (w.patch.showAt t).map g

theorem actor_eq (t : Finset (Fin n)) (g : Coin X) :
    w.actor t g = w.pair.fill (w.r ≫ F.map g + w.p ≫ (t.card • w.off g))
      (w.p ≫ H.map g) := by
  change w.block t (uniform (𝟙 _)) (uniform g) = _
  simp [block, stitch, uniform, gap]

theorem actor_r (t : Finset (Fin n)) (g) :
    w.actor t g ≫ w.r = w.r ≫ F.map g + w.p ≫ (t.card • w.off g) := by
  rw [actor_eq, Pairing.fill_r]

theorem actor_p (t : Finset (Fin n)) (g) :
    w.actor t g ≫ w.p = w.p ≫ H.map g := by
  rw [actor_eq, Pairing.fill_p]

def diagonal [Ship D] : w.patch.showAt (∅ : Finset (Fin n)) ≅ mate F H :=
  let P := parcel D
  let Y := (F.obj (chair X), H.obj (chair X))
  let b := (P.pair Y).fill w.r w.p
  NatIso.ofComponents (fun _ => w.pair.bridge (P.pair Y)) (fun g => by
    let f : Y ⟶ Y := (F.prod' H).map g
    change w.actor (∅ : Finset (Fin n)) g ≫ b = b ≫ P.join.map f
    apply (P.pair Y).ext
    · unfold b
      rw [Category.assoc, Category.assoc, P.ret.naturality, Pairing.fill_r, Pairing.fill_r_assoc]
      have e := w.actor_r (∅ : Finset (Fin n)) g
      rw [Finset.card_empty, zero_smul, Limits.comp_zero, add_zero] at e
      exact e
    · unfold b
      rw [Category.assoc, Category.assoc, P.prj.naturality, Pairing.fill_p, Pairing.fill_p_assoc]
      exact w.actor_p _ g)

variable [Linear ℚ D]

def scale (a : ℚ) := w.pair.fill (a • w.r) w.p

theorem scale_unit (a b : ℚ) (h : b*a=1) :
    w.scale a ≫ w.scale b = 𝟙 _ := by
  unfold scale
  apply w.pair.ext
  · simp [Pairing.fill_r, smul_smul, h]
  · simp [Pairing.fill_p]

theorem scale_actor (t : Finset (Fin n)) (g) :
    G.map g ≫ w.scale t.card = w.scale t.card ≫ w.actor t g := by
  unfold scale
  apply w.pair.ext
  · rw [Category.assoc, Pairing.fill_r, Linear.comp_smul, front,
      Category.assoc, actor_r, comp_add, Pairing.fill_r_assoc, Pairing.fill_p_assoc,
      ← Nat.cast_smul_eq_nsmul ℚ, Linear.comp_smul, Linear.smul_comp, smul_add]
  · rw [Category.assoc, Pairing.fill_p, last, Category.assoc, actor_p, Pairing.fill_p_assoc]

def comparable (t : Finset (Fin n)) (h : t ≠ ∅) : G ≅ w.patch.showAt t :=
  have e : (t.card : ℚ) ≠ 0 := by simpa
  NatIso.ofComponents
    (fun _ => ⟨w.scale t.card, w.scale ((t.card : ℚ)⁻¹),
      w.scale_unit _ _ (inv_mul_cancel₀ e), w.scale_unit _ _ (mul_inv_cancel₀ e)⟩)
    (fun g => w.scale_actor t g)

include w in
theorem triangular [Ship D] {d : ℤ} (x : V (Table X) d) :
    run G x = run (mate F H) x := by
  let n := d.toNat+1
  let p : Patch X n D := w.patch
  have e : ∑ t : Finset (Fin n), sgn t.card • (run G x - run (p.showAt t) x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [p.check (by unfold n; omega), sub_zero]
    exact Patch.bin_zero (fun _ => run G x) (0 : Fin n) (by simp)
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)] at e
  · unfold p at e; simpa [run_iso w.diagonal, sub_eq_zero] using e
  · intro t _ h
    unfold p; rw [run_iso (w.comparable t h), sub_self, smul_zero]

end Seam

/-- Upper triangular functors act as their diagonal on vertical homology. -/
theorem triangular [Ship D] [Linear ℚ D] {F G H : C ⥤ D}
    (i : F ⟶ G) (p : G ⟶ H) (h : ∀ X, Bisect (i.app X) (p.app X)) {d : ℤ} :
    run (d := d) G = run (mate F H) := by
  apply LinearMap.ext; intro x
  induction x using table_ind with
  | seat X x =>
    rw [run_run,run_run]
    obtain ⟨r,s,t⟩ := h X
    let w : Seam (dine X ⋙ F) (dine X ⋙ G) (dine X ⋙ H) :=
      ⟨_,_,_,_,t, fun _ => (i.naturality _).symm, fun _ => p.naturality _⟩
    exact w.triangular x
  | _ => simp_all

end BSD.P6.PathMark.Paint

end
end OAI.NumberTheory.BirchSwinnertonDyer
