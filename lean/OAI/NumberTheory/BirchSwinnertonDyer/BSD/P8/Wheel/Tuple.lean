module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Basic

/-!
# Point coordinates on splitting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

section

variable {R : Type} [CommRing R] [Algebra ℚ R] (ι : AlgebraicClosure ℚ →ₐ[ℚ] R)

private def eval (X Y : GS ℚ) : X.HomOver Y Ω →+ (X.pts R →+ Y.pts R) :=
  (X.onBaseAddHom Y (algebraMap ℚ R)).comp (X.mapOverAddHom Y ι)

private lemma eval_id (X : GS ℚ) (x : X.pts R) : eval ι X X (𝟙 _) x = x := by
  change ((𝟙 _ : X.HomOver X Ω).mapOver ι).onBase x = x
  rw [id_mapOver, id_onBase]

private lemma eval_comp {X Y Z : GS ℚ} (f : X.HomOver Y Ω) (g : Y.HomOver Z Ω) (x : X.pts R) :
    eval ι X Z (f ≫ g) x = eval ι Y Z g (eval ι X Y f x) := by
  change ((f ≫ g).mapOver ι).onBase x = _
  rw [comp_mapOver]
  rfl

private lemma eval_base {X Y : GS ℚ} (u : X ⟶ Y) :
    eval ι X Y (u.baseChange Ω) = u.onPts R := by
  change ((u.baseChange Ω).mapOver ι).onBase = _
  rw [baseChange_mapOver]
  rfl

/-- Evaluate a coordinate. -/
def coord (j : ZMod n) : W.X.pts R →+ E.pts R :=
  ((W.proj j).mapOver ι).onBase

/-- Insert in a slot. -/
def slot (i : ZMod n) : E.pts R →+ W.X.pts R :=
  ((W.incl i).mapOver ι).onBase

lemma coord_apply (j) : W.coord ι j = ((W.proj j).mapOver ι).onBase := rfl
lemma slot_apply (i) : W.slot ι i = ((W.incl i).mapOver ι).onBase := rfl

private lemma coord_eval (j) : W.coord ι j = eval ι _ _ (W.proj j) := rfl
private lemma slot_eval (i) : W.slot ι i = eval ι _ _ (W.incl i) := rfl

@[simp]
lemma coord_slot (i j) (y : E.pts R) : W.coord ι j (W.slot ι i y) = if i = j then y else 0 := by
  rw [coord_eval, slot_eval, ← eval_comp, incl_proj]
  split
  · exact eval_id ..
  · rw [map_zero]; rfl

lemma sum_slot_coord (x : W.X.pts R) : ∑ i, W.slot ι i (W.coord ι i x) = x := by
  simp_rw [slot_eval, coord_eval, ← eval_comp]
  rw [← AddMonoidHom.finsetSum_apply, ← map_sum, total, eval_id]

lemma coord_ext {x x' : W.X.pts R} (h : ∀ j, W.coord ι j x = W.coord ι j x') : x = x' := by
  simpa only [h, sum_slot_coord] using (W.sum_slot_coord ι x).symm

lemma exists_coord (f : ZMod n → E.pts R) : ∃ x, ∀ j, W.coord ι j x = f j :=
  ⟨∑ i, W.slot ι i (f i), fun j => by simp⟩

lemma coord_pow (j : ZMod n) (k : ℕ) (x : W.X.pts R) :
    W.coord ι j ((W.s ^ k).onPts R x) = W.coord ι (j - k) x := by
  rw [coord_eval, ← eval_base ι, ← eval_comp, pow_proj, coord_eval]

lemma pow_slot (i : ZMod n) (k : ℕ) (y : E.pts R) :
    (W.s ^ k).onPts R (W.slot ι i y) = W.slot ι (i + k) y := by
  rw [slot_eval, ← eval_base ι, ← eval_comp, incl_pow, slot_eval]

lemma coord_s (j : ZMod n) (x : W.X.pts R) :
    W.coord ι j (W.s.onPts R x) = W.coord ι (j - 1) x := by simpa using W.coord_pow ι j 1 x

lemma s_slot (i : ZMod n) (y : E.pts R) :
    W.s.onPts R (W.slot ι i y) = W.slot ι (i + 1) y := by simpa using W.pow_slot ι i 1 y

lemma aug_onPts (x : W.X.pts R) : W.aug.onPts R x = ∑ j, W.coord ι j x := by
  rw [← eval_base ι, aug_baseChange, map_sum, AddMonoidHom.finsetSum_apply]
  rfl

@[simp]
lemma aug_slot (i : ZMod n) (y : E.pts R) : W.aug.onPts R (W.slot ι i y) = y := by
  simp [W.aug_onPts ι]

@[simp]
lemma coord_diag (j : ZMod n) (y : E.pts R) : W.coord ι j (W.diag.onPts R y) = y := by
  rw [coord_eval, ← eval_base ι, ← eval_comp, diag_proj, eval_id]

@[simp]
lemma coord_one (j : ZMod 1) (x : E.pts R) : (one E).coord ι j x = x := eval_id ι E.toGS x

@[simp]
lemma slot_one (i : ZMod 1) (x : E.pts R) : (one E).slot ι i x = x := eval_id ι E.toGS x

end

namespace Step

variable {W} {V : Wheel E m} (L : Step W V)
  {R : Type} [CommRing R] [Algebra ℚ R] (ι : AlgebraicClosure ℚ →ₐ[ℚ] R)

lemma coord_tr (j : ZMod m) (x : W.X.pts R) :
    V.coord ι j (L.tr.onPts R x) = ∑ i ∈ L.fiber j, W.coord ι i x := by
  rw [coord_eval, ← eval_base ι, ← eval_comp, tr_proj, map_sum, AddMonoidHom.finsetSum_apply]
  rfl

lemma tr_slot (i : ZMod n) (y : E.pts R) :
    L.tr.onPts R (W.slot ι i y) = V.slot ι (L.red i) y := by
  rw [slot_eval, ← eval_base ι, ← eval_comp, incl_tr]
  rfl

lemma coord_Δ (i : ZMod n) (x : V.X.pts R) :
    W.coord ι i (L.Δ.onPts R x) = V.coord ι (L.red i) x := by
  rw [coord_eval, ← eval_base ι, ← eval_comp, Δ_proj]
  rfl

lemma Δ_slot (j : ZMod m) (y : E.pts R) :
    L.Δ.onPts R (V.slot ι j y) = ∑ i ∈ L.fiber j, W.slot ι i y := by
  rw [slot_eval, ← eval_base ι, ← eval_comp, incl_Δ, map_sum, AddMonoidHom.finsetSum_apply]
  rfl

end Step

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  (ι : AlgebraicClosure ℚ →ₐ[ℚ] R) (ι' : AlgebraicClosure ℚ →ₐ[ℚ] S)
  (f : R →ₐ[ℚ] S) (σ : GalAbs ℚ) (hs : f.comp ι = ι'.comp σ.toAlgHom)

include hs

lemma map_coord (j : ZMod n) (x : W.X.pts R) :
    E.mapPts f (W.coord ι j x) = W.coord ι' (j + W.χm σ) (W.X.mapPts f x) := by
  rw [coord_apply, ← mapOver_naturality, mapOver_mapOver, hs, ← mapOver_mapOver,
    coord_apply, ← proj_gal]

lemma map_slot (i : ZMod n) (y : E.pts R) :
    W.X.mapPts f (W.slot ι i y) = W.slot ι' (i + W.χm σ) (E.mapPts f y) := by
  rw [slot_apply, ← mapOver_naturality, mapOver_mapOver, hs, ← mapOver_mapOver,
    slot_apply, ← incl_gal]

end

lemma smul_coord (σ : GalAbs ℚ) (j : ZMod n) (x : W.X.pts Ω) :
    σ • W.coord (.id _ _) j x = W.coord (.id _ _) (j + W.χm σ) (σ • x) :=
  W.map_coord (.id _ _) (.id _ _) σ.toAlgHom σ rfl j x

lemma smul_slot (σ : GalAbs ℚ) (i : ZMod n) (y : E.pts Ω) :
    σ • W.slot (.id _ _) i y = W.slot (.id _ _) (i + W.χm σ) (σ • y) :=
  W.map_slot (.id _ _) (.id _ _) σ.toAlgHom σ rfl i y

namespace Step

variable {W} {V : Wheel E m} (L : Step W V)
  {R : Type} [CommRing R] [Algebra ℚ R] (ι : AlgebraicClosure ℚ →ₐ[ℚ] R)

include ι

lemma tr_surjective : Function.Surjective (L.tr.onPts R) := by
  intro y
  choose i hi using L.red_surjective
  refine ⟨∑ j, W.slot ι (i j) (V.coord ι j y), ?_⟩
  simp [map_sum, tr_slot, hi, sum_slot_coord]

lemma Δ_injective : Function.Injective (L.Δ.onPts R) := by
  intro y z h
  refine V.coord_ext ι fun j => ?_
  obtain ⟨i, rfl⟩ := L.red_surjective j
  rw [← coord_Δ, ← coord_Δ, h]

omit ι in
private lemma fiber_const {T : Sort*} (f : ZMod n → T) (hf : ∀ i, f (i + m) = f i)
    {i j : ZMod n} (h : L.red i = L.red j) : f i = f j := by
  have h' := (L.mem_fiber i (L.red j)).mpr h
  rw [fiber_red, Finset.mem_image] at h'
  obtain ⟨k, -, e⟩ := h'
  rw [← e]
  clear e
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, hf, ih]

lemma exists_Δ (x : W.X.pts R) (h : (W.s ^ m).onPts R x = x) :
    ∃ y, L.Δ.onPts R y = x := by
  have hf (i) : W.coord ι (i + m) x = W.coord ι i x := by
    have := W.coord_pow ι (i + m) m x
    rwa [h, add_sub_cancel_right] at this
  choose i hi using L.red_surjective
  obtain ⟨y, hy⟩ := V.exists_coord ι (fun j => W.coord ι (i j) x)
  refine ⟨y, W.coord_ext ι fun j => ?_⟩
  rw [coord_Δ, hy]
  exact L.fiber_const (fun i => W.coord ι i x) hf (hi _)

lemma exists_diff (x : W.X.pts R) (h : L.tr.onPts R x = 0) :
    ∃ z, (W.s ^ m).onPts R z - z = x := by
  let p := (W.s ^ m).onPts R - AddMonoidHom.id _
  let q := QuotientAddGroup.mk' p.range
  have hq (z) : q ((W.s ^ m).onPts R z) = q z := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z, rfl⟩
  choose i hi using L.red_surjective
  have hs (j : ZMod m) : ∑ k ∈ L.fiber j, q (W.slot ι k (W.coord ι k x)) = 0 := by
    have e (k) (hk : k ∈ L.fiber j) :
        q (W.slot ι k (W.coord ι k x)) = q (W.slot ι (i j) (W.coord ι k x)) :=
      L.fiber_const (fun l => q (W.slot ι l (W.coord ι k x)))
        (fun l => by rw [← pow_slot, hq]) (by rw [hi]; exact (L.mem_fiber _ _).mp hk)
    rw [Finset.sum_congr rfl e, ← map_sum, ← map_sum, ← coord_tr, h, map_zero, map_zero, map_zero]
  have : q x = 0 := by
    rw [← W.sum_slot_coord ι x, map_sum, ← Finset.sum_fiberwise _ L.red]
    exact Finset.sum_eq_zero fun j _ => hs j
  exact (QuotientAddGroup.eq_zero_iff (N := p.range) _).mp this

end Step

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
