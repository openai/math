import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.FramedFamily.LocalDiffeomorphisms

/-!
Reordering frames determines the signs of product orientations under swaps and permutations.
-/

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Module

variable {m n : ℕ}

namespace RightFirst

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def index : Fin m ⊕ Fin n ≃ Fin (m+n) :=
  ((Equiv.sumComm ..).trans finSumFinEquiv).trans (finCongr (Nat.add_comm n m))

variable (b : Basis (Fin m) ℝ E) (c : Basis (Fin n) ℝ F)

def frame : Basis (Fin (m+n)) ℝ (E × F) :=
  (b.prod c).reindex index

lemma frame_left (i : Fin m) : frame b c (index (.inl i)) = (b i, 0) := by
  simp [frame]

lemma frame_right (j : Fin n) : frame b c (index (.inr j)) = (0, c j) := by
  simp [frame]

lemma frame_map {E' F' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E ≃ₗ[ℝ] E') (g : F ≃ₗ[ℝ] F') :
    (frame b c).map (f.prodCongr g) = frame (b.map f) (c.map g) := by
  apply DFunLike.ext
  rintro i
  obtain ⟨(i|i),rfl⟩ := index.surjective i <;>
    simp [frame_left, frame_right]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma frame_iff (b' : Basis (Fin m) ℝ E) (c' : Basis (Fin n) ℝ F) :
    (frame b' c').orientation = (frame b c).orientation ↔
    (b'.orientation = b.orientation ↔ c'.orientation = c.orientation) := by
  let f := b.equiv b' (Equiv.refl _)
  let g := c.equiv c' (Equiv.refl _)
  have bf : b.map f = b' := DFunLike.ext _ _ fun i => by simp [f]
  have cg : c.map g = c' := DFunLike.ext _ _ fun i => by simp [g]
  rw [← bf, ← cg, ← frame_map]
  simp only [Basis.orientation_comp_linearEquiv_eq_iff_det_pos]
  change 0 < (f.toLinearMap.prodMap g.toLinearMap).det ↔ _
  rw [LinearMap.det_prodMap]
  rcases lt_or_gt_of_ne (show f.toLinearMap.det ≠ 0 by simpa using (LinearEquiv.det f).ne_zero) with h|h <;>
    rcases lt_or_gt_of_ne (show g.toLinearMap.det ≠ 0 by simpa using (LinearEquiv.det g).ne_zero) with k|k <;>
    simp [mul_pos_iff, h, k, h.not_gt, k.not_gt]

def canonical (e : finrank ℝ E = m) : Basis (Fin m) ℝ E :=
  (finBasis ℝ E).reindex (finCongr e)

variable (e : finrank ℝ E = m) (f : finrank ℝ F = n)

open scoped Classical in
def mul (u : ModelOrientation E m) (v : ModelOrientation F n) : ModelOrientation (E × F) (m+n) :=
  if (u = (canonical e).orientation ↔ v = (canonical f).orientation)
  then (frame (canonical e) (canonical f)).orientation
  else -(frame (canonical e) (canonical f)).orientation

lemma mul_frame : mul e f b.orientation c.orientation = (frame b c).orientation := by
  unfold mul
  split_ifs with h
  · exact ((frame_iff ..).mpr h).symm
  exact (Basis.orientation_ne_iff_eq_neg .. |>.mp (mt (frame_iff ..).mp h)).symm

omit [FiniteDimensional ℝ E] in
lemma neg_basis (u : ModelOrientation E m) : -u = b.orientation ↔ u ≠ b.orientation :=
  (neg_eq_iff_eq_neg (a := u) (b := b.orientation)).trans (b.orientation_ne_iff_eq_neg u).symm

lemma neg_mul (u : ModelOrientation E m) (v : ModelOrientation F n) :
    mul e f (-u) v = -mul e f u v := by
  unfold mul
  split_ifs <;> rename_i h k
  all_goals try rfl
  all_goals try exact (neg_neg (frame (canonical e) (canonical f)).orientation).symm
  all_goals erw [neg_basis] at h; tauto

lemma mul_neg (u : ModelOrientation E m) (v : ModelOrientation F n) :
    mul e f u (-v) = -mul e f u v := by
  unfold mul
  split_ifs <;> rename_i h k
  all_goals try rfl
  all_goals try exact (neg_neg (frame (canonical e) (canonical f)).orientation).symm
  all_goals erw [neg_basis] at h; tauto

lemma cases (e : finrank ℝ E = m) {motive : ModelOrientation E m → Prop}
    (basis : ∀ b : Basis (Fin m) ℝ E, motive b.orientation)
    (neg : ∀ u, motive u → motive (-u)) (u : ModelOrientation E m) : motive u := by
  obtain h|h := (canonical e).orientation_eq_or_eq_neg u
  · exact h.symm ▸ basis _
  · exact h.symm ▸ neg _ (basis _)

variable {E' F' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma shift_basis (L : E ≃L[ℝ] E') :
    map L m b.orientation = (b.map L.toLinearEquiv).orientation :=
  (Basis.orientation_map ..).symm

lemma natural (e' : finrank ℝ E' = m) (f' : finrank ℝ F' = n)
    (L : E ≃L[ℝ] E') (J : F ≃L[ℝ] F')
    (u : ModelOrientation E m) (v : ModelOrientation F n) :
    map (L.prodCongr J) _ (mul e f u v) =
      mul e' f' (map L _ u) (map J _ v) := by
  induction u using cases e with
  | neg _ ih => rw [neg_mul, TangentOrientation.map_neg, TangentOrientation.map_neg, neg_mul, ih]
  | basis b =>
    induction v using cases f with
    | neg _ ih => rw [mul_neg, TangentOrientation.map_neg, TangentOrientation.map_neg, mul_neg, ih]
    | basis c =>
      rw [mul_frame, shift_basis, shift_basis, shift_basis, mul_frame,
          ← frame_map]
      rfl

lemma right_injective (v : ModelOrientation F n) : Injective (fun u => mul e f u v) := by
  intro u u' h
  by_contra hu
  have k := (Orientation.ne_iff_eq_neg u u' (by simp [e])).mp hu
  dsimp only at h; rw [k, neg_mul] at h
  exact Ray.ne_neg_self _ h.symm

lemma left_injective (u : ModelOrientation E m) : Injective (mul e f u) := by
  intro v v' h
  by_contra hv
  have k := (Orientation.ne_iff_eq_neg v v' (by simp [f])).mp hv
  rw [k, mul_neg] at h
  exact Ray.ne_neg_self _ h.symm

end

variable {A A' : OpenManifold m} {B B' : OpenManifold n}

lemma through_prod {x y : A.X × B.X}
    (h : y ∈ chartDomain (A.atlas.I.prod B.atlas.I) x) (h₁ : y.1 ∈ chartDomain A.atlas.I x.1)
    (h₂ : y.2 ∈ chartDomain B.atlas.I x.2) :
    toChart h = (toChart h₁).prodCongr (toChart h₂) := by
  apply DFunLike.ext
  intro v
  suffices (toChart h).toContinuousLinearMap =
      (toChart h₁).toContinuousLinearMap.prodMap (toChart h₂).toContinuousLinearMap from
    DFunLike.congr_fun this v
  rw [toChart_eq_mfderiv, toChart_eq_mfderiv, toChart_eq_mfderiv]
  rw [chartDomain, extChartAt_source] at h₁ h₂
  have step := mfderiv_prodMap (I := A.atlas.I) (I' := B.atlas.I) (p := y)
    ((mdifferentiable_chart x.1).mdifferentiableAt h₁)
    ((mdifferentiable_chart x.2).mdifferentiableAt h₂)
  rw [chartedSpaceSelf_prod] at step
  exact step

lemma carrier_prod {x : A.X × B.X} {f : A.X → A'.X} {g : B.X → B'.X}
    (hf : A.atlas.LocalDiffeoAt A'.atlas f x.1) (hg : B.atlas.LocalDiffeoAt B'.atlas g x.2) :
    AtlasOrientation.derivativeEquiv (hf.prod hg) = (AtlasOrientation.derivativeEquiv hf).prodCongr
      (AtlasOrientation.derivativeEquiv hg) := by
  apply DFunLike.ext; intro v
  exact DFunLike.congr_fun (mfderiv_prodMap (p := x)
    (hf.mdifferentiableAt (by decide)) (hg.mdifferentiableAt (by decide))) v

end RightFirst

variable {A A' : OpenManifold m} {B B' : OpenManifold n}

/-- Product orientation in tail-first convention. -/
def rightFirst (u : Orientation.Field A) (v : Orientation.Field B) :
    Orientation.Field (A.prod B) := by
  refine AtlasOrientation.ofLocal (A.prod B).atlas.dim
    (fun x => RightFirst.mul A.atlas.dim B.atlas.dim (u.field x.1) (v.field x.2)) ?_
  intro x
  refine ⟨x, mem_extChartAt_source x, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually (u.eventually_eq_in_chart x.1),
    continuous_snd.continuousAt.eventually (v.eventually_eq_in_chart x.2),
    continuous_fst.continuousAt (extChartAt_source_mem_nhds (I := A.atlas.I) _),
    continuous_snd.continuousAt (extChartAt_source_mem_nhds (I := B.atlas.I) _)]
    with y ku kv i j h
  rw [AtlasOrientation.map_toChart_self, RightFirst.through_prod h i j]
  exact (RightFirst.natural A.atlas.dim B.atlas.dim A.atlas.dim B.atlas.dim
    _ _ (u.field y.1) (v.field y.2)).trans (congrArg₂ (RightFirst.mul _ _) (ku i) (kv j))

lemma rightFirst_val (u : Orientation.Field A) (v : Orientation.Field B) (x : A.X × B.X) :
    (rightFirst u v).field x =
      RightFirst.mul A.atlas.dim B.atlas.dim (u.field x.1) (v.field x.2) := rfl

lemma rightFirst_neg_left (u : Orientation.Field A) (v : Orientation.Field B) :
    rightFirst u.neg v = (rightFirst u v).neg :=
  AtlasOrientation.ext (funext fun x => RightFirst.neg_mul A.atlas.dim B.atlas.dim (u.field x.1)
      (v.field x.2))

lemma rightFirst_neg_right (u : Orientation.Field A) (v : Orientation.Field B) :
    rightFirst u v.neg = (rightFirst u v).neg :=
  AtlasOrientation.ext (funext fun x => RightFirst.mul_neg A.atlas.dim B.atlas.dim (u.field x.1)
      (v.field x.2))

variable {u : Orientation.Field A} {v : Orientation.Field B} {u' : Orientation.Field A'}
  {v' : Orientation.Field B'}
  {f : A.X → A'.X} {g : B.X → B'.X}

lemma PreservesOrientationAt.prod {x : A.X} {y : B.X}
    (hf : PreservesOrientationAt u u' f x) (hg : PreservesOrientationAt v v' g y) :
    PreservesOrientationAt (rightFirst u v) (rightFirst u' v') (Prod.map f g) (x, y) := by
  refine ⟨hf.regular.prod hg.regular, ?_⟩
  rw [AtlasOrientation.PreservesAt, RightFirst.carrier_prod (x := (x, y)) hf.regular hg.regular]
  exact (RightFirst.natural A.atlas.dim B.atlas.dim A'.atlas.dim B'.atlas.dim
    _ _ (u.field x) (v.field y)).trans (congrArg₂ (RightFirst.mul _ _) hf.preserves hg.preserves)

lemma PreservesOrientation.prod (hf : PreservesOrientation u u' f)
    (hg : PreservesOrientation v v' g) :
    PreservesOrientation (rightFirst u v) (rightFirst u' v') (Prod.map f g) :=
  positive_of fun x => (hf.pointwise x.1).prod (hg.pointwise x.2)

lemma PreservesOrientationAt.of_prod_left {x : A.X} {y : B.X}
    (h : PreservesOrientationAt (rightFirst u v) (rightFirst u' v') (Prod.map f g) (x, y))
    (hg : PreservesOrientationAt v v' g y) (r : A.atlas.LocalDiffeoAt A'.atlas f x) :
      PreservesOrientationAt u u' f x := by
  refine ⟨r, ?_⟩
  have hz := h.preserves
  rw [AtlasOrientation.PreservesAt, RightFirst.carrier_prod (x := (x, y)) r hg.regular] at hz
  apply RightFirst.right_injective A'.atlas.dim B'.atlas.dim (v'.field (g y))
  exact (congrArg₂ (RightFirst.mul A'.atlas.dim B'.atlas.dim) rfl hg.preserves.symm).trans
    ((RightFirst.natural A.atlas.dim B.atlas.dim A'.atlas.dim B'.atlas.dim
      _ _ (u.field x) (v.field y)).symm.trans hz)

end

end OAI.Geometry.Manifold.Orientation

/-! Orientation bookkeeping for swaps and associators. -/

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Module

variable {m n k : ℕ}

def castOrientation {A : OpenManifold m} (h : m = n) (u : Orientation.Field A) :
    Orientation.Field (A.castDim h) := by
  subst n; exact u

lemma castOrientation_val {A : OpenManifold m} (h : m = n) (u : Orientation.Field A) (x) :
    (castOrientation h u).field x = Orientation.reindex ℝ _ (finCongr h) (u.field x) := by
  subst n
  rw [finCongr_refl, Orientation.reindex_refl]; rfl

namespace RightFirst

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (b : Basis (Fin m) ℝ E) (c : Basis (Fin n) ℝ F)
  (d : Basis (Fin k) ℝ G)

lemma rotate_val (N k : ℕ) (i : Fin N) :
    ((finRotate N ^ k) i).val = (i.val + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
    let : NeZero N := i.neZero
    rw [Fin.val_add, Fin.val_one', ih]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma index_left_val (i : Fin m) : (index (n := n) (.inl i)).val = n + i.val := by
  simp [index]; omega

lemma index_right_val (i : Fin n) : (index (m := m) (.inr i)).val = i.val := by
  simp [index]

lemma frame_swap (i : Fin (m+n)) :
    (frame c b).reindex (finCongr (Nat.add_comm n m)) (finRotate (m+n) ^ m <| i) =
      (frame b c).map (LinearEquiv.prodComm ℝ E F) i := by
  rw [Basis.reindex_apply, Basis.map_apply]
  obtain ⟨(i|i),rfl⟩ := index.surjective i
  · rw [frame_left]
    have k : (finCongr (Nat.add_comm n m)).symm
        ((finRotate (m+n) ^ m) (index (.inl i))) = index (.inr i) := by
      ext; rw [index_right_val]; change ((finRotate (m+n) ^ m) _).val = _
      rw [rotate_val, index_left_val, show n + i.val + m = i.val + (m+n) by omega,
          Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [k, frame_right]; rfl
  · rw [frame_right]
    have k : (finCongr (Nat.add_comm n m)).symm
        ((finRotate (m+n) ^ m) (index (.inr i))) = index (.inl i) := by
      ext; rw [index_left_val]; change ((finRotate (m+n) ^ m) _).val = _
      rw [rotate_val, index_right_val, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [k, frame_left]; rfl

lemma frame_swap_orientation [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    let a := ((frame c b).reindex (finCongr (Nat.add_comm n m))).orientation
    ((frame b c).map (LinearEquiv.prodComm ℝ E F)).orientation =
      if Even (m*n) then a else -a := by
  let T := (frame c b).reindex (finCongr (Nat.add_comm n m))
  let U := (frame b c).map (LinearEquiv.prodComm ℝ E F)
  change U.orientation = if _ then T.orientation else -T.orientation
  have e : T.det U = (-1 : ℝ)^((m+n-1)*m) := by
    rw [show (U : Fin (m+n) → _) = T ∘ (finRotate (m+n) ^ m) from
          funext fun i => (frame_swap b c i).symm,
        AlternatingMap.map_perm, Basis.det_self, map_pow,
        sign_finRotate, ← pow_mul, Units.smul_def]
    simp
  have parity : Even ((m+n-1)*m) ↔ Even (m*n) := by
    by_cases h : 1 ≤ m+n
    · rw [Nat.even_mul, Nat.even_mul, Nat.even_sub h, Nat.even_add]
      simp only [Nat.not_even_one]
      tauto
    · simp [show m = 0 by omega]
  split_ifs with h
  · rw [eq_comm, Basis.orientation_eq_iff_det_pos, e, (parity.mpr h).neg_one_pow]
    norm_num
  apply (T.orientation_ne_iff_eq_neg _).mp
  apply Ne.symm
  rw [Ne, Basis.orientation_eq_iff_det_pos, e,
      (Nat.not_even_iff_odd.mp (mt parity.mp h)).neg_one_pow]
  norm_num

lemma frame_assoc :
    (frame (frame b c) d).map (LinearEquiv.prodAssoc ℝ E F G) =
      (frame b (frame c d)).reindex (finCongr (Nat.add_assoc m n k).symm) := by
  apply DFunLike.ext; intro i
  rw [Basis.map_apply, Basis.reindex_apply]
  obtain ⟨(i|i),rfl⟩ := index.surjective i
  · obtain ⟨(i|i),rfl⟩ := index.surjective i
    · have e : (finCongr (Nat.add_assoc m n k).symm).symm
          (index (.inl (index (.inl i)))) = index (.inl i) := by
        apply Fin.ext
        rw [index_left_val]
        change (index (m := m+n) (n := k) _).val = _
        rw [index_left_val, index_left_val]; omega
      rw [frame_left, frame_left, e, frame_left]; rfl
    · have e : (finCongr (Nat.add_assoc m n k).symm).symm
          (index (.inl (index (.inr i)))) = index (.inr (index (.inl i))) := by
        apply Fin.ext
        rw [index_right_val, index_left_val]
        change (index (m := m+n) (n := k) _).val = _
        rw [index_left_val, index_right_val]
      rw [frame_left, frame_right, e, frame_right, frame_left]; rfl
  · have e : (finCongr (Nat.add_assoc m n k).symm).symm
        (index (.inr i)) = index (.inr (index (.inr i))) := by
      apply Fin.ext
      rw [index_right_val, index_right_val]
      change (index (m := m+n) (n := k) _).val = _
      rw [index_right_val]
    rw [frame_right, e, frame_right, frame_right]; rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  (e : finrank ℝ E = m) (f : finrank ℝ F = n) (g : finrank ℝ G = k)

lemma swap (u : ModelOrientation E m) (v : ModelOrientation F n) :
    map (ContinuousLinearEquiv.prodComm ℝ E F) _ (mul e f u v) =
      let z := _root_.Orientation.reindex ℝ _ (finCongr (Nat.add_comm n m)) (mul f e v u)
      if Even (m*n) then z else -z := by
  dsimp only
  induction u using cases e with
  | neg _ ih =>
    rw [neg_mul, TangentOrientation.map_neg, ih, mul_neg, Orientation.reindex_neg]
    split_ifs <;> rfl
  | basis b =>
    induction v using cases f with
    | neg _ ih =>
      rw [mul_neg, TangentOrientation.map_neg, ih, neg_mul, Orientation.reindex_neg]
      split_ifs <;> rfl
    | basis c =>
      rw [mul_frame, mul_frame, shift_basis, ← Basis.orientation_reindex]
      exact frame_swap_orientation b c

lemma assoc (ef : finrank ℝ (E × F) = m+n) (fg : finrank ℝ (F × G) = n+k)
    (u : ModelOrientation E m) (v : ModelOrientation F n) (w : ModelOrientation G k) :
    map (ContinuousLinearEquiv.prodAssoc ℝ E F G) _
      (mul ef g (mul e f u v) w) =
      _root_.Orientation.reindex ℝ _ (finCongr (Nat.add_assoc m n k).symm)
        (mul e fg u (mul f g v w)) := by
  induction u using cases e with
  | neg _ ih => rw [neg_mul, neg_mul, TangentOrientation.map_neg, ih, neg_mul, Orientation.reindex_neg]
  | basis b =>
    induction v using cases f with
    | neg _ ih => rw [mul_neg, neg_mul, TangentOrientation.map_neg, ih, neg_mul, mul_neg, Orientation.reindex_neg]
    | basis c =>
      induction w using cases g with
      | neg _ ih => rw [mul_neg, TangentOrientation.map_neg, ih, mul_neg, mul_neg, Orientation.reindex_neg]
      | basis d =>
        rw [mul_frame, mul_frame, shift_basis, mul_frame, mul_frame, ← Basis.orientation_reindex,
            ← frame_assoc]; rfl

end RightFirst

variable {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold k}

private lemma carrier_swap (x : A.X × B.X)
    (r : (A.prod B).atlas.LocalDiffeoAt (B.prod A).atlas Prod.swap x) :
    AtlasOrientation.derivativeEquiv r = ContinuousLinearEquiv.prodComm ℝ A.atlas.E B.atlas.E := by
  apply DFunLike.ext; intro v
  have e : mfderiv (A.atlas.I.prod B.atlas.I) (B.atlas.I.prod A.atlas.I)
      (fun y => (y.2, y.1)) x v = v.swap := by
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    rfl
  exact e

lemma positive_swap (u : Orientation.Field A) (v : Orientation.Field B) :
    PreservesOrientation (rightFirst u v)
      (let w := castOrientation (Nat.add_comm n m) (rightFirst v u)
       if Even (m*n) then w else w.neg)
      Prod.swap := by
  let L := A.atlas.prodComm B.atlas
  refine ⟨L.isLocalDiffeomorph, fun x => ?_⟩
  unfold AtlasOrientation.PreservesAt
  let w := castOrientation (Nat.add_comm n m) (rightFirst v u)
  suffices map (AtlasOrientation.derivativeEquiv (show (A.prod B).atlas.LocalDiffeoAt
          (B.prod A).atlas Prod.swap x from
      L.isLocalDiffeomorph x)) _ ((rightFirst u v).field x) =
      (if Even (m*n) then w else w.neg).field x.swap from this
  rw [carrier_swap, rightFirst_val]
  refine (RightFirst.swap A.atlas.dim B.atlas.dim (u.field x.1) (v.field x.2)).trans ?_
  have eq := castOrientation_val (Nat.add_comm n m) (rightFirst v u) x.swap
  dsimp only
  split_ifs
  · exact eq.symm
  exact congrArg Neg.neg eq.symm

private lemma tangentMap_assoc (x : (A.X × B.X) × C.X) :
    AtlasOrientation.derivativeEquiv ((A.atlas.prodAssoc B.atlas C.atlas).isLocalDiffeomorph x) =
      ContinuousLinearEquiv.prodAssoc ℝ A.atlas.E B.atlas.E C.atlas.E := by
  apply DFunLike.ext; intro v
  have hf : MDifferentiableAt ((A.atlas.I.prod B.atlas.I).prod C.atlas.I)
      (A.atlas.I.prod B.atlas.I) Prod.fst x := mdifferentiableAt_fst
  have hg := mdifferentiableAt_fst.comp x hf
  have hh := mdifferentiableAt_snd.comp x hf
  have e : mfderiv ((A.atlas.I.prod B.atlas.I).prod C.atlas.I)
      (A.atlas.I.prod (B.atlas.I.prod C.atlas.I))
      (fun y => ((Prod.fst ∘ Prod.fst) y, (Prod.snd ∘ Prod.fst) y, y.2)) x v =
      (v.1.1, v.1.2, v.2) := by
    rw [mfderiv_prodMk hg (hh.prodMk mdifferentiableAt_snd),
        mfderiv_prodMk hh mdifferentiableAt_snd,
        mfderiv_comp x mdifferentiableAt_fst hf,
        mfderiv_comp x mdifferentiableAt_snd hf,
        mfderiv_fst, mfderiv_fst, mfderiv_snd, mfderiv_snd]
    rfl
  exact e

lemma positive_assoc (u : Orientation.Field A) (v : Orientation.Field B) (w : Orientation.Field C) :
    PreservesOrientation (rightFirst (rightFirst u v) w)
      (castOrientation (Nat.add_assoc m n k).symm (rightFirst u (rightFirst v w)))
      (Equiv.prodAssoc A.X B.X C.X) := by
  let L := A.atlas.prodAssoc B.atlas C.atlas
  refine ⟨L.isLocalDiffeomorph, fun x => ?_⟩
  have e := RightFirst.assoc A.atlas.dim B.atlas.dim C.atlas.dim
    (A.prod B).atlas.dim (B.prod C).atlas.dim
    (u.field x.1.1) (v.field x.1.2) (w.field x.2)
  have e' :
      map (AtlasOrientation.derivativeEquiv ((A.atlas.prodAssoc B.atlas C.atlas).isLocalDiffeomorph
            x)) _
      ((rightFirst (rightFirst u v) w).field x) =
      (castOrientation (Nat.add_assoc m n k).symm (rightFirst u (rightFirst v w))).field
        (x.1.1, x.1.2, x.2) := by
    rw [tangentMap_assoc x, castOrientation_val]
    exact e
  exact e'

end

end OAI.Geometry.Manifold.Orientation

/-! Triangular orientation test, via invariance through shear. -/

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Module
open Skein.FramedFamily

variable {m n : ℕ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def shear (L : E →ₗ[ℝ] F) : (E × F) ≃L[ℝ] (E × F) :=
  ((LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ F) L).toContinuousLinearEquiv

lemma shift_shear (ef : finrank ℝ (E × F) = n) (L : E →ₗ[ℝ] F)
    (a : ModelOrientation (E × F) n) : map (shear L) n a = a := by
  let e := shear ((2 : ℝ)⁻¹ • L)
  have sq : shear L = e.trans e := by
    apply DFunLike.ext
    intro x
    change (x.1, x.2 + L x.1) = (x.1,
      x.2 + (2 : ℝ)⁻¹ • L x.1 + (2 : ℝ)⁻¹ • L x.1)
    rw [add_assoc, ← add_smul]
    norm_num
  rw [sq, ← map_trans]
  obtain h|h := Orientation.eq_or_eq_neg (map e n a) a (by simp [ef])
  · rw [h, h]
  rw [h, TangentOrientation.map_neg, h]
  exact neg_neg a

end

variable {A A' : OpenManifold m} {B B' : OpenManifold n}
variable {u : Orientation.Field A} {v : Orientation.Field B} {u' : Orientation.Field A'}
  {v' : Orientation.Field B'}
variable {x : A.X} {y : B.X} {F : A.X × B.X → B'.X}

/-- On faces finding derivative action of family needs only slice derivative. -/
lemma shift_over (sm : SmoothAt (A.prod B) B' F (x, y))
    (r : B.atlas.LocalDiffeoAt B'.atlas (fun z => F (x, z)) y)
    (c : ModelOrientation (ModelSpace (A.prod B)) (m+n)) :
    map (AtlasOrientation.derivativeEquiv (show (A.prod B).atlas.LocalDiffeoAt (A.prod B').atlas
          («over» F) (x, y)
            from sm.localDiffeoAt_over r)) _ c =
      map ((ContinuousLinearEquiv.refl ℝ (ModelSpace A)).prodCongr
          (AtlasOrientation.derivativeEquiv r)) _ c := by
  let K := derivAt (A.prod B) B' F (x, y)
  let L : ModelSpace A →ₗ[ℝ] ModelSpace B' := K.toLinearMap.comp (LinearMap.inl _ _ _)
  have s : (A.prod B).atlas.LocalDiffeoAt (A.prod B').atlas («over» F) (x, y) :=
    sm.localDiffeoAt_over r
  have eq : AtlasOrientation.derivativeEquiv s =
      ((ContinuousLinearEquiv.refl ℝ (ModelSpace A)).prodCongr (AtlasOrientation.derivativeEquiv r)).trans (shear L) := by
    apply DFunLike.ext
    rintro ⟨i, j⟩
    apply (sm.d_over i j).trans
    change (i, K (i, j)) =
      (i, derivAt B B' (fun z => F (x, z)) y j + K (i, 0))
    rw [sm.d_slice, show derivAt _ _ _ _ = K from rfl, ← map_add,
        show ((0, j) : ModelSpace (A.prod B)) + (i, 0) = (i, j) from Prod.ext (zero_add i) (add_zero j)]
  rw [eq, ← map_trans]
  exact shift_shear (A.prod B').atlas.dim L _

lemma positiveAt_over_iff (sm : SmoothAt (A.prod B) B' F (x, y)) :
    PreservesOrientationAt (rightFirst u v) (rightFirst u v') («over» F) (x, y) ↔
      PreservesOrientationAt v v' (fun z => F (x, z)) y := by
  have step (r : B.atlas.LocalDiffeoAt B'.atlas (fun z => F (x, z)) y)
      (s : (A.prod B).atlas.LocalDiffeoAt (A.prod B').atlas («over» F) (x, y)) :
      map (AtlasOrientation.derivativeEquiv s) _ ((rightFirst u v).field (x, y)) =
      RightFirst.mul A.atlas.dim B'.atlas.dim (u.field x)
        (map (AtlasOrientation.derivativeEquiv r) _ (v.field y)) := by
    exact (shift_over sm r _).trans
      ((RightFirst.natural A.atlas.dim B.atlas.dim A.atlas.dim B'.atlas.dim
        _ _ (u.field x) (v.field y)).trans
          (congrArg₂ _ (map_id _) rfl))
  constructor
  · intro h
    have r := localDiffeoAt_slice (B := B) (C := B') (A := A)
      (f := F) (p := x) (x := y) h.regular
    exact ⟨r, RightFirst.left_injective _ _ _ ((step r h.regular).symm.trans h.preserves)⟩
  intro h
  refine ⟨sm.localDiffeoAt_over h.regular, ?_⟩
  exact (step h.regular (sm.localDiffeoAt_over h.regular)).trans (congrArg _ h.preserves)

lemma positiveAt_skew_right {f : A.X → A'.X}
    (sm : SmoothAt (A.prod B) B' F (x, y))
    (hf : PreservesOrientationAt u u' f x) (hg : PreservesOrientationAt v v'
        (fun z => F (x, z)) y) :
    PreservesOrientationAt (rightFirst u v) (rightFirst u' v')
      (fun z => (f z.1, F z)) (x, y) :=
  PreservesOrientationAt.comp ((positiveAt_over_iff (u := u) sm).mpr hg)
    (hf.prod ((PreservesOrientation.identity v').pointwise (F (x, y))))

lemma PreservesOrientationAt.redim (h : m = n) {f : A.X → A'.X}
    (hf : PreservesOrientationAt u u' f x) :
    PreservesOrientationAt (castOrientation h u) (castOrientation h u') f x := by
  subst n; exact hf

lemma PreservesOrientationAt.swapped {k : A.X × B.X → A'.X × B'.X}
    (hp : PreservesOrientationAt (rightFirst v u) (rightFirst v' u')
      (Prod.swap ∘ k ∘ Prod.swap) (y, x)) :
    PreservesOrientationAt (rightFirst u v) (rightFirst u' v') k (x, y) := by
  have hk := hp.redim (Nat.add_comm n m)
  have hs := positive_swap u v
  have hs' := positive_swap u' v'
  apply (hs'.pointwise (k (x, y))).of_comp_left Prod.swap_injective
  dsimp only at hs ⊢
  split_ifs at hs ⊢
  · exact (hs.pointwise (x, y)).comp hk
  · exact (hs.pointwise (x, y)).comp hk.neg

lemma positiveAt_skew_left {G : A.X × B.X → A'.X} {g : B.X → B'.X}
    (sm : SmoothAt (A.prod B) A' G (x, y))
    (hf : PreservesOrientationAt u u' (fun z => G (z, y)) x)
    (hg : PreservesOrientationAt v v' g y) :
    PreservesOrientationAt (rightFirst u v) (rightFirst u' v')
      (fun z => (G z, g z.2)) (x, y) := by
  apply PreservesOrientationAt.swapped
  have sm' : SmoothAt (B.prod A) A' (G ∘ Prod.swap) (y, x) :=
    SmoothAt.comp (A := B.prod A) (B := A.prod B) (f := Prod.swap) (x := (y, x)) sm (smoothAt_snd.pair smoothAt_fst)
  exact positiveAt_skew_right sm' hg hf

end

end OAI.Geometry.Manifold.Orientation
