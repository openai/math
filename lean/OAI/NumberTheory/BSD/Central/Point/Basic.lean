module
public import OAI.NumberTheory.BSD.Central.Point.Core
public import OAI.NumberTheory.BSD.Cat.Link

/-!
# Basic operations for a specialization point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {A : AC} [A.Tensor]
variable (P : A.Point)
variable {B B' B'' : A.Bundle}

/-! ### Maps of bundles -/

@[simp] theorem map_id (B : A.Bundle) : P.map B.id = (P.obj B).id :=
  (P.rel_map _).unique (P.link B).rel_id

@[simp] theorem map_comp (g : B' ⟶ᵦ B'') (f : B ⟶ᵦ B') :
    P.map (g ∘ᵦ f) = P.map g ∘ₒ P.map f :=
  (P.rel_map _).unique ((P.rel_map g).comp (P.rel_map f))

@[simp] theorem map_zero :
    P.map (0 : B ⟶ᵦ B') = 0 :=
  (P.rel_map _).unique ((P.link B).rel_zero (P.link B'))

@[simp] theorem map_add (f g : B ⟶ᵦ B') :
    P.map (f + g) = P.map f + P.map g := by
  rw [← (P.rel_map f).eq, ← (P.rel_map g).eq, ← (P.rel_map (f + g)).eq]
  exact (P.link B).map_add ..

def mapAdd (B B' : A.Bundle) : (B ⟶ᵦ B') →+ (P.obj B ⟶ₒ P.obj B') where
  toFun := P.map
  map_zero' := P.map_zero
  map_add' := P.map_add

@[simp] theorem mapAdd_apply (f : B ⟶ᵦ B') : P.mapAdd B B' f = P.map f := rfl

@[simp] theorem map_neg (f : B ⟶ᵦ B') : P.map (-f) = -P.map f :=
  _root_.map_neg (P.mapAdd ..) f

@[simp] theorem map_sub (f g : B ⟶ᵦ B') : P.map (f - g) = P.map f - P.map g :=
  _root_.map_sub (P.mapAdd ..) f g

@[simp] theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → B ⟶ᵦ B') :
    P.map (∑ i ∈ s, f i) = ∑ i ∈ s, P.map (f i) :=
  _root_.map_sum (P.mapAdd ..) f s

def mapIso (e : B ≅ᵦ B') : P.obj B ≅ₒ P.obj B' where
  hom := P.map e.hom
  bijective := by
    rw [← (P.rel_map e.hom).eq]
    exact ((P.link B).mapIso (P.link B') e.obj).bijective

@[simp] theorem mapIso_hom (e : B ≅ᵦ B') : (P.mapIso e).hom = P.map e.hom := rfl

theorem rel_mapIso (e : B ≅ᵦ B') :
    (P.link B).relIso (P.link B') e.obj (P.mapIso e) :=
  P.rel_map e.hom

@[simp] theorem mapIso_refl (B : A.Bundle) : P.mapIso (.refl B) = .refl _ :=
  (P.rel_mapIso _).unique (P.link B).rel_refl

@[simp] theorem mapIso_symm (e : B ≅ᵦ B') : P.mapIso e.symm = (P.mapIso e).symm :=
  (P.rel_mapIso _).unique (P.rel_mapIso e).symm

@[simp] theorem mapIso_trans (e : B ≅ᵦ B') (f : B' ≅ᵦ B'') :
    P.mapIso (e.trans f) = (P.mapIso e).trans (P.mapIso f) :=
  (P.rel_mapIso _).unique ((P.rel_mapIso e).trans (P.rel_mapIso f))

def unitIso : P.obj A.unit ≅ₒ P.D.unit :=
  (P.link A.unit).change P.F.unitLink

theorem rel_unitIso :
    (P.link A.unit).relIso P.F.unitLink (.refl _) P.unitIso :=
  (P.link A.unit).rel_change P.F.unitLink

theorem rel_tensIso (B B' : A.Bundle) :
    (P.link (B ⊗ᵦ B')).relIso ((P.link B).tens (P.link B')) (.refl _) (P.tensIso B B') := by
  have h : (P.link (B ⊗ᵦ B')).relink (P.tensIso B B') =
      (P.link B).tens (P.link B') :=
    AddFun.Link.ext (P.tensIso_link ..)
  rw [← h]
  simpa using (P.link (B ⊗ᵦ B')).rel_change ((P.link (B ⊗ᵦ B')).relink (P.tensIso B B'))

/-! ### Specialization on cuts -/

variable (B)

@[simp] theorem spec_bot : P.spec B ⊥ = ⊥ :=
  (eq_of_len_eq bot_le (by simp only [Cut.len_bot, P.len_spec])).symm

@[simp] theorem spec_top : P.spec B ⊤ = ⊤ :=
  eq_of_len_eq le_top (by rw [P.len_spec, Obj.len_top, Obj.len_top, P.vol_obj]; rfl)

theorem spec_mono : Monotone (P.spec B) := by
  intro x y h
  simpa using P.respect B.id (X := x) (Y := y) (by simpa)

theorem sup_spec_le (x y : B.Cut) :
    P.spec B x ⊔ P.spec B y ≤ P.spec B (x ⊔ y) :=
  sup_le ((P.spec_mono B) le_sup_left) ((P.spec_mono B) le_sup_right)

theorem spec_inf_le (x y : B.Cut) :
    P.spec B (x ⊓ y) ≤ P.spec B x ⊓ P.spec B y :=
  le_inf ((P.spec_mono B) inf_le_left) ((P.spec_mono B) inf_le_right)

theorem gap_spec_le (x y : B.Cut) :
    gap (P.spec B x) (P.spec B y) ≤ gap x y := by
  rw [gap_eq, gap_eq, P.len_spec]
  exact sub_le_sub_left ((P.len_spec B _).symm.trans_le (len_mono (P.spec_inf_le B x y))) _

theorem dist_spec_le (x y : B.Cut) :
    dist (P.spec B x) (P.spec B y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq]
  exact add_le_add (P.gap_spec_le B x y) (P.gap_spec_le B y x)

theorem lipschitz_spec : LipschitzWith 1 (P.spec B) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_spec_le B x y

theorem continuous_spec : Continuous (P.spec B) :=
  (P.lipschitz_spec B).continuous

theorem rigid_iff_gap (x y : B.Cut) :
    P.Rigid B x y ↔ gap (P.spec B x) (P.spec B y) = gap x y := by
  rw [gap_eq_sup, gap_eq_sup, P.len_spec, sub_left_inj, ← P.len_spec B (x ⊔ y)]
  exact ⟨fun h => congrArg len h, eq_of_len_eq (P.sup_spec_le B x y)⟩

theorem rigid_iff_inf (x y : B.Cut) :
    P.Rigid B x y ↔ P.spec B x ⊓ P.spec B y = P.spec B (x ⊓ y) := by
  rw [P.rigid_iff_gap, gap_eq, gap_eq, P.len_spec, sub_right_inj,
    ← P.len_spec B (x ⊓ y)]
  exact ⟨fun h => (eq_of_len_eq (P.spec_inf_le B x y) h.symm).symm, congrArg len⟩

theorem isClosed_rigid :
    IsClosed {p : B.Cut × B.Cut | P.Rigid B p.1 p.2} := by
  unfold Rigid
  exact isClosed_eq
    (((P.continuous_spec B).comp continuous_fst).sup
     ((P.continuous_spec B).comp continuous_snd))
    ((P.continuous_spec B).comp (continuous_fst.sup continuous_snd))

theorem rigid_of_le {x y : B.Cut} (h : x ≤ y) : P.Rigid B x y := by
  rw [Rigid, sup_of_le_right ((P.spec_mono B) h), sup_of_le_right h]

variable {P B}

theorem Rigid.symm {x y : B.Cut} (h : P.Rigid B x y) : P.Rigid B y x := by
  rw [Rigid, sup_comm, sup_comm y]; exact h

theorem Rigid.gap {x y : B.Cut} (h : P.Rigid B x y) :
    gap (P.spec B x) (P.spec B y) = gap x y := (P.rigid_iff_gap ..).mp h

theorem Rigid.spec_inf {x y : B.Cut} (h : P.Rigid B x y) :
    P.spec B (x ⊓ y) = P.spec B x ⊓ P.spec B y :=
  ((P.rigid_iff_inf ..).mp h).symm

theorem Rigid.spec_sup {x y : B.Cut} (h : P.Rigid B x y) :
    P.spec B (x ⊔ y) = P.spec B x ⊔ P.spec B y := Eq.symm h

theorem Inherits.refl (P : A.Point) : P.Inherits P := fun _ _ _ => id

theorem Inherits.trans {Q R : A.Point} (h : P.Inherits Q) (h' : Q.Inherits R) :
    P.Inherits R := fun _ _ _ hx => h _ _ _ (h' _ _ _ hx)

theorem genPoint_inherits (P : A.Point) : A.genPoint.Inherits P := fun _ _ _ _ => rfl

/-! ### Map/comap bounds -/

variable (P)

theorem map_spec_le (f : B ⟶ᵦ B') (x : B.Cut) :
    (P.map f).map (P.spec B x) ≤ P.spec B' (f.fiber.map x) :=
  P.respect f le_rfl

theorem spec_comap_le (f : B ⟶ᵦ B') (y : B'.Cut) :
    P.spec B (f.fiber.comap y) ≤ (P.map f).comap (P.spec B' y) := by
  exact ((P.map f).gc _ _).mp (P.respect f ((f.fiber.gc _ _).mpr le_rfl))

theorem spec_ker_le (f : B ⟶ᵦ B') :
    P.spec B f.fiber.ker ≤ (P.map f).ker := by
  simpa using P.spec_comap_le f ⊥

theorem range_le_spec (f : B ⟶ᵦ B') :
    (P.map f).range ≤ P.spec B' f.fiber.range := by
  simpa using P.map_spec_le f ⊤

theorem gap_map_spec_le (f : B ⟶ᵦ B') (x : B.Cut) (y : B'.Cut) :
    gap ((P.map f).map (P.spec B x)) (P.spec B' y) ≤ gap (f.fiber.map x) y :=
  (gap_mono_left (P.map_spec_le f x) _).trans (P.gap_spec_le ..)

theorem fiber_injective {f : B ⟶ᵦ B'} (h : Injective (P.map f)) :
    Injective f.fiber := by
  have h' : P.spec B f.fiber.ker ≤ ⊥ :=
    (P.spec_ker_le f).trans (Hom.ker_eq_bot.mpr h).le
  apply Hom.ker_eq_bot.mp
  apply len_eq_zero.mp
  rw [← P.len_spec B, bot_unique h', Cut.len_bot]

theorem fiber_surjective {f : B ⟶ᵦ B'} (h : Surjective (P.map f)) :
    Surjective f.fiber := by
  have h' : ⊤ ≤ P.spec B' f.fiber.range :=
    (Hom.range_eq_top.mpr h).ge.trans (P.range_le_spec f)
  apply Hom.range_eq_top.mp
  apply eq_of_len_eq le_top
  rw [← P.len_spec B', top_unique h', Obj.len_top, Obj.len_top, P.vol_obj]
  rfl

theorem map_spec_of_injective {f : B ⟶ᵦ B'} (h : Injective (P.map f)) (x : B.Cut) :
    (P.map f).map (P.spec B x) = P.spec B' (f.fiber.map x) := by
  apply eq_of_len_eq (P.map_spec_le f x)
  rw [Hom.len_map_of_injective h, P.len_spec, P.len_spec,
    Hom.len_map_of_injective (P.fiber_injective h)]

theorem comap_spec_of_surjective {f : B ⟶ᵦ B'} (h : Surjective (P.map f))
    (y : B'.Cut) :
    (P.map f).comap (P.spec B' y) = P.spec B (f.fiber.comap y) := by
  symm
  apply eq_of_len_eq (P.spec_comap_le f y)
  have hg : gap ⊤ ((P.map f).comap (P.spec B' y)) =
      gap ⊤ (f.fiber.comap y) := by
    rw [← Hom.gap_map, ← Hom.gap_map f.fiber, Hom.map_top, Hom.map_top,
      Hom.range_eq_top.mpr h,
      Hom.range_eq_top.mpr (P.fiber_surjective h),
      gap_of_ge le_top, gap_of_ge le_top, P.len_spec, Obj.len_top, Obj.len_top, P.vol_obj]
    rfl
  rw [gap_of_ge le_top, gap_of_ge le_top, Obj.len_top, Obj.len_top, P.vol_obj] at hg
  rw [P.len_spec]
  exact (sub_right_inj.mp hg).symm

theorem mapIso_map_spec (e : B ≅ᵦ B') (x : B.Cut) :
    (P.mapIso e).hom.map (P.spec B x) =
      P.spec B' (e.fiber.hom.map x) :=
  P.map_spec_of_injective (f := e.hom) (P.mapIso e).injective x

end OAI.NumberTheory.BSD.AC.Point
