module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board
import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp

/-! # Tilts: iterates, action on thickenings -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Tilt

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} {r s : ℕ}

def id (P : Panel k d) : P.Tilt 1 where
  hom := 𝟙 _
  pos := Nat.zero_lt_one
  raw_x := by simp
  raw_y := by simp
  raw_w := by simp
  raw_z := by simp
  line_H := by simp
  fix_point _ := rfl
  isFinite := inferInstance
  flat := inferInstance
  surjective := inferInstance
  radicial := inferInstance
  finrank x := by rw [Scheme.Hom.finrank_eq_one_of_isIso, one_pow]; rfl

lemma id_hom (P : Panel k d) : (id P).hom = 𝟙 _ := rfl
lemma id_over (P : Panel k d) : (id P).Over := Category.id_comp _

variable (T : P.Tilt r) (S : P.Tilt s)

/-- First T, then S. -/
def trans : P.Tilt (r*s) where
  hom := T.hom ≫ S.hom
  pos := Nat.mul_pos T.pos S.pos
  raw_x := by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, raw_x, map_pow, raw_x, pow_mul]
  raw_y := by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, raw_y, map_pow, raw_y, pow_mul]
  raw_w := by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, raw_w, map_pow, raw_w, pow_mul]
  raw_z := by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, raw_z, map_pow, raw_z, pow_mul]
  line_H := by rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, line_H, map_pow, line_H, pow_mul]
  fix_point _ := by rw [Scheme.Hom.comp_apply, fix_point, fix_point]
  isFinite := inferInstance
  flat := inferInstance
  surjective := inferInstance
  radicial := MorphismProperty.comp_mem _ _ _ T.radicial S.radicial
  finrank x := by
    rw [Scheme.Hom.finrank_comp _ _ _ (fun y _ => T.finrank y), S.finrank, mul_pow, mul_comm]

lemma trans_hom : (T.trans S).hom = T.hom ≫ S.hom := rfl

lemma Over.trans {T : P.Tilt r} {S : P.Tilt s} (t : T.Over) (s : S.Over) :
    (T.trans S).Over := by
  rw [Over, trans_hom, Category.assoc, s, t]

def pow : (n : ℕ) → P.Tilt (r ^ n)
  | 0 => id P
  | n+1 => (pow n).trans T

lemma pow_zero_hom : (T.pow 0).hom = 𝟙 _ := rfl

lemma pow_succ_hom (n : ℕ) : (T.pow (n+1)).hom = (T.pow n).hom ≫ T.hom := rfl

lemma pow_one_hom : (T.pow 1).hom = T.hom := by
  rw [pow_succ_hom, pow_zero_hom, Category.id_comp]

lemma Over.pow {T : P.Tilt r} (t : T.Over) (n : ℕ) :
    (T.pow n).Over := by
  induction n with
  | zero => exact id_over P
  | succ _ ih => exact ih.trans t

lemma pow_hom (n : ℕ) : (T.pow n).hom = End.of T.hom ^ n := by
  induction n with
  | zero => rw [pow_zero_hom, pow_zero]; rfl
  | succ n ih => rw [pow_succ_hom, ih, pow_succ']; rfl

lemma pow_add_hom (n m : ℕ) :
    (T.pow (n+m)).hom = (T.pow n).hom ≫ (T.pow m).hom := by
  rw [pow_hom, pow_hom, pow_hom, add_comm, pow_add]
  rfl

lemma pow_comm (n : ℕ) :
    (T.pow n).hom ≫ T.hom = T.hom ≫ (T.pow n).hom := by
  calc
    (T.pow n).hom ≫ T.hom = (T.pow (n+1)).hom := rfl
    _ = _ := by rw [add_comm, pow_add_hom, pow_one_hom]

variable {m n : ℕ}

lemma raw_axis (b : BFlag.Side) :
    T.hom.rawMap (P.F.axis b) = (P.F.axis b) ^ r := by
  cases b
  · exact T.raw_y
  · exact T.raw_w

lemma onD_line (h : m ≤ r*n) :
    (T.onD h).lineMap (P.HD n) = (P.HD m) ^ r := by
  rw [Panel.HD, BFlag.HD, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, T.onD_ι h,
    Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, T.line_H, map_pow]

lemma onD_raw (h : m ≤ r*n) {s : P.X.Raw} (e : T.hom.rawMap s = s ^ r) :
    (T.onD h).rawMap ((P.ι n).rawMap s) = ((P.ι m).rawMap s) ^ r := by
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, T.onD_ι h, Scheme.Hom.comp_rawMap,
    RingHom.comp_apply, e, map_pow]

lemma onD_pointD (h : m ≤ r*n) (hm : 0 < m) (hn : 0 < n) (b : BFlag.Mark d) :
    T.onD h (P.pointD hm b) = P.pointD hn b := by
  apply (P.ι n).injective
  rw [← Scheme.Hom.comp_apply, T.onD_ι, Scheme.Hom.comp_apply, P.ι_pointD,
    T.fix_point, P.ι_pointD]

lemma Over.onD {T : P.Tilt r} (t : T.Over) (h : m ≤ r*n) :
    T.onD h ≫ P.ι n ≫ P.π = P.ι m ≫ P.π := by
  rw [T.onD_ι_assoc, t]

lemma onD_eq_totalD (h : m ≤ r*n) :
    T.onD h = P.X.thickIncl P.F.x h ≫ T.totalD n := by
  rw [← cancel_mono (P.ι n), onD_ι, Category.assoc, totalD, onD_ι, ← Category.assoc,
    Scheme.cutIncl_ι]


lemma totalD_cart (n : ℕ) :
    IsPullback (P.ι (r*n)) (T.totalD n) T.hom (P.ι n) := by
  have src : (P.ι (r*n)).IsHypersurface (T.hom.rawMap (P.F.x ^ n)) := by
    rw [map_pow, T.raw_x, ← pow_mul]
    exact P.F.reg_x.thick _
  obtain ⟨f, hf⟩ := (P.F.reg_x.thick n).exists_pullback src
  have : T.totalD n = f :=
    (cancel_mono (P.ι n)).mp ((T.onD_ι _).trans hf.w.symm)
  exact this ▸ hf.flip

lemma totalD_finite (n : ℕ) : IsFinite (T.totalD n) :=
  MorphismProperty.of_isPullback (T.totalD_cart n) T.isFinite

lemma totalD_flat (n : ℕ) : Flat (T.totalD n) :=
  MorphismProperty.of_isPullback (T.totalD_cart n) T.flat

lemma totalD_surjective (n : ℕ) : Surjective (T.totalD n) :=
  MorphismProperty.of_isPullback (T.totalD_cart n) T.surjective

lemma totalD_radicial (n : ℕ) : UniversallyInjective (T.totalD n) :=
  MorphismProperty.of_isPullback (T.totalD_cart n) T.radicial

lemma totalD_finrank (n : ℕ) (x) : (T.totalD n).finrank x = r ^ 2 := by
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (T.totalD_cart n), T.finrank]

instance onD_finite (h : m ≤ r*n) : IsFinite (T.onD h) := by
  rw [onD_eq_totalD]
  have := T.totalD_finite n
  infer_instance

instance onD_radicial (h : m ≤ r*n) : UniversallyInjective (T.onD h) := by
  rw [onD_eq_totalD]
  exact MorphismProperty.comp_mem _ _ _ (by infer_instance) (T.totalD_radicial n)

lemma onD_surjective (h : m ≤ r*n) (hm : 0 < m) : Surjective (T.onD h) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x, e⟩ := T.hom.surjective (P.ι n y)
  have hx : ¬ IsUnit (P.F.x x) := by
    intro hx
    have hu : IsUnit (T.hom.rawMap P.F.x x) := by rw [T.raw_x]; exact hx.pow _
    have : IsUnit (P.F.x (T.hom x)) := (isUnit_map_iff (T.hom.mapOs x) _).mp hu
    rw [e] at this
    exact P.F.nonunit_D y this
  obtain ⟨z, rfl⟩ := ((P.F.reg_x.thick m).mem_range_iff x).mpr
    (by rwa [Pi.pow_apply, isUnit_pow_iff hm.ne'])
  refine ⟨z, (P.ι n).injective ?_⟩
  rwa [← Scheme.Hom.comp_apply, T.onD_ι, Scheme.Hom.comp_apply]

lemma thickIncl_surjective (P : Panel k d) (h : m ≤ n) (hm : 0 < m) :
    Surjective (P.X.thickIncl P.F.x h) :=
  (id P).onD_surjective (by rwa [one_mul]) hm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Tilt
