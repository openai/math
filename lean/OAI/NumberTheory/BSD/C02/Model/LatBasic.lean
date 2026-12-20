module
public import OAI.NumberTheory.BSD.C02.Model.Local

/-!
# Shifts and matrix action in the local model

Elementary lattice facts independent of the finite length theory.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tower

open Filter

variable {s : Scale} {K : NF} {v : K.Pl} (T : Tower v) (X : Coord s) (k : ℕ)

lemma anchor_max_zero (h : ℝ) : T.anchor X k (max h 0) = T.anchor X k h := by
  apply Lat.ext
  filter_upwards [T.eventually_anchor X k (max h 0), T.eventually_anchor X k h] with n a b c
  rw [a c, b c, rect_max_zero]

lemma shift_top (h : ℝ) : (⊤ : T.Lat X k).shift h = T.anchor X k h := by
  apply Lat.ext
  filter_upwards [(⊤ : T.Lat X k).eventually_shift h, Lat.eventually_top T X k,
    T.eventually_anchor X k h] with n a b e c
  rw [a c, b c, e c]
  rfl

namespace Lat

variable {T X k} (U V : T.Lat X k)

lemma eventually_pSub :
    ∀ᶠ n in divF, ∀ c, (T.P n).pSub (n.val * k) ≤ U.app n c := by
  obtain ⟨H, _, h⟩ := U.bd
  filter_upwards [h] with n e c using (T.P n).pSub_le_liftSub.trans (e c)

@[simp] lemma shift_zero : U.shift 0 = U := by
  apply ext
  filter_upwards [U.eventually_shift 0, U.eventually_pSub] with n a b c
  rw [a c, d_zero, RingPrism.liftSub_zero _ (b c)]

lemma shift_max_zero (h : ℝ) : U.shift (max h 0) = U.shift h := by
  apply ext
  filter_upwards [U.eventually_shift (max h 0), U.eventually_shift h] with n a b c
  rw [a c, b c, d_max_zero]

lemma shift_le (h : ℝ) : U.shift h ≤ U := by
  rw [le_def]
  filter_upwards [U.eventually_shift h, U.eventually_pSub] with n a b c
  rw [a c]
  exact (T.P n).liftSub_le (b c)

lemma shift_anti : Antitone U.shift := by
  intro h g e
  rw [le_def]
  filter_upwards [U.eventually_shift h, U.eventually_shift g, T.d_mono e] with n a b d c
  rw [a c, b c]
  exact (T.P n).liftSub_anti (d c)

lemma shift_mono {U V : T.Lat X k} (e : U ≤ V) (h : ℝ) : U.shift h ≤ V.shift h := by
  rw [le_def]
  filter_upwards [U.eventually_shift h, V.eventually_shift h, le_def.mp e] with n a b d c
  rw [a c, b c]
  exact (T.P n).liftSub_mono (d c)

lemma shift_le_anchor (h : ℝ) : U.shift h ≤ T.anchor X k h := by
  rw [← shift_top]
  exact shift_mono le_top h

lemma shift_shift {h g : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) :
    (U.shift h).shift g = U.shift (h + g) := by
  rw [add_comm]
  apply ext
  filter_upwards [(U.shift h).eventually_shift g, U.eventually_shift h,
    U.eventually_shift (g+h), T.d_add _ _ hg hh] with n a b e d c
  rw [a c, b c, e c, d c, RingPrism.liftSub_add]

lemma shift_sup (h : ℝ) :
    (U ⊔ V).shift h = U.shift h ⊔ V.shift h := by
  apply ext
  filter_upwards [(U ⊔ V).eventually_shift h, U.eventually_sup V, U.eventually_shift h,
    V.eventually_shift h, (U.shift h).eventually_sup (V.shift h)] with n a b c d e j
  rw [a j, b j, e j, c j, d j]
  unfold RingPrism.liftSub
  rw [Submodule.smul_sup']
  rw [sup_sup_sup_comm _ _ _ ((T.P n).pSub _), sup_idem]

variable {Y : Coord s} (f : Tbl X Y ℤ)

lemma comap_mono {U V : T.Lat X k} (e : U ≤ V) : U.comap f ≤ V.comap f := by
  rw [le_def]
  filter_upwards [U.eventually_comap f, V.eventually_comap f, le_def.mp e] with n a b d c
  rw [a c, b c]
  exact Submodule.comap_mono (d c)

lemma comap_inf :
    (U ⊓ V).comap f = U.comap f ⊓ V.comap f := by
  apply ext
  filter_upwards [(U ⊓ V).eventually_comap f, U.eventually_inf V, U.eventually_comap f,
    V.eventually_comap f, (U.comap f).eventually_inf (V.comap f)] with n a b c d e j
  rw [a j, b j, e j, c j, d j]
  rfl

end Lat

lemma shift_anchor {h g : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) :
    (T.anchor X k h).shift g = T.anchor X k (h + g) := by
  rw [← shift_top, Lat.shift_shift _ hh hg, shift_top]

variable {X} {Y Z : Coord s}

lemma comap_top (f : Tbl X Y ℤ) : (⊤ : T.Lat X k).comap f = ⊤ := by
  apply Lat.ext
  filter_upwards [(⊤ : T.Lat X k).eventually_comap f, Lat.eventually_top T X k,
    Lat.eventually_top T Y k] with n a b e c
  rw [a c, b c, e c]
  rfl

lemma comap_anchor (f : Tbl X Y ℤ) (h : ℝ) :
    T.anchor Y k h ≤ (T.anchor X k h).comap f := by
  rw [anchor_le_iff]
  filter_upwards [(T.anchor X k h).eventually_comap f, T.eventually_anchor X k h] with n a b c
  rw [a c, b c, ← Submodule.map_le_iff_le_comap]
  exact ((T.P n).map_liftSub_le _).trans ((T.P n).liftSub_mono le_top)

lemma act_ident (X : Coord s) (n : ℕ+) :
    T.act (Tbl.ident X ℤ) n = LinearMap.id := by
  classical
  rw [act, Tbl.over, Tbl.ident_apply, Matrix.map_one _ Int.cast_zero Int.cast_one,
    Matrix.mulVecLin_one]

lemma act_mul (f : Tbl X Y ℤ) (g : Tbl Y Z ℤ) (n : ℕ+) :
    T.act (f.mul g) n = (T.act f n).comp (T.act g n) := by
  have h : (f.mul g).over (T.R n) n = f.over (T.R n) n * g.over (T.R n) n :=
    Matrix.map_mul (f := Int.castRingHom _)
  rw [act, act, act, h, Matrix.mulVecLin_mul]

lemma act_scalar (a : ℕ+ → ℤ) (n : ℕ+) (x : X n → T.R n) :
    T.act (Tbl.scalar X a) n x = (a n : T.R n) • x := by
  classical
  have h : (Tbl.scalar X a).over (T.R n) n = Matrix.diagonal (fun _ => (a n : T.R n)) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  funext i
  rw [act, h, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  rfl

namespace Lat

variable {T k} (U : T.Lat X k)

lemma comap_ident : U.comap (Tbl.ident X ℤ) = U := by
  apply ext
  filter_upwards [U.eventually_comap (Tbl.ident X ℤ)] with n a c
  rw [a c, act_ident]
  rfl

lemma comap_mul (f : Tbl X Y ℤ) (g : Tbl Y Z ℤ) :
    U.comap (f.mul g) = (U.comap f).comap g := by
  apply ext
  filter_upwards [U.eventually_comap (f.mul g), U.eventually_comap f,
    (U.comap f).eventually_comap g] with n a b e c
  rw [a c, e c, b c, act_mul]
  rfl

lemma le_comap_scalar (a : ℕ+ → ℤ) : U ≤ U.comap (Tbl.scalar X a) := by
  rw [le_def]
  filter_upwards [U.eventually_comap (Tbl.scalar X a)] with n h c
  rw [h c]
  intro x hx
  rw [Submodule.mem_comap, act_scalar]
  exact Submodule.smul_mem _ _ hx

lemma anchor_le_comap {h : ℝ} (hu : T.anchor X k h ≤ U) (f : Tbl X Y ℤ) :
    T.anchor Y k h ≤ U.comap f :=
  (T.comap_anchor k f h).trans (comap_mono f hu)

end Lat

lemma act_zero (n : ℕ+) :
    T.act (0 : Tbl X Y ℤ) n = 0 := by
  have h : (0 : Tbl X Y ℤ).over (T.R n) n = 0 := by ext; simp
  simp [act, h]

lemma act_sub (f g : Tbl X Y ℤ) (n : ℕ+) :
    T.act (f - g) n = T.act f n - T.act g n := by
  have h : (f - g).over (T.R n) n = f.over (T.R n) n - g.over (T.R n) n := by
    ext
    simp
  rw [act, act, act, h]
  exact LinearMap.ext fun x => Matrix.sub_mulVec ..

namespace Lat

variable {T k} (U : T.Lat X k)

lemma comap_zero : U.comap (0 : Tbl X Y ℤ) = ⊤ := by
  apply ext
  filter_upwards [U.eventually_comap (0 : Tbl X Y ℤ), eventually_top T Y k] with n a b c
  rw [a c, b c, act_zero, Submodule.comap_zero]

lemma comap_sub (f g : Tbl X Y ℤ) :
    U.comap f ⊓ U.comap g ≤ U.comap (f-g) := by
  rw [le_def]
  filter_upwards [(U.comap f).eventually_inf (U.comap g), U.eventually_comap f,
    U.eventually_comap g, U.eventually_comap (f-g)] with n a b c d j
  rw [a j, b j, c j, d j, act_sub]
  intro x hx
  exact (U.app n j).sub_mem hx.1 hx.2

end Lat

end OAI.NumberTheory.BSD.C02.Tower
