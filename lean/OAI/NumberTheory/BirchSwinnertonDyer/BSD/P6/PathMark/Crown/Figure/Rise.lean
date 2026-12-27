module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Triangular
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Algebra.Rat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Mix

@[expose] public noncomputable section

/-!
# Standard stabilizer and its Levi
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Crown.Figure

open Paint CategoryTheory

variable {F : Type} [Field F] {a b r : ℕ} {d : ℤ}

theorem dine_inj {C : Type 1} [Category.{0} C] (X : C) :
    Function.Injective (run (d := d) (dine X)) := by
  intro x y h
  let e := Stem.repIso X
  have back : Table.conj e ⋙ Table.conj e.symm = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact Iso.ext (show e.symm.inv ≫ (e.inv ≫ _ ≫ e.hom) ≫ e.symm.hom = _ by simp))
  apply_fun (bud X).seat at h
  rw [Stem.seat_dine, Stem.seat_dine] at h
  apply_fun (run (Table.conj e.symm)) at h
  dsimp [e] at h back
  simpa only [run_run, back, run_id] using h

theorem Frame.injective (x : Frame F r b) : Function.Injective x.i.hom := by
  obtain ⟨g, hg⟩ := x.split
  have : Function.LeftInverse g.hom x.i.hom :=
    fun v => congrArg (fun f => ModuleCat.Hom.hom f v) hg
  exact this.injective

theorem Frame.transitive (x y : Frame F r b) : Nonempty (x ≅ y) := by
  have : FiniteDimensional F (E F r) := inferInstanceAs (FiniteDimensional F (Fin r → F))
  let f := LinearEquiv.ofInjective x.i.hom x.injective
  let g := LinearEquiv.ofInjective y.i.hom y.injective
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  refine ⟨Frame.iso e.toModuleIso ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  specialize he (f v)
  rw [LinearEquiv.trans_apply, f.symm_apply_apply] at he
  exact he.symm

theorem dine_surj (x : Frame F r b) : Function.Surjective (run (d := d) (dine x)) := by
  intro y
  induction y using table_ind with
  | seat z v =>
    obtain ⟨e⟩ := z.transitive x
    rw [run_iso (dine_conjIso e), ← run_run]
    exact ⟨_, rfl⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ih jh =>
    obtain ⟨i, rfl⟩ := ih
    obtain ⟨j, rfl⟩ := jh
    exact ⟨i + j, map_add ..⟩

namespace Shuffle

variable (s : Shuffle a b r)

/-- Insert a frame-width block at the front (up to shuffle). -/
def enter : Frame F b 0 ⥤ Frame F r a :=
  Prod.sectR (Frame.full F a) _ ⋙ Frame.join s (.last a)

def flag : Frame F r a := s.enter.obj (Frame.nil F b)

def liftR : E F b ⟶ E F r := s.pair 0 (𝟙 _)

@[reassoc (attr := simp)] theorem flag_fst :
    (s.flag (F := F)).i ≫ s.fst = 𝟙 _ :=
  ((last a).block_fst s (𝟙 _) 0).trans (Category.comp_id _)

@[reassoc (attr := simp)] theorem flag_snd :
    (s.flag (F := F)).i ≫ s.snd = 0 :=
  ((last a).block_snd s (𝟙 _) 0).trans (Limits.comp_zero)

@[reassoc (attr := simp)] theorem liftR_fst : s.liftR (F := F) ≫ s.fst = 0 := s.pair_fst ..
@[reassoc (attr := simp)] theorem liftR_snd : s.liftR (F := F) ≫ s.snd = 𝟙 _ := s.pair_snd ..

theorem pairing : Pairing (s.flag (F := F)).i s.snd s.fst s.liftR :=
  ⟨s.flag_fst, s.liftR_snd, s.flag_snd, s.liftR_fst, s.out (by simp) (by simp)⟩

def lower (f : s.flag (F := F) ⟶ s.flag) : E F b ⟶ E F b :=
  s.liftR ≫ f.mat ≫ s.snd

@[reassoc] theorem lower_eq (f : s.flag (F := F) ⟶ s.flag) :
    f.mat ≫ s.snd = s.snd ≫ s.lower f := by
  refine s.pairing.coext ?_ ?_
  · rw [← Category.assoc, f.comm]; simp
  · rw [liftR_snd_assoc]; rfl

theorem lower_id : s.lower (𝟙 (s.flag (F := F))) = 𝟙 _ := by simp [lower]

theorem lower_comp (f g : s.flag (F := F) ⟶ s.flag) :
    s.lower (f ≫ g) = s.lower f ≫ s.lower g := by
  rw [lower, Frame.comp_mat, Category.assoc, s.lower_eq g]
  simp [lower]

def quotient : Table (s.flag (F := F)) ⥤ Frame F b 0 where
  obj _ := Frame.nil F b
  map f := ⟨s.lower (mat f).hom, Subsingleton.elim ..⟩
  map_id _ := Frame.Hom.ext s.lower_id
  map_comp _ _ := Frame.Hom.ext (s.lower_comp ..)

def sit : Table (Frame.nil F b) ⥤ Table (s.flag (F := F)) where
  obj _ := .seat
  map f := s.enter.mapIso (mat f)
  map_id _ := Iso.ext (s.enter.map_id _)
  map_comp _ _ := Iso.ext (s.enter.map_comp _ _)

theorem sit_quotient : s.sit ⋙ s.quotient = dine (Frame.nil F b) := by
  refine Frame.functor_ext (fun _ => rfl) (fun f => ?_)
  change s.liftR ≫ s.block s (𝟙 _) (mat f).hom.mat ≫ s.snd = (mat f).hom.mat
  simp

theorem enter_inj : Function.Injective (run (d := d) (s.enter (F := F))) := by
  intro x y h
  obtain ⟨x, rfl⟩ := dine_surj (Frame.nil F b) x
  obtain ⟨y, rfl⟩ := dine_surj (Frame.nil F b) y
  have e : dine (Frame.nil F b) ⋙ s.enter = s.sit ⋙ dine s.flag := rfl
  rw [run_run, run_run, e, ← run_run, ← run_run] at h
  rw [← s.sit_quotient, ← run_run, ← run_run, dine_inj _ h]

end Shuffle

end BSD.P6.PathMark.Crown.Figure

/-!
# Upper triangular patch inside the stabilizer
-/

namespace BSD.P6.PathMark.Crown.Figure

open Paint CategoryTheory Preadditive

namespace Shuffle

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive D]
  {X : C} {M : D} {G H : Table X ⥤ D}
  (w : Seam ((Functor.const _).obj M) G H) {n : ℕ} [NeZero n]

theorem go_i (t : Finset (Fin n)) (u v : Pile X n) :
    w.i ≫ w.block t u v = w.i := by
  apply w.pair.ext
  · rw [Category.assoc, Seam.block, Pairing.fill_r, comp_add, ← Category.assoc w.i w.p,
      w.pair.ip]
    simp
  · rw [Category.assoc, Seam.block, Pairing.fill_p, ← Category.assoc, w.pair.ip]
    simp

variable [Linear ℚ D]

def dilation (c : ℚ) := c⁻¹ • w.scale c

theorem dilation_i {c : ℚ} (hc : c ≠ 0) :
    w.i ≫ dilation w c = w.i := by
  apply w.pair.ext
  · simp [dilation, Seam.scale, Pairing.fill_r, smul_smul, hc]
  · simp [dilation, Seam.scale, Pairing.fill_p, w.pair.ip]

theorem dilation_unit (a b : ℚ) (h : b * a = 1) :
    dilation w a ≫ dilation w b = 𝟙 _ := by
  rw [dilation, dilation, Linear.smul_comp, Linear.comp_smul, w.scale_unit _ _ h, smul_smul,
    ← mul_inv_rev, h, inv_one, one_smul]

def dilationIso (c : ℚ) (hc : c ≠ 0) : G.obj (chair X) ≅ G.obj (chair X) :=
  ⟨dilation w c, dilation w c⁻¹, dilation_unit _ _ _ (inv_mul_cancel₀ hc),
    dilation_unit _ _ _ (mul_inv_cancel₀ hc)⟩

theorem dilation_actor (t : Finset (Fin n)) (g) :
    G.map g ≫ dilation w t.card = dilation w t.card ≫ w.actor t g := by
  rw [dilation, Linear.comp_smul, Linear.smul_comp, w.scale_actor]

end

variable {F : Type} [Field F] {a b r n : ℕ} [NeZero n] (s : Shuffle a b r)

def seam : Seam ((Functor.const _).obj (E F a)) (dine s.flag ⋙ Frame.space)
    (s.quotient ⋙ Frame.space) :=
  ⟨_, _, _, _, s.pairing, fun g => ((mat g).hom.comm).trans (Category.id_comp _).symm,
    fun _ => s.lower_eq _⟩

def patch : Patch (s.flag (F := F)) n (Frame F r a) where
  Y := s.flag
  go t u v := ⟨s.seam.block t u v, go_i s.seam ..⟩
  refl t u := Frame.Hom.ext (s.seam.patch.refl t u)
  comp t u v w := Frame.Hom.ext (s.seam.block_comp t u v w)
  stable t g u v := Frame.Hom.ext (s.seam.patch.stable t g u v)
  skip t i u v h := Frame.Hom.ext (s.seam.patch.skip t i u v h)

theorem split : s.patch.showAt (∅ : Finset (Fin n)) = s.quotient ⋙ s.enter (F := F) := by
  refine Frame.functor_ext (fun _ => rfl) (fun g => ?_)
  change s.seam.actor (∅ : Finset (Fin n)) g = s.block s (𝟙 _) _
  refine s.out ?_ ?_
  · have h := s.seam.actor_r (∅ : Finset (Fin n)) g
    rw [Finset.card_empty, zero_smul, Limits.comp_zero, add_zero] at h
    exact h.trans (s.block_fst ..).symm
  · exact (s.seam.actor_p _ g).trans (s.block_snd ..).symm

open scoped ModuleCat.Algebra

variable [CharZero F]

def same (t : Finset (Fin n)) (h : t ≠ ∅) :
    dine (s.flag (F := F)) ≅ s.patch.showAt t :=
  have hc : (t.card : ℚ) ≠ 0 := by simpa
  NatIso.ofComponents
    (fun _ => Frame.iso (dilationIso s.seam _ hc) (dilation_i s.seam hc))
    (fun g => Frame.Hom.ext (dilation_actor s.seam t g))

/-- The stabilizer is homologically its Levi. -/
theorem enter_bijective {d : ℤ} :
    Function.Bijective (run (d := d) (s.enter (F := F))) := by
  refine ⟨s.enter_inj, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := dine_surj s.flag y
  let k := d.toNat + 1
  have e : ∑ t : Finset (Fin k), sgn t.card •
      (run (s.patch.showAt t) x - run (dine s.flag) x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [s.patch.check (by unfold k; omega),
      Patch.bin_zero (fun _ => run (dine s.flag) x) (0 : Fin k) (by simp), sub_zero]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)] at e
  · refine ⟨run s.quotient x, ?_⟩
    rw [run_run]
    simpa [s.split, sub_eq_zero] using e
  · intro t _ h
    rw [run_iso (s.same t h), sub_self, smul_zero]

end Shuffle

end BSD.P6.PathMark.Crown.Figure

/-!
# Stabilization by a full frame vertex
-/

namespace BSD.P6.PathMark.Crown.Figure

open Paint CategoryTheory

variable {F : Type} [Field F] {a b m : ℕ} {d : ℤ}

def rise (h : a + b = m) : Raw F b 0 →ₗ[ℚ] Raw F m a :=
  blend h (.last a) (point (Frame.full F a))

theorem rise_eq (h : a + b = m) (x : Raw F b 0) :
    rise h x = mean (fun s : Shuffle a b m => push s.enter x) := by
  simp [rise, blend_eq, glue_eq, point_cross, push_push, Shuffle.enter]

def climb (_h : a + b = m) (x : Cy (Frame F b 0) d) : Cy (Frame F m a) d :=
  mean (fun s : Shuffle a b m => ⟨_, push_cy s.enter x.property⟩)

theorem climb_val (h : a + b = m) (x : Cy (Frame F b 0) d) :
    (climb h x).val = rise h x.val := by
  rw [rise_eq]
  exact map_mean (Cy _ d).subtype _

theorem mark_climb (s : Shuffle a b m) (x : Cy (Frame F b 0) d) :
    mark (climb s.size x) = run s.enter (mark x) := by
  have : Nonempty (Shuffle a b m) := ⟨s⟩
  rw [climb, map_mean]
  refine Eq.trans ?_ (mean_const (I := Shuffle a b m) _)
  refine congrArg mean (funext fun t => ?_)
  change run t.enter (mark x) = _
  have e : t.enter (F := F) ≅ s.enter :=
    CategoryTheory.Functor.isoWhiskerLeft _ (Frame.joinIso ..)
  rw [run_iso e]

theorem at_rise (h : a + b = m) {y : Raw F b 0} (hy : At d y) : At d (rise h y) := by
  rw [rise_eq]
  exact At.smul _ (At.sum (fun _ _ => hy.push _))

theorem bd_rise (h : a + b = m) (y : Raw F b 0) : bd (rise h y) = rise h (bd y) := by
  simp [rise_eq, map_mean, push_bd]

variable [CharZero F]

theorem rise_surj (h : a + b = m) {x : Raw F m a} (hx : At d x) (hx' : bd x = 0) :
    ∃ y z, At d y ∧ At (d + 1) z ∧ bd y = 0 ∧ bd z = x - rise h y := by
  obtain ⟨s⟩ := Shuffle.nonempty h
  let X : Cy (Frame F m a) d := ⟨x, hx, hx'⟩
  obtain ⟨w, hw⟩ := s.enter_bijective.2 (mark X)
  obtain ⟨y, rfl⟩ := rep w
  rw [← mark_climb] at hw
  obtain ⟨z, hz, v⟩ := (mark_eq ..).mp hw.symm
  rw [climb_val] at v
  exact ⟨y.val, z, at_cy y, hz, bd_cy y, v⟩

/-- Stabilization quasi-isomorphism, raw form. Since rise commutes
with normalization this also suffices after normalization. -/
theorem rise_cone (h : a + b = m) {x : Raw F m a} {y : Raw F b 0}
    (hx : At d x) (hy : At (d - 1) y) (hx' : bd x = rise h y) (hy' : bd y = 0) :
    ∃ w z, At d w ∧ At (d + 1) z ∧ bd w = y ∧ bd z = x - rise h w := by
  obtain ⟨s⟩ := Shuffle.nonempty h
  let Y : Cy (Frame F b 0) (d - 1) := ⟨y, hy, hy'⟩
  have : mark Y = 0 := by
    apply s.enter_bijective.1
    rw [← mark_climb, map_zero, mark_zero, climb_val]
    exact ⟨x, by simpa, hx'⟩
  rw [mark_zero, sub_add_cancel] at this
  obtain ⟨w, hw, (hw' : bd w = y)⟩ := this
  obtain ⟨v, z, hv, hz, hv', hz'⟩ := rise_surj h (hx.sub (at_rise h hw)) (by
    simp [hx', bd_rise, hw'])
  exact ⟨w + v, z, hw.add hv, hz, by simp [hw', hv'], by rw [map_add, ← sub_sub, hz']⟩

theorem full_fill {x : Raw F a a} (hx : At d x) (hx' : bd x = 0) (m : aug x = 0) :
    ∃ z, At (d + 1) z ∧ bd z = x := by
  obtain ⟨y, z, hy, hz, _, hz'⟩ := rise_surj (Nat.add_zero a) hx hx'
  have e : aug y = 0 := by
    have := congrArg aug hz'.symm
    simpa [m, rise, aug_blend] using this
  have ey : y = 0 := by
    have k : (Functor.const (Frame F 0 0)).obj (Frame.nil F 0) = 𝟭 _ :=
      Frame.functor_ext (fun _ => Subsingleton.elim ..) (fun _ => Subsingleton.elim ..)
    rw [← push_id y, ← k, hy.push_const, e, zero_smul]
  exact ⟨z, hz, by simpa [ey] using hz'⟩

end BSD.P6.PathMark.Crown.Figure

end OAI.NumberTheory.BirchSwinnertonDyer
