module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Log

/-!
# Pullbacks and specialization along radial lifts

Consider pullbacks of the model. For one admitting a radial lift
as specified by `Bridge`, we can compare specialization via the
logarithmic total space to specialization on the given pullback.
This file treats the homotopy underlying this comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic
open scoped unitInterval

variable {L : Latch} {Y : QP L.R} {A : QP L.K} {m : Model L Y A}
  {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- A pullback of the model over the complex plane. -/
structure Cart (m : Model L Y A)
    (z : E → ℂ) (F : Type) [TopologicalSpace F] where
  map : F → m.total
  proj : F → E
  sq : TopPB map proj m.p z

namespace Cart

variable {z : E → ℂ} (C : Cart m z F)

section Root

variable {r : L.R →+* ℂ} (hr : r.comp L.minus.C = L.σ)
    (e : E) (h : z e = r L.minus.z)

/-- Inclusion of the punctured fiber, lifted to a point of the pullback base. -/
def punct (h : z e = r L.minus.z) (y : Y.space.pt r) : F :=
  C.sq.lift (m.into hr y) e ((m.p_into _ _).trans h.symm)

lemma continuous_punct : Continuous (C.punct hr e h) :=
  C.sq.continuous_lift (m.isEmbedding_into hr).continuous continuous_const _

lemma map_punct (y) : C.map (C.punct hr e h y) = m.into hr y := C.sq.lift_fst ..

lemma proj_punct (y) : C.proj (C.punct hr e h y) = e := C.sq.lift_snd ..

end Root

section Center

variable (c : E) (hc : z c = 0)

/-- Inclusion at a center point. -/
def center (hc : z c = 0) (a : A.space.pt L.σ) : F :=
  C.sq.lift (m.T.center a) c ((m.T.over_center _).trans hc.symm)

lemma continuous_center : Continuous (C.center c hc) :=
  C.sq.continuous_lift m.T.continuous_center continuous_const _

lemma map_center (a) : C.map (C.center c hc a) = m.T.center a := C.sq.lift_fst ..

lemma proj_center (a) : C.proj (C.center c hc a) = c := C.sq.lift_snd ..

end Center

variable {E' F' : Type} [TopologicalSpace E'] [TopologicalSpace F']
  {z' : E' → ℂ} (C' : Cart m z' F')
  (u : E → E') (hz : ∀ e, z' (u e) = z e)

/-- Map lifting a function on bases. -/
def changeBase (hz : ∀ e, z' (u e) = z e) (x : F) : F' :=
  C'.sq.lift (C.map x) (u (C.proj x)) ((C.sq.w _).trans (hz _).symm)

lemma map_changeBase (x) :
    C'.map (C.changeBase C' u hz x) = C.map x := C'.sq.lift_fst ..

lemma proj_changeBase (x) :
    C'.proj (C.changeBase C' u hz x) = u (C.proj x) := C'.sq.lift_snd ..

lemma changeBase_sq (hu : Continuous u) :
    TopPB (C.changeBase C' u hz) C.proj C'.proj u := by
  refine TopPB.of_right ?_ C'.sq hu (C.proj_changeBase C' u hz)
  rw [show C'.map ∘ C.changeBase C' u hz = C.map from funext (C.map_changeBase C' u hz),
      show z' ∘ u = z from funext hz]
  exact C.sq

lemma changeBase_punct {r : L.R →+* ℂ} (hr : r.comp L.minus.C = L.σ)
    {e e' h h'} (he : u e = e') (y : Y.space.pt r) :
    C.changeBase C' u hz (C.punct hr e h y) = C'.punct hr e' h' y :=
  C'.sq.ext (by rw [map_changeBase, map_punct, map_punct])
    (by rw [proj_changeBase, proj_punct, proj_punct, he])

/-- Standard pullback. -/
def obj (m : Model L Y A) {z : E → ℂ} (h : Continuous z) :
    Cart m z (TopPB.Obj m.p z) :=
  ⟨_, _, TopPB.obj (Plane.continuous_proj _ _) h⟩

/-- Pullback to log base. -/
def log (m : Model L Y A) (t : Tip L.U) :
    Cart m (fun b ↦ (Log.proj t b : ℂ)) (Log.total t Y) :=
  ⟨_, _, m.logSq t⟩

lemma log_punct (m : Model L Y A) (t : Tip L.U)
    (b : Log.Base t) (y : Y.space.pt (Log.param t b)) (hr h) :
    (log m t).punct hr b h y = ⟨b, y⟩ :=
  (log m t).sq.ext ((log m t).map_punct ..) ((log m t).proj_punct ..)

end Cart

/-- Data bridging a center point with the log base. The homotopy
goes from the constant center point to a map lifting the log base map,
ending at `d` over the tip. The parameter norm is bounded by its
final value (as for radial paths). -/
structure Bridge (t : Tip L.U) (z : E → ℂ) (c d : E) where
  center : z c = 0
  rad : I × Log.Base t → E
  continuous_rad : Continuous rad
  start (b) : rad (0, b) = c
  finish (b) : z (rad (1, b)) = Log.proj t b
  norm_le (s b) : ‖z (rad (s, b))‖ ≤ ‖(Log.proj t b : ℂ)‖
  target : rad (1, Log.base t) = d

namespace Bridge

variable {t : Tip L.U} {z : E → ℂ} {c d : E}
    (B : Bridge t z c d) (C : Cart m z F)

include B
lemma tip : z d = t.base := by rw [← B.target, B.finish]; rfl

/-- Lift from log-total. -/
def carry : Log.total t Y → F :=
  (Cart.log m t).changeBase C _ B.finish

lemma continuous_carry : Continuous (B.carry C) :=
  ((Cart.log m t).changeBase_sq C _ B.finish
    (B.continuous_rad.comp (continuous_const.prodMk continuous_id))).continuous_fst

lemma carry_tip (y : Y.space.pt (L.minus.atPoint t.base)) (hr h) :
    B.carry C ⟨Log.base t, y⟩ = C.punct hr d h y := by
  let h0 := (Log.var t (Log.base t)).symm
  exact (congrArg (B.carry C) (Cart.log_punct m t (Log.base t) y hr h0).symm).trans
    ((Cart.log m t).changeBase_punct C _ B.finish hr B.target y)

lemma carry_pick :
    ContinuousMap.Homotopic
      ⟨C.center c B.center, C.continuous_center c B.center⟩
      ⟨B.carry C ∘ m.pick t, (B.continuous_carry C).comp (m.continuous_pick t)⟩ := by
  let e (w : I × A.space.pt L.σ) := B.rad (w.1, m.pickBase t w.2)
  let r (w : I × A.space.pt L.σ) : {v : A.space.pt L.σ × ℂ // ‖v.2‖ < m.T.radius v.1} :=
    ⟨(w.2, z (e w)), (B.norm_le ..).trans_lt (m.pick_mem t w.2)⟩
  have he : Continuous e :=
    B.continuous_rad.comp (continuous_fst.prodMk ((m.continuous_pickBase t).comp continuous_snd))
  have hr : Continuous r :=
    (continuous_snd.prodMk (C.sq.continuous_bottom.comp he)).subtype_mk _
  refine ⟨{ toFun := fun w ↦ C.sq.lift (m.T.τ (r w)) (e w) (m.T.over _)
            continuous_toFun := C.sq.continuous_lift (m.T.continuous_τ.comp hr) he _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro a
    change C.sq.lift _ _ _ = C.center c B.center a
    have h : e (0, a) = c := B.start _
    apply C.sq.ext
    · rw [C.sq.lift_fst, C.map_center]
      exact congrArg m.T.τ (Subtype.ext (Prod.ext rfl ((congrArg z h).trans B.center)))
    · rw [C.sq.lift_snd, C.proj_center, h]
  · intro a
    change C.sq.lift _ _ _ = B.carry C (m.pick t a)
    apply C.sq.ext
    · rw [C.sq.lift_fst, carry, Cart.map_changeBase]
      refine Eq.trans ?_ (m.from_pick t a).symm
      exact congrArg m.T.τ (Subtype.ext (Prod.ext rfl (B.finish (m.pickBase t a))))
    · rw [C.sq.lift_snd, carry, Cart.proj_changeBase]
      rfl

def path : Path c d where
  toFun s := B.rad (s, Log.base t)
  continuous_toFun := B.continuous_rad.comp (continuous_id.prodMk continuous_const)
  source' := B.start _
  target' := B.target

lemma path_in (s : I) : ‖z (B.path s)‖ < t.radius :=
  (B.norm_le s (Log.base t)).trans_lt t.base_lt_radius

end Bridge

namespace Log

variable (t : Tip L.U) (e : ℕ+)

def root (b : Base t) : Base (t.root e) :=
  of _ (z t b / (e : ℕ)) <| by
    rw [t.root_floor, Complex.div_natCast_im,
        div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr e.2)]
    exact lt_z ..

lemma continuous_root : Continuous (root t e) :=
  (continuous_iff ..).mpr ((continuous_z t).div_const (e : ℕ))

lemma root_base : root t e (base t) = base (t.root e) := by
  apply injective_z
  change t.zbase / _ = (t.root e).zbase
  rw [div_eq_iff (Nat.cast_ne_zero.mpr e.ne_zero), mul_comm, t.root_zbase e]

lemma proj_root (b : Base t) :
    (proj _ (root t e b) : ℂ)^(e : ℕ) = proj t b := by
  rw [val_proj, val_proj, ← qexp_nat_mul]
  change qexp (_ * (z t b / (e : ℕ))) = _
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr e.ne_zero)]

lemma proj_lt (b : Base t) : ‖(proj t b : ℂ)‖ < t.radius := by
  rw [val_proj, t.lt_radius]
  exact lt_z ..

end Log

namespace Bridge

variable (t : Tip L.U) {c d : E} {q z : E → ℂ}

/-- A bridge for a root tip also gives one for the original. -/
def pow (e : ℕ+) (B : Bridge (t.root e) q c d) (hz : ∀ x, z x = q x ^ (e : ℕ)) :
    Bridge t z c d where
  center := by rw [hz, B.center, zero_pow e.ne_zero]
  rad w := B.rad (w.1, Log.root t e w.2)
  continuous_rad := B.continuous_rad.comp
    (continuous_fst.prodMk ((Log.continuous_root ..).comp continuous_snd))
  start _ := B.start _
  finish b := ((hz _).trans (congrArg (· ^ (e : ℕ)) (B.finish _))).trans (Log.proj_root t e b)
  norm_le s b := by
    rw [hz, ← Log.proj_root t e b, norm_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.norm_le ..) _
  target := by
    change B.rad (1, Log.root t e (Log.base t)) = _
    rw [Log.root_base, B.target]

/-- Bridges on a cover. -/
lemma exists_cover {ν : E → L.plus.U} (h : IsCoveringMap ν)
    (hz : ∀ x, z x = ν x) (hc : z c = 0) :
    ∃ d, Nonempty (Bridge t z c d) := by
  let H : C(I × Log.Base t, L.plus.U) :=
    ⟨fun w ↦ t.radial (x := L.incl (Log.proj t w.2)) (Log.proj_lt ..) w.1, by
     have := Log.cont t
     apply continuous_induced_rng.mpr
     change Continuous (fun w : I × Log.Base t ↦ ((w.1 : ℝ) : ℂ) * (Log.proj t w.2 : ℂ))
     fun_prop⟩
  let f := ContinuousMap.const (Log.Base t) c
  have h0 (b) : H (0, b) = ν (f b) := by
    apply Subtype.ext
    rw [← hz]
    change ((0 : ℝ) : ℂ) * _ = z c
    rw [Complex.ofReal_zero, zero_mul, hc]
  let γ := h.liftHomotopy H f h0
  have hγ (s b) : z (γ (s, b)) = ((s : ℝ) : ℂ) * Log.proj t b :=
    (hz _).trans (congrArg Subtype.val (congrFun (h.liftHomotopy_lifts H f h0) (s, b)))
  exact ⟨_, ⟨{
    center := hc
    rad := γ
    continuous_rad := γ.continuous
    start := h.liftHomotopy_zero H f h0
    finish b := by simp [hγ]
    norm_le s b := by
      rw [hγ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
    target := rfl }⟩⟩

end Bridge
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
