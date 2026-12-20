module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Match
public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
public import OAI.NumberTheory.HeckeWeil.AR.Reval
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Axis
import OAI.NumberTheory.HeckeWeil.G.Lens
import OAI.NumberTheory.HeckeWeil.G.Probe

/-!
# Moment theorem

We have proved that a pair of `Tilt`s must preserve length. Apply this with
tensor probes to conclude the trivial center property, finishing the proof.

Compare the same probe argument in HW.G.PureLens for spaces revalued by
extreme nodes. Here we cannot simply change to a single extreme node,
because we have multiple spaces to construct coherently. We used that result
indirectly to prove a square-moment growth bound for truncated exponentials.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.G Optics MeasureTheory

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

private structure Color (W : Web F) [Lat W] where
  val (A : F) : W A → ℝ
  continuous (A : F) : Continuous (val A)
  node : Node (W := W) (fun A x => val A x.val) 1
  stack {A B C : F} (s : Split W A B C) (x y) :
    val A (s.stack x y) = s.p * val B x + (1-s.p) * val C y

namespace Color

private def Twin (f g : Color W) : Prop :=
  ∀ ⦃A⦄ (x : W A), f.val A x + g.val A x = len x + len x

private def prismPt (f : Color W) : prism W := ⟨_, f.node⟩

variable {f g : Color W}

private lemma Twin.symm (h : f.Twin g) : g.Twin f :=
  fun _ x => (add_comm ..).trans (h x)

section
variable (h : f.Twin g)
include h
variable [DisplAPI.{1}] [RevalAPI.{1}]

private lemma see_call_le (x y : Bnd (W A)) (t : ℝ) :
    call (see f.prismPt x) (see f.prismPt y) t ≤ 2 * call x.val y.val t := by
  apply le_trans (le_add_of_nonneg_right (call_nonneg (see g.prismPt x) (see g.prismPt y) t))
  apply le_of_eq
  unfold call gap
  rw [← seeShift, ← seeShift, ← seeInf, ← seeInf, seeLen, seeLen, seeLen, seeLen,
    ← add_sub_add_comm]
  change f.val _ y.val + g.val _ y.val -
    (f.val _ (y.val ⊓ shift x.val t) + g.val _ (y.val ⊓ shift x.val t)) = _
  rw [h, h]
  ring

variable [AllTight W]

private lemma see_dist (x y : Bnd (W A)) :
    dist (see f.prismPt x) (see f.prismPt y) ≤ 2 * dist x.val y.val := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^2) (sq_nonneg _))
  rw [← area_bt, ← area_bt]
  unfold area
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul]
  refine integral_mono ((integrableOn_call ..).add (integrableOn_call ..))
    (((integrableOn_call ..).add (integrableOn_call ..)).const_mul _) ?_
  intro t
  dsimp only
  rw [mul_add]
  exact add_le_add (see_call_le h x y t) (see_call_le h y x t)

omit h [DisplAPI] [RevalAPI] in
private lemma dense (W : Web F) [Lat W] [AllTight W] (A : F) :
    DenseRange (fun x : Bnd (W A) => x.val) :=
  fun x => closure_mono
    (show {x | Capped x} ⊆ Set.range (fun y : Bnd (W A) => y.val) from
      fun y hy => ⟨⟨y,hy⟩,rfl⟩) (bt_tight x)

private lemma Twin.tilt : ∃ t : Tilt W, ∀ ⦃A⦄ (x : W A), len (t.see x) = f.val A x := by
  choose map lip ext using fun A : F =>
    Optics.extend (dense W A) (see f.prismPt) 2 (by simpa using see_dist (A := A) h)
  have ell (A : F) (x : W A) : len (map A x) = f.val A x := by
    induction x using (dense W A).induction_on with
    | hp => exact isClosed_eq (continuous_len.comp (map A).continuous) (f.continuous A)
    | ih x => rw [ext, seeLen]; rfl
  refine ⟨{
    web := web f.prismPt
    see := fun {A} => map A
    continuous := fun A => (map A).continuous
    stack := by intros; rw [ell, ell, ell]; exact f.stack ..
    zero := fun A => (ext A 0).trans (seeZero _)
    shift := ?_
    inf := ?_
    sup := ?_
    ten := ?_
  }, fun _ => ell _⟩
  · intro A x t
    induction x using (dense W A).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      rw [ext, ← seeShift]
      exact ext A (shift x t)
  · intro A x y
    induction x using (dense W A).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      induction y using (dense W A).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih y =>
        rw [ext, ext, ← seeInf]
        exact ext _ (x ⊓ y)
  · intro A x y
    induction x using (dense W A).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      induction y using (dense W A).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih y =>
        rw [ext, ext, ← seeSup]
        exact ext _ (x ⊔ y)
  · intro A B x y
    induction x using (dense W A).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      induction y using (dense W B).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih y =>
        rw [ext, ext, ← seeTen]
        exact ext _ (cappedTen x y)

end

private lemma probeStack {C E : F} (s : Split W A B C) (v w : W E) (x y) :
    probe v w (s.stack x y) = s.p * probe v w x + (1-s.p) * probe v w y := by
  have p := s.mix 0 x 0 y v v
  simp only [s.stack_zero, Web.dist_ten_l] at p
  unfold probe coupling
  rw [p, ← s.stack_zero, s.mix]
  ring

private def probed {v w : W A} {M : ℝ} (h : v ≤ w) (m : len w - len v = M) (hp : 0 < M) :
    Color W where
  val _ x := M⁻¹ * probe v w x
  continuous _ := by unfold probe coupling; fun_prop
  node := by
    have n : Node (W := W) (fun _ x => probe v w x.val) (len w - len v) :=
      { mono := fun _ _ _ e => probe_mono h (show _ ≤ _ from e)
        modular := fun x y => probe_modular v w x.val y.val
        zero := fun _ => probe_zero v w
        shift := fun x t => probe_shift v w x.val t
        act := fun g x => probe_act v w g x.val
        ten := fun x y => probe_ten v w x.val y.val }
    have n' := n.smul (inv_nonneg.mpr hp.le)
    rw [m, inv_mul_cancel₀ hp.ne'] at n'
    exact n'
  stack s x y := by rw [probeStack]; ring

end Color

variable [AllTight W] [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}]

namespace Pairing

variable {X Y : F → Plate} {V : Web F} [Lat V] [AllTight V]
variable {D : ∀ A, Desk (X A) (Y A)} [∀ A, (D A).Laws]
variable {t : Double X} {u : Double Y}
variable {pt : ∀ ⦃A⦄, X A → W A} {py : ∀ ⦃A⦄, Y A → V A}
variable (h : Pairing D t u pt py)
include h

private lemma twin {f g : Color W} (k : f.Twin g) (x : W A) : f.val A x = len x := by
  obtain ⟨r,er⟩ := k.tilt
  obtain ⟨s,es⟩ := k.symm.tilt
  have e : r.Pair s := by intro _ y; rw [er, es, k]
  rw [← er, h.tilt_len e]

-- Same probe trick as HW.G.PureLens.probe_product.
private lemma probe_diag {x : W A} (hx : Capped x) :
    probe 0 x x = len x * len x := by
  obtain ⟨a,b,lo,hi⟩ := hx
  obtain ⟨M,hM⟩ := exists_gt (max 0 (max (len x - a) (b - len x)))
  rw [max_lt_iff, max_lt_iff] at hM
  have l : 0 ≤ shift x (M - len x) :=
    le_shift_iff.mpr ((anchor_mono (by linarith : -(M-len x) ≤ a)).trans lo)
  have r : x ≤ shift 0 (M + len x) := hi.trans (anchor_mono (by linarith))
  let f := Color.probed l (M := M) (by rw [len_shift, len_zero, Lat.rate_one]; ring) hM.1
  let g := Color.probed r (M := M) (by rw [len_shift, len_zero, Lat.rate_one]; ring) hM.1
  have k : f.Twin g := by
    intro _ z
    change M⁻¹ * probe _ _ _ + M⁻¹ * probe _ _ _ = _
    rw [probe_end, probe_end, probe_swap 0]
    have := hM.1
    field_simp
    ring
  have e := h.twin k x
  change M⁻¹ * probe _ _ _ = _ at e
  rw [probe_end, inv_mul_eq_iff_eq_mul₀ hM.1.ne'] at e
  linear_combination e

private lemma center : TrivialCenter W where
  center x hx := by
    have diag : size (x ⊗ᵍ x) ^ 2 = 2 * size x ^ 2 + 2 * len x ^ 2 := by
      clear hx
      induction x using (Color.dense W _).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih x =>
        have e := h.probe_diag (x := x.val) x.mem
        rw [probe, coupling, Web.ten_zero, dist_origin_left, dist_origin_left] at e
        linear_combination 2 * e
    rw [Center, diag, hx]; ring

end Pairing

end OAI.NumberTheory.BSD.RADCOM.Moment
namespace OAI.NumberTheory.BSD.RADCOM.Moment
open OAI.NumberTheory.HeckeWeil.AR

public theorem momentGoal [DisplAPI.{1}] [RevalAPI.{1}]
    [ProductDisplAPI.{1}] : Goal := by
  intro F X Y W V _ _ _ _ D _ t u pt py l r sq
  have h : Pairing D t u pt py := ⟨l,r,sq⟩
  exact ⟨h.center, h.matched, l.cubeLimit⟩

end OAI.NumberTheory.BSD.RADCOM.Moment
