module

public import OAI.CategoryTheory.Langlands.Skew.Model
public import OAI.Logic.Langlands.Mix.Dial.Scale

/-!
# Rescaling depth and length together in skew local models
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands.Depths MeasureTheory
open scoped NumberTheory.Langlands.Ac

namespace Scale

open NumberTheory.Langlands

open Logic.Langlands.Mix
variable (s : Dial) (M : Model)

def cat : Ac := s.cat M.C

instance : Abel (cat s M) := M.abel
instance : SemTensor (cat s M) := M.tensor
instance : TensorRightExact (cat s M) := M.rightExact
instance : Measured (cat s M) := inferInstanceAs (Measured (s.cat M.C))
instance [LengthComplete M.C] : LengthComplete (cat s M) :=
  inferInstanceAs (LengthComplete (s.cat M.C))

def un : AF (cat s M) M.C := AF.id M.C

instance : Depths (cat s M) where
  D t X := D (s.old t) (un s M X)
  K t X := K (s.old t) (un s M X)
  D_nonpos ht X := D_nonpos (by simpa only [s.zero] using s.mono.monotone ht) (un s M X)
  D_add hs ht X := by
    rw [s.add]
    exact D_add (s.nonneg hs) (s.nonneg ht) (un s M X)
  push_D_le t {_ _} f := push_D_le (s.old t) ((un s M).map f)
  le_push_D t {_ _ f} hf := le_push_D (f := (un s M).map f) (s.old t) hf
  le_K_iff t {X} S := le_K_iff (X := un s M X) (s.old t) S

def ev (e : M.w.Ω) : Length (cat s M) ℝ where
  toFun X := s.factor * M.w.ev e (un s M X)
  zero := by change _ * M.w.ev e 0 = _; rw [Length.zero, mul_zero]
  add h := (congrArg (s.factor * ·) ((M.w.ev e).add h)).trans (mul_add ..)
  nonneg _ := mul_nonneg s.pos.le (Length.nonneg ..)

theorem max_old (t) : max (s.old t) 0 = s.old (max t 0) := by
  rw [s.mono.monotone.map_max, s.zero]

theorem h (e : M.w.Ω) (X : cat s M) (t) :
    (ev s M e).h X t = s.factor * (M.w.ev e).h (un s M X) (s.old t) := rfl

theorem profile (e : M.w.Ω) (X : cat s M) (t) :
    (ev s M e).profile X t = (M.w.ev e).profile (un s M X) (s.old t) := by
  unfold Length.profile
  rw [max_old]
  let f : Set.Ioi (max t 0) → Set.Ioi (s.old (max t 0)) :=
    fun x => ⟨s.old x, s.mono x.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hx : max t 0 < s.factor * y := s.mono.lt_iff_lt.mp (by rw [s.old_mul]; exact hy)
    exact ⟨⟨_, hx⟩, Subtype.ext (s.old_mul y)⟩
  rw [← hf.iSup_comp]
  apply iSup_congr
  intro x
  rw [h, h, ← mul_sub]
  conv => lhs; rhs; rw [← s.factor_mul_old (_ - _), s.sub]
  rw [mul_div_mul_left _ _ s.pos.ne']

def model : Model where
  C := cat s M
  w := {
    Ω := M.w.Ω
    μ := M.w.μ
    ev := ev s M
    continuous X := continuous_const.mul (M.w.continuous (un s M X))
    mean X := by
      change (∫ e, s.factor * M.w.ev e (un s M X) ∂M.w.μ) =
        s.factor * len M.C (un s M X)
      rw [integral_const_mul, M.w.mean]
    torsion X := by
      obtain ⟨d, k⟩ := M.w.torsion (un s M X)
      refine ⟨s.factor * d, ?_⟩
      change Killed (s.old _) (un s M X)
      rwa [s.old_mul]
    balanced e := ⟨fun X t => congrArg (s.factor * ·)
      ((M.w.balanced e).sb_K (un s M X) (s.old t))⟩
    bound X := by
      obtain ⟨r, k⟩ := M.w.bound (un s M X)
      refine ⟨r, fun e t => (mul_le_mul_of_nonneg_left (k e (s.old t)) s.pos.le).trans_eq ?_⟩
      rw [← mul_assoc, max_old, s.factor_mul_old]
    product e X Y t := by
      rw [profile, profile, profile]
      exact M.w.product ..
    I t := M.w.I (s.old t)
    i_len e d := by
      change s.factor * M.w.ev e (M.w.I (s.old d)) = _
      rw [M.w.i_len, max_old, s.factor_mul_old]
    drop l := M.w.drop (s.mono.monotone l)
    drop_seq j k := M.w.drop_seq (s.mono.monotone j) (s.mono.monotone k)
    drop_epic l := M.w.drop_epic (s.mono.monotone l)
    drop_ker l := M.w.drop_ker (s.mono.monotone l)
    χ d X := M.w.χ _ (un s M X)
    χ_epic d X := M.w.χ_epic _ (un s M X)
    χ_ker d X := M.w.χ_ker _ (un s M X)
    χ_nat d {_ _} f := M.w.χ_nat _ ((un s M).map f)
    χ_triangle d X Y := M.w.χ_triangle _ (un s M X) (un s M Y)
    χ_drop l X := M.w.χ_drop (s.mono.monotone l) (un s M X) }

theorem complete [LengthComplete M.C] : LengthComplete (model s M).C :=
  inferInstanceAs (LengthComplete (cat s M))

theorem linear [q : QLinear M.C] : QLinear (model s M).C := q

def shift (g : Shift M) : Shift (model s M) where
  F := g.F
  eqv := g.eqv
  length e X := congrArg (s.factor * ·) (g.length e (un s M X))
  swap := g.swap
  natural := @g.natural

end Scale

end OAI.CategoryTheory.Langlands.Skew
