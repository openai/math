module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Reward
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Cut
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR
set_option linter.unusedSectionVars false

variable {S : Sheet} [S.Length] [S.Tensor] [S.Rectangle]
variable {X Y : S.Ob}

def margin (F J : ℝ → S.Cut) (M : ℝ) (V : S.Cut) : ℝ :=
  reward F V - reward J V - M * len V

/-- Cell potential, subtracting also a reference reward. -/
def capital (F J : ℝ → S.Cut) (V : S.Cut) (M k : ℝ) (U : S.Cut) : ℝ :=
  margin F J M (U ⊓ V) - k * reward F U

/-- Horizontally uniform with respect to the given ladder,
in the sense of reward on all rectangular steps. -/
def UniformMask (X Y : S.Ob) (F : ℝ → S.Cut) (I : S.Cut) (r : ℝ) : Prop :=
  ∀ ⦃C D⦄, C ≤ D → D ≤ X.full →
    Portion F (C * Y.full) (D * Y.full) (C * Y.full ⊔ D * I) r

variable [S.ProductLength] [S.PureRects]

theorem UniformMask.of_blind
    {F : ℝ → S.Cut} {I : S.Cut} {r : ℝ} (i : I ≤ Y.full)
    (P : S.Cut → Prop)
    (cyl : ∀ ⦃C⦄, C ≤ X.full → P (C * Y.full))
    (flag : ∀ t, P (F t))
    (sup : ∀ ⦃U V⦄, P U → P V → P (U ⊔ V))
    (inf : ∀ ⦃U V⦄, P U → P V → P (U ⊓ V))
    (rate : ∀ ⦃U⦄, P U → len (U ⊓ X.full * I) = r * len U) :
    UniformMask X Y F I r := by
  intro C D cd dx
  rw [← Cut.exchange dx i]
  exact portion F (mul_le_mul' cd le_rfl) _ _
    (rate (cyl (cd.trans dx))) (rate (cyl dx))
    (fun t => rate (sup (cyl (cd.trans dx)) (inf (flag t) (cyl dx))))

theorem UniformMask.cylinder
    {F : ℝ → S.Cut} {I : S.Cut} {r : ℝ} (i : I ≤ Y.full)
    (ext : ∀ t, ∃ C ≤ X.full, F t = C * Y.full)
    (rate : len I = Y.rk * r) : UniformMask X Y F I r := by
  refine .of_blind i (fun U => ∃ C ≤ X.full, U = C * Y.full)
    (fun _ c => ⟨_, c, rfl⟩) ext ?_ ?_ ?_
  · rintro _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
    exact ⟨_, sup_le u v, (Cut.sup_mul_cut ..).symm⟩
  · rintro _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
    exact ⟨_, inf_le_left.trans u, (Cut.inf_mul_cut u v le_rfl).symm⟩
  · rintro _ ⟨C,c,rfl⟩
    rw [Cut.exchange c i, Cut.len_mul c i, Cut.len_mul c le_rfl, rate, Ob.rk]
    ring

/-- Ingredients in one cell. `a` the scale of horizontal scores, `r` the mask
density, `k` a slightly enlarged density, `e` a reward allowance on the mask.

`F` the upper comparison, `G` an omitted-variable comparison, `J` the
posted flag. `R` a horizontal flag, `T` vertical cut in a score cell.
-/
structure CellMatch (X Y : S.Ob) (F G J R : ℝ → S.Cut) (V I B T C : S.Cut)
    (s a r k e : ℝ) : Prop where
  upper : Ladder (X.full * Y.full) F
  omitted : Ladder (X.full * Y.full) G
  interlace : F ≤ bump G a
  interlace' : G ≤ bump F a
  lower : Ladder (X.full * Y.full) J
  nn : J 0 = X.full * Y.full
  horizon : Ladder Y.full R
  floor : R (-a) = Y.full
  ceil : Ceil R a
  safe : -(Y.rk * e) ≤ reward R I
  tx : T ≤ X.full
  cx : C ≤ X.full
  hs : a ≤ s
  nested : I ≤ B
  bind : B ≤ Y.full
  len_i : len I = Y.rk * r
  len_b : len B = Y.rk * k
  le : r ≤ k
  fi : UniformMask X Y F I r
  gi : UniformMask X Y G I r
  gb : UniformMask X Y G B k
  rectangle (u) : T * R u ≤ J (s+u)
  shallow : ∃ E ≤ C * Y.full, T * B ≤ V ⊔ E ∧ E ≤ J (s-a)
  deep : ∃ E ≤ C * Y.full, T * I ≤ V ⊔ E ∧ E ≤ J (s+a)

namespace CellMatch
variable {F G J R : ℝ → S.Cut} {V I B T C : S.Cut} {s a r k e : ℝ}
variable (h : CellMatch X Y F G J R V I B T C s a r k e)
include h

private theorem dx : (C ⊔ T) * Y.full ≤ X.full * Y.full :=
  mul_le_mul' (sup_le h.cx h.tx) le_rfl

private theorem width :
    len ((C ⊔ T) * Y.full) - len (C * Y.full) =
      (len (C ⊔ T) - len C) * Y.rk := by
  rw [Cut.len_mul (sup_le h.cx h.tx) le_rfl, Cut.len_mul h.cx le_rfl, sub_mul]; rfl

private theorem placed :
    C * Y.full ⊔ (C ⊔ T) * B ≤ (((C ⊔ T)*Y.full) ⊓ V) ⊔ C * Y.full := by
  obtain ⟨E,ec,l,_⟩ := h.shallow
  rw [inf_sup_assoc_of_le _ (mul_le_mul' le_sup_left le_rfl)]
  refine le_inf (sup_le (mul_le_mul' le_sup_left le_rfl) (mul_le_mul' le_rfl h.bind))
    (sup_le le_sup_right ?_)
  rw [Cut.sup_mul_cut]
  exact sup_le (le_sup_of_le_right (mul_le_mul' le_rfl h.bind))
    (l.trans (sup_le_sup le_rfl ec))

private theorem certified {E N U}
    (u : U ≤ Y.full)
    (ec : E ≤ C * Y.full) (en : E ≤ N)
    (n : T * U ≤ N) (v : T * U ≤ V ⊔ E) :
    (len (C ⊔ T) - len C) * len U ≤
      len (N ⊓ (((C ⊔ T)*Y.full) ⊓ V)) - len (N ⊓ ((C*Y.full) ⊓ V)) := by
  refine le_trans ?_ (certify (mul_le_mul' le_sup_left le_rfl) V E N _
    ec en (mul_le_mul' le_sup_right u) n v)
  rw [gap_eq, Cut.mul_inf_mul_cut h.tx h.cx u le_rfl, inf_eq_left.mpr u,
    Cut.len_mul h.tx u, Cut.len_mul (inf_le_left.trans h.tx) u, ← sub_mul,
    ← gap_eq, gap_eq_sup, sup_comm T]

private theorem lower_gain :
    (len (C ⊔ T) - len C) *
        (s * len B + reward R I - a * (len B - len I)) ≤
      reward J (((C ⊔ T)*Y.full) ⊓ V) - reward J ((C*Y.full) ⊓ V) := by
  refine h.lower.lower h.nn h.horizon h.floor h.hs h.nested (h.nested.trans h.bind)
    ?_ ?_
  · intro t ht
    obtain ⟨E,ec,v,en⟩ := h.shallow
    have u := h.lower.anti ht
    apply h.certified h.bind ec (en.trans u) _ v
    have l := h.rectangle (-a)
    rw [h.floor, ← sub_eq_add_neg] at l
    exact (mul_le_mul' le_rfl h.bind).trans (l.trans u)
  · intro t _
    rcases le_or_gt t (s+a) with l | l
    · obtain ⟨E,ec,v,en⟩ := h.deep
      refine h.certified (inf_le_left.trans (h.horizon.le _)) ec
        (en.trans (h.lower.anti l)) ?_ ((mul_le_mul' le_rfl inf_le_right).trans v)
      exact (mul_le_mul' le_rfl inf_le_left).trans
        (by simpa using h.rectangle (t-s))
    · rw [h.ceil (by linarith : a < t-s), bot_inf_eq, Cut.len_bot, mul_zero]
      exact sub_nonneg.mpr (len_mono (inf_le_inf_left _ (inf_le_inf_right _
        (mul_le_mul' le_sup_left le_rfl))))

/-- Cell bound on the potential `capital`. -/
theorem bound {M : ℝ} (hi : Ceil F M) :
    capital F J V M k ((C ⊔ T)*Y.full) - capital F J V M k (C*Y.full) ≤
      Y.rk * (-k * (s+M) + 3*a*(k-r) + e) * (len (C ⊔ T)-len C) := by
  have cd : C ≤ C ⊔ T := le_sup_left
  have d := sup_le h.cx h.tx
  have p := h.gb cd d
  have pay := h.upper.portion_le h.omitted h.interlace h.interlace' h.dx h.le
    (sup_le_sup le_rfl (mul_le_mul' le_rfl h.nested)) (h.fi cd d) (h.gi cd d) p
  have up := h.upper.upper hi h.dx V (mul_le_mul' cd le_rfl) p.width h.placed pay
  rw [h.width] at up
  have low := h.lower_gain
  rw [h.len_b, h.len_i] at low
  unfold capital margin
  linarith only [up, low, mul_le_mul_of_nonneg_left h.safe
    (sub_nonneg.mpr (len_mono cd))]

end CellMatch
end OAI.NumberTheory.BSD.RADCOM.C14
