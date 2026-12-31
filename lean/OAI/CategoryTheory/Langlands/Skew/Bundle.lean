module

public import OAI.CategoryTheory.Langlands.Skew.Model
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.Ac.Quiver.AbelBasic
import OAI.NumberTheory.Langlands.Length.Defect
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Formal bundles

For the transverse theorem of Paper 1. We use the quiver API (later,
its tensor) and `FullSub`. `Model.flat_iff` relates evaluated to mean
flatness. Two criteria for an inverse system to be a bundle use mean
length proportional to width, plus *either* flatness *or* the
transition kernel condition (`Flows.form_flat`, `Flows.form_ker`).
The system includes a convenient width zero (necessarily zero object).
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

structure Step where
  d : ℝ≥0
  b : ℝ≥0
  le : d ≤ b

abbrev widths : Ac.Quiver where
  Vertex := ℝ≥0
  Edge := Step
  src := Step.b
  tgt := Step.d

/-- Inverse system, not yet requiring transitivity. -/
abbrev Levels (M : Model) : Ac := widths.cat M.C

variable {M : Model} {d b c : ℝ≥0}

@[instance_reducible]
def level (d : ℝ≥0) : AF (Levels M) M.C := widths.eval d

def drop (A : Levels M) (h : d ≤ b) : Mor (level b A) (level d A) :=
  widths.arrow ⟨d, b, h⟩ A

@[instance_reducible]
def levels (X : ℝ≥0 → M.C) (p : ∀ {d b : ℝ≥0}, d ≤ b → Mor (X b) (X d)) : Levels M :=
  widths.obj X fun e => p e.le

/-- Transitive epimorphisms. -/
structure Flows (A : Levels M) : Prop where
  seq {d b c : ℝ≥0} (h : d ≤ b) (k : b ≤ c) : drop A k ≫ₐ drop A h = drop A (h.trans k)
  epic {d b : ℝ≥0} (h : d ≤ b) : (drop A h).Epic

/-- Conditions for this system to be a formal bundle. -/
structure Form (A : Levels M) : Prop extends Flows A where
  ker {d b : ℝ≥0} (h : d ≤ b) : (drop A h).ker = D d (level b A)
  flat (b : ℝ≥0) : (len M.C).Flat b (level b A)

theorem Model.flat_iff (d : ℝ) (X : M.C) :
    (len M.C).Flat d X ↔ ∀ e, (M.w.ev e).Flat d X := by
  constructor
  · intro hx e
    rw [Length.flat_iff_crooked _ hx.killed, Length.crooked_eq,
      hx.D_eq (len_faithful M.C), sub_self]
  · intro h
    have hk := (h M.w.μ.nonempty_of_neZero.some).killed
    rw [Length.flat_iff_crooked _ hk, Length.crooked_eq, sub_eq_zero]
    simp only [Length.sb, ← M.w.mean]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun e => by
      have hd := (h e).crooked_zero (d / 2)
      rw [Length.crooked_eq, sub_eq_zero] at hd
      exact hd

theorem flat_profile {ℓ : Length M.C ℝ} [ℓ.DepthBounded] {X : M.C}
    {r : ℝ} (hf : ℓ.Flat b X) (hu : ℓ X = b * r) (t : ℝ) :
    ℓ.profile X t = if max t 0 < b then r else 0 := by
  rw [hf.profile_eq]
  split
  next h =>
    have pos := lt_of_le_of_lt (le_max_right _ _) h
    rw [hf.len_eq, max_eq_left b.coe_nonneg] at hu
    exact mul_left_cancel₀ pos.ne' hu
  next => rfl

variable {A : Levels M}

theorem Form.eval_flat (hf : Form A) (e : M.w.Ω) (b : ℝ≥0) :
    (M.w.ev e).Flat b (level b A) := (Model.flat_iff _ _).mp (hf.flat b) e

theorem Flows.self (hf : Flows A) (d : ℝ≥0) :
    drop A (le_refl d) = aid _ :=
  (hf.epic (le_refl d)).cancel.mp (by rw [hf.seq, Mor.seq_aid])

private theorem at_drop (hf : Flows A) (h : d ≤ b)
    (hk : (drop A h).ker = D d (level b A)) (ℓ : Length M.C ℝ) :
    ℓ (level d A) = ℓ.h (level b A) d := by
  rw [← ℓ.rk_epic (hf.epic h), ℓ.rk_eq_quot_ker, hk]
  rfl

theorem Form.scale (hf : Form A) (ℓ : Length M.C ℝ)
    (hx : ∀ d : ℝ≥0, ℓ.Flat d (level d A)) (d : ℝ≥0) :
    ℓ (level d A) = d * ℓ (level 1 A) := by
  let b := max d 1
  have h₁ : 1 ≤ b := le_max_right _ _
  have hd : d ≤ b := le_max_left _ _
  obtain ⟨r, hr⟩ := (hx b).linear
  have eqn {x : ℝ≥0} (h : x ≤ b) : ℓ (level x A) = x * r := by
    rw [at_drop hf.toFlows h (hf.ker h), hr, min_eq_left (NNReal.coe_le_coe.mpr h),
      max_eq_left x.coe_nonneg]
  rw [eqn hd, eqn h₁, NNReal.coe_one, one_mul]

theorem Form.length (hf : Form A) (d : ℝ≥0) :
    len M.C (level d A) = d * len M.C (level 1 A) :=
  hf.scale _ hf.flat _

theorem Flows.form_ker (hf : Flows A) (r : ℝ)
    (hk : ∀ {d b : ℝ≥0} (h : d ≤ b), (drop A h).ker = D d (level b A))
    (hlen : ∀ d : ℝ≥0, len M.C (level d A) = d * r) :
    Form A where
  toFlows := hf
  ker := hk
  flat b := by
    have kill : Killed b (level b A) := by
      unfold Killed
      rw [← hk (le_refl b), hf.self, Mor.ker_aid]
    let d : ℝ≥0 := ⟨b / 2, by positivity⟩
    have h : d ≤ b := half_le_self b.coe_nonneg
    rw [Length.flat_iff_crooked _ kill, Length.crooked, sub_half]
    change (len M.C).h _ d + (len M.C).h _ d - _ = _
    rw [← at_drop hf h (hk h), hlen, hlen]
    change (b : ℝ) / 2 * r + (b : ℝ) / 2 * r - _ = _
    ring

theorem Flows.form_flat (hf : Flows A) (r : ℝ)
    (hflat : ∀ d : ℝ≥0, (len M.C).Flat d (level d A))
    (hlen : ∀ d : ℝ≥0, len M.C (level d A) = d * r) :
    Form A where
  toFlows := hf
  flat := hflat
  ker {d b} h := by
    refine ((len_faithful M.C).sb_eq ((hflat d).killed.le_ker _) ?_).symm
    have rel := (len M.C).ker_add_rk (drop A h)
    rw [Length.rk_epic _ (hf.epic h), hlen d] at rel
    rw [Length.sb_D, (hflat b).linear_profile, min_eq_left (NNReal.coe_le_coe.mpr h),
      max_eq_left d.coe_nonneg, flat_profile (hflat b) (hlen b), max_self, ← rel]
    split
    · exact add_sub_cancel_right _ _
    rename_i hn
    have : (d : ℝ) = 0 := le_antisymm ((NNReal.coe_le_coe.mpr h).trans (not_lt.mp hn)) d.coe_nonneg
    rw [this, zero_mul, zero_mul, add_zero, sub_zero]

theorem Form.zero : Form (0 : Levels M) := by
  have flow : Flows (0 : Levels M) := {
    seq := by
      intros
      change (0 : Mor (0 : M.C) 0) ≫ₐ (0 : Mor (0 : M.C) 0) = 0
      rw [Mor.zero_seq]
    epic := by
      intros
      change (0 : Mor (0 : M.C) 0).Epic
      exact fun _ => ⟨0, Subsingleton.elim _ _⟩
  }
  refine flow.form_ker 0 ?_ ?_
  · intro d b h
    change (0 : Mor (0 : M.C) 0).ker = D d 0
    rw [← Mor.aid_zero, Mor.ker_aid, (killed_zero _).D_eq]
  · intro d
    change len M.C 0 = _
    rw [Length.zero, mul_zero]

theorem Form.add {B : Levels M} (ha : Form A) (hb : Form B) :
    Form (bip A B) := by
  have flow : Flows (bip A B) := {
    seq := by
      intro d b c h k
      change bip.map (drop A k) (drop B k) ≫ₐ bip.map (drop A h) (drop B h) =
        bip.map (drop A (h.trans k)) (drop B (h.trans k))
      rw [bip.map_seq_map, ha.seq, hb.seq]
    epic := fun h => bip.epic_map (ha.epic h) (hb.epic h)
  }
  refine flow.form_flat (len M.C (level 1 A) + len M.C (level 1 B))
    (fun d => (ha.flat d).bip (hb.flat d)) (fun d => ?_)
  change len M.C (bip (level d A) (level d B)) = _
  rw [Length.bip, ha.length d, hb.length d, mul_add]

def forms (M : Model) : FullSub (Levels M) where
  mem := Form
  zero := Form.zero
  add := Form.add

/-- Formal bundles on a local model. Concretely, systems satisfying
`Form`, with all levelwise maps commuting with transitions. -/
@[instance_reducible] def Bundle (M : Model) : Ac := (forms M).cat

@[instance_reducible]
def bundle (A : Levels M) (h : Form A) : Bundle M := ⟨A, h⟩

@[instance_reducible]
def forget {M : Model} : AF (Bundle M) (Levels M) := (forms M).incl

theorem form (X : Bundle M) : Form (forget X) := X.2

/-- Width `d` window. -/
@[instance_reducible]
def win (d : ℝ≥0) : AF (Bundle M) M.C := forget.seq (level d)

def down (X : Bundle M) (h : d ≤ b) : Mor (win b X) (win d X) :=
  drop (forget X) h

section
variable (X : Bundle M)

theorem down_seq (h : d ≤ b) (k : b ≤ c) :
    down X k ≫ₐ down X h = down X (h.trans k) := (form X).seq h k

theorem down_epic (h : d ≤ b) : (down X h).Epic := (form X).epic h

theorem down_ker (h : d ≤ b) : (down X h).ker = D d (win b X) := (form X).ker h

theorem flat (d : ℝ≥0) : (len M.C).Flat d (win d X) := (form X).flat d

theorem killed (d : ℝ≥0) : Killed d (win d X) := (flat X d).killed

theorem eval_flat (d : ℝ≥0) (e : M.w.Ω) :
    (M.w.ev e).Flat d (win d X) := (form X).eval_flat e d

/-- Evaluated rank. -/
def size (e : M.w.Ω) (X : Bundle M) : ℝ := M.w.ev e (win 1 X)

theorem length_win (d : ℝ≥0) :
    len M.C (win d X) = d * len M.C (win 1 X) := (form X).length d

theorem eval_win (e : M.w.Ω) (d : ℝ≥0) :
    M.w.ev e (win d X) = d * size e X :=
  (form X).scale _ ((form X).eval_flat e) d

theorem profile_win (e : M.w.Ω) (d : ℝ≥0) (t : ℝ) :
    (M.w.ev e).profile (win d X) t = if max t 0 < d then size e X else 0 :=
  flat_profile (eval_flat X d e) (eval_win X e d) t

end

variable {X Y : Bundle M}

theorem natural (f : Mor X Y) (h : d ≤ b) :
    (win b).map f ≫ₐ down Y h = down X h ≫ₐ (win d).map f :=
  widths.natural ⟨d, b, h⟩ (forget.map f)

def assemble (f : ∀ d, Mor (win d X) (win d Y))
    (h : ∀ {d b : ℝ≥0} (k : d ≤ b), f b ≫ₐ down Y k = down X k ≫ₐ f d) :
    Mor X Y :=
  (forms M).liftMor (widths.hom f (fun e => h e.le))

@[simp] theorem map_assemble (f : ∀ d, Mor (win d X) (win d Y)) (h) (d : ℝ≥0) :
    (win d).map (assemble f h) = f d := rfl

theorem win_ext {f g : Mor X Y} (h : ∀ d, (win d).map f = (win d).map g) :
    f = g := widths.ext (f := forget.map f) (g := forget.map g) h

theorem isIso_of_win {f : Mor X Y} (h : ∀ d, ((win d).map f).IsIso) :
    f.IsIso := by
  let e : IsoA X Y := (forms M).liftIso (widths.iso (fun d => (h d).iso)
    (fun w => natural f w.le))
  exact e.hom_isIso

instance [QLinear M.C] : QLinear (Bundle M) where
  isIso_nsmul_aid X n h := by
    refine isIso_of_win fun d => ?_
    change ((win d).mapHom X X (n • aid X)).IsIso
    rw [map_nsmul]
    change (n • (win d).map (aid X)).IsIso
    rw [AF.map_aid]
    exact QLinear.isIso_nsmul_aid _ _ h

end OAI.CategoryTheory.Langlands.Skew
