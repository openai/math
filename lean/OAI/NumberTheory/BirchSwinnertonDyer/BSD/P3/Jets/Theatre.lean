module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Slots of a jet wire

The special case of Stage with a volume factor; slots over a clopen
sector around a place form a Run. The evaluation map from wire into
Laurent object.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2 BSD.SharedCat

/-- A clopen sector around a rational place. -/
@[ext]
structure Sector where
  v : Place ℚ
  U : TopologicalSpace.Clopens (PlaceOver v)

@[expose] section

namespace Sector

variable (S : Sector) {p q : Pole} {h d h' d' : ℝ}

/-- Indicator pole. -/
abbrev pole := Pole.sector S.v S.U

/-- Weight of the sector. -/
abbrev width := S.pole.width

def At (p : Pole) (h : ℝ) : Prop := ∀ x ∈ S.U, p x.lab = h

def Below (p : Pole) (h : ℝ) : Prop := ∀ x ∈ S.U, p x.lab ≤ h

theorem pole_nonneg : 0 ≤ S.pole := Pole.sector_nonneg _ _

theorem pole_one : S.At S.pole 1 := by
  intro x hx
  rw [pole, Pole.sector_lab, _root_.ite_eq_left hx]

theorem width_nonneg : 0 ≤ S.width := Pole.width_nonneg S.pole_nonneg

theorem width_pos (hn : S.U ≠ ⊥) : 0 < S.width := by
  refine Pole.width_pos (lt_of_le_of_ne S.pole_nonneg fun e => hn ?_)
  refine bot_unique fun x hx => ?_
  have := S.pole_one x hx
  rw [← e, Pole.zero_apply] at this
  exact (zero_ne_one this).elim

theorem at_pole (h : ℝ) : S.At (h • S.pole) h :=
  fun x hx => by rw [Pole.smul_apply, S.pole_one x hx, mul_one]

theorem depth_nonneg (d : ℝ) : 0 ≤ d⁺ • S.pole := smul_nonneg (posPart_nonneg _) S.pole_nonneg

/-- Lowering by the duration. -/
theorem lower (p : Pole) (d : ℝ) : p - d⁺ • S.pole ≤ p :=
  sub_le_self _ (S.depth_nonneg _)

/-- The sector slot with pole h and duration d. -/
def pane (h d : ℝ) := Pane.sector S.v S.U (-h) (-h + d)

@[simp] theorem pane_region (h d) : (S.pane h d).region = S.U := Pane.sector_region ..

@[simp] theorem pane_hi (h d) (x : PlaceOver S.v) :
    (S.pane h d).hi x.lab = h := by simp [pane]

theorem pane_lo (h d) : S.At (S.pane h d).lo (h - d⁺) := by
  intro x hx
  rw [pane, Pane.sector_lo_lab _ _ _ _ hx]
  simp only [posPart_def]; grind

theorem pane_τ (h d) : S.At (S.pane h d).τ h := fun x _ => by simp

@[simp] theorem pane_depth (h d) : (S.pane h d).depth = d⁺ • S.pole := by
  rw [pane, Pane.sector_depth, add_sub_cancel_left]

variable {S}

theorem At.below (a : S.At p h) : S.Below p h := fun x hx => (a x hx).le

theorem At.sup (a : S.At p h) (b : S.At q h) : S.At (p ⊔ q) h :=
  fun x hx => by simp [a x hx, b x hx]

theorem Below.sup (a : S.Below p h) (b : S.Below q h) : S.Below (p ⊔ q) h :=
  fun x hx => sup_le (a x hx) (b x hx)

theorem Below.mono (a : S.Below q h) (le : p ≤ q) : S.Below p h :=
  fun x hx => (le _).trans (a x hx)

theorem Below.raise (a : S.Below p h) (le : h ≤ h') : S.Below p h' :=
  fun x hx => (a x hx).trans le

theorem Below.at_sup (a : S.Below p h) (b : S.At q h) : S.At (p ⊔ q) h :=
  fun x hx => by rw [Pole.sup_apply, b x hx, sup_eq_right.mpr (a x hx)]

theorem At.add (a : S.At p h) (b : S.At q h') : S.At (p+q) (h+h') :=
  fun x hx => by simp [a x hx, b x hx]

theorem At.sub (a : S.At p h) (b : S.At q h') : S.At (p-q) (h-h') :=
  fun x hx => by simp [a x hx, b x hx]

theorem Below.exists_ge (a : S.Below p h) : ∃ q ≥ p, S.At q h :=
  ⟨_, le_sup_left, a.at_sup (S.at_pole h)⟩

theorem Below.pane (a : S.Below p h) (d) : (S.pane h d).Below p := by
  intro x hx
  rw [S.pane_region] at hx
  rw [S.pane_hi]
  exact a x hx

theorem At.matches (a : S.At p h) (d) : (S.pane h d).Matches p := by
  intro x hx
  have hx := (S.pane h d).mem_region _ hx
  rw [S.pane_region] at hx
  rw [S.pane_hi]
  exact a x hx

theorem Below.blind (a : S.Below p (h - d⁺)) : (S.pane h d).Blind p := by
  intro x hx
  have hx := (S.pane h d).mem_region _ hx
  rw [S.pane_region] at hx
  rw [S.pane_lo h d x hx]
  exact a x hx

variable (S)

theorem canMove {k : Pole} (a : S.Below k (h' - h))
    (b : S.Below k ((h'-d') - (h-d))) :
    (S.pane h d).CanMove k (S.pane h' d') where
  sub := by simp
  hi := by
    simp only [pane_region, pane_hi]
    intro x hx
    linarith [a x hx]
  lo := by
    simp only [pane_region]
    intro x hx
    rw [S.pane_lo h d x hx, S.pane_lo h' d' x hx]
    have := a x hx
    have := b x hx
    simp only [posPart_def]; grind

theorem canMove_zero (hh : h ≤ h') (hl : h-d ≤ h'-d') :
    (S.pane h d).CanMove 0 (S.pane h' d') :=
  S.canMove (fun _ _ => sub_nonneg.mpr hh) (fun _ _ => sub_nonneg.mpr hl)

end Sector
end

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]

structure Theatre (_P : ProCompletion C) extends Stage C where
  binary : Rect.Binary 0 W.toFunctor
  factor : ℝ
  factor_nonneg : 0 ≤ factor
  len_obj (p) : len (W.obj p) = p.width⁺ * factor

namespace Theatre

variable {P : ProCompletion C} (T : Theatre P)
variable {S : Sector} {p q : Pole} {h d h' d' : ℝ}

/-- Read a section on a slot. -/
abbrev pread (S : Sector) (h d : ℝ) (p : Pole) : T.W.obj p ⟶ T.W.obj (S.pane h d).τ :=
  (S.pane h d).read T.W.toFunctor p

theorem len_pane (S : Sector) (h d) :
    len (T.W.obj (S.pane h d).τ) = d⁺ * (S.width * T.factor) := by
  rw [T.len_obj, Pane.width_τ, S.pane_depth, Pole.width_smul,
    posPart_eq_self.mpr (mul_nonneg (posPart_nonneg _) S.width_nonneg), mul_assoc]

private theorem epi_pread (a : S.At p h) (hw : d⁺ * S.width ≤ p.width) :
    Epi (T.pread S h d p) := by
  have ⟨_,_,e⟩ := Lens.read_ses T.binary (a.matches d).lens (by simpa)
  exact epi_of_epi_fac (h := 𝟙 (T.W.obj (S.pane h d).τ)) e.rr

private theorem mono_pread (a : S.At p h) (hw : p.width ≤ d⁺ * S.width) :
    Mono (T.pread S h d p) := by
  have : IsSplitMono (T.pread S h d p) := Lens.read_splitMono T.binary (a.matches d).lens (by simpa)
  infer_instance

open Subobject

private theorem incl_pread (le : p ≤ q) (a : S.Below q h) (d) :
    T.W.incl le ≫ T.pread S h d q = T.pread S h d p :=
  Pane.go_read T.binary (a.pane d).fits le

private theorem kernel_pread (a : S.At p h) (d) :
    kernelSubobject (T.pread S h d p) = T.W.cut (S.lower p d) := by
  have le : T.W.cut (S.lower p d) ≤ kernelSubobject (T.pread S h d p) := by
    rw [Sheet.cut_eq_image, image_le_kernel_iff, T.incl_pread _ a.below]
    exact Pane.read_zero T.binary (a.sub (S.at_pole _)).below.blind
  rcases le_total p.width (d⁺ * S.width) with hw|hw
  · exact le_antisymm ((kernel_eq_bot_iff.mpr (T.mono_pread a hw)).le.trans bot_le) le
  have := T.epi_pread a hw
  refine (eq_of_le_of_size_eq le ?_).symm
  rw [eq_sub_of_add_eq (size_kernel_add_rk _), rk_of_epi, len_pane, Sheet.size_cut, len_obj, len_obj,
    Pole.width_sub, Pole.width_smul, posPart_eq_self.mpr (sub_nonneg.mpr hw),
    posPart_eq_self.mpr ((mul_nonneg (posPart_nonneg _) S.width_nonneg).trans hw)]
  ring

private theorem kernel_pread_same (a : S.At p h) (hh : h ≤ h') (hl : h-d = h'-d')
    (hd : 0 ≤ d) :
    kernelSubobject (T.pread S h' d' p) = T.W.cut (S.lower p d) := by
  let q := p + (h'-h) • S.pole
  have le : p ≤ q :=
    le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hh) S.pole_nonneg)
  have aq : S.At q h' := by simpa [q] using a.add (S.at_pole (h' - h))
  have hd' : 0 ≤ d' := by linarith
  rw [← T.incl_pread le aq.below, kernel_comp, T.kernel_pread aq, Sheet.pull_cut]
  refine T.W.cut_congr _ _ ?_
  have e : q - d'⁺ • S.pole = p - d⁺ • S.pole := by
    rw [posPart_eq_self.mpr hd', posPart_eq_self.mpr hd, show d' = (h'-h) + d by linarith]
    rw [show q = _ from rfl, add_smul, ← sub_sub, add_sub_cancel_right]
  rw [e, inf_eq_left.mpr (S.lower p d)]

theorem mono_pread_pane (S : Sector) (hh : h ≤ h') (hl : h-d = h'-d') :
    Mono (T.pread S h' d' (S.pane h d).τ) := by
  rw [← kernel_eq_bot_iff]
  rcases le_total d 0 with hd|hd
  · have e : (⊥ : Subobject (T.W.obj (S.pane h d).τ)) = ⊤ :=
      eq_of_le_of_size_eq bot_le (by rw [size_bot, size_top, len_pane, posPart_eq_zero.mpr hd, zero_mul])
    exact bot_unique (e ▸ le_top)
  rw [T.kernel_pread_same (S.pane_τ h d) hh hl hd,
    ← T.kernel_pread (S.pane_τ h d)]
  exact kernel_eq_bot_iff.mpr (T.mono_pread (S.pane_τ h d) (by simp))

theorem epi_pread_pane (S : Sector) (hl : h-d ≤ h-d') :
    Epi (T.pread S h d' (S.pane h d).τ) :=
  T.epi_pread (S.pane_τ h d) (by
    rw [Pane.width_τ, S.pane_depth, Pole.width_smul]
    exact mul_le_mul_of_nonneg_right (posPart_mono (by linarith)) S.width_nonneg)

/-- Slots over a clopen sector, presented by the critical wires. -/
@[expose, instance_reducible]
def run (S : Sector) : Run P where
  slot h d := T.W.obj (S.pane h d).τ
  weight := S.width * T.factor
  weight_nonneg := mul_nonneg S.width_nonneg T.factor_nonneg
  len_slot := T.len_pane S
  move {h d h' d'} _ _ := (S.pane h d).move (S.pane h' d') T.W.toFunctor
  move_id _ _ := Pane.move_self T.binary _
  move_move hh hl hh' hl' :=
    Pane.move_move T.binary (S.canMove_zero hh hl) (S.canMove_zero hh' hl')
  epi_move hl := T.epi_pread_pane S hl
  mono_move hh hl := T.mono_pread_pane S hh hl

theorem run_weight (S) : (T.run S).weight = S.width * T.factor := rfl

/-- Read to a sector slot. -/
@[expose] def read (S : Sector) (h d : ℝ) (p : Pole) :
    T.W.obj p ⟶ (T.run S).slot h d :=
  (S.pane h d).read T.W.toFunctor p

theorem epi_read (a : S.At p h) (hw : d⁺ * S.width ≤ p.width) :
    Epi (T.read S h d p) := T.epi_pread a hw

theorem mono_read (a : S.At p h) (hw : p.width ≤ d⁺ * S.width) :
    Mono (T.read S h d p) := T.mono_pread a hw

theorem kernel_read (a : S.At p h) (d) :
    kernelSubobject (T.read S h d p) = T.W.cut (S.lower p d) :=
  T.kernel_pread a d

theorem read_τ (S : Sector) (h d) :
    T.read S h d (S.pane h d).τ = 𝟙 _ :=
  Pane.read_τ T.binary _

@[reassoc]
theorem incl_read (le : p ≤ q) (a : S.Below q h) (d) :
    T.W.incl le ≫ T.read S h d q = T.read S h d p :=
  T.incl_pread le a d

@[reassoc]
theorem read_move (a : S.Below p h) (hh : h ≤ h') (hl : h-d ≤ h'-d') :
    T.read S h d p ≫ (T.run S).move hh hl = T.read S h' d' p :=
  Pane.read_move T.binary (S.canMove_zero hh hl) (a.pane d)

open Classical in
/-- Read a wire in the Laurent object, when its pole is below h in the sector. -/
def eval (S : Sector) (h : ℝ) (p : Pole) :
    P.i.obj (T.W.obj p) ⟶ (T.run S).L h :=
  if a : S.Below p h then
    (T.run S).lift (fun d => P.i.map (T.read S h d p))
      (fun _ => by rw [← Functor.map_comp, Run.short, T.read_move a])
  else 0

@[reassoc]
theorem eval_π (a : S.Below p h) (d) :
    T.eval S h p ≫ (T.run S).π h d = P.i.map (T.read S h d p) := by
  rw [eval, _root_.dite_eq_left a, Run.lift_π]

@[reassoc]
theorem incl_eval (le : p ≤ q) (a : S.Below q h) :
    P.i.map (T.W.incl le) ≫ T.eval S h q = T.eval S h p := by
  apply (T.run S).hom_ext
  intro d
  rw [Category.assoc, T.eval_π a, T.eval_π (a.mono le), ← Functor.map_comp, T.incl_read le a]

@[reassoc]
theorem eval_incl (a : S.Below p h) (hh : h ≤ h') :
    T.eval S h p ≫ (T.run S).incl hh = T.eval S h' p := by
  apply (T.run S).hom_ext
  intro d
  rw [Category.assoc, Run.incl_π _ _ (sub_le_sub_right hh d),
    T.eval_π_assoc a, T.eval_π (a.raise hh), ← Functor.map_comp, T.read_move a]

theorem mono_eval (hne : S.U ≠ ⊥) (a : S.Below p h) :
    Mono (T.eval S h p) := by
  obtain ⟨q,le,aq⟩ := a.exists_ge
  let d := q.width / S.width
  have hw : q.width ≤ d⁺ * S.width := (div_le_iff₀ (S.width_pos hne)).mp (le_posPart _)
  have := T.mono_read aq hw
  have := mono_of_mono_fac (T.eval_π aq.below d)
  rw [← T.incl_eval le aq.below]
  infer_instance

end Theatre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
