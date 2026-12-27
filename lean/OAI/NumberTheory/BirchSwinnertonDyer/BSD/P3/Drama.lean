module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Bonus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MarketDay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open P2 Refinement Absolute _root_.CategoryTheory CategoryTheory Limits Log SharedCat
open scoped Classical ENNReal

abbrev Block (z : ℝ) (I : Type) := AxBlock (Axis z) I

@[ext] structure Drama (R : Realization) [R.World]
    (z : ℝ) (c p : Nat.Primes) (n : ℕ) where
  program : Scalar (WideLayout (Axis z) Seam (refine_ref_nonneg R p))
    (Plot.any _) ((R.refining z c p).palettePlus n)
  good : program.GoodFrame
  bonus : ∀ {I : Type} [Finite I] (B : Block z I),
    IsProjectiveFrame 0 0 (phaseBonus p).Rule (program.wide B)

attribute [instance] Drama.good

variable {R : Realization} {z : ℝ} {c p : Nat.Primes}

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.drama [R.World] (M : Refinement R z c p) (n : ℕ) :
    Drama R z c p n where
  program := M.fplus n
  good := M.fplus_goodFrame n
  bonus := M.projectiveBonus n

abbrev Cinema (R : Realization) := LengthInf.Fin R.sat.RAb

section
variable (R : Realization) (c : Nat.Primes) (n : ℕ)

def cw : ℝ := Real.log c * n

theorem cw_eq : cw c n = Real.log (c.val ^ n : ℕ) := by
  simp [cw, Real.log_pow, mul_comm]

theorem cw_nonneg : 0 ≤ cw c n :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast c.2.one_lt.le)) (by positivity)

def price (I : Type) [Fintype I] := cw c n / R.b ^ Fintype.card I

theorem price_nonneg (I : Type) [Fintype I] : 0 ≤ price R c n I :=
  div_nonneg (cw_nonneg ..) (pow_nonneg R.b_pos.le _)

theorem elen_Wmod : elen (R.Wmod (c.val ^ n)) = ENNReal.ofReal (cw c n) := by
  rw [cw_eq]; exact R.entropy_Wmod _

abbrev W : Cinema R := ⟨R.Wmod (c.val ^ n), (elen_Wmod ..).trans_ne ENNReal.ofReal_ne_top⟩

@[simp] theorem len_W : len (W R c n) = cw c n :=
  (congrArg ENNReal.toReal (elen_Wmod ..)).trans (ENNReal.toReal_ofReal (cw_nonneg ..))

end

namespace Drama

variable [R.World] {n : ℕ} {I : Type} [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

/-- Measured matrix sheaf. -/
def X : Sh I (T I p) R.sat.RAb :=
  (Sh.push (R.apply _ _)).obj (A.program.mat B)

theorem eco : Eco (A.X B) (price R c n I) := by
  let F := R.apply (c.val ^ n) ((R.refining z c p).palettePlus n B.s)
  refine ⟨(A.program.isSheaf B).push F,
    Priced.of_weigh ((A.program.frame B).push F) F ?_
      (fun d _ => ⟨(Sh.Γpush F _).app d⟩),
    ((A.bonus B).frame_matrix (atlas _)).push F,
    price_nonneg ..⟩
  have e : mass (ordinary (RefinedPole p) R.ref) = R.b :=
    (RefinesPole.mass_ordinary _).trans R.width_ref
  rw [price, cw_eq, ←e]
  exact R.priced_apply _ A.program (e.symm ▸ R.b_pos) _

theorem sound : Sound (book (A.X B)) (price R c n I) := (A.eco B).sound

theorem duration (s : State p I) :
    elen (s.folio.val (A.X B)) =
      ENNReal.ofReal (price R c n I * ∏ i, (s.rim i).wd) :=
  (A.eco B).length s.tw_good

def obj (s : State p I) : Cinema R :=
  ⟨_, (A.duration B s).trans_ne ENNReal.ofReal_ne_top⟩

theorem len_obj (s : State p I) :
    len (A.obj B s) = price R c n I * ∏ i, (s.rim i).wd :=
  (congrArg ENNReal.toReal (A.duration B s)).trans (ENNReal.toReal_ofReal
    (mul_nonneg (price_nonneg ..) (Finset.prod_nonneg fun _ _ => Rim.wd_nonneg _)))

variable {s t u : State p I}

def arr (h : s ≤ t) : A.obj B s ⟶ A.obj B t :=
  ⟨Folio.restrict (A.X B) (State.folio_mono h)⟩

@[simp]
theorem arr_refl (s : State p I) : A.arr B (le_refl s) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Folio.Sends.res_self _)

@[reassoc]
theorem arr_comp (h : s ≤ t) (k : t ≤ u) :
    A.arr B h ≫ A.arr B k = A.arr B (h.trans k) :=
  ObjectProperty.hom_ext _ (Folio.Sends.res_comp _ _)

def film : State p I ⥤ Cinema R where
  obj := A.obj B
  map f := A.arr B f.le
  map_id := A.arr_refl B
  map_comp _ _ := (A.arr_comp B _ _).symm

end Drama

section

variable {m : ℕ}

def meterUnit (S : Subring (End (R.Wmod m))) :
    (R.apply m S).obj (vunit _) ≅ R.Wmod m :=
  (R.applyReps m S).app (vunit _) ≪≫ (Raw.evaluateFrame (Raw.unit _)).unitIso

variable {S : Subring (End (R.Wmod m))}
variable {I : Type} [Finite I] {T' : Type} [Preorder T']
variable {X : Sh I T' (Obj (RawOver S))}

/-- Measure a vector. -/
def meter (x : Pt X) :
    R.Wmod m ⟶ (Γ ((Sh.push (R.apply m S)).obj X)).obj x.deg :=
  (meterUnit S).inv ≫ (R.apply m S).map x.val.hom ≫ (Sh.Γpush (R.apply m S) X).hom.app x.deg

instance (x : Pt X) [IsIso x.val.hom] : IsIso (meter x) := by
  exact ((meterUnit S).symm ≪≫ (R.apply m S).mapIso (asIso x.val.hom) ≪≫
    (Sh.Γpush (R.apply m S) X).app x.deg).isIso_hom

end

namespace Drama

variable [R.World] {n : ℕ} {I : Type} [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

def ticket :
    R.Wmod (c.val ^ n) ≅ (Γ (A.X B)).obj (.base (ordinary (RefinedPole p) R.ref)) :=
  let i := asIso (meter (A.program.unitPt B)); i


def drop (s : State p I) : (Γ (A.X B)).obj s.tw ⟶ (A.obj B s).obj :=
  (Γmap (QSlot.π (A.X B) s.box.pins)).app s.tw

@[reassoc]
theorem drop_arr {s t} (h : s ≤ t) :
    A.drop B s ≫ (A.arr B h).hom =
      (Γ (A.X B)).map (homOfLE (State.tw_mono h)) ≫ A.drop B t :=
  (Folio.sends (A.X B) (State.folio_mono h)).π_res

instance : IsIso (A.drop B (State.base R p I)) := by
  have t (s : State p I) (h : s.box.pins = []) : IsIso (A.drop B s) := by
    change IsIso ((Γmap (QSlot.π _ s.box.pins)).app s.tw)
    rw [h]
    change IsIso ((Γmap (𝟙 (A.X B))).app s.tw)
    infer_instance
  refine t _ (List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_)
  obtain ⟨i, hi, rfl⟩ := (Row.mem_pins _).mp he
  exact hi

/-- Passive identification. -/
def pass : W R c n ≅ A.obj B (State.base R p I) :=
  let i := asIso (A.drop B (State.base R p I))
  ObjectProperty.isoMk _ (A.ticket B ≪≫ i)

end Drama

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
