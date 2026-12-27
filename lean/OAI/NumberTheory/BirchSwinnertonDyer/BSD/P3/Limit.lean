module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.CompletionExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Desc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCForm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.LenFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Reduction and length in the limit

`Viewport` chooses the indices and moduli. `realize` takes rational
forms to the length ultralimit; `eval` on rational lattices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Vol Probe SharedCat _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

/-- A limit with moduli tending to infinity. -/
structure Viewport where
  I : Type
  φ : Ultrafilter I
  m : I → ℕ
  high : Tendsto m φ atTop

namespace Viewport

variable (z : Viewport) (P : Probe)

/-- Unit log m. (We don't care what happens at m=0,1.) -/
def unit (i : z.I) : ℝ≥0∞ := ENNReal.ofReal (Real.log (z.m i))

lemma unit_ne_top (i : z.I) : z.unit i ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma unit_pos {i : z.I} (h : 1 < z.m i) : 0 < z.unit i :=
  ENNReal.ofReal_pos.mpr (Real.log_pos (by exact_mod_cast h))

lemma unit_high : Tendsto z.unit z.φ (𝓝 ⊤) :=
  ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp z.high))

/-- Length divided by log m. -/
def U : Ultra (fun _ : z.I => P.RAb) :=
  ⟨z.φ, fun i =>
    { toFun := fun X => elen X / z.unit i
      zero' := fun h => by rw [show elen _ = 0 from (LengthInf.std _).zero' h, ENNReal.zero_div]
      nonneg' := fun _ => bot_le
      iso' := fun e => congrArg (· / _) ((LengthInf.std _).iso' e)
      exact' := fun h => (congrArg (· / _) ((LengthInf.std _).exact' h)).trans ENNReal.add_div }⟩

@[simp] lemma U_u : (z.U P).u = z.φ := rfl

lemma U_L (i) (X) : (z.U P).L i X = elen X / z.unit i := rfl

/-- Reduction functor at modulus m. -/
abbrev reduce (i : z.I) : Form P ⥤ P.RAb :=
  Form.srcFunctor P ⋙ Adic.Red.functor (z.m i)

variable {P} [P.Saturated]

lemma tendsto_length (X : Form P) :
    Tendsto (fun i => (z.U P).L i ((z.reduce P i).obj X))
      z.φ (𝓝 (ENNReal.ofReal (QForm.rank X.toQ))) := by
  let t (i : z.I) := elen (kernel (z.m i • 𝟙 X.src)) / z.unit i
  have h : Tendsto t z.φ (𝓝 0) := by
    have e := ENNReal.Tendsto.const_div z.unit_high (.inr X.isForm.ker)
    rw [ENNReal.div_top] at e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [z.high.eventually (eventually_gt_atTop 0)] with i hi
    exact ENNReal.div_le_div_right (X.torsion_bound _ hi) _
  have k := h.add_const (ENNReal.ofReal (QForm.rank X.toQ))
  rw [zero_add] at k
  apply k.congr'
  filter_upwards [z.high.eventually (eventually_gt_atTop 1)] with i hi
  symm
  rw [U_L]
  change (cokernel (z.m i • 𝟙 X.src)).entropy / _ = _
  rw [X.isForm.index_nat _ (by omega), ENNReal.ofReal_mul X.toQ.dim_arch_nonneg, ENNReal.add_div,
    ← unit, ENNReal.mul_div_cancel_right (z.unit_pos hi).ne' (z.unit_ne_top i)]
  rfl

variable (P)

lemma lands : (z.U P).Lands (z.reduce P) := by
  intro X
  rw [Ultra.bounded_iff, tendsto_nhds_unique ((z.U P).tendsto_piLen _) (z.tendsto_length X)]
  exact ENNReal.ofReal_ne_top

/-- Limit test on integral forms. -/
@[instance_reducible]
def enter : Form P ⥤ (z.U P).UL :=
  (z.U P).into _ (z.lands P)

private lemma red_preserves (C : Type*) [Category* C] [Abelian C] (n : ℕ) :
    PreservesFiniteColimits (Adic.Red.functor (C := C) n) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S h
  obtain ⟨δ,-,-,-,-,ex,epi⟩ := ses_snake h.ses h.ses
    (show (n • 𝟙 _) ≫ S.f = S.f ≫ (n • 𝟙 _) by simp)
    (show (n • 𝟙 _) ≫ S.g = S.g ≫ (n • 𝟙 _) by simp)
  exact ⟨ex.exact,epi⟩

attribute [local instance] red_preserves

local instance (i) : PreservesFiniteColimits (z.reduce P i) :=
  comp_preservesFiniteColimits _ _

instance : PreservesFiniteColimits (z.enter P) := by unfold enter; infer_instance
instance : (z.enter P).Additive := by unfold enter; infer_instance

variable {P}

lemma len_enter (X : Form P) : len ((z.enter P).obj X) = QForm.rank X.toQ := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) (QForm.rank.nonneg' _)]
  exact tendsto_nhds_unique ((z.U P).tendsto_len _) (z.tendsto_length X)

variable (P)

-- Exact by right exactness and preservation of length.
private theorem exact_of_len {C E : Type*} [Category* C] [Abelian C]
    [Category* E] [Abelian E] [Length E] (F : C ⥤ E) [F.Additive] [PreservesFiniteColimits F]
    (h : ∀ S : ShortComplex C, S.ShortExact →
      len (F.obj S.X₂) = len (F.obj S.X₁) + len (F.obj S.X₃)) :
    PreservesFiniteLimits F := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hs
  have k := F.preservesFiniteColimits_iff_forall_exact_map_and_epi
  obtain ⟨ex,epi⟩ := k.mp inferInstance S hs
  refine ⟨ex, (rk_eq_len_source_iff _).mp ?_⟩
  apply add_right_cancel (b := len (F.obj S.X₃))
  rw [← h S hs, ← rk_of_epi (F.map S.g)]
  exact rk_add_rk ex

instance : PreservesFiniteLimits (z.enter P) := by
  apply exact_of_len
  intro S h
  rw [len_enter, len_enter, len_enter]
  exact QForm.rank.exact' (h.map_of_exact (Form.rat P))

lemma inverts : (Form.null P).isoModSerre.IsInvertedBy (z.enter P) := by
  apply Serre.inverts_of_kills
  intro X h
  rw [← len_eq_zero,len_enter]
  exact QForm.rank.zero' ((Form.isZero_toQ_iff X).mpr h)

/-- Limit test on rational integral forms. -/
@[instance_reducible]
def realize : QForm P ⥤ (z.U P).UL :=
  QForm.lift _ (z.inverts P)

instance : PreservesFiniteLimits (z.realize P) := by unfold realize; infer_instance
instance : PreservesFiniteColimits (z.realize P) := by unfold realize; infer_instance
instance : (z.realize P).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {P}

lemma len_realize (X : QForm P) : len ((z.realize P).obj X) = QForm.rank X :=
  z.len_enter X.model

private lemma rk_of_len {C E : Type*} [Category* C] [Abelian C]
    [Category* E] [Abelian E] [Length E] (F : C ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (L : Len C ℝ) (h : ∀ X, len (F.obj X) = L X)
    {X Y : C} (f : X ⟶ Y) :
    rk (F.map f) = L.rk f :=
  ((Length.std _).rk_map F f).trans (h (imageSubobject f))

lemma rk_realize {X Y : QForm P} (f : X ⟶ Y) :
    rk ((z.realize P).map f) = QForm.rank.rk f :=
  rk_of_len _ _ z.len_realize f

lemma realize_map {X Y : Form P} (f : X ⟶ Y) :
    (z.realize P).map (Form.homQ f) =
      (z.U P).arrow _ _ (fun i => Adic.Red.map (z.m i) (Form.srcMap f)) :=
  QForm.lift_map _ (z.inverts P) f

variable (P)

/-- Limit test on rational lattices. -/
@[instance_reducible]
def eval : Lat P ⥤ (z.U P).UL :=
  Lat.toQFunctor P ⋙ z.realize P

instance : (z.eval P).Additive := by unfold eval; infer_instance

variable {P} {X Y : Lat P}

lemma eval_rep (X : Lat P) : ((z.eval P).obj X).rep = fun i => Adic.Red (z.m i) X.disc :=
  rfl

lemma len_eval (X : Lat P) : len ((z.eval P).obj X) = X.arch.dim :=
  z.len_realize X.toQ

lemma rk_eval (f : X ⟶ Y) : rk ((z.eval P).map f) = f.rank :=
  (z.rk_realize f.toQ).trans (Lat.rk_toQ f)

lemma eval_integral (f : X ⟶ Y) (hf : f.Integral) :
    (z.eval P).map f =
      (z.U P).arrow _ _ (fun i => Adic.Red.map (z.m i) (f.disc hf)) := by
  change (z.realize P).map f.toQ = _
  rw [← Lat.homQ_form f hf]
  exact z.realize_map _

instance : (z.eval P).Faithful where
  map_injective {X Y} f g e := by
    apply (Lat.toQFunctor P).map_injective
    rw [← sub_eq_zero, ← (Lat.toQFunctor P).map_sub]
    change (f-g).toQ = 0
    rw [← Lat.rk_eq_zero, Lat.rk_toQ, ← z.rk_eval, (z.eval P).map_sub, e, sub_self, rk_zero]

lemma isIso_realize_nsmul (X : QForm P) (n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 ((z.realize P).obj X)) := by
  rw [← (z.realize P).map_id, ← (z.realize P).map_nsmul]
  have := isIso_nsmul_id n hn X
  infer_instance

/-! ## Prime powers -/

instance : CountablyIncomplete z.φ := ⟨⟨z.m,z.high⟩⟩

instance (P : Probe) : CountablyIncomplete (z.U P).u :=
  inferInstanceAs (CountablyIncomplete z.φ)

/-- Index filter for typical tests along prime powers (`standard.power p`). -/
@[instance_reducible]
def standard : Viewport :=
  ⟨ℕ,Ultrafilter.of atTop,id,tendsto_id.mono_left (Ultrafilter.of_le _)⟩

variable (p : Nat.Primes)

/-- Use prime powers, i.e. z now supplies the *depths*. -/
@[instance_reducible]
def power : Viewport :=
  ⟨z.I,z.φ,fun i => p.val ^ z.m i,(tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt).comp z.high⟩

section Scalar

variable {I : Type} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
  (U : Ultra C)

private def repAction {R : Type*} [Ring R] (A : U.UL)
    (t : ∀ i, R →+* End (A.rep i)) :
    R →+* End A where
  toFun x := U.arrow _ _ (fun i => t i x)
  map_one' := by simp only [map_one]; exact U.arrow_id _
  map_zero' := by simp only [map_zero]; exact U.arrow_zero _ _
  map_add' _ _ := by simp only [map_add]; exact U.arrow_add _ _ _ _
  map_mul' _ _ := by simp only [map_mul]; exact (U.arrow_comp_arrow _ _ _ _ _).symm

private lemma natural_nsmul (n : I → ℕ) {A B : U.UL} (f : A ⟶ B) :
    U.arrow A A (fun i => n i • 𝟙 _) ≫ f = f ≫ U.arrow B B (fun i => n i • 𝟙 _) := by
  symm
  refine U.naturality (𝟭 _) (𝟭 _) (fun X => U.arrow X X (fun i => n i • 𝟙 _)) ?_ f
  intro X Y g
  simp [Ultra.arrow_comp_arrow]

end Scalar

private def residue (A : Type*) [Ring A] (n : ℕ) (h : (p.val ^ n : ℕ) • (1 : A) = 0) :
    ℤ_[p] →+* A :=
  (ZMod.castHom ((CharP.cast_eq_zero_iff A (ringChar A) _).mp
    ((nsmul_one _).symm.trans h)) A).comp (PadicInt.toZModPow n)

private lemma residue_apply (A : Type*) [Ring A] (n : ℕ) (h) (x : ℤ_[p]) :
    residue p A n h x = x.appr n • (1 : A) := by
  rw [residue,RingHom.comp_apply,show PadicInt.toZModPow n x = (x.appr n : ℕ) from rfl,
    map_natCast,nsmul_one]

private def scalarInt (X : QForm P) :
    ℤ_[p] →+* End (((z.power p).realize P).obj X) :=
  repAction _ _ (fun i => residue p _ (z.m i) (Adic.Red.nsmul_id _ X.model.src))

/-- ℚ_p scalars on the values of the prime-power test. -/
@[no_expose] noncomputable def scalar (X : QForm P) :
    ℚ_[p] →+* End (((z.power p).realize P).obj X) :=
  Frac.extendPadic (z.scalarInt p X)
    ((z.power p).isIso_realize_nsmul X _ p.prop.ne_zero)

lemma scalar_coe (X : QForm P) (x : ℤ_[p]) :
    z.scalar p X (x : ℚ_[p]) =
      ((z.power p).U P).arrow _ _ (fun i => x.appr (z.m i) • 𝟙 _) := by
  rw [scalar,Frac.extendPadic_coe]
  unfold scalarInt repAction
  simp only [RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,residue_apply]
  rfl

lemma scalar_comm {X Y : QForm P}
    (f : ((z.power p).realize P).obj X ⟶ ((z.power p).realize P).obj Y) (x : ℚ_[p]) :
    z.scalar p X x ≫ f = f ≫ z.scalar p Y x := by
  refine Frac.commPadic _ _ f (fun y => ?_) x
  rw [scalar_coe,scalar_coe]
  exact natural_nsmul _ _ _

end Viewport
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
