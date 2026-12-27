module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Ledger.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeQuotient

/-!
# Rectangles and gauged lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe u
open Vol Probe Probe.RAb SharedCat QForm
open scoped ENNReal
namespace Ledger

variable {P : Probe.{u}}
attribute [local irreducible] Frac.functor

open RAb.Part

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

section Rect

variable {A B X Y : P.RAb} (u : Rows ι A X)

def rect (D : X.Part) : A.Part := ⨅ i, D.preimage (u.π i)

def split : A ⟶ RAb.pi (fun _ : ι => X) := piLift u.π

instance : IsIso (split u) := by
  refine ⟨u.lift (proj _), ?_, ?_⟩
  · refine u.hom_ext (fun i => ?_)
    rw [Category.assoc, u.lift_π, split, piLift_proj, Category.id_comp]
  · refine pi_ext (fun i => ?_)
    rw [Category.assoc, split, piLift_proj, u.lift_π, Category.id_comp]

variable (D E : X.Part)

theorem rect_apply {U : P.C} (x : A U) :
    rect u D x ↔ ∀ i, D (u.π i x) :=
  iInf_apply ..

theorem rect_split :
    rect u D = (RAb.Part.pi (fun _ => D)).preimage (split u) := by
  ext U x
  rw [rect_apply, preimage_apply, Part.pi_apply]
  rfl

theorem rect_inf : rect u (D ⊓ E) = rect u D ⊓ rect u E := by
  simp only [rect, preimage_inf, iInf_inf_eq]

theorem rect_mono {D E : X.Part} (h : D ≤ E) : rect u D ≤ rect u E :=
  iInf_mono fun _ => preimage_mono _ h

theorem rect_cut (S : Subobject X) : (u.cut S).part = rect u S.part := by
  have : u.cut S = ⨅ i, S.pull (u.π i) := by
    refine eq_of_forall_le_iff fun T => ?_
    simp only [u.le_cut, Subobject.mapsTo_iff_le_pull, le_iInf_iff]
  rw [this, Subobject.part_iInf]
  exact iInf_congr fun _ => Subobject.part_pull ..

theorem rect_bot : rect u ⊥ = ⊥ := by
  simpa only [u.cut_bot, Subobject.part_bot] using (rect_cut u ⊥).symm

theorem h_rect :
    h (rect u D) (rect u E) = Fintype.card ι * h D E := by
  rw [rect_split, rect_split, ← h_image, image_preimage_of_epi, h_pi_finite]
  simp

theorem rect_unit : rect (.unit X) D = D := by
  simp [rect, Rows.unit_π]

variable {u} {v : Rows ι B Y} {f : A ⟶ B} {g : X ⟶ Y}

theorem rect_preimage (w : u.Matches v f g) (D : Y.Part) :
    (rect v D).preimage f = rect u (D.preimage g) := by
  rw [rect, rect, preimage_iInf]
  refine iInf_congr fun i => ?_
  rw [← preimage_comp, w.π, preimage_comp]

theorem rect_image (w : u.Matches v f g) :
    (rect u D).image f = rect v (D.image g) := by
  have c : f ≫ split v = split u ≫ piMap (fun _ => g) := by
    refine pi_ext fun i => ?_
    rw [Category.assoc, split, piLift_proj, w.π]
    ext U x; rfl
  rw [rect_split, rect_split, ← preimage_image_of_mono ((Part.preimage _ _).image f) (split v),
    ← image_comp, c, image_comp, image_preimage_of_epi, image_piMap]

theorem rect_refine {v : Rows κ B X} {w : Rows τ A B} (r : w.Refines u v) :
    rect u D = rect w (rect v D) := by
  obtain ⟨e, he⟩ := r
  ext U x
  simp only [rect_apply]
  rw [← e.forall_congr_right, Prod.forall]
  simp only [← he]
  rfl

end Rect

variable [P.Saturated]

section Gauges

variable {A B : P.RAb} (D : Banach ℝ A) (E : Banach ℝ B)

include E in
theorem closed_kernel (f : A ⟶ B) : D.IsClosed (kernelSubobject f) :=
  (Ban.continuous (X := ⟨_, D⟩) (Y := ⟨_, E⟩) f).isClosed_kernel

theorem inter (f : A ⟶ B) : D.scalar.Inter E.scalar f :=
  Ban.linear (X := ⟨_, D⟩) (Y := ⟨_, E⟩) f

def restrictGauge (f : A ⟶ B) [Mono f] (h : E.IsClosed (imageSubobject f)) :
    Banach ℝ A :=
  E.induced f (by
    unfold Balls.IsClosed at h ⊢
    rw [Subobject.part_mk, ← Subobject.part_image]
    exact h) D.scalar (inter D E f)

end Gauges

structure Frame (X : QForm P) where
  L : Subobject X.generic
  g : Banach ℝ X.arch
  integral : Integral X L
  clean : Clean X

namespace Frame
variable {X Y Z W : QForm P} (b : Frame X)

def canonical (h : Mono X.model.hom) : Frame X :=
  ⟨_, X.finite_arch.banach, Ledger.integral h, Ledger.clean h⟩

abbrev ball (t : ℝ) : X.arch.Part := b.g.ball (Real.exp t)

def sub (i : Y ⟶ X) [Mono i] : Frame Y where
  L := b.L.pull (genericMap i)
  g := restrictGauge Y.finite_arch.banach b.g (archMap i) (by
    have e : ExactPair (archMap i) (archMap (cokernel.π i)) :=
      (ExactPair.cokernel i).map (archFunctor P)
    rw [pair_iff.mp e]
    exact closed_kernel b.g (cokernel i).finite_arch.banach _)
  integral := b.integral.pull i
  clean := b.clean.of_mono i

theorem sub_ball (i : Y ⟶ X) [Mono i] (t) :
    (b.sub i).ball t = (b.ball t).preimage (archMap i) := rfl

theorem sub_L (i : Y ⟶ X) [Mono i] :
    (b.sub i).L = b.L.pull (genericMap i) := rfl

def quotient {q : X ⟶ Y} (hq : Liquid q) : Frame Y :=
  letI := hq.1
  { L := b.L.push (genericMap q)
    g := b.g.quotient (archMap q) (closed_kernel b.g Y.finite_arch.banach _) _
      (inter b.g Y.finite_arch.banach _)
    integral := b.integral.push q
    clean := hq.2 }

theorem onto {q : X ⟶ Y} (hq : Liquid q) (t) :
    (b.ball t).image (archMap q) ≤ (b.quotient hq).ball t :=
  letI := hq.1
  Banach.image_le_quotient _ _ _ _ (inter _ _ _) _

theorem back {q : X ⟶ Y} (hq : Liquid q) (t) :
    (b.quotient hq).ball t ≤ (b.ball (t+1)).image (archMap q) := by
  have := hq.1
  exact Banach.quotient_le_image _ _ _ _ (inter _ _ _) (Real.exp_lt_exp.mpr (lt_add_one t))

variable (u : Rows ι W X)

def rows : Frame W where
  L := (wide u).cut b.L
  g := restrictGauge W.finite_arch.banach (Banach.pi (fun _ => b.g)) (split (high u))
    (by
      have h : Epi (split (high u)) := by infer_instance
      rw [Subobject.image_eq_top_iff.mpr h, Balls.IsClosed, Subobject.part_top]
      exact Balls.closed_top _)
  integral := b.integral.rows u
  clean := b.clean.rows u

theorem rows_L : (b.rows u).L = (wide u).cut b.L := rfl

theorem rows_ball (t) :
    (b.rows u).ball t = rect (high u) (b.ball t) := by
  rw [rect_split]
  ext U x
  rw [preimage_apply, Part.pi_apply]
  exact Banach.pi_ball (fun _ => b.g) _ (split (high u) x)

def box (t : ℝ) : X.generic.Part :=
  b.L.part ⊓ (b.ball t).preimage X.toArch

theorem box_L (t) : b.box t ≤ b.L.part := inf_le_left

theorem box_ball (t) : b.box t ≤ (b.ball t).preimage X.toArch := inf_le_right

theorem box_sub (i : Y ⟶ X) [Mono i] (t) :
    (b.sub i).box t = (b.box t).preimage (genericMap i) := by
  rw [box, sub_L, sub_ball, box, Subobject.part_pull, preimage_inf, ← preimage_comp,
    ← preimage_comp, toArch_naturality]

theorem box_rows (t) : (b.rows u).box t = rect (wide u) (b.box t) := by
  rw [box, rows_L, rows_ball, rect_cut, rect_preimage (matches_toArch u),
    box, rect_inf]

theorem box_mono : Monotone b.box :=
  fun _ _ h => inf_le_inf_left _ (Part.preimage_mono _ (b.g.ball_mono
    (Real.exp_le_exp.mpr h)))

theorem box_exhaust : ⨆ t, b.box t = b.L.part := by
  have e : ⨆ t, b.ball t = ⊤ := by
    apply top_unique
    rw [← b.g.exhaust]
    exact iSup_mono (fun r => b.g.ball_mono (Real.add_one_le_exp r |>.trans' (by linarith)))
  simp only [box, ← inf_iSup_eq, ← preimage_iSup, e, preimage_top, inf_top_eq]

theorem box_minus {r s t : ℝ} (h : Real.exp r + Real.exp s ≤ Real.exp t) :
    b.box r - b.box s ≤ b.box t := by
  rw [Part.sub_le_iff]
  intro U x y hx hy
  refine ⟨b.L.isGroup_part.sub hx.1 hy.1, ?_⟩
  rw [preimage_apply, X.toArch.app_sub]
  exact Part.mono_mem (b.g.ball_mono h)
    (b.g.sub_mem (Real.exp_pos _).le (Real.exp_pos _).le hx.2 hy.2)

abbrev room : Ban ℝ P := ⟨X.arch, b.g⟩

theorem lattice : LCLattice (b.L.push X.toArch) := by
  obtain ⟨F, e, he, _, l⟩ := b.integral
  rw [← l, ← Subobject.push_comp, toArch_naturality, Subobject.push_comp,
    ← Subobject.image_comp, F.toQ.ι_toArch]
  exact F.isForm.lattice.push _

def count (t : ℝ) : ℝ := (h (b.box t) ⊥).toReal

omit [P.Saturated] in
theorem h_im {A B : P.RAb} (f : A ⟶ B) [Mono f] (D : A.Part) :
    h (D.image f) ⊥ = h D ⊥ := by
  rw [h_image, ← image_bot f, preimage_image_of_mono]

theorem box_h (t : ℝ) :
    h (b.box t) ⊥ = h ((b.L.push X.toArch).part ⊓ b.ball t) 0 := by
  have : Mono X.toArch := b.clean
  rw [← h_im X.toArch, box, image_inf_preimage, Subobject.part_push]
  rfl

theorem box_fin (t : ℝ) : h (b.box t) ⊥ ≠ ⊤ := by
  rw [box_h]
  exact LCLattice.count_ne_top b.room b.lattice _

open Filter Topology

theorem small : Tendsto b.count atBot (𝓝 0) := by
  have e : Tendsto (fun t => h (b.box t) ⊥) atBot (𝓝 0) := by
    simp only [box_h]
    have f : b.room.Finite := X.finite_arch
    exact (b.lattice.discrete.limit_inf f.isLC b.lattice.closed).comp Real.tendsto_exp_atBot_nhdsGT
  simpa using! (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp e

theorem pv :
    ∃ d, (∀ t, d ≤ b.count t - m.r X * t) ∧
      Tendsto (fun t => b.count t - m.r X * t) atTop (𝓝 d) := by
  simp only [count, box_h]
  refine ⟨latticeOrigin (b.L.push X.toArch) - b.room.ballOrigin, fun t => ?_, ?_⟩
  · simpa only [Real.log_exp] using!
      LCLattice.lower_count b.room b.lattice (Real.exp_pos t)
  · simpa only [Function.comp_def, Real.log_exp] using!
      (LCLattice.tendsto_count b.room b.lattice).comp Real.tendsto_exp_atTop

/-- Intercept (height is its negative, with centering correction). -/
def d : ℝ := b.pv.choose

theorem lower (t) : b.d ≤ b.count t - m.r X * t :=
  b.pv.choose_spec.1 t

theorem limit : Tendsto (fun t => b.count t - m.r X * t) atTop (𝓝 b.d) :=
  b.pv.choose_spec.2

end Frame

end Ledger

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
