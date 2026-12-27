module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cartier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.ZCocycle

/-!
# The line bundle associated to a Cartier divisor

We glue by the usual Zariski cocycle of ratios of local equations, and
deduce that every Cartier divisor is the divisor of a rational frame.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common.Sch
variable {R : Type} [CommRing R] {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]

public instance : Subsingleton (Equation (X := X) (genericPoint _)) := by
  let p := genericPoint X.scheme.left
  have h (f : X.ff) : RegularFnAt f p := X.stalkFF_generic.2 f
  have z (a : Equation p) : a = 0 := by
    obtain ⟨f,rfl⟩ := eqn_surjective p a
    exact (eqn_zero_iff_regular _).mpr ⟨h _,h _⟩
  exact ⟨fun a b => (z a).trans (z b).symm⟩

namespace Cartier
variable (D : X.Cartier)

def patch (f : X.ffˣ) : X.OpenSub :=
  OpenSub.ofOpens ⟨_, D.isOpen_eq (principal f)⟩

theorem mem_patch (f : X.ffˣ) (x) :
    x ∈ (D.patch f).opens ↔ D x = eqn x f := by
  rw [patch, OpenSub.opens_ofOpens]
  rfl

theorem patch_eta (f) : (D.patch f).contains X.eta := by
  rw [OpenSub.contains_local, support_eta, mem_patch]
  exact Subsingleton.elim ..

def pair_eta (f g) : (D.patch f ⊓ D.patch g).obj.pts X.ff :=
  ⟨X.eta,(OpenSub.contains_inf ..).mpr ⟨D.patch_eta f,D.patch_eta g⟩⟩

/-- Transition f,j = j/f, regular unit on the overlap. -/
theorem exists_transition (f g : X.ffˣ) :
    ∃ u : (D.patch f ⊓ D.patch g).obj.Func,
      (D.patch f ⊓ D.patch g).obj.eval (D.pair_eta f g) u = (g/f).val := by
  apply OpenSub.exists_func_of_regular
  rw [OpenSub.opens_inf]
  rintro p ⟨hf,hg⟩
  apply eqn_nonneg.mp
  rw [eqn_div, ← (D.mem_patch f p).mp hf, ← (D.mem_patch g p).mp hg, sub_self]

def transFn (f g) := (D.exists_transition f g).choose

open LineBundle

variable {p : X.Arg} {f g k : X.ffˣ}

def rat (s : Has D.patch p f) (t : Has D.patch p g) : p :=
  (D.patch f ⊓ D.patch g).obj.eval (f := p.ι)
    ⟨p.x,(OpenSub.contains_inf ..).mpr ⟨s,t⟩⟩ (D.transFn f g)

theorem rat_eta (f g : X.ffˣ) :
    D.rat (p := Arg.of X.eta) (f := f) (g := g)
      (D.patch_eta f) (D.patch_eta g) = (g/f).val :=
  (D.exists_transition f g).choose_spec

theorem trans_id (f) : D.transFn f f = 1 := by
  have h := (D.exists_transition f f).choose_spec
  apply (D.patch f ⊓ D.patch f).eval_eta_injective (D.pair_eta f f).2
  rw [map_one]
  exact h.trans (by rw [div_self']; rfl)

theorem rat_mul (s : Has D.patch p f) (t : Has D.patch p g) (u : Has D.patch p k) :
    D.rat s t * D.rat t u = D.rat s u := by
  let P := D.patch f ⊓ D.patch g ⊓ D.patch k
  have a : P ≤ D.patch f ⊓ D.patch g := inf_le_left
  have b : P ≤ D.patch g ⊓ D.patch k := inf_le_inf inf_le_right le_rfl
  have c : P ≤ D.patch f ⊓ D.patch k := inf_le_inf inf_le_left le_rfl
  have h : (OpenSub.inclusion a).pullFun (D.transFn f g) *
      (OpenSub.inclusion b).pullFun (D.transFn g k) =
        (OpenSub.inclusion c).pullFun (D.transFn f k) := by
    apply P.eval_eta_injective ((OpenSub.contains_inf ..).mpr
      ⟨(D.pair_eta f g).2,D.patch_eta k⟩)
    rw [map_mul, eval_pullFun, eval_pullFun, eval_pullFun]
    change D.rat (p := Arg.of X.eta) (D.patch_eta f) (D.patch_eta g) *
      D.rat (p := Arg.of X.eta) (D.patch_eta g) (D.patch_eta k) =
        D.rat (p := Arg.of X.eta) (D.patch_eta f) (D.patch_eta k)
    rw [rat_eta, rat_eta, rat_eta, mul_comm, ← Units.val_mul, div_mul_div_cancel]
  have z := congrArg (P.obj.eval (f := p.ι) ⟨p.x,(OpenSub.contains_inf ..).mpr
    ⟨(OpenSub.contains_inf ..).mpr ⟨s,t⟩,u⟩⟩) h
  rw [map_mul, eval_pullFun, eval_pullFun, eval_pullFun] at z
  exact z

theorem rat_inv (s : Has D.patch p f) (t : Has D.patch p g) :
    D.rat s t * D.rat t s = 1 := by
  rw [rat_mul, rat, trans_id, map_one]

def cocycle : ZCocycle D.patch where
  g s t := ⟨D.rat s t, D.rat t s, D.rat_inv s t, D.rat_inv t s⟩
  cocycle s t u := Units.ext (D.rat_mul s t u)
  naturality := by
    intro p q h f g s t
    apply Units.ext
    change D.rat (has_map _ h s) (has_map _ h t) = h.φ (D.rat s t)
    rw [rat, rat, ← eval_map_apply h.φ h.base.w]
    exact congrArg (fun x => (D.patch f ⊓ D.patch g).obj.eval x (D.transFn f g))
      (Subtype.ext h.comm.symm)

public theorem exists_div : ∃ (L : LineBundle X) (s : L.RFrame), L.div s = D := by
  obtain ⟨L,⟨u⟩⟩ := D.cocycle.effective (fun x =>
    let ⟨f,e⟩ := eqn_surjective x (D x)
    ⟨f,(D.mem_patch f x).mpr e.symm⟩)
  let frame (f) : L.RFrame := u.frame (p := Arg.of X.eta) (D.patch_eta f)
  have ratio (f) : (frame 1).ratio (frame f) = f := by
    refine (u.ratio (p := Arg.of X.eta) (D.patch_eta 1) (D.patch_eta f)).trans ?_
    exact Units.ext ((D.rat_eta 1 f).trans (by rw [div_one]))
  refine ⟨L,frame 1, Cartier.ext (fun x => ?_)⟩
  obtain ⟨f,e⟩ := eqn_surjective x (D x)
  have s : Has D.patch (Arg.of (X.localPt x)) f :=
    (D.patch f).contains_localPt.mpr ((D.mem_patch f x).mpr e.symm)
  have k : (L.germFF x).frame (u.frame s) = frame f :=
    u.naturality (Arg.hom _ _ (X.map_stalkFF x)) s
  rw [div_apply _ (u.frame s), k, ratio, e]

@[expose] public section

/-- Line bundle associated to a Cartier divisor. -/
def line : LineBundle X := D.exists_div.choose

def ratFrame : D.line.RFrame := D.exists_div.choose_spec.choose

theorem div_ratFrame : D.line.div D.ratFrame = D := D.exists_div.choose_spec.choose_spec

theorem iso_line_iff {L : LineBundle X} :
    Nonempty (L.Iso D.line) ↔ ∃ s : L.RFrame, L.div s = D := by
  constructor
  · rintro ⟨a⟩
    exact ⟨_, (a.symm.div_map D.ratFrame).trans D.div_ratFrame⟩
  · rintro ⟨s,e⟩
    obtain ⟨a,-⟩ := exists_iso_of_div_eq (e.trans D.div_ratFrame.symm)
    exact ⟨a⟩

theorem line_add (E : X.Cartier) :
    Nonempty ((D.line * E.line).Iso (D+E).line) :=
  (iso_line_iff _).mpr ⟨D.ratFrame.mul E.ratFrame,
    by rw [LineBundle.div_mul,div_ratFrame,div_ratFrame]⟩

theorem line_neg : Nonempty ((D.line⁻¹).Iso (-D).line) :=
  (iso_line_iff _).mpr ⟨D.ratFrame.dual, by rw [div_dual, div_ratFrame]⟩

theorem iso_line_principal {L : LineBundle X} (s : L.RFrame) :
    Nonempty (L.Iso D.line) ↔ ∃ f : X.ffˣ, principal f + L.div s = D := by
  rw [iso_line_iff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.ratio s, by rw [← div_smul,t.ratio_smul]⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f • s,div_smul _ _⟩

theorem iso_iff (E : X.Cartier) :
    Nonempty (D.line.Iso E.line) ↔ ∃ f, principal f + D = E := by
  rw [iso_line_principal E D.ratFrame, div_ratFrame]

theorem principal_iff : (∃ f, principal f = D) ↔
    Nonempty ((1 : LineBundle X).Iso D.line) := by
  rw [iso_line_principal D .o,div_o]
  simp

theorem pull_line {Y : Sch R} [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (i : Y ⟶ X) [IsDominant i.scheme.left] :
    Nonempty ((D.line.pull i).Iso (pull i D).line) := by
  rw [iso_line_iff]
  exact ⟨_, ((pull_div i D.ratFrame).symm.trans (congrArg _ D.div_ratFrame))⟩

def sectionsLine : D.line.Section ≃ₗ[R] D.sections :=
  (sectionsEquiv D.ratFrame).trans (LinearEquiv.ofEq _ _ (congrArg _ D.div_ratFrame))

theorem sectionsLine_apply (t : D.line.Section) :
    (D.sectionsLine t).val = D.ratFrame.coord (t.app X.eta) := rfl

/-- Canonical section for an effective Cartier divisor. -/
def canonical (h : 0 ≤ D) : D.line.Section :=
  D.sectionsLine.symm ⟨1,D.one_mem_sections.mpr h⟩

theorem canonical_eta (h : 0 ≤ D) :
    (D.canonical h).app X.eta = D.ratFrame.val := by
  apply D.ratFrame.coord.injective
  rw [← sectionsLine_apply, canonical, LinearEquiv.apply_symm_apply]
  exact D.ratFrame.coord_val.symm

theorem canonical_ne_zero (h : 0 ≤ D) : D.canonical h ≠ 0 := by
  intro e
  have k : D.ratFrame.coord ((D.canonical h).app X.eta) = 1 := by
    rw [canonical_eta, D.ratFrame.coord_val]
  rw [e,Section.zero_app,map_zero] at k
  exact zero_ne_one k

theorem canonical_open (h : 0 ≤ D) (x) :
    x ∈ (D.canonical h).basicOpen.opens ↔ D x = 0 := by
  rw [← Section.basisAt_iff, canonical_eta, ← div_apply_zero, div_ratFrame]

end

end Cartier
end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
