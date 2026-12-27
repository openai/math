module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQDenom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Vol.Lat

open Probe Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

attribute [-simp] End.one_def End.mul_def

variable {P : Probe.{u}} [P.Saturated] (X : Lat P)

/-- Rational span in Λ. -/
def aq : Subalgebra ℚ X.Λ := RatSpan.span X.integral

theorem mem_aq {x : X.Λ} : x ∈ X.aq ↔ ∃ d : ℕ, 0 < d ∧ d • x ∈ X.integral := .rfl

/-- Fixed denominator arithmetic operators. -/
structure AQ where
  val : X.Λ
  property : val ∈ X.aq

def equivAQ : X.AQ ≃ X.aq where
  toFun a := ⟨a.val, a.property⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Ring X.AQ := OpaqueTransfer.ring X.equivAQ
instance : Algebra ℚ X.AQ := OpaqueTransfer.algebra _ X.equivAQ

def aqEquiv : X.AQ ≃ₐ[ℚ] X.aq := OpaqueTransfer.algEquiv _ X.equivAQ

def aqΛ : X.AQ →+* X.Λ := (X.aq.val.comp X.aqEquiv.toAlgHom).toRingHom

@[simp] theorem aqΛ_mk (x : X.Λ) (hx) : X.aqΛ ⟨x, hx⟩ = x := rfl

theorem aqΛ_injective : Function.Injective X.aqΛ :=
  Subtype.val_injective.comp X.equivAQ.injective

@[simp] theorem aqΛ_inj {x y : X.AQ} : X.aqΛ x = X.aqΛ y ↔ x = y :=
  X.aqΛ_injective.eq_iff

@[simp] theorem aqΛ_mem (x : X.AQ) : X.aqΛ x ∈ X.aq := x.property

theorem aqΛ_range : X.aqΛ.range = X.aq.toSubring := by
  ext x
  exact ⟨by rintro ⟨x, rfl⟩; exact x.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

def aAQ : X.A →+* X.AQ :=
  X.aqEquiv.symm.toAlgHom.toRingHom.comp
    (X.toΛ.codRestrict X.aq fun x ↦ RatSpan.cleared_of_mem (X.toΛ_mem_integral x))

@[simp] theorem aqΛ_aAQ (x : X.A) : X.aqΛ (X.aAQ x) = X.toΛ x := rfl

theorem aAQ_injective : Function.Injective X.aAQ :=
  fun _ _ h ↦ X.toΛ_injective (congrArg X.aqΛ h)

@[simp] theorem aAQ_inj {x y : X.A} : X.aAQ x = X.aAQ y ↔ x = y :=
  X.aAQ_injective.eq_iff

/-- Integral operators as subring in AQ. -/
def iAQ : Subring X.AQ := X.integral.comap X.aqΛ


theorem mem_iAQ {x : X.AQ} : x ∈ X.iAQ ↔ X.aqΛ x ∈ X.integral := .rfl

@[simp] theorem aAQ_mem (x : X.A) : X.aAQ x ∈ X.iAQ := x.property

def ofIAQ (x : X.AQ) (hx : x ∈ X.iAQ) : X.A := ⟨X.aqΛ x, hx⟩

@[simp] theorem aAQ_ofIAQ (x : X.AQ) (hx) : X.aAQ (X.ofIAQ x hx) = x := rfl

theorem mem_iAQ_iff {x : X.AQ} : x ∈ X.iAQ ↔ ∃ a : X.A, X.aAQ a = x :=
  ⟨fun hx ↦ ⟨X.ofIAQ x hx, rfl⟩, by rintro ⟨_, rfl⟩; exact X.aAQ_mem _⟩

theorem aAQ_range : X.aAQ.range = X.iAQ :=
  SetLike.ext fun _ ↦ (X.mem_iAQ_iff).symm

theorem clears_iAQ (x : X.AQ) : ∃ d : ℕ, 0 < d ∧ d • x ∈ X.iAQ :=
  let ⟨d, hd, hx⟩ := X.mem_aq.mp (X.aqΛ_mem x)
  ⟨d, hd, by rwa [X.mem_iAQ, map_nsmul]⟩

theorem aAQ_isSpan : RatSpan.IsSpan X.aAQ where
  inj := X.aAQ_injective
  clr x :=
    let ⟨d, hd, hx⟩ := X.clears_iAQ x
    ⟨d, hd, X.ofIAQ _ hx, rfl⟩

def iAQEquiv : X.A ≃+* X.iAQ :=
  { X.aAQ.codRestrict X.iAQ X.aAQ_mem with
    invFun := fun x ↦ X.ofIAQ _ x.property
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }


@[simp] theorem coe_iAQEquiv (x : X.A) : (X.iAQEquiv x : X.AQ) = X.aAQ x := rfl
@[simp] theorem aAQ_iAQEquiv_symm (x : X.iAQ) : X.aAQ (X.iAQEquiv.symm x) = x := rfl

/-! ### Realizations -/

def actAQ : X.AQ →+* End X := X.act.comp X.aqΛ

theorem actAQ_injective : Function.Injective X.actAQ :=
  X.act_injective.comp X.aqΛ_injective

@[simp] theorem act_aqΛ (x : X.AQ) : X.act (X.aqΛ x) = X.actAQ x := rfl

@[simp] theorem actAQ_aAQ (x : X.A) : X.actAQ (X.aAQ x) = X.actA x := rfl

theorem mem_iAQ_act {x : X.AQ} : x ∈ X.iAQ ↔ (X.actAQ x).coeHom.Integral := .rfl

theorem isTame_actAQ (x : X.AQ) : (X.actAQ x).coeHom.IsTame := X.isTame_act _

/-- Archimedean realization. -/
def archAQ : X.AQ →+* End X.arch := X.actArch.comp X.aqΛ

theorem archAQ_injective : Function.Injective X.archAQ :=
  X.actArch_injective.comp X.aqΛ_injective

@[simp] theorem actArch_aqΛ (x : X.AQ) : X.actArch (X.aqΛ x) = X.archAQ x := rfl

@[simp] theorem archAQ_aAQ (x : X.A) : X.archAQ (X.aAQ x) = X.actArchA x := rfl

@[simp] theorem archAQ_inj {x y : X.AQ} : X.archAQ x = X.archAQ y ↔ x = y :=
  X.archAQ_injective.eq_iff


theorem archAQ_coeHom (x : X.AQ) : (X.archAQ x).coeHom = (X.actAQ x).coeHom.arch := rfl

theorem mem_iAQ_arch {x : X.AQ} :
    x ∈ X.iAQ ↔ ∃ g, HasDisc X X (X.archAQ x).coeHom g := .rfl

theorem tame_archAQ (x : X.AQ) : Vol.Tame (X.archAQ x).coeHom :=
  (X.isTame_actAQ x).arch

/-! ### Constructor -/

/-- Effective criterion for being arithmetic with a fixed denominator. -/
structure ArchInAQ (f : X.arch ⟶ X.arch) : Prop where
  tame : Vol.Tame f
  cle : ∃ d : ℕ, 0 < d ∧ ∃ g, HasDisc X X (d • f) g

theorem archInAQ (x : X.AQ) : X.ArchInAQ (X.archAQ x).coeHom where
  tame := X.tame_archAQ x
  cle :=
    let ⟨d, hd, hx⟩ := X.clears_iAQ x
    ⟨d, hd, by rwa [X.mem_iAQ_arch, map_nsmul] at hx⟩

theorem ArchInAQ.rational {X} {f : X.arch ⟶ X.arch} (h : ArchInAQ (P := P) X f) :
    Rational X X f :=
  let ⟨_, hd, _, hg⟩ := h.cle
  rational_of_nsmul hd hg.rational

/-- Build an AQ operator from a tame singleton at ∞ admitting a denominator. -/
def mkAQ (f : X.arch ⟶ X.arch) (hf : X.ArchInAQ f) : X.AQ :=
  let g : X ⟶ X := ⟨f, hf.rational⟩
  have h : ∃ d : ℕ, 0 < d ∧ (d • g).Integral := by
    obtain ⟨d, hd, hf⟩ := hf.cle
    refine ⟨d, hd, ?_⟩
    simpa [Hom.Integral, g] using hf
  have ht : g.IsTame := by
    obtain ⟨_, hd, h⟩ := h
    exact ⟨hf.tame, .of_nsmul hd (.of_integral fun _ ↦ h)⟩
  ⟨X.mkΛ g ht, by simpa [mem_aq, mem_integral] using h⟩

@[simp] theorem archAQ_mkAQ (f) (hf) : X.archAQ (X.mkAQ f hf) = End.coeEnd f := rfl

theorem archInAQ_iff {f : X.arch ⟶ X.arch} :
    X.ArchInAQ f ↔ ∃ x, (X.archAQ x).coeHom = f :=
  ⟨fun hf ↦ ⟨X.mkAQ f hf, rfl⟩, by rintro ⟨_, rfl⟩; exact X.archInAQ _⟩

theorem mem_archAQ_range {x : End X.arch} :
    x ∈ X.archAQ.range ↔ X.ArchInAQ x.coeHom :=
  ⟨by rintro ⟨_, rfl⟩; exact X.archInAQ _, fun hx ↦ ⟨X.mkAQ _ hx, rfl⟩⟩

section
variable {R : Type*} [Ring R] (ρ : R →+* End X.arch)

/-- Action lift via the same criterion. -/
def liftAQ (h : ∀ x, X.ArchInAQ (ρ x).coeHom) : R →+* X.AQ where
  toFun x := X.mkAQ _ (h x)
  map_zero' := X.archAQ_injective (End.coeHom_injective (by simp))
  map_one' := X.archAQ_injective (End.coeHom_injective (by simp))
  map_add' _ _ := X.archAQ_injective (End.coeHom_injective (by simp))
  map_mul' _ _ := X.archAQ_injective (End.coeHom_injective (by simp))

@[simp] theorem archAQ_liftAQ (h) (x : R) : X.archAQ (X.liftAQ ρ h x) = ρ x := rfl

end

/-! ### Plot -/

def plotAQ : Plot X.AQ := (archPlot X.arch).withLocalDenom X.archAQ X.iAQ

variable {I : Type} {b : Budget I}

theorem plotAQ_tame_iff {x : I → X.AQ} :
    X.plotAQ.Tame b x ↔
      (archPlot X.arch).Tame b (fun i ↦ X.archAQ (x i)) ∧ LocalDenom X.iAQ b x := .rfl

theorem plotAQ_tame_iff_weight {x : I → X.AQ} :
    X.plotAQ.Tame b x ↔
      ScaledWeight b.v b.T (fun _ ↦ 0) (fun i ↦ (X.archAQ (x i)).coeHom) ∧
        LocalDenom X.iAQ b x := .rfl

theorem plotAQ_good_iff {m n : I → Shape} {x : CMat X.AQ m n} :
    X.plotAQ.Good b x ↔
      (archPlot X.arch).Good b (fun i ↦ (x i).map X.archAQ) ∧ MatLocalDenom X.iAQ b x :=
  Plot.good_withLocalDenom_iff ..

theorem plotAQ_tame_aAQ_iff {x : I → X.A} :
    X.plotAQ.Tame b (fun i ↦ X.aAQ (x i)) ↔ X.plotA.Tame b x := by
  rw [plotAQ_tame_iff_weight, plotA_tame_iff_weight]
  exact and_iff_left (.integral fun _ ↦ X.aAQ_mem _)

theorem plotAQ_good_aAQ_iff {m n : I → Shape} {x : CMat X.A m n} :
    X.plotAQ.Good b (fun i ↦ (x i).map X.aAQ) ↔ X.plotA.Good b x :=
  ⟨fun h ↦ ⟨h.row, h.col, (X.plotAQ_tame_aAQ_iff).mp h.tame⟩,
   fun h ↦ ⟨h.row, h.col, (X.plotAQ_tame_aAQ_iff).mpr h.tame⟩⟩

theorem plotAQ_tame_of_plot {x : I → X.AQ}
    (h : X.plot.Tame b (fun i ↦ X.aqΛ (x i))) (h' : LocalDenom X.iAQ b x) :
    X.plotAQ.Tame b x :=
  ⟨((X.plot_tame_iff).mp h).weight, h'⟩

theorem plotAQ_tame_const (u : I → ℝ) (x : X.AQ) :
    X.plotAQ.Tame (Budget.basic u) (fun _ ↦ x) := by
  apply X.plotAQ_tame_of_plot (X.plot_tame_const _ _)
  obtain ⟨d, hd, hx⟩ := X.clears_iAQ x
  exact fun _ ↦ ⟨d, hd, fun _ _ ↦ hx⟩

theorem plotAQ_tame_algebraMap (b : Budget I) (q : ℚ) :
    X.plotAQ.Tame b (fun _ ↦ algebraMap ℚ _ q) := by
  apply X.plotAQ_tame_of_plot
  · have hm : X.aqΛ (algebraMap ℚ _ q) = algebraMap ℚ _ q :=
      (X.aq.val.comp X.aqEquiv.toAlgHom).commutes q
    simpa only [hm] using X.plot_tame_algebraMap b q
  · obtain ⟨d, hd, hx⟩ := X.clears_iAQ (algebraMap ℚ _ q)
    exact fun _ ↦ ⟨d, hd, fun _ _ ↦ hx⟩

theorem plotAQ_tame_smul {x : I → X.AQ} (hx : X.plotAQ.Tame b x) (q : ℚ) :
    X.plotAQ.Tame b (fun i ↦ q • x i) := by
  simp only [Algebra.smul_def]
  exact X.plotAQ.mul (X.plotAQ_tame_algebraMap b q) hx

@[instance_reducible]
def aAQHom : PlotHom X.plotA X.plotAQ :=
  .of X.aAQ fun h ↦ (X.plotAQ_tame_aAQ_iff).mpr h

@[instance_reducible]
def archAQHom : PlotHom X.plotAQ (archPlot X.arch) :=
  .of X.archAQ fun h ↦ h.1

@[simp] theorem aAQHom_f : X.aAQHom.f = X.aAQ := rfl
@[simp] theorem archAQHom_f : X.archAQHom.f = X.archAQ := rfl

theorem aAQHom_trans_archAQHom_f :
    (X.aAQHom.trans X.archAQHom).f = X.actArchA := rfl

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
