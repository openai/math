module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AnalyticPadding
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Patch
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra


open OAI.Analysis.AsymptoticField GaugeSpace
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

/-!
## Pricing symbols from the outer ledger
-/

section

open SymbolAlgebra MovingDomain Set
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

local notation "ST" => 𝓡 × AsymptoticVector3

variable {w : World I}

omit [Fintype I] in
theorem loops_aside {E : Type} (w : World I) (f : ST → E) : w.Loops (aside f) :=
  fun _ _ _ => by simp [aside, ea]

namespace Pantry.Patch

variable {l : Pantry w} {L : MovingDomain.Ledger AsymptoticVector3} {stars}
variable (h : l.Patch L stars)
include h

theorem sub : l.ledger.sheet.Sub (Ledger.turn L w.da) := by
  rw [h.ledger]
  exact ⟨h.theater.turn_dom, fun _ => Subset.rfl⟩

theorem day_sub (t) : (l.ledger.day t).sheet.Sub ((Ledger.turn L w.da).day t) := by
  rw [h.ledger]
  exact ⟨fun _ hp => ⟨h.theater.turn_dom hp.1, hp.2⟩, fun _ => Subset.rfl⟩

theorem cameo_sub {s} (hs : s ∈ stars) : (w.cameo s).dom ⊆ (s.turn I).dom := by
  intro x hx
  refine ⟨?_, trivial⟩
  rw [h.theater.epoch.dom hs]
  exact h.theater.sub ⟨h.theater.start, hx.1⟩

theorem lit {E : Type} [AddCommGroup E] [Module 𝓡 E] {f : Pt I → E}
    (hf : ∀ s ∈ stars, Lit (s.turn I) f) : ∀ s ∈ l.stars, Lit s f := by
  rw [h.stars_eq]
  rintro _ ⟨s, hs, rfl⟩
  intro x hx
  exact hf s hs (h.cameo_sub hs hx)

/-- Ready, based on equality anywhere on the inner workspace. -/
theorem ready {g : w.Sym} {f : Pt I → 𝓡} (ht : l.tame g)
    (he : EqOn (fun p => g (w.here p)) f w.S)
    (hf : MovingDomain.HasLineExtensionBound (Ledger.turn L w.da) f)
      (hl : ∀ s ∈ stars, Lit (s.turn I) f) :
    l.Ready g := by
  rw [← h.ok.dom] at he
  exact {
    tame := ht
    filed := (hf.restrict h.sub).congr he
    lit := fun s hs =>
      (h.lit hl s hs).congr (h.ok.epoch.stable hs)
        (he.mono (h.ok.epoch.fit hs).sub)
  }

variable [PantryAPI] {a b : ℤ} {p : ℝ}

theorem test {g : w.Sym} {f : Pt I → 𝓡} (ht : l.tame g)
    (he : EqOn (fun p => g (w.here p)) f w.S)
    (hf : MovingDomain.HasLineExtensionBound (Ledger.turn L w.da) f)
      (hl : ∀ s ∈ stars, Lit (s.turn I) f)
    (hd : ∀ t ∈ w.U, MovingDomain.LineExtensionBound
      ((Ledger.turn L w.da).day t) f (l.price a b p t)) :
    (l.stock.test a b).B g p :=
  h.ok.kit.test.mpr {
    toReady := h.ready ht he hf hl
    day := fun t htu =>
      ((hd t htu).restrict (h.day_sub t)).congr fun _ hp => he (h.ok.dom ▸ hp.1)
  }

section

variable {E E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [IsUltrametricDist E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem nice {f : Pt I → E} (hf : MovingDomain.HasLineExtensionBound (Ledger.turn L w.da) f)
    (hl : w.Loops f) : w.Nice f :=
  h.ok.kit.nice (hf.restrict h.sub) hl

theorem nice_aside {f : ST → E} (hf : MovingDomain.HasLineExtensionBound L f) : w.Nice (aside f) :=
  h.nice (Filed.aside (h := hf) _) (loops_aside _ _)

end

/-! ### Angle-independent inputs -/

variable (tame : ∀ f, (∀ k, A.Indep k f) → l.tame f)
include tame

theorem test_aside {g : w.Sym} {f : ST → 𝓡}
    (he : EqOn (fun p => g (w.here p)) (aside f) w.S)
    (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f)
    (hd : ∀ t ∈ w.U, MovingDomain.LineExtensionBound (L.day t) f (l.price a b p t)) :
    (l.stock.test a b).B g p :=
  h.test (tame g (h.ok.world.indep_of_aside he)) he (Filed.aside (h := hf) _)
    (fun s hs => (hl s hs).aside)
    (fun t ht => Loan.aside (h := (hd t ht)) _)

theorem columns_aside {g : Mat3 w.Sym} {f : ST → AsymptoticMatrix3}
    (he : EqOn (fun p => A.mat (w.here p) g) (aside f) w.S)
    (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f)
    (hd : ∀ t ∈ w.U, ∀ j, MovingDomain.LineExtensionBound (L.day t) (fun x => (f x).col j)
      (l.price (1 + LayerSplice.tilt j) b p t)) :
    (l.stock.columns b).B g p :=
  fun i j => h.test_aside tame (fun _ hp => congrArg (fun M => M i j) (he hp))
    (hf.loan.entry i j).filed (fun s hs => (hl s hs).entry i j)
    (fun t ht => (hd t ht j).apply i)

end Pantry.Patch
end

/-!
## Pricing padded symbols from the inner ledger
-/

section

open SymbolAlgebra MovingDomain Set
open scoped FastCol

variable [Scale]

section

variable {X X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A loan may be used on a different domain if the function vanishes there
off the old domain. Needs NI to hold, otherwise no compatibility required. -/
theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Loan.relend
    {L M : MovingDomain.Ledger X} {f : 𝓡 × X → Y} {A : ℝ}
    (h : MovingDomain.LineExtensionBound L f A) (hl : L.OK) (hm : M.OK)
    (ht : M.clock = L.clock) (hc : M.cap = L.cap)
    (hn : NearlyInternalOn f M.dom) (he : ∀ p ∈ M.dom, p ∉ L.dom → f p = 0) :
    MovingDomain.LineExtensionBound M f A := by
  exact h.refill hl.sheet hm.sheet (fun _ _ _ => by simp [Ledger.sheet, ht, hc]) hn he

end

variable {I : Type} [Fintype I] [DecidableEq I] {w : World I}

namespace Pantry

/-- Charge on the *outer* ledger (with angles). -/
structure Paid {E E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (l : Pantry w) (L : MovingDomain.Ledger AsymptoticVector3)
      (stars : Set (Sky AsymptoticVector3)) (a b : ℤ)
    (f : Pt I → E) (p : ℝ) : Prop where
  lit : ∀ s ∈ stars, Lit (s.turn I) f
  day : ∀ t ∈ w.U, MovingDomain.LineExtensionBound ((Ledger.turn L w.da).day t) f (l.price a b p t)
  loan : 0 ≤ b → 0 ≤ a + b → MovingDomain.LineExtensionBound (Ledger.turn L w.da) f (Real.exp p)

variable {l : Pantry w} {L M : MovingDomain.Ledger AsymptoticVector3}
  {stars : Set (Sky AsymptoticVector3)} {a b : ℤ} {p : ℝ}

theorem Paid.pi {E E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {ι : Type} [Fintype ι] {f : Pt I → ι → E}
    (hf : ∀ i, l.Paid L stars a b (fun p => f p i) p) :
    l.Paid L stars a b f p where
  lit _ hs := Lit.pi fun i => (hf i).lit _ hs
  day _ ht := LineExtensionBound.pi (Real.exp_pos _).le fun i => (hf i).day _ ht
  loan hb hab := LineExtensionBound.pi (Real.exp_pos _).le fun i => (hf i).loan hb hab

private theorem Paid.mat {f : Pt I → AsymptoticMatrix3}
    (hf : ∀ i j, l.Paid L stars a b (fun p => f p i j) p) :
    l.Paid L stars a b f p :=
  Paid.pi fun i => Paid.pi (hf i)

namespace Patch

variable (h : l.Patch L stars)
include h

theorem lit_pad {f : w.Sym} (hf : l.Ready f) :
    ∀ s ∈ stars, Lit (s.turn I) (w.pad f) := by
  intro s hs x _ d hd
  have hs' : w.cameo s ∈ l.stars := h.stars_eq ▸ mem_image_of_mem _ hs
  have hs'' := h.ok.epoch.stable hs'
  by_cases hx : x ∈ (w.cameo s).dom
  · exact (hf.lit _ hs' hx hd).congr fun _ hp =>
      w.pad_apply _ (hs''.maps hx hd hp).2.1
  · refine (Glow.const 0).congr fun p hp => w.pad_of_notMem _ ?_
    intro e
    have hx' : ((w.cameo s).line x d p).2 ∈ (w.cameo s).dom := ⟨e, trivial⟩
    have hd' : ‖-(p.2 * d)‖ < (w.cameo s).color.width := by
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp.2.le).trans_lt hd
    exact hx (by simpa [Sky.line] using hs'' hx' hd')

variable (hm : M.OK) (ht : M.clock = L.clock) (hc : M.cap = L.cap)
include hm ht hc

omit hc in
private theorem times {p : Pt I} (hp : p ∈ (Ledger.turn M w.da).dom) : p.1 ∈ w.U := by
  rw [← h.theater.dom, ← ht]
  exact hm.time hp

omit hm ht in
private theorem cap : (Ledger.turn M w.da).cap = l.ledger.cap := by
  simp only [h.ledger, World.inner, Ledger.restrict, Ledger.turn, hc]

omit hm hc in
private theorem clock : (Ledger.turn M w.da).clock = l.ledger.clock :=
  h.ledger ▸ ht

omit ht hc in
private theorem turn_ok : (Ledger.turn M w.da).OK :=
  Ledger.OK.turn hm fun i => (h.theater.da i).ne'

private theorem pay_day {f : w.Sym} (hf : l.Ball a b f p)
    (hn : NearlyInternalOn (w.pad f) (Ledger.turn M w.da).dom) (t) (hu : t ∈ w.U) :
    MovingDomain.LineExtensionBound ((Ledger.turn M w.da).day t) (w.pad f) (l.price a b p t) := by
  have huz : t ∈ (Ledger.turn M w.da).clock.dom := ht.symm ▸ h.theater.dom.symm ▸ hu
  refine Loan.relend ((hf.day t hu).congr ?_)
    (h.ok.epoch.ok.day ((h.clock ht) ▸ huz))
    ((h.turn_ok hm).day huz) (h.clock ht) (h.cap hc) (hn.mono fun _ hx => hx.1) ?_
  · intro x hx
    exact w.pad_apply _ (show x ∈ w.S from h.ok.dom ▸ hx.1).2.1
  · intro x hx hx'
    exact w.pad_of_notMem _ fun hw =>
      hx' ⟨h.ok.dom ▸ (show x ∈ w.S from ⟨h.times hm ht hx.1, hw, trivial⟩),
           h.clock ht ▸ hx.2⟩

variable {J : ℕ} {s : Score w J} (hi : MovingDomain.Inset w.W s.core)
include hi

variable [PantryAPI]

/-- Pad a sealed symbol. Charge it even on different domain. -/
theorem pay_on {f : w.Sym} (hs : s.Seal f)
    (hf : (l.stock.test a b).B f p) : l.Paid M stars a b (w.pad f) p := by
  have kit := h.ok.kit
  have hf' := kit.test.mp hf
  have ni : NearlyInternalOn (w.pad f) (Ledger.turn M w.da).dom :=
    (h.ok.world.reg_pad h.theater.op hi hs).ni.mono fun _ hp =>
      ⟨h.times hm ht hp, trivial⟩
  refine {
    lit := h.lit_pad hf'.toReady
    day := h.pay_day hm ht hc hf' ni
    loan := ?_ }
  intro hb hab
  have flat : l.Ball 0 0 f p :=
    kit.test.mp (kit.stockOK.weaken hf hb (by simpa))
  refine LineExtensionBound.of_days (h.turn_ok hm) (Real.exp_pos _).le ni fun t hu => ?_
  have : t ∈ w.U := h.theater.dom ▸ ht ▸ hu
  simpa [price, weight] using h.pay_day hm ht hc flat ni t this

theorem payM_on {f} (hs : MPred s.Seal f)
    (hf : (l.stock.test a b).mat3.B f p) : l.Paid M stars a b (w.padM f) p :=
  Paid.mat fun i j => h.pay_on hm ht hc hi (hs i j) (hf i j)

omit hm ht hc

theorem payV {f} (hs : VPred s.Seal f)
    (hf : (l.stock.test a b).vec.B f p) : l.Paid L stars a b (w.padV f) p :=
  Paid.pi fun i => h.pay_on h.theater.epoch.ok rfl rfl hi (hs i) (hf i)

theorem payM {f} (hs : MPred s.Seal f)
    (hf : (l.stock.test a b).mat3.B f p) : l.Paid L stars a b (w.padM f) p :=
  h.payM_on h.theater.epoch.ok rfl rfl hi hs hf

end Patch
end Pantry
end

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
