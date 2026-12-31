module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# Mixed jets with an extra derivative

An estimate regime `PlusTab` controlling one extra derivative, possibly on
selected test points. Applications include charging one spatial derivative
(for divergence of stresses) on selected label regions. The extra direction
should itself be scaled according to its price cut; if that makes it an allowed
thin step at each selected point, the original estimate suffices (`of_thin`).

For spacetime, the extra direction will be spatial; this enhancement obeys
slicing, time basics and integration rules like the original Tab.
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

variable {X : Type}

/-- Narrow the set of test points. -/
abbrev Box.window (b : Box X) (J : Set X) : Box X :=
  { b with test := b.test ∩ J }

omit [Scale] in
theorem Box.Gives.window {b b' : Box X} (h : b.Gives b') {J J' : Set X} (j : J' ⊆ J) :
    (b.window J).Gives (b'.window J') :=
  ⟨h.sub, inter_subset_inter h.test j, h.thin, h.thick⟩

variable {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Tab with the same estimate on a window J for one extra
derivative. We include openness for calculus. The price of the extra
derivative is encoded in the size of the step w. -/
structure PlusTab (b : Box X) (J : Set X) (w : X) (f : X → E) (A : ℝ) : Prop where
  isOpen : IsOpen b.U
  tab : Tab b f A
  extra : Tab (b.window J) (dirDerivWithin univ w f) A

variable {b : Box X} {J : Set X} {w : X} {f g : X → E} {A B : ℝ}

theorem Tab.window (h : Tab b f A) (J : Set X) : Tab (b.window J) f A :=
  ⟨h.reg, h.nonneg, fun _ hx ht => h.pass _ hx ht.1⟩

namespace PlusTab

theorem nonneg (h : PlusTab b J w f A) : 0 ≤ A := h.tab.nonneg

theorem mono (h : PlusTab b J w f A) (hAB : A ≤ B) : PlusTab b J w f B :=
  ⟨h.isOpen, h.tab.mono hAB, h.extra.mono hAB⟩

theorem restrict {b' : Box X} {J' : Set X}
    (h : PlusTab b J w f A) (e : b.Gives b') (ho : IsOpen b'.U) (j : J' ⊆ J) :
    PlusTab b' J' w f A :=
  ⟨ho, h.tab.restrict e, h.extra.restrict (e.window j)⟩

theorem level (h : PlusTab b J w f A) {k : ℕ} (hk : k ≤ b.grade) :
    PlusTab (b.level k) J w f A :=
  h.restrict (.level hk) h.isOpen Subset.rfl

theorem charge [ModelVectorSpace X X₀] [ModelVectorSpace E E₀] {k : ℕ} {v : X} {R : ℝ}
    (h : PlusTab b J v f A) (e : Fee b k w R) :
    PlusTab (b.level k) J v (dirDerivWithin univ w f) (R * A) := by
  refine ⟨h.isOpen, h.tab.charge h.isOpen e, ?_⟩
  have e' : Fee (b.window J) k w R :=
    ⟨e.pos, e.level, fun x hx ht => e.pay x hx ht.1⟩
  exact (h.extra.charge h.isOpen e').congr h.isOpen fun _ hx =>
    (h.tab.reg.regAt (h.isOpen.mem_nhds hx)).dirDerivWithin_comm _ _

theorem of_thin [ModelVectorSpace X X₀] [ModelVectorSpace E E₀]
    (ho : IsOpen b.U) (h : Tab b f A)
    (hw : ∀ x ∈ b.U, x ∈ b.test → x ∈ J → w ∈ b.thin x) :
    PlusTab b J w f A :=
  ⟨ho, h, (h.window J).thin_dirDerivWithin ho fun _ hx ht => hw _ hx ht.1 ht.2⟩

theorem cdr {x} (h : PlusTab b J w f A) (hx : x ∈ b.U) :
    CDR f univ x :=
  (h.tab.reg.regAt (h.isOpen.mem_nhds hx)).cdr

theorem congr (h : PlusTab b J w f A) (e : EqOn g f b.U) : PlusTab b J w g A :=
  ⟨h.isOpen, h.tab.congr h.isOpen e, h.extra.congr h.isOpen fun _ hx =>
    cds_congr_nhds (Filter.eventually_of_mem (h.isOpen.mem_nhds hx) e) [w]⟩

theorem const (ho : IsOpen b.U) (c : E) : PlusTab b J w (fun _ => c) ‖c‖ :=
  ⟨ho, .const _, (Tab.zero.mono (norm_nonneg _)).congr ho fun _ _ => dirDerivWithin_const ..⟩

theorem fst {f : X → E × F} (h : PlusTab b J w f A) :
    PlusTab b J w (fun x => (f x).1) A :=
  ⟨h.isOpen, h.tab.fst, h.extra.fst.congr h.isOpen fun _ hx => (h.cdr hx).dirDerivWithin_fst _⟩

theorem snd {f : X → E × F} (h : PlusTab b J w f A) :
    PlusTab b J w (fun x => (f x).2) A :=
  ⟨h.isOpen, h.tab.snd, h.extra.snd.congr h.isOpen fun _ hx => (h.cdr hx).dirDerivWithin_snd _⟩

variable {ι : Type} [Fintype ι]

theorem apply {f : X → ι → E} (h : PlusTab b J w f A) (i : ι) :
    PlusTab b J w (fun x => f x i) A :=
  ⟨h.isOpen, h.tab.apply i,
    (h.extra.apply i).congr h.isOpen fun _ hx => (h.cdr hx).dirDerivWithin_apply i _⟩

theorem pi {f : X → ι → E} (ho : IsOpen b.U) (hA : 0 ≤ A)
    (h : ∀ i, PlusTab b J w (fun x => f x i) A) :
    PlusTab b J w f A := by
  have hf := Tab.pi hA fun i => (h i).tab
  exact ⟨ho, hf, Tab.pi hA fun i => (h i).extra.congr ho fun _ hx =>
    ((hf.reg.regAt (ho.mem_nhds hx)).cdr.dirDerivWithin_apply i w).symm⟩

section
variable [ModelVectorSpace E E₀]

theorem add (h : PlusTab b J w f A) (j : PlusTab b J w g B) :
    PlusTab b J w (fun x => f x + g x) (max A B) :=
  ⟨h.isOpen, h.tab.add j.tab, (h.extra.add j.extra).congr h.isOpen fun _ hx =>
    (h.cdr hx).dirDerivWithin_add (j.cdr hx) w⟩

theorem neg (h : PlusTab b J w f A) : PlusTab b J w (fun x => - f x) A :=
  ⟨h.isOpen, h.tab.neg, h.extra.neg.congr h.isOpen fun _ hx => (h.cdr hx).dirDerivWithin_neg w⟩

theorem sub (h : PlusTab b J w f A) (j : PlusTab b J w g B) :
    PlusTab b J w (fun x => f x - g x) (max A B) := by
  simp only [sub_eq_add_neg]
  exact h.add j.neg

theorem smul {r : X → 𝓡} (h : PlusTab b J w r A) (j : PlusTab b J w f B) :
    PlusTab b J w (fun x => r x • f x) (A * B) := by
  have t := (h.extra.smul (j.tab.window J)).add ((h.tab.window J).smul j.extra)
  exact ⟨h.isOpen, h.tab.smul j.tab, (t.mono (max_self _).le).congr h.isOpen
    fun _ hx => (h.cdr hx).dirDerivWithin_smul (j.cdr hx) w⟩

end

theorem mul {f g : X → 𝓡} (h : PlusTab b J w f A) (j : PlusTab b J w g B) :
    PlusTab b J w (fun x => f x * g x) (A * B) :=
  h.smul j

end PlusTab

/-! ## Drums -/

variable {d : Drum} {p : Board} {a t : 𝓡}
variable {K : Set AsymptoticVector3} {v : AsymptoticVector3} {f : FieldOn E}
variable [ModelVectorSpace E E₀]

/-- Spacetime version, extra spatial derivative on selected labels. -/
abbrev Extra (d : Drum) (p : Board) (K : Set AsymptoticVector3) (v : AsymptoticVector3) :=
  PlusTab (E := E) (d.box p) (Prod.snd ⁻¹' K) (0, v)

theorem Tab.integrate_window
    (h : Tab ((d.box p).window (Prod.snd ⁻¹' K)) f A)
    (hp : p.OK) (hd : d.OK p) (ha : a ∈ d.span) :
    Tab ((d.box p).window (Prod.snd ⁻¹' K)) (PressureLaw.integrate a f) A := by
  refine ⟨reg_integrate hp h.reg (hd.subset ha), h.nonneg, ?_⟩
  rintro ⟨t, x⟩ hm ⟨ht, hx⟩
  exact Drum.At.integrate hp hd h.reg ha ht hm.2 fun _ hs =>
    h.pass _ ⟨hd.subset hs, hm.2⟩ ⟨hs, hx⟩

namespace PlusTab

theorem integrate (h : Extra d p K v f A)
    (hp : p.OK) (hd : d.OK p) (ha : a ∈ d.span) :
    Extra d p K v (integrate a f) A :=
  ⟨hp.isOpen, h.tab.integrate hp hd ha,
    (h.extra.integrate_window hp hd ha).congr hp.isOpen
      (dirDerivWithin_integrate hp h.tab.reg (hd.subset ha) v)⟩

omit [ModelVectorSpace E E₀] in
theorem slice (h : Extra d p K v f A) (hp : p.OK)
    (ht : t ∈ p.U) (hs : t ∈ d.span) :
    PlusTab (d.spatial p.Ω) K v (slice f t) A := by
  refine ⟨hp.openΩ.isOpen, h.tab.slice ht hs, ?_⟩
  have j : Tab ((d.spatial p.Ω).window K) (PressureLaw.slice (dirDerivWithin univ (0, v) f) t) A :=
    ⟨reg_slice h.extra.reg ht, h.nonneg, fun _ hx hx' =>
      Drum.At.slice (d := d) (h.extra.pass _ ⟨ht, hx⟩ ⟨hs, hx'.2⟩)⟩
  exact j.congr hp.openΩ.isOpen fun x hx =>
    (h.tab.reg.regAt (x := (t, x)) (hp.isOpen.mem_nhds ⟨ht, hx⟩)).dirDerivWithin_right v

theorem interval (h : Extra d p K v f A)
    (hp : p.OK) (hd : d.OK p) (ha : a ∈ d.span) (ht : t ∈ d.span) :
    PlusTab (d.spatial p.Ω) K v (interval a t f) A :=
  (h.integrate hp hd ha).slice hp (hd.subset ht) ht

omit [ModelVectorSpace E E₀] in
theorem of_slice (hp : p.OK) (hf : RegularOn f p.dom) (hA : 0 ≤ A)
    (h0 : ∀ t ∈ d.span, d.pace t = ∅)
    (h : ∀ t ∈ d.span, t ∈ p.U →
      PlusTab (d.spatial p.Ω) K v (PressureLaw.slice f t) A) :
    Extra d p K v f A := by
  refine ⟨hp.isOpen, Tab.of_slice hp hf hA h0 (fun t ht hu => (h t ht hu).tab), ?_⟩
  have hr : RegularOn (dirDerivWithin univ (0, v) f) p.dom := hf.cds_univ hp.isOpen [(0, v)]
  refine ⟨hr, hA, ?_⟩
  rintro ⟨t, x⟩ hm ⟨ht, hx⟩
  refine Drum.At.of_spatial (d := d) (hr.regAt (hp.isOpen.mem_nhds hm)) (h0 t ht) ?_
  have e : EqOn (PressureLaw.slice (dirDerivWithin univ (0, v) f) t)
      (dirDerivWithin univ v (PressureLaw.slice f t)) p.Ω :=
    fun y hy => ((hf.regAt (x := (t, y)) (hp.isOpen.mem_nhds ⟨hm.1, hy⟩)).dirDerivWithin_right v).symm
  exact ((h t ht hm.1).extra.congr hp.openΩ.isOpen e).pass _ hm.2 ⟨trivial, hx⟩

omit [ModelVectorSpace E E₀] in
theorem static {g : AsymptoticVector3 → E} (h : PlusTab (d.spatial p.Ω) K v g A)
    (hp : p.OK) :
    Extra d p K v (fun x => g x.2) A := by
  refine ⟨hp.isOpen, h.tab.static, ?_⟩
  have j : Tab ((d.box p).window (Prod.snd ⁻¹' K)) (fun x => dirDerivWithin univ v g x.2) A :=
    ⟨h.extra.reg.liftRight, h.nonneg, fun _ hm ht =>
      Drum.At.static (d := d) (h.extra.pass _ hm.2 ⟨trivial, ht.2⟩)⟩
  apply j.congr hp.isOpen
  rintro ⟨t, x⟩ hm
  exact ((h.tab.static.reg.regAt (hp.isOpen.mem_nhds hm)).dirDerivWithin_right v).symm

end PlusTab

/-! ## Three-dimensional vectors and matrices -/

namespace PlusTab

variable {M N : X → AsymptoticMatrix3} {u z : X → AsymptoticVector3}

theorem entry (h : PlusTab b J w M A) (i j : Fin 3) :
    PlusTab b J w (fun x => M x i j) A :=
  ((show PlusTab b J w (fun x i => M x i) A from h).apply i).apply j

theorem vec (h : ∀ i, PlusTab b J w (fun x => u x i) A) :
    PlusTab b J w u A :=
  pi (h 0).isOpen (h 0).nonneg h

theorem mat (h : ∀ i j, PlusTab b J w (fun x => M x i j) A) :
    PlusTab b J w M A :=
  pi (h 0 0).isOpen (h 0 0).nonneg (fun i => vec (h i))

theorem sum3 {f : X → AsymptoticVector3} (h : ∀ i, PlusTab b J w (fun x => f x i) A) :
    PlusTab b J w (fun x => ∑ i, f x i) A := by
  simp only [Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).mono (by rw [max_self, max_self])

theorem col (h : PlusTab b J w M A) (j) :
    PlusTab b J w (fun x => (M x).col j) A :=
  vec (fun i => h.entry i j)

theorem transpose (h : PlusTab b J w M A) :
    PlusTab b J w (fun x => (M x)ᵀ) A :=
  mat (fun i j => h.entry j i)

theorem dot (h : PlusTab b J w u A) (j : PlusTab b J w z B) :
    PlusTab b J w (fun x => u x ⬝ᵥ z x) (A * B) :=
  sum3 (fun i => (h.apply i).mul (j.apply i))

theorem mulVec (h : PlusTab b J w M A) (j : PlusTab b J w u B) :
    PlusTab b J w (fun x => M x *ᵥ u x) (A * B) :=
  vec fun i => (h.transpose.col i).dot j

theorem matMul (h : PlusTab b J w M A) (j : PlusTab b J w N B) :
    PlusTab b J w (fun x => M x * N x) (A * B) :=
  mat fun i a => (h.transpose.col i).dot (j.col a)

theorem adjugate (h : PlusTab b J w M A) :
    PlusTab b J w (fun x => (M x).adjugate) (A ^ 2) := by
  refine mat (fun i j => ?_)
  simp only [adjugate_entry, sq]
  exact (((h.entry _ _).mul (h.entry _ _)).sub ((h.entry _ _).mul (h.entry _ _))).mono
    (max_self _).le

end PlusTab

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
