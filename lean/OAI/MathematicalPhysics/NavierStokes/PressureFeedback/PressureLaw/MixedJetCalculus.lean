module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
public import OAI.Analysis.AsymptoticField.MixedJet
public import OAI.Tactic.Jets.EstimateJets
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.LinearAlgebra.CrossProduct.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Mixed jet calculus

`Tab`: regularity on a domain plus a uniform mixed-jet estimate (on test region).
Here are restriction and resizing of directions, elementary Tab algebra,
and the specialization to drums (space and time directions). In particular:

* `Tab.of_slice` suffices for drums measuring only spatial derivatives.
* To add temporal directions, one can exploit separate knowledge of the
  material derivative, `Drum.At.of_dot`.
* For suitable drum (`Drum.OK`) a uniform price on a source also suffices
  for its time primitive, `Tab.integrate`. If a short time interval, and only
  charging for spatial directions at output, one can also gain the norm
  of the time difference (`Tab.short_interval`).
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-- A derivative in direction w sends this box to the one with grade k
at price R. To pay, use any thin direction with suitable length,
or also (if k is lower) a thick one. -/
structure Fee {X : Type} [SMul 𝓡 X] (b : Box X) (k : ℕ) (w : X) (R : ℝ) : Prop where
  pos : 0 < R
  level : k ≤ b.grade
  pay : ∀ x ∈ b.U, x ∈ b.test → ∃ c : 𝓡, ‖c‖ = R⁻¹ ∧
    (c • w ∈ b.thin x ∨ (k < b.grade ∧ c • w ∈ b.thick))

/-!
## Core calculus for Tab estimates
-/

section
omit [Scale]

variable {X : Type}

/-- Change box without extra cost, from `b` to `b'`. -/
structure Box.Gives (b b' : Box X) : Prop where
  sub : b'.U ⊆ b.U
  test : b'.test ⊆ b.test
  thin : ∀ x, b'.thin x ⊆ b.thin x
  thick : (b'.thick ⊆ b.thick ∧ b'.grade ≤ b.grade) ∨
    b'.grade = 0 ∨ (∀ x, b'.thick ⊆ b.thin x)

variable {b b' b'' : Box X}

theorem Box.Gives.level {k : ℕ} (hk : k ≤ b.grade) : b.Gives (b.level k) :=
  ⟨Subset.rfl, Subset.rfl, fun _ => Subset.rfl, Or.inl ⟨Subset.rfl, hk⟩⟩

theorem Box.Gives.refl : b.Gives b := level le_rfl

theorem Box.Gives.trans (h : b.Gives b') (g : b'.Gives b'') : b.Gives b'' := by
  refine ⟨g.sub.trans h.sub, g.test.trans h.test,
    fun x => (g.thin x).trans (h.thin x), ?_⟩
  rcases g.thick with ⟨gt, gk⟩ | gz | gt
  · rcases h.thick with ⟨ht, hk⟩ | hz | ht
    · exact Or.inl ⟨gt.trans ht, gk.trans hk⟩
    · exact Or.inr (Or.inl (Nat.eq_zero_of_le_zero (gk.trans hz.le)))
    · exact Or.inr (Or.inr fun x => gt.trans (ht x))
  · exact Or.inr (Or.inl gz)
  · exact Or.inr (Or.inr fun x => (gt x).trans (h.thin x))

end

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

variable {k : ℕ} {x v : X} {f g : X → Y} {A B : ℝ}
variable {b b' : Box X}

open Filter Topology

namespace Tab

theorem cjet (h : Tab b f A) (hx : x ∈ b.U) (ht : x ∈ b.test) :
    JetBound (b.thin x) f x A :=
  (h.pass _ hx ht).cjet

theorem norm (h : Tab b f A) (hx : x ∈ b.U) (ht : x ∈ b.test) :
    ‖f x‖ ≤ A :=
  (h.pass _ hx ht).norm

theorem of_cjet (hk : b.grade = 0) (hf : RegularOn f b.U) (hA : 0 ≤ A)
    (h : ∀ x ∈ b.U, x ∈ b.test → JetBound (b.thin x) f x A) :
    Tab b f A :=
  ⟨hf, hA, fun x hx ht => by rw [hk, MixedJet.zero_iff]; exact h x hx ht⟩

theorem mono (h : Tab b f A) (hAB : A ≤ B) : Tab b f B :=
  ⟨h.reg, h.nonneg.trans hAB, fun _ hx ht => (h.pass _ hx ht).mono hAB⟩

theorem sInf {S : Set ℝ} (ne : S.Nonempty) (h : ∀ p ∈ S, Tab b f p) :
    Tab b f (sInf S) := by
  obtain ⟨p, hp⟩ := ne
  have ne : S.Nonempty := ⟨p, hp⟩
  refine ⟨(h p hp).reg, le_csInf ne (fun q hq => (h q hq).nonneg), fun x hx ht => ⟨?_⟩⟩
  intro vs hv hm
  have jet q hq := ((h q hq).pass x hx ht).jets vs hv hm
  exact ⟨(jet p hp).reg, fun ws hw => le_csInf ne (fun q hq => (jet q hq).bound ws hw)⟩

theorem restrict (h : Tab b f A) (hb : b.Gives b') : Tab b' f A := by
  refine ⟨h.reg.mono hb.sub, h.nonneg, fun x hx ht => ?_⟩
  have p := h.pass _ (hb.sub hx) (hb.test ht)
  rcases hb.thick with ⟨g, k⟩ | z | g
  · exact p.restrict (hb.thin x) g k
  · rw [z, MixedJet.zero_iff]; exact p.cjet.mono_set (hb.thin x)
  · exact .of_cjet p.cjet (hb.thin x) (g x)

theorem level (h : Tab b f A) (hk : k ≤ b.grade) : Tab (b.level k) f A :=
  h.restrict (.level hk)

theorem congr (h : Tab b f A) (hb : IsOpen b.U) (e : EqOn g f b.U) : Tab b g A :=
  ⟨h.reg.congr e, h.nonneg, fun _ hx ht =>
    (h.pass _ hx ht).congr (eventually_of_mem (hb.mem_nhds hx) e)⟩

theorem thin_cds [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] (h : Tab b f A) (hb : IsOpen b.U)
    (vs : List X) (hv : ∀ x ∈ b.U, x ∈ b.test → ∀ v ∈ vs, v ∈ b.thin x) :
    Tab b (cds univ vs f) A :=
  ⟨h.reg.cds_univ hb _, h.nonneg, fun _ hx ht => (h.pass _ hx ht).thin_cds _ (hv _ hx ht)⟩

theorem thin_dirDerivWithin [ModelVectorSpace X X₀]
    [ModelVectorSpace Y Y₀] (h : Tab b f A) (hb : IsOpen b.U)
    (hv : ∀ x ∈ b.U, x ∈ b.test → v ∈ b.thin x) :
    Tab b (dirDerivWithin univ v f) A :=
  h.thin_cds hb [v] (by simpa)

theorem of_succ (hk : b.grade = k + 1) (h : Tab (b.level 0) f A)
    (hd : ∀ v ∈ b.thick, Tab (b.level k) (dirDerivWithin univ v f) A) :
    Tab b f A := by
  refine ⟨h.reg, h.nonneg, fun _ hx ht => ?_⟩
  rw [hk]
  exact .succ (h.cjet hx ht) fun v hv => (hd v hv).pass _ hx ht

theorem const (c : Y) : Tab b (fun _ => c) ‖c‖ :=
  ⟨.const _, norm_nonneg c, fun _ _ _ => .const c⟩

theorem zero : Tab b (fun _ => (0 : Y)) 0 := (const 0).mono norm_zero.le

theorem prod {g : X → Z} (hf : Tab b f A) (hg : Tab b g B) :
    Tab b (fun x => (f x, g x)) (max A B) :=
  ⟨hf.reg.prod hg.reg, le_max_of_le_left hf.nonneg,
    fun _ hx ht => (hf.pass _ hx ht).prod (hg.pass _ hx ht)⟩

theorem fst {f : X → Y × Z} (hf : Tab b f A) : Tab b (fun x => (f x).1) A :=
  ⟨hf.reg.fst, hf.nonneg, fun _ hx ht => (hf.pass _ hx ht).fst⟩

theorem snd {f : X → Y × Z} (hf : Tab b f A) : Tab b (fun x => (f x).2) A :=
  ⟨hf.reg.snd, hf.nonneg, fun _ hx ht => (hf.pass _ hx ht).snd⟩

theorem apply {ι : Type} [Fintype ι] {f : X → ι → Y} (hf : Tab b f A) (i : ι) :
    Tab b (fun x => f x i) A :=
  ⟨hf.reg.apply i, hf.nonneg, fun _ hx ht => (hf.pass _ hx ht).apply i⟩

theorem pi {ι : Type} [Fintype ι] {f : X → ι → Y} (h : 0 ≤ A)
    (hf : ∀ i, Tab b (fun x => f x i) A) : Tab b f A :=
  ⟨.pi fun i => (hf i).reg, h, fun _ hx ht => .pi h fun i => (hf i).pass _ hx ht⟩

section
variable [ModelVectorSpace Y Y₀]

theorem add (hf : Tab b f A) (hg : Tab b g B) :
    Tab b (fun x => f x + g x) (max A B) :=
  ⟨hf.reg.add hg.reg, le_max_of_le_left hf.nonneg,
    fun _ hx ht => (hf.pass _ hx ht).add (hg.pass _ hx ht)⟩

theorem neg (hf : Tab b f A) : Tab b (fun x => - f x) A :=
  ⟨hf.reg.neg, hf.nonneg, fun _ hx ht => (hf.pass _ hx ht).neg⟩

theorem sub (hf : Tab b f A) (hg : Tab b g B) :
    Tab b (fun x => f x - g x) (max A B) :=
  ⟨hf.reg.sub hg.reg, le_max_of_le_left hf.nonneg,
    fun _ hx ht => (hf.pass _ hx ht).sub (hg.pass _ hx ht)⟩

theorem smul {r : X → 𝓡} (hr : Tab b r A) (hf : Tab b f B) :
    Tab b (fun x => r x • f x) (A * B) :=
  ⟨hr.reg.smul hf.reg, mul_nonneg hr.nonneg hf.nonneg,
    fun _ hx ht => (hr.pass _ hx ht).smul (hf.pass _ hx ht)⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → Y} (h : 0 ≤ A)
    (hf : ∀ i ∈ s, Tab b (f i) A) : Tab b (fun x => ∑ i ∈ s, f i x) A := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction f (Tab b · A)
    (fun _ _ u v => (u.add v).mono (max_self _).le) (zero.mono h) hf

end

theorem mul {f g : X → 𝓡} (hf : Tab b f A) (hg : Tab b g B) :
    Tab b (fun x => f x * g x) (A * B) := hf.smul hg

theorem pow {f : X → 𝓡} (hf : Tab b f A) (n : ℕ) :
    Tab b (fun x => f x ^ n) (A ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact (const 1).mono norm_one.le
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem charge {R : ℝ} {w : X} (h : Tab b f A) (ho : IsOpen b.U) (e : Fee b k w R) :
    Tab (b.level k) (dirDerivWithin univ w f) (R * A) :=
  ⟨h.reg.cds_univ ho [w], mul_nonneg e.pos.le h.nonneg,
    fun _ hx ht => (h.pass _ hx ht).charge e.pos e.level (e.pay _ hx ht)⟩

theorem thicken {D : ℝ}
    (h : Tab b f A) (hD : 1 ≤ D) (hu : b'.U ⊆ b.U) (ht : b'.test ⊆ b.test)
    (hp : ∀ x, b'.thin x ⊆ b.thin x)
    (hq : ∀ w ∈ b'.thick, ∀ x, ∃ c : 𝓡, ‖c‖ = D⁻¹ ∧ c • w ∈ b.thin x) :
    Tab b' f (D ^ b'.grade * A) := by
  refine ⟨h.reg.mono hu, mul_nonneg (pow_nonneg (zero_le_one.trans hD) _) h.nonneg,
    fun x hx ht' => .restrict ?_ (hp x) Subset.rfl le_rfl⟩
  induction b'.grade with
  | zero => simpa [MixedJet.zero_iff] using h.cjet (hu hx) (ht ht')
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact ih.promote hD fun w hw => hq w hw x

end Tab

end

/-!
## Matrix and vector operations for Tab

Adapted from `AsymptoticField.MatrixJet`.
-/

namespace Tab

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {P : Box X} {a b : ℝ}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {A : X → Matrix m n E}

theorem rowApply (h : Tab P A a) (i : m) : Tab P (fun y => A y i) a :=
  (show Tab P (fun y i => A y i) a from h).apply i

theorem entry (h : Tab P A a) (i : m) (j : n) : Tab P (fun y => A y i j) a :=
  (h.rowApply i).apply j

theorem of_entry (ha : 0 ≤ a) (h : ∀ i j, Tab P (fun y => A y i j) a) :
    Tab P A a :=
  Tab.pi ha fun i => Tab.pi ha fun j => h i j

theorem transpose (h : Tab P A a) : Tab P (fun y => (A y)ᵀ) a :=
  of_entry h.nonneg fun i j => h.entry j i

theorem col (h : Tab P A a) (j : n) : Tab P (fun y => (A y).col j) a :=
  pi h.nonneg fun i => h.entry i j

end

theorem dot {v w : X → m → 𝓡} (h : Tab P v a) (k : Tab P w b) :
    Tab P (fun y => v y ⬝ᵥ w y) (a * b) :=
  sum (mul_nonneg h.nonneg k.nonneg) fun i _ => (h.apply i).mul (k.apply i)

theorem matMul {A : X → Matrix l m 𝓡} {B : X → Matrix m n 𝓡}
    (h : Tab P A a) (k : Tab P B b) :
    Tab P (fun y => A y * B y) (a * b) :=
  of_entry (mul_nonneg h.nonneg k.nonneg) fun i j => (h.rowApply i).dot (k.col j)

theorem mulVec {A : X → Matrix m n 𝓡} {v : X → n → 𝓡}
    (h : Tab P A a) (k : Tab P v b) :
    Tab P (fun y => A y *ᵥ v y) (a * b) :=
  pi (mul_nonneg h.nonneg k.nonneg) fun i => (h.rowApply i).dot k

theorem vecMulVec {v : X → m → 𝓡} {w : X → n → 𝓡}
    (h : Tab P v a) (k : Tab P w b) :
    Tab P (fun y => Matrix.vecMulVec (v y) (w y)) (a * b) :=
  of_entry (mul_nonneg h.nonneg k.nonneg) fun i j => (h.apply i).mul (k.apply j)

section
variable {A : X → Matrix m m 𝓡}

theorem trace (h : Tab P A a) : Tab P (fun y => (A y).trace) a :=
  sum h.nonneg fun i _ => h.entry i i

theorem det [DecidableEq m] (h : Tab P A a) :
    Tab P (fun y => (A y).det) (a ^ Fintype.card m) :=
  det_price_rule (Tab P) ((Tab.const _).mono norm_one.le)
    mul neg sum h.nonneg h.entry

end

theorem cross {v w : X → AsymptoticVector3} (h : Tab P v a) (k : Tab P w b) :
    Tab P (fun y => crossProduct (v y) (w y)) (a * b) := by
  refine pi (mul_nonneg h.nonneg k.nonneg) fun i => ?_
  simp only [CrossMatrix.cross_product_apply]
  exact (((h.apply _).mul (k.apply _)).sub ((h.apply _).mul (k.apply _))).mono (max_self _).le

theorem adjugate {A : X → AsymptoticMatrix3} (h : Tab P A a) :
    Tab P (fun y => (A y).adjugate) (a ^ 2) := by
  refine of_entry (sq_nonneg _) fun i j => ?_
  simp only [CrossMatrix.adjugate_eq_cross, sq]
  exact ((h.col _).cross (h.col _)).apply j

end Tab

/-! ### Tactic support for pointwise expressions

As with `JetBound`, use `jets` with lambda syntax rather than unapplied
functions (`fun x => f x + g x`, not `f + g`). Sums and construction
of tuples of varying dimension not automatic.
-/

attribute [jet_pred f] Tab
attribute [jet_mono] Tab.mono

namespace Tab

attribute [jet_rule 1100] const
attribute [jet_rule]
  add sub neg mul smul pow prod fst snd dot cross
  transpose col matMul mulVec vecMulVec
  trace det adjugate
attribute [jet_rule low] apply entry rowApply

end Tab

/-!
## Drums: spacetime estimates
-/

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable {b : Board} {d : Drum}
variable {t a e : 𝓡} {x : AsymptoticVector3} {p : Event} {f : FieldOn E} {A : ℝ}

open Filter Topology

theorem reg_slice (hf : RegularOn f b.dom) (ht : t ∈ b.U) : RegularOn (slice f t) b.Ω :=
  hf.holdLeft ht

theorem reg_column (hf : RegularOn f b.dom) (hx : x ∈ b.Ω) :
    RegularOn (fun t => f (t, x)) b.U :=
  hf.holdRight hx

/-! ### Single-point estimates -/

open Drum

private theorem pass_of_slice {P Q : Set AsymptoticVector3} {k : ℕ} (hr : RegularAt f (t, x))
    (h : MixedJet P Q k (slice f t) x A) :
    MixedJet (lift P) (lift Q) k f (t, x) A := by
  refine .of_bound hr fun us vs hu hv l => ?_
  have e {R : Set AsymptoticVector3} {ws : List Event} (hw : ∀ w ∈ ws, w ∈ lift R) :
      (ws.map Prod.snd).map (fun v => ((0 : 𝓡), v)) = ws := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    exact fun w m => Prod.ext (hw w m).1.symm rfl
  rw [← e hu, ← e hv, ← List.map_append, ← hr.cds_right]
  exact h.bound _ _
    (List.forall_mem_map.mpr fun _ m => (hu _ m).2)
    (List.forall_mem_map.mpr fun _ m => (hv _ m).2)
    (by simpa)

theorem Drum.At.slice (h : d.At f (t, x) A) :
    MixedJet (d.thin x) d.thick d.grade (slice f t) x A :=
  h.pull ((RegularAt.const t).prod .id) _
    (fun x => (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    (fun _ hv => Or.inl ⟨rfl, hv⟩)
    (fun _ hv => ⟨rfl, hv⟩)

theorem Drum.At.of_spatial (hr : RegularAt f (t, x)) (h0 : d.pace t = ∅)
    (h : MixedJet (d.thin x) d.thick d.grade (PressureLaw.slice f t) x A) : d.At f (t, x) A :=
  (pass_of_slice hr h).restrict
    (by simp [steps, h0]) Subset.rfl le_rfl

theorem Drum.At.of_dirDerivWithin [ModelVectorSpace E E₀] (hr : RegularAt f (t, x))
    (h : MixedJet (d.thin x) d.thick d.grade (PressureLaw.slice f t) x A)
    (hd : ∀ w ∈ d.pace t, d.At (dirDerivWithin univ (w, 0) f) (t, x) A) :
    d.At f (t, x) A := by
  refine (pass_of_slice hr h).union ?_
  rintro ⟨w, z⟩ ⟨hw, hz⟩
  change z = 0 at hz
  subst z
  exact hd w hw

theorem Drum.At.static {g : AsymptoticVector3 → E}
    (h : MixedJet (d.thin x) d.thick d.grade g x A) :
    d.At (fun p => g p.2) (t, x) A := by
  let L := ContinuousLinearMap.snd 𝓡 𝓡 AsymptoticVector3
  refine h.insert_zero.pull RegularAt.id.snd L
    (fun _ => L.hasFDerivAt) ?_ ?_
  · rintro _ (h | h)
    · exact Or.inr h.2
    · exact Or.inl h.2
  · exact fun _ h => Or.inr h.2

namespace Tab

theorem at_drum (h : Tab (d.box b) f A) (hp : p ∈ b.dom) (ht : p.1 ∈ d.span) :
    d.At f p A :=
  h.pass _ hp ht

theorem of_drum (hr : RegularOn f b.dom) (hA : 0 ≤ A)
    (h : ∀ p ∈ b.dom, p.1 ∈ d.span → d.At f p A) :
    Tab (d.box b) f A :=
  ⟨hr, hA, h⟩

theorem slice (h : Tab (d.box b) f A) (ht : t ∈ b.U) (hs : t ∈ d.span) :
    Tab (d.spatial b.Ω) (slice f t) A :=
  ⟨reg_slice h.reg ht, h.nonneg, fun x hx _ => (h.at_drum (p := (t, x)) ⟨ht, hx⟩ hs).slice⟩

theorem of_slice (hb : b.OK) (hr : RegularOn f b.dom) (hA : 0 ≤ A)
    (h0 : ∀ t ∈ d.span, d.pace t = ∅)
    (h : ∀ t ∈ d.span, t ∈ b.U → Tab (d.spatial b.Ω) (PressureLaw.slice f t) A) :
    Tab (d.box b) f A :=
  of_drum hr hA fun _ hp ht => .of_spatial
    (hr.regAt (hb.isOpen.mem_nhds hp)) (h0 _ ht) ((h _ ht hp.1).pass _ hp.2 trivial)

/-- Time-independent. -/
theorem static {g : AsymptoticVector3 → E} (h : Tab (d.spatial b.Ω) g A) :
    Tab (d.box b) (fun p => g p.2) A :=
  .of_drum h.reg.liftRight h.nonneg fun _ hp _ => .static (h.pass _ hp.2 trivial)

/-- Space-independent. -/
theorem temporal {g : 𝓡 → E} (hg : RegularOn g b.U) (hA : 0 ≤ A)
    (h : ∀ t ∈ d.span, t ∈ b.U → JetBound (d.pace t) g t A) :
    Tab (d.box b) (fun p => g p.1) A := by
  refine ⟨hg.liftLeft, hA, fun p hp ht => ?_⟩
  let L := ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3
  refine (MixedJet.of_cjet (h _ ht hp.1) Subset.rfl Subset.rfl).insert_zero.pull
    RegularAt.id.fst L (fun _ => L.hasFDerivAt) ?_ ?_
  · rintro _ (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · exact fun _ h => Or.inl h.1

end Tab

namespace Drum

/-- Change drum without extra cost. -/
structure Gives (d d' : Drum) : Prop where
  span : d'.span ⊆ d.span
  pace : ∀ t, d'.pace t ⊆ d.pace t
  thin : ∀ x, d'.thin x ⊆ d.thin x
  thick : (d'.thick ⊆ d.thick ∧ d'.grade ≤ d.grade) ∨
    d'.grade = 0 ∨ (∀ x, d'.thick ⊆ d.thin x)

variable {d' : Drum}

theorem Gives.spatial (h : d.Gives d') {Ω} :
    (d.spatial Ω).Gives (d'.spatial Ω) :=
  ⟨Subset.rfl, Subset.rfl, h.thin, h.thick⟩

theorem steps_subset {d d' : Drum} (hp : d'.pace p.1 ⊆ d.pace p.1)
    (hx : d'.thin p.2 ⊆ d.thin p.2) :
    d'.steps p ⊆ d.steps p :=
  union_subset_union (prod_mono Subset.rfl hx) (prod_mono hp Subset.rfl)

theorem Gives.box (h : d.Gives d') : (d.box b).Gives (d'.box b) := by
  refine ⟨Subset.rfl, preimage_mono h.span, fun _ => steps_subset (h.pace _) (h.thin _), ?_⟩
  rcases h.thick with ⟨ht, hk⟩ | z | ht
  · exact Or.inl ⟨prod_mono Subset.rfl ht, hk⟩
  · exact Or.inr (Or.inl z)
  · exact Or.inr (Or.inr fun _ _ g => Or.inl ⟨g.1, ht _ g.2⟩)

end Drum

/-!
## Column calculus and drum estimates for time integrals
-/

open scoped Interval

theorem column_dot (hr : RegularAt f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (dot f (t, x)) t := by
  rw [dot, ← hr.dirDerivWithin_left, dirDerivWithin_one, derivWithin_univ]
  exact hr.holdRight.diff.hasDerivAt

theorem reg_dot (hb : b.OK) (hf : RegularOn f b.dom) : RegularOn (dot f) b.dom :=
  hf.cds_univ hb.isOpen [(1, 0)]

theorem reg_cds_slice (hb : b.OK) (hf : RegularOn f b.dom) (vs : List AsymptoticVector3) :
    RegularOn (fun p => cds univ vs (slice f p.1) p.2) b.dom :=
  hf.sliceCds_right_open hb.isOpen vs

variable [ModelVectorSpace E E₀]

theorem interval_eq_sub (hb : b.OK) {g : FieldOn E} (hg : RegularOn g b.dom)
    (ha : a ∈ b.U) (he : e ∈ b.U) (hx : x ∈ b.Ω)
    (hd : ∀ t ∈ [[a, e]], dot g (t, x) = f (t, x)) :
    interval a e f x = g (e, x) - g (a, x) := by
  have sub := hb.interval.uIcc_subset ha he
  refine intervalIntegral_eq_sub ((reg_column hg hx).ni.mono sub) fun t ht => ?_
  rw [← hd _ ht]
  exact (column_dot (hg.regAt (hb.isOpen.mem_nhds ⟨sub ht, hx⟩))).hasDerivWithinAt

@[simp] theorem interval_same (f : FieldOn E) (a : 𝓡) (x : AsymptoticVector3) :
    interval a a f x = 0 := intervalIntegral_same ..

@[simp] theorem integrate_same (f : FieldOn E) (a : 𝓡) (x : AsymptoticVector3) :
    integrate a f (a, x) = 0 := interval_same ..

section
variable (hb : b.OK) (hf : RegularOn f b.dom) (ha : a ∈ b.U)
include hb hf ha

theorem reg_integrate :
    RegularOn (integrate a f) b.dom := by
  unfold integrate interval
  refine RegularOn.ci ?_ (.const a) RegularOn.id.fst (.of_isOpen hb.isOpen) hb.isOpen.uniqueDiffOn
  exact hf.comp (RegularOn.id.snd.prod RegularOn.id.fst.snd) fun _ hp =>
    ⟨hb.interval.uIcc_subset ha hp.1.1 hp.2, hp.1.2⟩

theorem reg_interval (he : e ∈ b.U) :
    RegularOn (interval a e f) b.Ω :=
  reg_slice (reg_integrate hb hf ha) he

theorem dot_integrate :
    EqOn (dot (integrate a f)) f b.dom := by
  rintro ⟨t, x⟩ hp
  exact (column_dot ((reg_integrate hb hf ha).regAt (hb.isOpen.mem_nhds hp))).unique
    ((hasDerivWithinAt_intervalIntegral hb.interval (reg_column hf hp.2).ni ha hp.1).hasDerivAt
      (hb.openU.isOpen.mem_nhds hp.1))

theorem cds_interval (he : e ∈ b.U)
    (hx : x ∈ b.Ω) (vs : List AsymptoticVector3) :
    cds univ vs (interval a e f) x = intervalIntegral a e (fun t => cds univ vs (slice f t) x) :=
  RegularOn.cds_intervalIntegral_const_open (f := fun y t => f (t, y))
    (hf.swapPair.mono (prod_mono Subset.rfl (hb.interval.uIcc_subset ha he)))
    hb.openΩ.isOpen hx vs

theorem dirDerivWithin_integrate (v : AsymptoticVector3) :
    EqOn (dirDerivWithin univ (0, v) (integrate a f))
      (integrate a (dirDerivWithin univ (0, v) f)) b.dom := by
  rintro ⟨t, x⟩ hp
  have hr := (reg_integrate hb hf ha).regAt (hb.isOpen.mem_nhds hp)
  rw [← hr.dirDerivWithin_right]
  refine (cds_interval hb hf ha hp.1 hp.2 [v]).trans (intervalIntegral_congr fun s hs => ?_)
  have hm : (s, x) ∈ b.dom := ⟨hb.interval.uIcc_subset ha hp.1 hs, hp.2⟩
  exact (hf.regAt (hb.isOpen.mem_nhds hm)).dirDerivWithin_right v

private theorem pass_interval (he : e ∈ b.U)
    (hx : x ∈ b.Ω) {P Q : Set AsymptoticVector3} {k : ℕ}
    (h : ∀ t ∈ [[a, e]], MixedJet P Q k (slice f t) x A) :
    MixedJet P Q k (interval a e f) x (‖e - a‖ * A) := by
  refine .of_bound ((reg_interval hb hf ha he).regAt (hb.openΩ.isOpen.mem_nhds hx))
    fun us vs hu hv l => ?_
  rw [cds_interval hb hf ha he hx]
  exact norm_intervalIntegral_le ((reg_column (reg_cds_slice hb hf _) hx).ni.mono
    (hb.interval.uIcc_subset ha he)) fun _ ht => (h _ ht).bound _ _ hu hv l

theorem Tab.interval_of_slice (he : e ∈ b.U)
    (h : ∀ t ∈ [[a, e]], Tab (d.spatial b.Ω) (PressureLaw.slice f t) A) :
    Tab (d.spatial b.Ω) (interval a e f) (‖e - a‖ * A) :=
  ⟨reg_interval hb hf ha he, mul_nonneg (norm_nonneg _) (h _ left_mem_uIcc).nonneg,
    fun _ hx _ => pass_interval hb hf ha he hx fun _ ht => (h _ ht).pass _ hx trivial⟩

end

theorem Tab.short_interval (h : Tab (d.box b) f A)
    (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span) (he : e ∈ d.span) :
    Tab (d.spatial b.Ω) (interval a e f) (‖e - a‖ * A) :=
  .interval_of_slice hb h.reg (hd.subset ha) (hd.subset he) fun _ ht =>
    have hs := hd.interval.uIcc_subset ha he ht
    h.slice (hd.subset hs) hs

/-- Complete time directions using the equation of a field. -/
theorem Drum.At.of_dot {g : FieldOn E} {B : ℝ} (hr : RegularAt f (t, x))
    (h : MixedJet (d.thin x) d.thick d.grade (PressureLaw.slice f t) x A)
    (e : dot f =ᶠ[𝓝 (t, x)] g)
    (hg : d.At g (t, x) B)
    (hcost : ∀ w ∈ d.pace t, ‖w‖ * B ≤ A) :
    d.At f (t, x) A := by
  refine .of_dirDerivWithin hr h fun w hw => ?_
  refine (((MixedJet.const w).smul hg).mono (hcost w hw)).congr ?_
  filter_upwards [e] with p ep
  rw [show (w, (0 : AsymptoticVector3)) = w • ((1, 0) : Event) by simp, dirDerivWithin_smul_dir]
  rw [← ep]
  rfl

theorem Drum.At.integrate (hb : b.OK) (hd : d.OK b) (hf : RegularOn f b.dom)
    (ha : a ∈ d.span) (ht : t ∈ d.span) (hx : x ∈ b.Ω)
    (h : ∀ s ∈ d.span, d.At f (s, x) A) :
    d.At (PressureLaw.integrate a f) (t, x) A := by
  have hau := hd.subset ha
  have hn := hb.isOpen.mem_nhds (show (t, x) ∈ b.dom from ⟨hd.subset ht, hx⟩)
  have nn := (h t ht).nonneg
  have p := pass_interval hb hf hau (hd.subset ht) hx
    (fun s hs => (h s (hd.interval.uIcc_subset ha ht hs)).slice)
  exact .of_dot ((reg_integrate hb hf hau).regAt hn)
    (p.mono (mul_le_of_le_one_left nn (um_sub (hd.size _ ht) (hd.size _ ha))))
    (eventually_of_mem hn (dot_integrate hb hf hau))
    (h t ht) (fun _ hw => mul_le_of_le_one_left nn (hd.slow _ ht _ hw))

theorem Tab.integrate (h : Tab (d.box b) f A) (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span) :
    Tab (d.box b) (integrate a f) A :=
  .of_drum (reg_integrate hb h.reg (hd.subset ha)) h.nonneg fun _ hp ht =>
    .integrate hb hd h.reg ha ht hp.2 fun _ hs => h.at_drum ⟨hd.subset hs, hp.2⟩ hs

theorem Tab.interval (h : Tab (d.box b) f A)
    (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span) (he : e ∈ d.span) :
    Tab (d.spatial b.Ω) (interval a e f) A :=
  (h.integrate hb hd ha).slice (hd.subset he) he

end

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
