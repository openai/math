module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Table
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.CubeCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Transfer real fields to jets

`Tx` (transmit): strong field on cube maps to jet in Beat algebra.
`Rx` (receive): ditto weak. Specialized APIs for `Extract` to work
with ordinary real functions. In particular we can transfer polynomial
equations and derivatives from all nine slots to identities of jets.
Existence for fields with `CubePoly`/`CubeWPoly` bounds.

`Wide`: uniform on patches. To transfer equations it suffices to
have them on the slots in this sense (for weak fields, weak equality).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open scoped Room Accelerate

attribute [local instance low] Axes.finiteDimensional

section
variable {E : Type} [TopologicalSpace E] {S : Set E} {p q : ℋ (E → Prop)}

def Wide (S : Set E) (p : ℋ (E → Prop)) : Prop :=
  ∀ᶠ U in along S, Ev (∀ x ∈ U, p x)

lemma Wide.mono (h : Wide S p) (g : ∀ [Cur], ∀ x, p x → q x) : Wide S q :=
  Eventually.mono h fun _ r => r.mono fun t x hx => g x (t x hx)

lemma Wide.and (h : Wide S p) (g : Wide S q) : Wide S (fun x => p x ∧ q x) :=
  (Eventually.and h g).mono fun _ z => (z.1.and z.2).mono fun t x hx => ⟨t.1 x hx, t.2 x hx⟩

lemma Wide.near (h : Wide S p) : Wide S (fun x => ∀ᶠ y in 𝓝 x, p y) := by
  filter_upwards [h, along_open S] with U hh o
  exact hh.mono fun t x hx => eventually_of_mem (o.mem_nhds hx) fun y hy => t y hy

lemma wide_all {κ : Type} [Finite κ] {p : ℋ (E → κ → Prop)} (h : ∀ i, Wide S (fun x => p x i)) :
    Wide S (fun x => ∀ i, p x i) := by
  filter_upwards [eventually_all.mpr h] with _ t
  exact (eventually_all.mpr t).mono fun _ z x hx i => z i x hx
end

variable {E ι : Type} [Fintype ι] [Room E ι]
  {K : Scale} {S T : Set E} {l : Step K} {α β : Jet (A K S)}
  {f g : ℋ (Cube (E → ℝ))} {u v : ℋ (𝒲 (Cube (E → ℝ)))}

def Tx (l : Step K) (f : ℋ (Cube (E → ℝ))) (α : Jet (A K S)) : Prop :=
  Extract l (fun i j => ⟨fun z => f i j z, 0⟩) α

def Rx (l : Step K) (u : ℋ (𝒲 (Cube (E → ℝ)))) (α : Jet (A K S)) : Prop :=
  Extract l (fun i j => ⟨0, fun z => u i j z⟩) α

private theorem Extract.ofEq {p q : Cube (Raw E)} (hp : Extract l p α)
    (he : ∀ i j, p i j = q i j) : Extract l q α :=
  (funext fun i => funext (he i)) ▸ hp

namespace Tx

theorem raw (h : Tx l f α) : Extract l (fun i j => ⟨fun x => f i j x, 0⟩) α := h

theorem unique (h : Tx l f α) (k : Tx l f β) : α = β := h.raw.unique k

theorem zero : Tx l (fun _ _ _ => 0) (0 : Jet (A K S)) := by
  apply Extract.zero.ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem add (h : Tx l f α) (k : Tx l g β) :
    Tx l (fun i j x => f i j x + g i j x) (α+β) := by
  apply (h.raw.add k.raw).ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem neg (h : Tx l f α) : Tx l (fun i j x => -f i j x) (-α) := by
  apply h.raw.neg.ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem sub (h : Tx l f α) (k : Tx l g β) :
    Tx l (fun i j x => f i j x - g i j x) (α-β) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} [Fintype ι] {f : ℋ (ι → Cube (E → ℝ))} {α : ι → Jet (A K S)}
    (h : ∀ n, Tx l (f n) (α n)) :
    Tx l (fun i j x => ∑ n, f n i j x) (∑ n, α n) := by
  simpa only [Cube, Finset.sum_fn] using sum_induction₂ (s := Finset.univ) (Tx l) add zero
    (fun n _ => h n)

theorem res (h : Tx l f α) (hi : T ⊆ S) :
    Tx l f (jmap (res hi) α) := h.raw.res hi

theorem d (h : Tx l f α) (k : ι) :
    Tx l (fun i j => pd k (f i j)) (d.onJets k α) := by
  apply (h.raw.d k).ofEq
  intros; apply Raw.ext <;> intros
  · exact congrFun (pd_ofReal ..) _
  · exact pd_const k 0

theorem corner (h : Tx l f α) (i j) :
    Shows (fun x => f i j x) (jb α) :=
  h.raw.corner i j

theorem constant {f : ℋ (E → ℝ)} {a : A K S} (h : Shows (fun x => f x) a) :
    Tx l (fun _ _ => f) (jin a) :=
  Extract.const h

end Tx

namespace Rx

theorem raw (h : Rx l u α) : Extract l (fun i j => ⟨0, fun x => u i j x⟩) α := h

theorem unique (h : Rx l u α) (k : Rx l u β) : α = β := h.raw.unique k

theorem zero : Rx l (fun _ _ _ => 0) (0 : Jet (A K S)) := by
  apply Extract.zero.ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem add (h : Rx l u α) (k : Rx l v β) :
    Rx l (fun i j x => u i j x + v i j x) (α+β) := by
  apply (h.raw.add k.raw).ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem neg (h : Rx l u α) : Rx l (fun i j x => -u i j x) (-α) := by
  apply h.raw.neg.ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem sub (h : Rx l u α) (k : Rx l v β) :
    Rx l (fun i j x => u i j x - v i j x) (α-β) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} [Fintype ι] {u : ℋ (𝒲 (ι → Cube (E → ℝ)))} {α : ι → Jet (A K S)}
    (h : ∀ n, Rx l (u n) (α n)) :
    Rx l (fun i j x => ∑ n, u n i j x) (∑ n, α n) := by
  simpa only [Cube, Finset.sum_fn] using sum_induction₂ (s := Finset.univ) (Rx l) add zero
    (fun n _ => h n)

theorem res (h : Rx l u α) (hi : T ⊆ S) :
    Rx l u (jmap (res hi) α) := h.raw.res hi

theorem d (h : Rx l u α) (k : ι) :
    Rx l (fun i j => pd k (u i j)) (d.onJets k α) := by
  apply (h.raw.d k).ofEq
  intros; apply Raw.ext <;> intros
  · exact pd_const k 0
  · exact congrFun (pd_ofReal ..) _

theorem corner (h : Rx l u α) (i j) :
    WShows (fun x => u i j x) (jb α) :=
  h.raw.corner i j

theorem constant {u : ℋ (𝒲 (E → ℝ))} {a : A K S} (h : WShows (fun x => u x) a) :
    Rx l (fun _ _ => u) (jin a) :=
  Extract.const h

end Rx

theorem Tx.mul (h : Tx l f α) (k : Tx l g β) :
    Tx l (fun i j x => f i j x * g i j x) (α*β) := by
  apply (h.raw.mul k.raw).ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem Tx.rat (q) : Tx l (fun _ _ _ => algebraMap ℚ ℝ q) (algebraMap ℚ (Jet (A K S)) q) := by
  apply (Extract.rat q).ofEq; intros
  apply Raw.ext
  · intros; change algebraMap ℚ ℂ q = ↑(algebraMap ℚ ℝ q); simp
  · intros; rfl

theorem Tx.one : Tx l (fun _ _ _ => 1) (1 : Jet (A K S)) := by
  simpa using (Tx.rat (K := K) (S := S) (l := l) 1)

theorem Rx.mul_left (k : Rx l u β) (h : Tx l f α) :
    Rx l (fun i j x => f i j x * u i j x) (α*β) := by
  apply (h.raw.mul k.raw).ofEq; intros; apply Raw.ext <;> intros <;> simp

theorem Rx.mul_right (k : Rx l u β) (h : Tx l f α) :
    Rx l (fun i j x => u i j x * f i j x) (β*α) := by
  apply (k.raw.mul h.raw).ofEq; intros; apply Raw.ext <;> intros <;> simp [mul_comm]

theorem Tx.fixed (h : Tx l f α) : pr α = α := h.raw.project.unique h.raw

theorem Rx.null (h : Rx l u α) : pr α = 0 := h.raw.project.unique Extract.zero

/-! ### Existence -/

theorem CubeWPoly.clm {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {δ : ℋ ℝ} {f : ℋ (𝒲 (Cube (E → V)))} (hf : CubeWPoly K δ S f)
    (L : V →L[ℝ] W) : CubeWPoly K δ S (fun i j x => L (f i j x)) := by
  intro i j
  simp only [Cube.diff_clm]
  exact (hf i j).clm L

theorem CubeWPoly.const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {δ : ℋ ℝ} {f : ℋ (𝒲 (E → V))} (hf : WPoly K S f) :
    CubeWPoly K δ S (fun _ _ => f) := by
  intro i j
  cases i <;> cases j <;> simp only [Cube.diff, Cube.diff1, sub_self, smul_zero]
  · exact hf
  all_goals exact WPoly.zero

theorem Tx.exists (hf : ∀ᶠ U in along S, CubePoly K l.δ U f) :
    ∃ α : Jet (A K S), Tx l f α := by
  apply Extract.exists_iff.mpr
  intro i j
  rw [Step.tab_eq]
  exact hf.mono fun _ h => ⟨h.clm Complex.ofRealCLM i j, CubeWPoly.const .zero i j⟩

theorem Rx.exists (hu : ∀ᶠ U in along S, CubeWPoly K l.δ U u) :
    ∃ α : Jet (A K S), Rx l u α := by
  apply Extract.exists_iff.mpr
  intro i j
  rw [Step.tab_eq]
  exact hu.mono fun _ h => ⟨CubePoly.const .zero i j, h.clm Complex.ofRealCLM i j⟩

lemma Tx.poly (h : Tx l f α) : ∀ᶠ U in along S, CubePoly K l.δ U f := by
  have e : ∀ᶠ U in along S, CubePoly K l.δ U (fun i j x => Complex.ofReal (f i j x)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have r := Extract.exists_iff.mp ⟨_, h.raw⟩ i j
    rw [Step.tab_eq] at r
    exact r.mono fun _ => And.left
  exact e.mono fun _ r => r.clm Complex.reCLM

/-! ### Regularity and transferring identities -/

lemma Tx.smooth (h : Tx l f α) (i j) : Wide S (fun x => CAt ⊤ (f i j) x) :=
  (h.corner i j).poly.mono fun _ p => p.choose_spec.smooth.mono fun t x hx =>
    (t x hx).clm Complex.reCLM

lemma Rx.reg (h : Rx l u α) (i j) : Wide S (fun x => WAt (u i j) x) := by
  filter_upwards [(h.corner i j).poly, along_open S] with U p ho
  exact p.choose_spec.valid.mono fun t x hx => (t.wAt (ho.mem_nhds hx)).clm Complex.reCLM

lemma Rx.smooth (h : Rx l u α) (i j) : Wide S (fun x => ∀ [Tick], CAt ⊤ (u i j) x) :=
  (h.reg i j).mono fun _ r => r.smooth

lemma Tx.matching (h : Tx l f α) (e : ∀ i j, Wide S (fun x => f i j x = g i j x)) : Tx l g α :=
  h.raw.congr fun i j => Eventually.mono (e i j) fun _ h => h.mono fun h =>
    ⟨fun x hx => congrArg Complex.ofReal (h x hx), fun _ _ => WAt.zero.refl⟩

lemma Rx.congr (h : Rx l u α) (e : ∀ i j, Wide S (WEq (u i j) (v i j))) : Rx l v α :=
  h.raw.congr fun i j => Eventually.mono (e i j) fun _ h => h.mono fun h =>
    ⟨fun _ _ => rfl, fun x hx => (h x hx).clm Complex.ofRealCLM⟩

lemma Rx.matching (h : Rx l u α) (e : ∀ i j, Wide S (fun x => ∀ [Tick], u i j x = v i j x)) :
    Rx l v α :=
  h.congr fun i j => ((h.reg i j).and (e i j).near).mono fun _ z => z.1.eq z.2

lemma Tx.eq (h : Tx l f α) (k : Tx l g β) (e : ∀ i j, Wide S (fun x => f i j x = g i j x)) :
    α = β :=
  (h.matching e).unique k

lemma Rx.wEq (h : Rx l u α) (k : Rx l v β) (e : ∀ i j, Wide S (WEq (u i j) (v i j))) :
    α = β :=
  (h.congr e).unique k

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
