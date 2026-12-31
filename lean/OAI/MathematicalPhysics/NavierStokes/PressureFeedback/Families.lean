module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.IndexSetSummation
public import OAI.Analysis.AsymptoticField.Matrix

/-!
# Working with fields in families

We often combine hyperfinite families of signals, with a finite or
hyperfinite number of terms. With the help of the Ix machinery
we can treat both in essentially the same way:

* Family analogues of Calculus: `Bill`, clocks and integration;
  near-internal families are crucial because we can control their
  indexed totals.
* `Canal` (with spatial `Hose` and spacetime `Duct`) and `Natural`:
  qualitative linearity-locality packages. For example, committing
  to preserving regularity in families is enough to commute with
  totals.
* Basics of relative support.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

section

open scoped Matrix Matrix.Norms.Elementwise Quick

variable {ι : Type} [Index ι]
variable {A B : ℝ}

/-!
## Estimates through a family and total
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

variable {κ : Type} [Index κ]
variable {b b' : Box X} {f g : ι → X → Y}

namespace Bill

theorem nonneg (h : Bill b f A) : 0 ≤ A := (h.tab (Index.decode 0)).nonneg

theorem mono (h : Bill b f A) (hAB : A ≤ B) : Bill b f B :=
  ⟨h.store, fun i => (h.tab i).mono hAB⟩

theorem restrict (h : Bill b f A) (hb : b.Gives b') : Bill b' f A :=
  ⟨h.store.mono hb.sub, fun i => (h.tab i).restrict hb⟩

theorem pull (h : Bill b f A) {u : κ → ι} (hu : Change u) :
    Bill b (fun j => f (u j)) A :=
  ⟨h.store.pull hu, fun _ => h.tab _⟩

theorem const {f : X → Y} (h : Tab b f A) : Bill b (fun _ : ι => f) A :=
  ⟨.const h.reg, fun _ => h⟩

theorem varies {w : ι → Y} (h : Varies w) (hw : ∀ i, ‖w i‖ ≤ A) :
    Bill b (fun i _ => w i) A :=
  ⟨h.store, fun i => (Tab.const _).mono (hw i)⟩

theorem zero : Bill b (fun (_ : ι) _ => (0 : Y)) 0 := const .zero

theorem congr (h : Bill b f A) (hb : IsOpen b.U) (e : ∀ i, EqOn (g i) (f i) b.U) :
    Bill b g A :=
  ⟨h.store.congr e, fun i => (h.tab i).congr hb (e i)⟩

theorem charge [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] {R : ℝ} {k : ℕ} {w : X}
    (h : Bill b f A) (ho : IsOpen b.U) (e : Fee b k w R) :
    Bill (b.level k) (fun i => dirDerivWithin univ w (f i)) (R * A) :=
  ⟨h.store.cd ho _, fun i => (h.tab i).charge ho e⟩

theorem prod {g : ι → X → Z} (hf : Bill b f A) (hg : Bill b g B) :
    Bill b (fun i x => (f i x, g i x)) (max A B) :=
  ⟨hf.store.prod hg.store, fun i => (hf.tab i).prod (hg.tab i)⟩

theorem fst {f : ι → X → Y × Z} (hf : Bill b f A) :
    Bill b (fun i x => (f i x).1) A :=
  ⟨hf.store.fst, fun i => (hf.tab i).fst⟩

theorem snd {f : ι → X → Y × Z} (hf : Bill b f A) :
    Bill b (fun i x => (f i x).2) A :=
  ⟨hf.store.snd, fun i => (hf.tab i).snd⟩

variable [ModelVectorSpace Y Y₀]

theorem add (hf : Bill b f A) (hg : Bill b g B) :
    Bill b (fun i x => f i x + g i x) (max A B) :=
  ⟨hf.store.add hg.store, fun i => (hf.tab i).add (hg.tab i)⟩

theorem neg (hf : Bill b f A) : Bill b (fun i x => - f i x) A :=
  ⟨hf.store.neg, fun i => (hf.tab i).neg⟩

theorem sub (hf : Bill b f A) (hg : Bill b g B) :
    Bill b (fun i x => f i x - g i x) (max A B) :=
  ⟨hf.store.sub hg.store, fun i => (hf.tab i).sub (hg.tab i)⟩

theorem smul {r : ι → X → 𝓡} (hr : Bill b r A) (hf : Bill b f B) :
    Bill b (fun i x => r i x • f i x) (A * B) :=
  ⟨hr.store.smul hf.store, fun i => (hr.tab i).smul (hf.tab i)⟩

theorem mul {f g : ι → X → 𝓡} (hf : Bill b f A) (hg : Bill b g B) :
    Bill b (fun i x => f i x * g i x) (A * B) :=
  hf.smul hg

end Bill

variable [ModelVectorSpace Y Y₀]

theorem Select.bill {W : Type} {d : ι → W} (hd : Select d)
    {f : W → ι → X → Y} (hf : ∀ w, Bill b (f w) A) :
    Bill b (fun i => f (d i) i) A :=
  ⟨hd.store fun w => (hf w).store, fun i => (hf _).tab i⟩

theorem Select.bill_ite {p : ι → Prop} [DecidablePred p] (hp : Select p)
    (hf : Bill b f A) (hg : Bill b g A) :
    Bill b (fun i => if p i then f i else g i) A := by
  refine ⟨hp.store_ite hf.store hg.store, fun i => ?_⟩
  split
  · exact hf.tab i
  · exact hg.tab i

theorem Bill.sum_elim {g : κ → X → Y} (hf : Bill b f A) (hg : Bill b g A) :
    Bill b (Sum.elim f g) A := by
  refine ⟨hf.store.sum_elim hg.store, ?_⟩
  rintro (i|j)
  · exact hf.tab i
  · exact hg.tab j

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.MixedJet.total
    {U : Set X} {x : X} {P Q : Set X} {k : ℕ}
    (hU : IsOpen U) (hx : x ∈ U) (hf : Store U f) (h : ∀ i, MixedJet P Q k (f i) x A) :
    MixedJet P Q k (fun y => total fun i => f i y) x (‖Index.size ι‖ * A) := by
  refine .of_bound ((hf.reg_total hU).regAt (hU.mem_nhds hx)) fun us vs hu hv l => ?_
  rw [hf.cds_total hU hx]
  exact norm_total_le ((hf.cds hU _).varies hx) fun i => (h i).bound _ _ hu hv l

theorem Tab.total (hb : IsOpen b.U) (hf : Store b.U f) (h : ∀ i, Tab b (f i) A) :
    Tab b (fun x => total fun i => f i x) (‖Index.size ι‖ * A) :=
  ⟨hf.reg_total hb, mul_nonneg (norm_nonneg _) (h (Index.decode 0)).nonneg,
    fun _ hx ht => Asymptotic.MixedJet.total hb hx hf fun i => (h i).pass _ hx ht⟩

theorem Bill.tab_total (hf : Bill b f A) (hb : IsOpen b.U) :
    Tab b (fun x => total fun i => f i x) (‖Index.size ι‖ * A) :=
  .total hb hf.store hf.tab

theorem Bill.total {f : ι × κ → X → Y} (hf : Bill b f A) (hb : IsOpen b.U) :
    Bill b (fun i x => total fun j => f (i, j) x) (‖Index.size κ‖ * A) :=
  ⟨hf.store.total hb, fun i => (hf.pull ((Change.const i).prod Change.id)).tab_total hb⟩

end

/-!
## Vector and matrix algebra for indexed bills
-/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace Bill

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
variable {b : Box X} {f : ι → X → m → E}

theorem apply (h : Bill b f A) (j : m) : Bill b (fun i x => f i x j) A :=
  ⟨h.store.joint.apply j, fun i => (h.tab i).apply j⟩

theorem pi (hA : 0 ≤ A) (h : ∀ j, Bill b (fun i x => f i x j) A) :
    Bill b f A :=
  ⟨RegularOn.pi (fun j => (h j).store.joint), fun i => .pi hA (fun j => (h j).tab i)⟩

variable {M : ι → X → Matrix m n E}

theorem rowApply (h : Bill b M A) (j : m) :
    Bill b (fun i x => M i x j) A :=
  ⟨h.store.joint.rowApply j, fun i => (h.tab i).rowApply j⟩

theorem col (h : Bill b M A) (j : n) :
    Bill b (fun i x => (M i x).col j) A :=
  ⟨h.store.joint.col j, fun i => (h.tab i).col j⟩

theorem transpose (h : Bill b M A) :
    Bill b (fun i x => (M i x)ᵀ) A :=
  ⟨h.store.joint.transpose, fun i => (h.tab i).transpose⟩

theorem matMul {u : ι → X → Matrix m n 𝓡} {v : ι → X → Matrix n l 𝓡}
    (h : Bill b u A) (g : Bill b v B) :
    Bill b (fun i x => u i x * v i x) (A * B) :=
  ⟨h.store.joint.matMul g.store.joint, fun i => (h.tab i).matMul (g.tab i)⟩

theorem mulVec {u : ι → X → Matrix m n 𝓡} {v : ι → X → n → 𝓡}
    (h : Bill b u A) (g : Bill b v B) :
    Bill b (fun i x => u i x *ᵥ v i x) (A * B) :=
  ⟨h.store.joint.mulVec g.store.joint, fun i => (h.tab i).mulVec (g.tab i)⟩

theorem dot {u : ι → X → m → 𝓡} {v : ι → X → m → 𝓡}
    (h : Bill b u A) (g : Bill b v B) :
    Bill b (fun i x => u i x ⬝ᵥ v i x) (A * B) :=
  ⟨Store.sum (fun j _ => ((h.apply j).store).mul (g.apply j).store),
    fun i => (h.tab i).dot (g.tab i)⟩

theorem vecMulVec {u : ι → X → m → 𝓡} {v : ι → X → n → 𝓡}
    (h : Bill b u A) (g : Bill b v B) :
    Bill b (fun i x => Matrix.vecMulVec (u i x) (v i x)) (A * B) :=
  ⟨h.store.joint.vecMulVec g.store.joint, fun i => (h.tab i).vecMulVec (g.tab i)⟩

end Bill

/-!
## Temporal drum estimates
-/

/-- Temporal restrictions of drum estimates. -/
abbrev Drum.clock (d : Drum) (U : Set 𝓡) : Box 𝓡 :=
  ⟨U, d.span, d.pace, ∅, 0⟩

variable {d : Drum} {b : Board}

theorem Tab.clock {f : 𝓡 → E} (h : Tab (d.clock b.U) f A) :
    Tab (d.box b) (fun p => f p.1) A :=
  Tab.temporal h.reg h.nonneg fun _ ht hu => h.cjet hu ht

theorem Bill.clock {f : ι → 𝓡 → E} (h : Bill (d.clock b.U) f A) :
    Bill (d.box b) (fun i p => f i p.1) A :=
  ⟨h.store.comp (.const RegularOn.id.fst) (fun _ _ hp => hp.1), fun i => (h.tab i).clock⟩

theorem Tab.column {f : FieldOn E} {x : AsymptoticVector3} (hf : Tab (d.box b) f A) (hx : x ∈ b.Ω) :
    Tab (d.clock b.U) (fun t => f (t, x)) A :=
  .of_cjet rfl (reg_column hf.reg hx) hf.nonneg (fun t ht hs =>
    (hf.cjet (x := (t, x)) ⟨ht, hx⟩ hs).left fun _ hv => Or.inr ⟨hv, rfl⟩)

/-!
## Integration preserves families
-/

open Index
variable {a e : 𝓡}

theorem Store.atTime {f : ι → FieldOn E} (hf : Store b.dom f) {t : ι → 𝓡}
    (ht : Varies t) (hu : ∀ i, t i ∈ b.U) :
    Store b.Ω (fun i => PressureLaw.slice (f i) (t i)) :=
  hf.comp (ht.store.prod (.const .id)) fun i _ hx => ⟨hu i, hx⟩

theorem Store.static {g : ι → AsymptoticVector3 → E} (hg : Store b.Ω g) :
    Store b.dom (fun i p => g i p.2) :=
  hg.comp (.const RegularOn.id.snd) fun _ _ hp => hp.2

variable [ModelVectorSpace E E₀]

theorem Store.integrateVar {f : ι → FieldOn E} (hf : Store b.dom f) (hb : b.OK)
    {a : ι → 𝓡} (ha : Varies a) (hu : ∀ i, a i ∈ b.U) :
    Store b.dom (fun i => integrate (a i) (f i)) := by
  have h := isOpen_tube (ι := ι) |>.prod hb.isOpen
  unfold Store integrate interval
  refine RegularOn.ci ?_ ha.store.joint RegularOn.id.snd.fst (.of_isOpen h) h.uniqueDiffOn
  exact hf.joint.comp
    (RegularOn.id.fst.fst.prod (RegularOn.id.snd.prod RegularOn.id.fst.snd.snd))
    fun _ hp => ⟨hp.1.1, hb.interval.uIcc_subset (hu _) hp.1.2.1 hp.2, hp.1.2.2⟩

theorem Store.integrate {f : ι → FieldOn E} (hf : Store b.dom f) (hb : b.OK) (ha : a ∈ b.U) :
    Store b.dom (fun i => integrate a (f i)) :=
  hf.integrateVar hb (.const _) fun _ => ha

theorem Store.interval {f : ι → FieldOn E} (hf : Store b.dom f) (hb : b.OK)
    (ha : a ∈ b.U) (he : e ∈ b.U) :
    Store b.Ω (fun i => interval a e (f i)) :=
  (hf.integrate hb ha).atTime (.const e) fun _ => he

namespace Bill

variable {f : ι → FieldOn E}

omit [ModelVectorSpace E E₀] in
theorem atTime (hf : Bill (d.box b) f A) {t : ι → 𝓡}
    (ht : Varies t) (hu : ∀ i, t i ∈ b.U) (hs : ∀ i, t i ∈ d.span) :
    Bill (d.spatial b.Ω) (fun i => slice (f i) (t i)) A :=
  ⟨hf.store.atTime ht hu, fun i => (hf.tab i).slice (hu i) (hs i)⟩

omit [ModelVectorSpace E E₀] in
theorem static {g : ι → AsymptoticVector3 → E} (hg : Bill (d.spatial b.Ω) g A) :
    Bill (d.box b) (fun i p => g i p.2) A :=
  ⟨hg.store.static, fun i => (hg.tab i).static⟩

theorem integrateVar (hf : Bill (d.box b) f A) (hb : b.OK) (hd : d.OK b)
    {a : ι → 𝓡} (ha : Varies a) (hu : ∀ i, a i ∈ d.span) :
    Bill (d.box b) (fun i => integrate (a i) (f i)) A :=
  ⟨hf.store.integrateVar hb ha (fun i => hd.subset (hu i)),
    fun i => (hf.tab i).integrate hb hd (hu i)⟩

theorem integrate (hf : Bill (d.box b) f A) (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span) :
    Bill (d.box b) (fun i => integrate a (f i)) A :=
  hf.integrateVar hb hd (.const _) fun _ => ha

theorem interval (hf : Bill (d.box b) f A) (hb : b.OK) (hd : d.OK b)
    (ha : a ∈ d.span) (he : e ∈ d.span) :
    Bill (d.spatial b.Ω) (fun i => interval a e (f i)) A :=
  (hf.integrate hb hd ha).atTime (.const e) (fun _ => hd.subset he) fun _ => he

end Bill

end

/-!
## Relative support
-/

section

open Filter Topology

variable {X Y : Type} {U K K' : Set X} {f g : X → Y}

namespace Inside

section
omit [Scale]
variable [Zero Y]

theorem zero_at (h : Inside U K f) {x : X} (hx : x ∈ U) (hn : x ∉ K) : f x = 0 :=
  by_contra fun e => hn (h _ hx e)

theorem of_zero (h : ∀ x ∈ U, x ∉ K → f x = 0) : Inside U K f :=
  fun x hx ne => by_contra fun hn => ne (h x hx hn)

theorem zero : Inside U K (fun _ => (0 : Y)) :=
  of_zero fun _ _ _ => rfl

theorem mono (h : Inside U K f) (s : K ⊆ K') : Inside U K' f :=
  fun _ hx ne => s (h _ hx ne)

theorem germ [TopologicalSpace X] (h : Inside U K f) (hu : IsOpen U) (hk : IsClosed K)
    {x} (hx : x ∈ U) (hn : x ∉ K) : f =ᶠ[𝓝 x] fun _ => 0 :=
  eventually_of_mem ((hu.sdiff hk).mem_nhds ⟨hx, hn⟩) fun _ hp => h.zero_at hp.1 hp.2

theorem congr (h : Inside U K f) (e : EqOn g f U) : Inside U K g :=
  of_zero fun _ hx hn => (e hx).trans (h.zero_at hx hn)

end

section
omit [Scale]

theorem add [AddZeroClass Y] (hf : Inside U K f) (hg : Inside U K g) :
    Inside U K (fun x => f x + g x) :=
  of_zero fun _ hx hn => by rw [hf.zero_at hx hn, hg.zero_at hx hn, add_zero]

theorem neg [AddGroup Y] (hf : Inside U K f) : Inside U K (fun x => -f x) :=
  of_zero fun _ hx hn => by rw [hf.zero_at hx hn, neg_zero]

theorem sub [AddGroup Y] (hf : Inside U K f) (hg : Inside U K g) :
    Inside U K (fun x => f x - g x) :=
  of_zero fun _ hx hn => by rw [hf.zero_at hx hn, hg.zero_at hx hn, sub_self]

theorem smul {R : Type} [Zero Y] [SMulZeroClass R Y]
    (hf : Inside U K f) (a : X → R) : Inside U K (fun x => a x • f x) :=
  of_zero fun _ hx hn => by rw [hf.zero_at hx hn, smul_zero]

end

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem total {Y₀ : ℕ → Type} [Model Y Y₀]
    [ModelVectorSpace Y Y₀] {ι : Type} [Index ι] {f : ι → X → Y}
    (h : ∀ i, Inside U K (f i)) :
    Inside U K (fun x => total fun i => f i x) := by
  refine of_zero fun x hx hn => ?_
  rw [show (fun i => f i x) = fun _ => 0 from funext fun i => (h i).zero_at hx hn]
  exact total_zero

theorem cd [NormedAddCommGroup X] [NormedSpace 𝓡 X] (h : Inside U K f)
    (hu : IsOpen U) (hk : IsClosed K) (v : X) :
    Inside U K (dirDerivWithin univ v f) :=
  of_zero fun _ hx hn => (cds_congr_nhds (h.germ hu hk hx hn) [v]).trans (dirDerivWithin_const _ _)

end Inside

namespace Board.Holds

variable {b : Board} {K K' : Set AsymptoticVector3} {f g : FieldOn Y}

section
variable [Zero Y]

theorem zero_at (h : b.Holds K f) {p : Event} (hp : p ∈ b.dom) (hn : p.2 ∉ K) : f p = 0 :=
  (h _ hp.1).zero_at hp.2 hn

theorem of_zero (h : ∀ p ∈ b.dom, p.2 ∉ K → f p = 0) : b.Holds K f :=
  fun _ ht => .of_zero fun _ hx hn => h _ ⟨ht, hx⟩ hn

theorem zero : b.Holds K (fun _ => (0 : Y)) := fun _ _ => Inside.zero

theorem mono (h : b.Holds K f) (s : K ⊆ K') : b.Holds K' f :=
  fun _ ht => (h _ ht).mono s

theorem congr (h : b.Holds K f) (e : EqOn g f b.dom) : b.Holds K g :=
  of_zero fun _ hp hn => (e hp).trans (h.zero_at hp hn)

theorem inside (h : b.Holds K f) : Inside b.dom (Prod.snd ⁻¹' K) f :=
  fun _ hp => h _ hp.1 _ hp.2

theorem of_inside (h : Inside b.dom (Prod.snd ⁻¹' K) f) : b.Holds K f :=
  fun _ ht _ hx => h _ ⟨ht, hx⟩

end

theorem add [AddZeroClass Y] (hf : b.Holds K f) (hg : b.Holds K g) :
    b.Holds K (fun p => f p + g p) :=
  of_inside (hf.inside.add hg.inside)

theorem neg [AddGroup Y] (hf : b.Holds K f) : b.Holds K (fun p => -f p) :=
  of_inside hf.inside.neg

theorem sub [AddGroup Y] (hf : b.Holds K f) (hg : b.Holds K g) :
    b.Holds K (fun p => f p - g p) :=
  of_inside (hf.inside.sub hg.inside)

theorem smul {R : Type} [Zero Y] [SMulZeroClass R Y]
    (hf : b.Holds K f) (a : FieldOn R) : b.Holds K (fun p => a p • f p) :=
  of_inside (hf.inside.smul a)

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem total {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀] {ι : Type} [Index ι]
    {f : ι → FieldOn Y} (h : ∀ i, b.Holds K (f i)) :
    b.Holds K (fun p => total fun i => f i p) :=
  of_inside (.total fun i => (h i).inside)

theorem cd (h : b.Holds K f) (hb : b.OK) (hk : IsClosed K) (v : Event) :
    b.Holds K (dirDerivWithin univ v f) :=
  of_inside (h.inside.cd hb.isOpen (hk.preimage continuous_snd) v)

end Board.Holds

end

/-!
## Linear regular ductwork

`Duct` is like `Natural`, but also covers spatial differential
operators. The action is linear, respects closed spatial support, and
preserves regularity in families, so commutes with indexed totals.
-/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {G : Type} {G₀ : ℕ → Type} [Model G G₀] [NormedAddCommGroup G] [NormedSpace 𝓡 G]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A linear operator on regular fields, compatible with families, and
local on closed supports in the specified spatial coordinates. -/
structure Canal (U : Set X) (loc : X → AsymptoticVector3) (T : (X → E) → X → F) : Prop where
  isOpen : IsOpen U
  congr : ∀ {f g}, EqOn f g U → EqOn (T f) (T g) U
  add : ∀ {f g}, RegularOn f U → RegularOn g U → EqOn (T (f + g)) (T f + T g) U
  smul : ∀ {f}, RegularOn f U → ∀ c : 𝓡, EqOn (T (c • f)) (c • T f) U
  store : ∀ {ι : Type} [Index ι] {f : ι → X → E},
    Store U f → Store U (fun i => T (f i))
  inside : ∀ {K f}, IsClosed K → Inside U (loc ⁻¹' K) f → Inside U (loc ⁻¹' K) (T f)

namespace Canal

variable {U : Set X} {loc : X → AsymptoticVector3} {T T' : (X → E) → X → F} {f g : X → E}

theorem reg (h : Canal U loc T) (hf : RegularOn f U) : RegularOn (T f) U :=
  (h.store (.const (ι := Unit) hf)).slice ()

theorem zero (h : Canal U loc T) : EqOn (T 0) 0 U :=
  fun _ hp => (h.inside isClosed_empty (.zero (Y := E))).zero_at hp (notMem_empty _)

theorem neg (h : Canal U loc T) (hf : RegularOn f U) :
    EqOn (T (-f)) (-T f) U := by
  simpa only [neg_one_smul] using h.smul hf (-1)

theorem sub [ModelVectorSpace E E₀] (h : Canal U loc T) (hf : RegularOn f U) (hg : RegularOn g U) :
    EqOn (T (f - g)) (T f - T g) U := by
  intro p hp
  rw [sub_eq_add_neg, h.add (g := -g) hf hg.neg hp, sub_eq_add_neg, Pi.add_apply, h.neg hg hp]
  rfl

theorem sum [ModelVectorSpace E E₀] {ι : Type} {u : Finset ι} {z : ι → X → E}
    (h : Canal U loc T) (hz : ∀ i ∈ u, RegularOn (z i) U) :
    EqOn (T (fun p => ∑ i ∈ u, z i p)) (fun p => ∑ i ∈ u, T (z i) p) U := by
  classical
  intro p hp
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact h.zero hp
  | @insert i u hi ih =>
    have hz' : ∀ i ∈ u, RegularOn (z i) U := fun _ hj => hz _ (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (h.add (hz i (Finset.mem_insert_self _ _)) (.sum hz') hp).trans
      (congrArg (_ + ·) (ih hz'))

theorem total [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    [ModelVectorSpace E E₀] [ModelVectorSpace F F₀] {ι : Type} [Index ι] {z : ι → X → E}
    (h : Canal U loc T) (hz : Store U z) :
    EqOn (T (fun p => total fun i => z i p)) (fun p => total fun i => T (z i) p) U := by
  intro p hp
  exact (total_commute h.isOpen
    hz (K := univ) (fun _ _ _ _ => trivial) (fun f => T f p)
    (fun _ hf _ => (h.store hf).varies hp)
    (fun _ _ hf hg _ _ => h.add hf hg hp)
    (fun _ _ he => h.congr he hp)).symm

theorem comp {S : (X → F) → X → G} (hS : Canal U loc S) (hT : Canal U loc T) :
    Canal U loc (fun f => S (T f)) where
  isOpen := hS.isOpen
  congr e := hS.congr (hT.congr e)
  add hf hg := (hS.congr (hT.add hf hg)).trans (hS.add (hT.reg hf) (hT.reg hg))
  smul hf c := (hS.congr (hT.smul hf c)).trans (hS.smul (hT.reg hf) c)
  store hf := hS.store (hT.store hf)
  inside hk hf := hS.inside hk (hT.inside hk hf)

theorem prod {S : (X → E) → X → G} (hT : Canal U loc T) (hS : Canal U loc S) :
    Canal U loc (fun f p => (T f p, S f p)) where
  isOpen := hT.isOpen
  congr e _ hp := Prod.ext (hT.congr e hp) (hS.congr e hp)
  add hf hg _ hp := Prod.ext (hT.add hf hg hp) (hS.add hf hg hp)
  smul hf c _ hp := Prod.ext (hT.smul hf c hp) (hS.smul hf c hp)
  store hf := (hT.store hf).prod (hS.store hf)
  inside hk hf := .of_zero fun _ hp hn =>
    Prod.ext ((hT.inside hk hf).zero_at hp hn) ((hS.inside hk hf).zero_at hp hn)

/-- Pointwise duct, from linearity and regularity. -/
theorem pointwise (ho : IsOpen U) {L : X → E → F}
    (add : ∀ p x y, L p (x + y) = L p x + L p y)
    (smul : ∀ p (c : 𝓡) x, L p (c • x) = c • L p x)
    (reg : RegularOn (fun z : X × E => L z.1 z.2) (U ×ˢ univ)) :
    Canal U loc (fun f p => L p (f p)) where
  isOpen := ho
  congr e _ hp := congrArg _ (e hp)
  add _ _ _ _ := add _ _ _
  smul _ _ _ _ := smul _ _ _
  store hf := reg.comp (RegularOn.id.snd.prod hf.joint) fun _ hp => ⟨hp.2, trivial⟩
  inside _ hf := .of_zero fun p hp hn => by
    rw [hf.zero_at hp hn]
    simpa using (add p 0 0).symm

/-- Pointwise postcomposition. -/
theorem map (h : Canal U loc T) (L : X → F → G)
    (add : ∀ p x y, L p (x + y) = L p x + L p y)
    (smul : ∀ p (c : 𝓡) x, L p (c • x) = c • L p x)
    (reg : RegularOn (fun z : X × F => L z.1 z.2) (U ×ˢ univ)) :
    Canal U loc (fun f p => L p (T f p)) :=
  (pointwise h.isOpen add smul reg).comp h

theorem plus [ModelVectorSpace F F₀] (h : Canal U loc T) (h' : Canal U loc T') :
    Canal U loc (fun f p => T f p + T' f p) :=
  (h.prod h').map (fun _ x => (x : F × F).1 + x.2)
    (fun _ _ _ => add_add_add_comm _ _ _ _)
    (fun _ _ _ => (smul_add _ _ _).symm)
    (RegularOn.id.snd.fst.add RegularOn.id.snd.snd)

open Filter Topology

/-- Local (e.g., differential) operators. -/
theorem of_local (ho : IsOpen U) (hc : Continuous loc)
    (locality : ∀ {f g : X → E} {p}, f =ᶠ[𝓝 p] g → T f p = T g p)
    (add : ∀ {f g p}, p ∈ U → RegularAt f p → RegularAt g p →
      T (f + g) p = T f p + T g p)
    (smul : ∀ {f p}, p ∈ U → RegularAt f p → ∀ c : 𝓡, T (c • f) p = c • T f p)
    (store : ∀ {ι : Type} [Index ι] {f : ι → X → E},
      Store U f → Store U (fun i => T (f i))) :
    Canal U loc T := by
  refine ⟨ho, fun e _ hp => locality (eventually_of_mem (ho.mem_nhds hp) e),
    fun hf hg _ hp => add hp (hf.regAt (ho.mem_nhds hp)) (hg.regAt (ho.mem_nhds hp)),
    fun hf c _ hp => smul hp (hf.regAt (ho.mem_nhds hp)) c,
    store, ?_⟩
  intro K f hk hf
  refine .of_zero fun p hp hn => ?_
  rw [locality (hf.germ ho (hk.preimage hc) hp hn)]
  simpa using! (add (f := 0) (g := 0) hp (.const _) (.const _)).symm

end Canal

/-- Spatial version. -/
abbrev Hose (Ω : Set AsymptoticVector3)
    (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F) : Prop :=
  Canal Ω id T

/-- Spacetime version. -/
abbrev Duct (b : Board) (T : FieldOn E → FieldOn F) : Prop :=
  Canal b.dom Prod.snd T

namespace Canal
variable {b : Board} {T : FieldOn E → FieldOn F}

theorem holds (h : Duct b T) {K f} (hk : IsClosed K) (hf : b.Holds K f) :
    b.Holds K (T f) :=
  .of_inside (h.inside hk hf.inside)

/-- Any spacetime duct, used with static input at a fixed time. -/
theorem static (h : Duct b T) {t} (ht : t ∈ b.U) :
    Hose b.Ω (fun f x => T (fun p => f p.2) (t, x)) := by
  refine ⟨?_, fun e _ hx => h.congr (fun _ hp => e hp.2) ⟨ht, hx⟩,
    fun hf hg _ hx => h.add hf.liftRight hg.liftRight ⟨ht, hx⟩,
    fun hf c _ hx => h.smul hf.liftRight c ⟨ht, hx⟩, ?_,
    fun hk hf _ hx => h.inside hk (fun _ hp => hf _ hp.2) _ ⟨ht, hx⟩⟩
  · have e : (fun x => (t, x)) ⁻¹' b.dom = b.Ω := by ext; exact and_iff_right ht
    exact e ▸ (h.isOpen.preimage (continuous_const.prodMk continuous_id))
  intro _ _ _ hf
  exact (h.store hf.static).atTime (.const t) (fun _ => ht)

end Canal

end

/-!
## Column-linear operations
-/

open scoped Interval

/-- A regular linear operation acting independently in each spatial
column, using times between the anchor `a` and the query. -/
structure Natural (b : Board) (a : 𝓡) (T : FieldOn E → FieldOn F) : Prop
    extends duct : Canal b.dom Prod.snd T where
  board : b.OK
  anchor : a ∈ b.U
  eq : ∀ {t x f g} (_ : t ∈ b.U) (_ : x ∈ b.Ω)
    (_ : ∀ s ∈ uIcc a t, f (s, x) = g (s, x)), T f (t, x) = T g (t, x)

variable {b : Board} {a : 𝓡}

namespace Natural

variable {T : FieldOn E → FieldOn F} {f : FieldOn E}

lemma sub_interval (h : Natural b a T) {t} (ht : t ∈ b.U) : [[a, t]] ⊆ b.U :=
  h.board.interval.uIcc_subset h.anchor ht

theorem zero_at (h : Natural b a T) {t x} (ht : t ∈ b.U) (hx : x ∈ b.Ω)
    (e : ∀ s ∈ [[a, t]], f (s, x) = 0) : T f (t, x) = 0 :=
  (h.eq (g := 0) ht hx e).trans (h.zero ⟨ht, hx⟩)

theorem holds (h : Natural b a T) {K} (hf : b.Holds K f) : b.Holds K (T f) :=
  .of_zero fun _ hp hn => h.zero_at hp.1 hp.2 fun _ hs =>
    hf.zero_at ⟨h.sub_interval hp.1 hs, hp.2⟩ hn

theorem scale (h : Natural b a T) (hf : RegularOn f b.dom) (c : AsymptoticVector3 → 𝓡) :
    EqOn (T (fun p => c p.2 • f p)) (fun p => c p.2 • T f p) b.dom := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  rw [h.eq (g := c x • f) ht hx]
  · exact h.smul hf (c x) ⟨ht, hx⟩
  · exact fun _ _ => rfl

theorem comp {S : FieldOn F → FieldOn G} (hS : Natural b a S)
    (hT : Natural b a T) : Natural b a (fun z => S (T z)) where
  board := hS.board
  anchor := hS.anchor
  eq ht hx e := hS.eq ht hx fun _ hs =>
    hT.eq (hT.sub_interval ht hs) hx fun _ hu => e _ (uIcc_subset_uIcc_left hs hu)
  duct := hS.duct.comp hT.duct

theorem prod {S : FieldOn E → FieldOn G} (hT : Natural b a T) (hS : Natural b a S) :
    Natural b a (fun z p => (T z p, S z p)) where
  board := hT.board
  anchor := hT.anchor
  eq ht hx e := Prod.ext (hT.eq ht hx e) (hS.eq ht hx e)
  duct := hT.duct.prod hS.duct

theorem pointwise (hb : b.OK) (ha : a ∈ b.U) {L : Event → E → F}
    (add : ∀ p x y, L p (x + y) = L p x + L p y)
    (smul : ∀ p (c : 𝓡) x, L p (c • x) = c • L p x)
    (reg : RegularOn (fun z : Event × E => L z.1 z.2) (b.dom ×ˢ univ)) :
    Natural b a (fun f p => L p (f p)) where
  board := hb
  anchor := ha
  eq _ _ e := congrArg _ (e _ right_mem_uIcc)
  duct := Canal.pointwise hb.isOpen add smul reg

end Natural

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
