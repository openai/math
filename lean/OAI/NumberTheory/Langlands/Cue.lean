module

public import OAI.NumberTheory.Langlands.Recital
public import OAI.NumberTheory.Langlands.Harmonic.ScalarGraph
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Represent
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance.Descent

/-!
# Using the model operations in deck coordinates

Paper 3 kernel results. Explicit adapters.
A Cue specifies product group coordinates for presenting a positive power.
Use `action` to present the quotient (CurveLeaves.dance), `pick` to act on
groups in projection/diagonal diagrams (CurveLeaves.step), `leg` and `ends`
for the one- and two-end coefficient systems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.CategoryTheory FundamentalCurve.Context FundamentalCurve Sites Forms Lift Hyper CompactlySupported

theorem relabel_id {Z : Type} [Monoid Z] (n) :
    relabel id = 𝟙 (free Z n) := rfl

variable {K : Type} [Group K] [TopologicalSpace K]

structure Cue (B : OpenSubgroup K) (P : Permission (TimeGroup K))
    (Γ : Type) [Group Γ] where
  rolls : Rolls B P
  index : Γ ≃* (Fin P.n → B)

namespace Cue

/-- The field curve uses the group B itself. -/
def curve (B : OpenSubgroup K) :
    Cue B (Permission.single (TimeGroup K)) B where
  rolls := curve_rolls B
  index := {
    toFun g _ := g
    invFun r := r (0 : Fin 1)
    left_inv _ := rfl
    right_inv r := funext (fun i => congrArg r (Subsingleton.elim (α := Fin 1) _ i))
    map_mul' _ _ := rfl }

variable {B : OpenSubgroup K} {P Q : Permission (TimeGroup K)}
  {Γ Δ : Type} [Group Γ] [Group Δ]
variable (p : Cue B P Γ) (q : Cue B Q Δ)
variable (f : Fin Q.n → Fin P.n)
  (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

def action : Γ →* End P where
  toFun g := actD p.rolls (p.index g)
  map_one' := by
    rw [map_one]
    exact actD_one _
  map_mul' _ _ := by
    rw [map_mul]
    exact actD_mul _ _ _

def pick : Γ →* Δ :=
  q.index.symm.toMonoidHom.comp ((relegs B f).comp p.index.toMonoidHom)

theorem index_pick (g) : q.index (p.pick q f g) = relegs B f (p.index g) :=
  q.index.apply_symm_apply _

/-- Checks step requirement for any arrow by reindexing. -/
theorem action_pick (g) :
    (p.action g : P ⟶ P).sub ≫ relabel f =
      relabel f ≫ (q.action (p.pick q f g) : Q ⟶ Q).sub := by
  change _ = relabel f ≫ roll B (q.index _)
  rw [index_pick]
  exact roll_relabel _ _ _

def scalar (Γ : Type) [Group Γ] : Twist Γ where
  space := ℂ
  act _ := .id ℂ _
  one := rfl
  mul _ _ := rfl

def leg (i : Fin P.n) : Twist Γ where
  space := E
  act g := atLeg E i (p.index g)
  one := by rw [map_one]; exact atLeg_one ..
  mul _ _ := by rw [map_mul]; exact atLeg_mul ..

def ends (i j : Fin P.n) : Twist Γ where
  space := EndC E
  act g := atEnds E i j (p.index g)
  one := by rw [map_one]; exact atEnds_one ..
  mul _ _ := by rw [map_mul]; exact atEnds_mul ..

theorem evaluate_prod [GalCompact K] (i) :
    Twist.Product (p.leg E i) (p.leg E.dual i) (scalar Γ) (evaluate E) :=
  fun _ _ _ => (evaluate_natural ..).symm

theorem outer_prod [GalCompact K] (i j) :
    Twist.Product (p.leg E.dual i) (p.leg E j) (p.ends E i j) (outer E) :=
  fun _ _ _ => outer_natural ..

theorem feed_prod (i j) :
    Twist.Product (p.leg E i) (p.ends E i j) (p.leg E j) (feed E) :=
  fun _ _ _ => feed_natural ..

theorem thenDo_prod (i j k) :
    Twist.Product (p.ends E i j) (p.ends E j k) (p.ends E i k) (thenDo E) :=
  fun _ _ _ => thenDo_natural ..

variable [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {k : Type} [Field k] [Points k]
  {H : Harmonic K} {A : Album k (land K) H}
variable (r : A.Dance P Γ) (s : A.Dance Q Δ)
variable (b : r.Step s)

theorem allow_leg (h : b.i = p.pick q f) (i) :
    b.Allow (E := p.leg E (f i)) (F := q.leg E i) (.id ℂ (E : Type)) := by
  intro g
  change atLeg E (f i) (p.index g) = atLeg E i (q.index (b.i g))
  rw [h, index_pick]
  exact (atLeg_relegs ..).symm

theorem allow_ends (h : b.i = p.pick q f) (i j) :
    b.Allow (E := p.ends E (f i) (f j)) (F := q.ends E i j) (.id ℂ (EndC E)) := by
  intro g
  change atEnds E (f i) (f j) (p.index g) = atEnds E i j (q.index (b.i g))
  rw [h, index_pick]
  exact (atEnds_relegs ..).symm

theorem allow_trace (h : b.i = p.pick q f) {i j} (he : f i = f j) :
    b.Allow (E := scalar Γ) (F := q.ends E i j) (tr E) := by
  intro g
  apply ContinuousLinearMap.ext
  intro x
  change tr E x = tr E (atEnds E i j (q.index (b.i g)) x)
  rw [h, index_pick, atEnds_relegs, he]
  exact (tr_natural ..).symm

section

variable (hr : r.φ = p.action)

include hr

theorem sub (g : Γ) : r.sub g = roll B (p.index g) := by
  change (r.φ g : P ⟶ P).sub = _
  rw [hr]
  rfl

private theorem out (T : Twist Γ)
    (a : (Fin P.n → B) → T →L[ℂ] T) (ha : ∀ g, T.act g = a (p.index g)) (d) :
    r.Out T d = H.invarPiece (roll B) a d := by
  ext x
  rw [Album.Dance.Out, H.mem_invarPiece, H.mem_invarPiece, H.mem_invar, H.mem_invar]
  simp only [ha, p.sub r hr, p.index.surjective.forall]

theorem out_leg (i d) :
    r.Out (p.leg E i) d = H.invarPiece (roll B) (atLeg E i) d :=
  p.out r hr (p.leg E i) (atLeg E i) (fun _ => rfl) d

theorem out_ends (i j d) :
    r.Out (p.ends E i j) d = H.invarPiece (roll B) (atEnds E i j) d :=
  p.out r hr (p.ends E i j) (atEnds E i j) (fun _ => rfl) d

variable [(land K).DivPull] [HaveOmega k]

/-- The representation predicate in the kernel results is precisely:
divisor invariant, kernel invariant and in grade two,
and the geometric c₁ comparison equation. -/
theorem represents_iff (N : Harmonic.Cutoff)
    {d₀ : C_c((land K).Pt, ℝ) →ₗ[ℝ] ℝ}
    (t : A.Plays d₀ (deg K)) (i j)
    (h : r.Descent (p.ends E i j) t)
    (v : TwistBy (EndC E) (P.DvsC (PlacePt K))) (x : H.RE (EndC E) P.n) :
    Represents E p.rolls i j v x ↔
    ∃ (hv : v ∈ r.Div (p.ends E i j)) (hx : x ∈ r.Out (p.ends E i j) 2),
      r.c₁ N (p.ends E i j) t.toPowers ⟨v, hv⟩ =
        r.swing N (p.ends E i j) t 2 ⟨x, hx⟩ := by
  have e : v ∈ r.Div (p.ends E i j) ↔
      ∀ a, TwistBy.map (atEnds E i j a) (pullD (actD p.rolls a)) v = v := by
    change (∀ g, TwistBy.map (atEnds E i j (p.index g)) (pullD (r.φ g)) v = v) ↔ _
    rw [hr]
    symm
    exact p.index.surjective.forall
  have m : x ∈ r.Out (p.ends E i j) 2 ↔
      x ∈ H.invarPiece (roll B) (atEnds E i j) 2 := by
    rw [p.out_ends E r hr]; rfl
  simp only [← h.kernel]
  exact ⟨fun y => ⟨e.mpr y.stable, m.mpr y.class_fixed, y.kernel⟩,
    fun ⟨hv, hx, k⟩ => ⟨k, e.mp hv, m.mp hx⟩⟩

end
end Cue
end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

namespace OAI.NumberTheory.Langlands.Harmonic

open CompactlySupported HeckeLFunctions Arena Hyper _root_.CategoryTheory Schatten

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {H : Harmonic K} {Y : Type} [TopologicalSpace Y]
  {d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ} {d : C_c(Y, ℂ) →ₗ[ℂ] ℂ}
  {U : Set (TimeGroup K)} {hu : IsOpen U}
  {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {T : Trial ℝ C (H.Labels Y (Permission.pair U hu))}
  {p : H.Prepared d₀ d J T}

/-- Scalar headline in terms of completed projective tensors, with any graph support permission
and at every coefficient level. -/
theorem Recital.projective_graph (h : Recital p) (N) (b : CcOnC U) :
    (∃ t, H.c₁ N p.good ((Permission.pair U hu).graphC Y PairIdx.two b) =
      p.play N (H.scalarChart.includeK t)) ↔
    ∀ d, IsTraceClass (H.graphAverage b d) := by
  let := p.nontrivial
  have e (x : H.R 2) :
      H.c₁ N p.good ((Permission.pair U hu).graphC Y PairIdx.two b) =
        p.play N x ↔ H.KernelGraph b x :=
    (h.kernel ..).symm.trans (H.kernel_graph_iff ..)
  simp_rw [e]
  constructor
  · rintro ⟨t, ht⟩ d
    exact ht.traceClass_grade d
  · intro ht
    have hc : IsTraceClass (graphOp H b) := by
      rw [← graphAverage_one]; exact ht 1
    obtain ⟨w, hw⟩ := (H.exists_kernelGraph_iff p.trace b).mpr hc
    refine ⟨H.scalarChart.coords w, ?_⟩
    have e := (H.scalar_valid w).mpr hw.homog
    rwa [show H.scalarChart.includeK _ = w from e]

end OAI.NumberTheory.Langlands.Harmonic
