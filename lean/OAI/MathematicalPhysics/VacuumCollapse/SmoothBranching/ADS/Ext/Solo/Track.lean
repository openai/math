module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory

/-!
# Tree costs and forecast for the one-packet analysis

We need to recursively read the plane wave tree of ADS bchirp.
Here we give exact facts (including solved channels), ordinary
pricing and regularity, and a means of comparing a current to an
estimate. We use the algebraic degree bounds and facts of the
tree theory throughout.

There are two types of estimates:

* for `build`, the tree with solutions inserted;
* estimating a current at the top (before inserting a solution
  there), e.g. on lower solution fields of the actual step.
  Here we use pairs of arguments and the comparison fees are
  paid ultimately in Cyan precision.

Finally we use forecasts to close the induction and the cheapness
bootstrap; see the second part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc
open scoped Matrix

variable [Zoom]
variable {σ : Type} [Fintype σ] {c : Scene} {I : Finset σ}

omit [Zoom] in
theorem channel_virtual {I : Finset σ} (h : I ∈ Tree.channel Finset.univ)
    (hi : 2 ≤ I.card) : Virtual I :=
  ⟨hi, h.2.trans (Finset.card_univ ..).le⟩

omit [Zoom] in
theorem Virtual.channel (h : Virtual I) :
    I ∈ Tree.channel Finset.univ :=
  ⟨Finset.subset_univ _, h.2.trans (Finset.card_univ ..).ge⟩

namespace Band.Good

variable {b : Band σ} {z : K4}

theorem card_le (h : b.Good c) (I : Finset σ) : I.card ≤ 24 :=
  I.card_le_univ.trans (by have := h.size; omega)

theorem fee (h : b.Good c) {d : ℝ} (hd : d ≤ 0) (I : Finset σ) :
    25000 * d ≤ Tree.fee I * d :=
  mul_le_mul_of_nonpos_right (by
    exact_mod_cast show Tree.fee I ≤ 25000 by unfold Tree.fee; have := h.card_le I; omega) hd

variable [FineTheory]

theorem tree_sq (h : b.Good c) (hz : z ∈ c.D) (I : Finset σ) :
    Tree.sq (c.m z) (Tree.mom (b.mom c z) I) = b.sq c I z := by
  rw [Tree.sq, Tree.dot, (h.scene.model hz).inv]
  rfl

theorem tree_iq (h : b.Good c) (hv : Virtual I) :
    c.Gold (fun z => (Tree.sq (c.m z) (Tree.mom (b.mom c z) I))⁻¹) :=
  (h.iq hv).congr h.scene.slab.stable
    (fun _ hz => congrArg Inv.inv (h.tree_sq hz _).symm)

end Band.Good

/-! ## Pricing and regularity of built fields -/

namespace Meter

variable {X : Type} (P : Meter X)

/-- EE relation charging the left side only. -/
def rel (d : ℝ) (hd : d ≤ 0) : EE.Rel (X → KC) (X → KC) where
  r n x _ := P.r (n * d) x
  mono h e := P.mono h (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr e) hd)
  add h k := P.add h k
  neg h := P.neg h
  mul h k := by rw [Nat.cast_add, add_mul]; exact P.mul h k
  zero := P.zero
  one := by rw [Nat.cast_zero, zero_mul]; exact P.one
  half := by rw [Nat.cast_zero, zero_mul]; exact P.half

/-- Transfer of quality conclusions about the geometry to the meter. -/
def Spot (c : Scene) (z : X → K4) : Prop :=
  ∀ ⦃f p⦄, Quality c.D c.R c.g p f → P.r p (fun x => f (z x))

namespace Spot

variable {P} {z : X → K4} {ι κ : Type} {p : ℝ}

theorem vec (g : P.Spot c z) {f : K4 → ι → KC}
    (hf : Quality c.D c.R c.g p f) :
    P.v p (fun x => f (z x)) :=
  P.v_iff.mpr (fun i => g (Quality.pi_iff.mp hf i))

theorem mat (g : P.Spot c z) {f : K4 → Matrix ι κ KC}
    (hf : Quality c.D c.R c.g p f) :
    P.m p (fun x => f (z x)) :=
  P.m_iff.mpr (fun i j => g (Quality.matrix_iff.mp hf i j))

theorem room (g : P.Spot c z) (h : c.Good) : P.Room c z :=
  ⟨h.tariff.g_pos, g h.amp, g h.amp_inv, g.mat h.Γ, g.mat h.G, g.mat h.pol⟩

variable {b : Band σ}

private theorem v (P : Meter X) (h : b.Good c) (i : σ) :
    P.v (-c.g) (fun _ => b.v i) :=
  P.v_iff.mpr fun j => P.const ((h.v i).apply j)

variable [Tree.Theory] [FineTheory] {l : X → Line σ}

theorem built (g : P.Spot c z) (h : b.Good c)
    (hl : ∀ i, P.v (-10 * c.p) (fun x => (l x).input i (z x))) (I : Finset σ) :
    P.m (-(10^10 * c.p)) (fun x => (l x).build c b (z x) I) ∧
    P.m (-(10^10 * c.p)) (fun x => (l x).builtCurrent c b (z x) I) := by
  have t := h.scene.tariff
  have f := h.scene.fine
  have d : -20 * c.p ≤ 0 := by sfee t
  let R := P.rel _ d
  let m x := c.m (z x)
  let k x := b.mom c (z x)
  let D : Set (Finset σ) := Tree.channel Finset.univ
  let y x := (l x).seed c b (z x)
  let a x J := b.gauge J (z x)
  have e : ((1 : ℕ) : ℝ) * (-20 * c.p) ≤ -c.g := by push_cast; sfee t
  have base : Tree.Across R I m m k k := by
    refine ⟨fun i j => P.mono (P.entry (g.mat f.m) i j) e,
      P.mono (g f.di) (by push_cast; sfee t), ?_, fun i _ j => ?_⟩
    · have q : Quality c.D c.R c.g 0 (fun x => (c.m x).det⁻¹ * (c.m x).det) :=
        (Quality.const Price.one).congr h.scene.slab.stable
          (fun _ hz => (inv_mul_cancel₀ (f.model hz).det).symm)
      exact P.mono (g q) (by simp)
    · exact P.mono (P.val (g.vec (f.mom (h.v i) (h.refHz i))) j)
        (by push_cast; sfee t)
  have seed : Tree.AcrossInputs R I y y :=
    fun i _ j j' => P.mono (P.entry ((g.room h.scene).render (v P h i) (hl i)) j j')
      (by push_cast; sfee t)
  have hard : Tree.AcrossHard R I m m k k D :=
    fun _ _ hJ hj => P.mono (g (h.tree_iq (channel_virtual hJ hj))) e
  have gauge : Tree.AcrossGauge R I a a D :=
    fun _ _ hJ hj i => P.mono (P.val (g.vec (h.gauge (channel_virtual hJ hj))) i) e
  have get := base.acrossBuild seed hard gauge
  have fee : -(10^10 * c.p) ≤ Tree.fee I * (-20 * c.p) :=
    (h.fee d I).trans' (by sfee t)
  exact ⟨P.m_iff.mpr fun i j => P.mono (get.metric i j) fee,
    P.m_iff.mpr fun i j => P.mono (get.current i j) fee⟩

theorem call (g : P.Spot c z) (h : b.Good c)
    (hl : ∀ i, P.v (-10 * c.p) (fun x => (l x).input i (z x)))
    (hp : P.r 0 (fun x => (l x).payment (z x))) (i : σ) :
    P.v (-2 * (10^10 * c.p)) (fun x => (l x).call c b i (z x)) :=
  have r := g.room h.scene
  have u : Price (-c.g) (-b.refHz i)⁻¹ := by
    rw [inv_neg]; exact (h.refHz_low i).inv.neg
  P.mono_v (r.omega (v P h i) (P.const u)
      (P.smul_m (P.mul hp r.ν) (g.built h hl (rest i)).2))
    (by sfee h.scene.tariff)

end Spot

theorem spot_price {z : K4} (hz : z ∈ c.D) :
    price.Spot c (fun _ : Unit => z) :=
  fun _ _ h _ => h.price hz

theorem spot_long (h : c.Good) {z : K4} (hz : z ∈ c.D) :
    (hol (disc c.p (z 3))).Spot c (put z) :=
  fun _ _ f => (f.width.long hz).mono (disc_anti h.tariff.g_lt_p.le)

theorem spot_lifts {Y : Type} [Reps X Y] {S : Set X} {z : X → K4}
    (hz : LiftsOn z S) (hm : Set.MapsTo z S c.D) :
    (lifts S).Spot c z :=
  fun _ _ f => f.lifts.comp hz hm

end Meter

section Use

variable [Tree.Theory] [FineTheory] {b : Band σ} {z : K4}

theorem Band.Good.built_aux (h : b.Good c) (l : Line σ) : l.Built c b where
  price _ hz hi I :=
    let g := (Meter.spot_price hz).built (l := fun _ => l) h (fun i _ => hi i) I
    ⟨g.1 (), g.2 ()⟩
  long _ hz hi :=
    (Meter.spot_long h.scene hz).built (l := fun _ => l) h hi

namespace Line.Good

variable {l : Line σ}

theorem lifts_call (h : l.Good c b) (i : σ) :
    LiftsOn (l.call c b i) c.D :=
  (Meter.spot_lifts LiftsOn.id (Set.mapsTo_id _)).call (l := fun _ => l) h.band
    h.input_lifts h.gold_pay.lifts i

theorem price_call (h : l.Good c b) (hz : z ∈ c.D) (i : σ) :
    Price (-2 * (10^10 * c.p)) (l.call c b i z) :=
  (Meter.spot_price hz).call (l := fun _ => l) h.band
    (fun j _ => (h.input j hz).mono (by sfee h.scene.tariff))
    (fun _ => (h.payment hz).price) i ()

theorem long_call (h : l.Good c b) (hz : z ∈ c.D)
    (hi : ∀ i, Long c.p z (l.input i)) (i : σ) :
    Long c.p z (l.call c b i) :=
  (Meter.spot_long h.scene hz).call (l := fun _ => l) h.band hi
    (h.gold_pay.width.long hz) i

theorem called_aux [IntegrationTheory] [GenericTheory] (h : l.Good c b) : l.Called c b where
  call _ hz i := (h.price_call hz i).mono (by sfee h.scene.tariff)
  echo z hz i := by
    have q := h.scene.slab.price_take h.scene.tariff hz (h.lifts_call i)
      (fun _ ht => h.price_call (h.scene.slab.maps hz ht) i)
    exact (((Meter.spot_price hz).room h.scene).render (fun _ => h.band.v i)
      (fun _ => q.neg) ()).mono (by sfee h.scene.tariff)
  long_call _ := h.long_call

theorem long_echo [IntegrationTheory] (h : l.Good c b) (hz : z ∈ c.D)
    (hi : ∀ i, Long c.p z (l.input i)) (i : σ) :
    Long c.p z (l.echo c b i) := by
  have q := h.scene.slab.long_take hz (h.lifts_call i)
    h.scene.tariff.g_lt_p.le (h.long_call hz hi i)
  exact (h.scene.room_long hz).render (p := 0) (v := fun _ => b.v i)
    (l := fun s => -(c.take (l.call c b i) (put z s))) (Hol.const _) (Hol.neg q)

end Line.Good

namespace Lane.Good

variable {L : Lane σ}

theorem lifts_build (h : L.Good c b) (I : Finset σ) :
    LiftsOn (fun x => (L.line x.1).build c b x.2 I) (L.strip c) :=
  ((Meter.spot_lifts (c := c) (S := L.strip c) LiftsOn.id.snd (fun _ hx => hx.2)).built
    (l := fun x : K × K4 => L.line x.1) h.band h.input I).1

theorem lifts_call (h : L.Good c b) (i : σ) :
    LiftsOn (fun x => (L.line x.1).call c b i x.2) (L.strip c) :=
  (Meter.spot_lifts (c := c) (S := L.strip c) LiftsOn.id.snd (fun _ hx => hx.2)).call
    (l := fun x : K × K4 => L.line x.1) h.band h.input (Line.Good.lifts_theta_prod h.theta _) i

end Lane.Good

end Use

/-! ## Comparing currents -/

namespace Twin

variable [Tree.Theory] {ι : Type} [Fintype ι] {s : Swatch ι} {d b : ℝ}

/-- Pair of tree currents with common momenta and metric. -/
private theorem current (hd : d ≤ 0)
    {Y Z : ι → Finset σ → KM} {m : KM}
    {p : ι → σ → Tree.V KC}
    (eY : ∀ t, Y t ∅ = m) (eZ : ∀ t, Z t ∅ = m)
    (det : m.det ≠ 0) (di : Price d m.det⁻¹)
    (hp : ∀ i, Cyan s d (fun t => p t i))
    (h : ∀ J, J ⊆ I → Twin s b d (fun t => Y t J) (fun t => Z t J)) :
    Twin s b (Tree.fee I * d)
      (fun t => Tree.current (p t) (Y t) I)
      (fun t => Tree.current (p t) (Z t) I) := by
  have mat (J) (hJ : J ⊆ I) :
      Tree.mat (rel s b d hd) 1 (fun t => Y t J) (fun t => Z t J) :=
    fun i j => ((h J hJ).entry i j).rel_one hd
  have base : Tree.Across (rel s b d hd) I (fun t => Y t ∅) (fun t => Z t ∅) p p := by
    refine ⟨mat ∅ (Finset.empty_subset _), ?_, ?_, ?_⟩
    · simp only [eY, eZ]
      exact (refl (.const di)).rel_one hd
    · simp only [eY, eZ, inv_mul_cancel₀ det]
      exact (rel s b d hd).one
    · exact fun i _ j => ((refl (hp i)).apply j).rel_one hd
  exact matrix ((base.acrossOutput (Y := Y) (Y' := Z) mat).current)

end Twin

/-- Current with top wave omitted. -/
def topple (p : σ → Tree.V KC) (Z : Finset σ → KM) (I : Finset σ) : KM := by
  classical
  exact Tree.current p (Function.update Z I 0) I

namespace Warm

variable [Tree.Theory] [FineTheory] {ι : Type} [Fintype ι] [Nonempty ι]
    {s : Swatch ι} {l : ι → Line σ} {b : ι → Band σ} {z : K4} {d q : ℝ}

/-- Difference estimate for a current compared to a toppled
current from lower wave estimates. The unit cost `d` is a
(negative) price allowance for geometry and lower waves. -/
theorem compare (h : Warm s c b l) (hz : z ∈ c.D)
    (hi : Proper I) (d₀ : d ≤ -10 * c.g)
    (hy : ∀ J, Proper J → Cyan s d (fun t => (l t).y c J z))
    {Z : ι → Finset σ → KM} (head : ∀ t, Z t ∅ = c.m z) (hq : 0 ≤ q)
    (e : ∀ J, J ⊂ I → J ≠ ∅ → Cyan s q (fun t => (l t).y c J z - Z t J)) :
    Twin s q (25000 * d)
      (fun t => (l t).current c (b t) I z)
      (fun t => topple ((b t).mom c z) (Z t) I) := by
  classical
  have r := h.scene.tariff
  have f := h.scene.fine
  have dneg : d ≤ 0 := by sfee r [d₀]
  unfold Line.current topple
  refine Twin.mono ?_ ((h.good (Classical.arbitrary ι)).band.fee dneg I)
  refine Twin.current dneg ?_ ?_ (h.scene.model hz).det
    ((f.di.price hz).mono (by sfee r [d₀])) (fun i => ((h.ink.tone hz).mom i).mono d₀) ?_
  · intro; simp [Line.below]
  · intro; rw [Function.update_of_ne hi.ne_empty.symm, head]
  intro J hJ
  by_cases eq : J = I
  · subst J
    simp only [Function.update_self, Line.below, ite_eq_right hi.ne_empty, ssubset_irrefl,
      ↓reduceIte]
    exact .zero
  have ss := Finset.ssubset_iff_subset_ne.mpr ⟨hJ, eq⟩
  simp only [Function.update_of_ne eq, Line.below, ite_eq_left ss]
  by_cases j : J = ∅
  · subst J
    simp only [↓reduceIte, head]
    exact .refl (.const ((f.m.price hz).mono (by sfee r [d₀])))
  have good : Proper J :=
    ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr j),
      (Finset.card_lt_card ss).trans hi.2⟩
  simp only [ite_eq_right j]
  exact .of_diff hq (hy J good) ((e J ss j).mono (by rarith [dneg]))

/-- Rough current estimate. -/
theorem rough (h : Warm s c b l) (hi : Proper I) (hz : z ∈ c.D) :
    Cyan s (-c.w) (fun t => (l t).current c (b t) I z) := by
  have r := h.scene.tariff
  refine (h.compare (d := -(10 ^ 20 * c.p)) hz hi (by sfee r)
    (fun _ hj => h.cheap hj hz) (Z := fun t => (l t).below c I z)
    (by intro; simp [Line.below]) le_rfl ?_).left.mono (by sfee r)
  intro _ ss j
  simp only [Line.below, ite_eq_right j, ite_eq_left ss, sub_self]
  exact .zero

end Warm

/-! ## Solved channels -/

section

theorem topple_eq {Z : Finset σ → KM} (p : σ → Tree.V KC) (h : Z I = 0) :
    topple p Z I = Tree.current p Z I := by
  classical
  rw [topple, ← h, Function.update_eq_self]

/-- No waves, only background. -/
def idle (m : KM) (p : σ → Tree.V KC) : Finset σ → KM :=
  Tree.build m p 0 ∅ 0

theorem idle_empty (m : KM) (p : σ → Tree.V KC) :
    idle m p ∅ = m :=
  Tree.build_empty ..

theorem idle_eq_zero (m : KM) (p : σ → Tree.V KC) (hi : I ≠ ∅) :
    idle m p I = 0 := by
  rw [idle, Tree.build_eq, ite_eq_right hi]
  simp

variable [Tree.Theory]

theorem topple_idle (m : KM) (p : σ → Tree.V KC) (hi : I ≠ ∅) :
    topple p (idle m p) I = 0 := by
  rw [topple_eq p (idle_eq_zero _ _ hi)]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hi
  have e := ((Tree.treeFacts m p I).multi_current ∅ 0).lin
    (a := 0) (b := 0) (c := 0) hi (s := 0) (t := 0) (by simp)
    (fun _ _ _ => ⟨rfl, rfl⟩)
  simpa only [idle, zero_smul, add_zero] using e

theorem topple_of_solved {p : σ → Tree.V KC} {Z : Finset σ → KM}
    (hi : I ≠ ∅) (ok : Tree.FieldOK Z I) (hy : Tree.current p Z I = 0) :
    topple p Z I = -EE.symbol (Z ∅) (Z ∅)⁻¹ (Tree.mom p I) (Z I) := by
  classical
  have ok' : Tree.FieldOK (Function.update Z I 0) I := by
    constructor
    · rw [Function.update_of_ne hi.symm]
      exact ok.metric
    intro J hJ
    rcases eq_or_ne J I with rfl|e
    · rw [Function.update_self]; exact Matrix.isSymm_zero
    · rw [Function.update_of_ne e]; exact ok.symm J hJ
  have e := (ok.fieldFacts p).change_top (Finset.nonempty_iff_ne_empty.mpr hi)
    ok' (fun J ss => (Function.update_of_ne (ne_of_lt ss) _ _).symm)
  rw [hy, zero_sub, Function.update_self, sub_zero] at e
  exact (neg_eq_iff_eq_neg.mp e)

end

namespace Band.Good

variable [FineTheory] [SW.Theory]
    {b : Band σ} {z : K4}

/-- Tree inputs are on-shell. -/
theorem shell (h : b.Good c) (hz : z ∈ c.D) (l : Line σ) :
    Tree.Shell (c.m z) (b.mom c z) (l.seed c b z) Finset.univ := by
  have m := h.scene.model hz
  have tt (i) := h.scene.render_tt hz (b.v i) (h.refHz_low i).ne_zero (l.input i z)
  refine ⟨⟨⟨m.symm, isUnit_iff_ne_zero.mpr m.det⟩, fun i _ => (tt i).slice.1, ?_⟩,
    h.conserve hz, ?_⟩
  · intro i _
    rw [m.inv]
    exact (SW.Theory.symbol_eq_zero (m.setup _ (h.refHz_low i).ne_zero)
      (m.sq ..) (tt i).slice).mpr (tt i)
  · intro _ _ ch sz
    rw [h.tree_sq hz]
    exact h.sq_ne (channel_virtual ch sz) hz

variable [Tree.Theory]

/-- Exact recursion at built virtual channels on the plateau.
For matching the virtual operator to the tree we use its symbol
identity and the on-shell solution. -/
theorem virtual_build (h : b.Good c) (hz : z ∈ c.D) (ht : c.taper z = 1)
    (l : Line σ) (hv : Virtual I) :
    l.build c b z I = b.prev c I z (topple (b.mom c z) (l.build c b z) I) := by
  have sh := h.shell hz l
  have inp : Tree.Inputs (c.m z) (b.mom c z) (l.seed c b z) I :=
    ⟨sh.metric, fun i _ => sh.symm i (Finset.mem_univ _),
      fun i _ => sh.symbol i (Finset.mem_univ _)⟩
  have ok : Tree.FieldOK (l.build c b z) I := inp.inputFacts.field ..
  have slice : SW.Slice (b.gauge I z) (l.build c b z I) :=
    ⟨ok.symm I (Finset.Subset.refl _), inp.inputFacts.slice _ (fun J => b.gauge J z)
      hv.1 (h.gauge_pair hv hz)⟩
  have low : IsLowerSet (Tree.channel (Finset.univ : Finset σ)) :=
    fun _ _ e hm => ⟨Finset.subset_univ _,
      (Nat.add_le_add_right (Finset.card_le_card e) 2).trans hm.2⟩
  have solve : Tree.current (b.mom c z) (l.build c b z) I = 0 :=
    sh.toInputs.inputFacts.solve low sh.hard _ I (Finset.subset_univ _) hv.channel
  have sym := topple_of_solved hv.proper.ne_empty ok solve
  have head : l.build c b z ∅ = c.m z := Tree.build_empty ..
  rw [head, (h.scene.model hz).inv] at sym
  have L := SW.lin_virtual (c.m z) (b.total c I z) (b.gauge I z) (b.iq c I z)
  rw [prev, ht, one_smul, sym, L.map_neg, neg_neg]
  change _ = SW.virtual _ _ _ _ (EE.symbol _ _ (b.total c I z) _)
  rw [SW.Theory.virtual_symbol (h.setup hv hz) (h.iq_mul hv hz) slice.1,
    SW.Theory.cut_slice _ slice]

end Band.Good

/-- Built complementary channel itself is zero, so its current
before insertion agrees with the built current. -/
theorem Line.topple_rest (size : Fintype.card σ = 24)
    (l : Line σ) (c : Scene) (b : Band σ) (i : σ) (z : K4) :
    topple (b.mom c z) (l.build c b z) (rest i) =
      Tree.current (b.mom c z) (l.build c b z) (rest i) := by
  have card : (rest i).card = 23 := by rw [rest_card, size]
  have ne : rest i ≠ ∅ := by intro e; rw [e, Finset.card_empty] at card; omega
  have nch : rest i ∉ Tree.channel Finset.univ := by
    intro h
    have := h.2
    rw [card, Finset.card_univ, size] at this
    omega
  apply topple_eq
  rw [Line.build, Tree.build_eq, ite_eq_right ne, ite_eq_right (by omega), ite_eq_right nch]

end

/-!
# Reading the one-packet tree

We close two calculations in the one-packet analysis of ADS bchirp:
cheapness (hence `BuilderTheory`) and reading the leading tree.
The inductions are quite similar. At a point and for an entire
stencil, we say what our forecast is for the waves of proper
non-enhanced channels. Then:

* if the actual fields are cheap,
* and the forecast matches the input at leaves and obeys the virtual
  recursion **with taper**,

the actual waves are close to that forecast. And the current for
an enhanced channel follows as well, which we can use along a chord.

For cheapness we use this estimate against the zero forecast,
along with the damping argument (`Damping.Gain`). Once cheapness
is known, we can use it with a different cost allowance and with
the nontrivial on-shell forecast on the taper plateau.
-/

open ZoomCalc

variable [Zoom]

section Track

variable {ι σ : Type} [Fintype ι] [Fintype σ]

/-- Channel not at the top, and not enhanced. We use it on the
strictly lower labels for comparing currents. -/
def Free (I : Finset σ) : Prop :=
  I ≠ Finset.univ ∧ I.card ≠ 23

/-- Use a budget decreasing by 1% per label size. -/
def credit (q : ℝ) (I : Finset σ) : ℝ :=
  q - I.card * (q/100)

section
variable (s : Swatch ι) (c : Scene) (b : ι → Band σ)
    (l : ι → Line σ) (z : K4) (Z : ι → Finset σ → KM)

/-- The current error at a label. -/
def CurrentError (p : ℝ) (I : Finset σ) : Prop :=
  Cyan s p (fun t =>
    (l t).current c (b t) I z - topple ((b t).mom c z) (Z t) I)

/-- The wave error at a label. -/
def WaveError (p : ℝ) (I : Finset σ) : Prop :=
  Cyan s p (fun t => (l t).y c I z - Z t I)

/-- A suitable forecast at a point. Start with accuracy `q`.
Need cheap waves with (negative) price allowance `d`, small in
magnitude compared with `q`. -/
structure Forecast (q d : ℝ) : Prop where
  here : z ∈ c.D
  warm : Warm s c b l
  unit : d ≤ -10 * c.g
  wage : 10 ^ 9 * (-d) ≤ q
  cap : q ≤ c.h
  y : ∀ I, Proper I → Cyan s d (fun t => (l t).y c I z)
  head : ∀ t, Z t ∅ = c.m z
  seed : ∀ i, Cyan s (q - 5*c.g) (fun t => (l t).seed c (b t) z i - Z t {i})
  virtual : ∀ t I, Virtual I →
    Z t I = (b t).prev c I z (topple ((b t).mom c z) (Z t) I)

end

namespace Forecast

variable {s : Swatch ι} {c : Scene} {b : ι → Band σ}
    {l : ι → Line σ} {z : K4} {Z : ι → Finset σ → KM} {q d : ℝ}
    [Nonempty ι] {I : Finset σ}

theorem tariff (h : Forecast s c b l z Z q d) : c.toTariff.Good :=
  h.warm.scene.tariff

theorem pos (h : Forecast s c b l z Z q d) : 0 < q := by
  sfee h.tariff [h.unit, h.wage]

theorem small_unit (h : Forecast s c b l z Z q d) :
    100000 * c.g ≤ q/100 := by
  rarith [h.unit, h.wage, h.tariff.g_pos]

theorem credit_lo (h : Forecast s c b l z Z q d) (I : Finset σ) :
    76*q/100 ≤ credit q I := by
  have e : (I.card : ℝ) ≤ 24 := by
    exact_mod_cast (h.warm.good (Classical.arbitrary ι)).band.card_le I
  have e' := mul_le_mul_of_nonneg_right e (by have := h.pos; positivity : 0 ≤ q/100)
  unfold credit; rarith [e']

theorem credit_hi (h : Forecast s c b l z Z q d) (hi : Proper I) :
    credit q I + q/100 ≤ q := by
  have e : (1 : ℝ) ≤ I.card := by exact_mod_cast hi.1
  have e' := mul_le_mul_of_nonneg_right e (by have := h.pos; positivity : 0 ≤ q/100)
  unfold credit; rarith [e']

theorem credit_step (h : Forecast s c b l z Z q d) {J} (ss : J ⊂ I) :
    credit q I + q/100 ≤ credit q J := by
  have e : (J.card : ℝ) + 1 ≤ I.card := by exact_mod_cast Finset.card_lt_card ss
  have e' := mul_le_mul_of_nonneg_right e (by have := h.pos; positivity : 0 ≤ q/100)
  rw [add_mul, one_mul] at e'
  unfold credit; rarith [e']

theorem free_sub (h : Forecast s c b l z Z q d) (hi : Proper I)
    {J} (ss : J ⊂ I) : Free J := by
  have j := Finset.card_lt_card ss
  have := h.warm.size
  have := hi.2
  constructor
  · intro e; rw [e, Finset.card_univ] at j; omega
  · omega

variable [Tree.Theory] [FineTheory]

/-- Current error from strictly lower wave errors. -/
private theorem step (h : Forecast s c b l z Z q d) (hi : Proper I)
    (ih : ∀ J, J ⊂ I → Free J → WaveError s c l z Z (credit q J) J) :
    CurrentError s c b l z Z (credit q I + 1000*c.g) I := by
  have e : 0 ≤ credit q I + q/100 := by rarith [h.credit_lo I, h.pos]
  exact (h.warm.compare h.here hi h.unit h.y h.head e (fun J ss _ =>
    Cyan.mono (ih J ss (h.free_sub hi ss)) (h.credit_step ss))).diff.mono
      (by rarith [h.unit, h.wage, h.tariff.g_pos])

omit [Tree.Theory] [FineTheory] in
private theorem empty (h : Forecast s c b l z Z q d) :
    WaveError s c l z Z (credit q (∅ : Finset σ)) ∅ := by
  have g := h.warm.scene
  unfold WaveError
  refine ((Cyan.const (g.ready h.here).bg).mono ?_).congr (fun t => ?_)
  · simp only [credit, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero]
    sfee h.tariff [h.cap]
  rw [h.head, Line.y, (h.warm.good t).bg h.here]
  simp [Line.factor, Line.phase, Scene.enh]

variable [RecipeTheory] [SW.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]

private theorem track (h : Forecast s c b l z Z q d) (hi : Free I) :
    WaveError s c l z Z (credit q I) I := by
  have g := h.tariff.g_pos
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases e : I = ∅
    · subst I; exact h.empty
    have pr := proper_iff.mpr ⟨e, hi.1⟩
    have cap : credit q I + 1000*c.g ≤ c.h := by
      rarith [h.credit_hi pr, h.small_unit, g, h.cap]
    rcases pr.cases h.warm.size with v | ⟨i, rfl⟩ | ⟨sz, i, rfl⟩
    · unfold WaveError
      have f := h.warm.virtual v h.here cap (x := fun t => topple _ (Z t) I) (h.step pr ih)
      exact (f.mono (by rarith)).congr (fun t => by rw [← h.virtual t I v])
    · unfold WaveError
      exact ((h.warm.single h.here i).mono (by rarith [cap, g])).sub_trans
        ((h.seed i).mono (by rarith [h.credit_hi pr, h.small_unit, g]))
    · exact (hi.2 (by rw [rest_card, sz])).elim

/-- Transfer of wave forecast. -/
theorem wave (h : Forecast s c b l z Z q d) (hi : Free I) :
    Cyan s (76*q/100) (fun t => (l t).y c I z - Z t I) :=
  Cyan.mono (h.track hi) (h.credit_lo I)

/-- Transfer of current forecast. -/
theorem current (h : Forecast s c b l z Z q d) (hi : Proper I) :
    Cyan s (76*q/100) (fun t =>
      (l t).current c (b t) I z - topple ((b t).mom c z) (Z t) I) :=
  Cyan.mono (h.step hi (fun _ _ => h.track))
    (by rarith [h.credit_lo I, h.tariff.g_pos])

end Forecast

end Track

variable {ι σ : Type} [Fintype ι] [Fintype σ]
    {s : Swatch ι} {c : Scene} {b : ι → Band σ}
    {l : ι → Line σ} {z : K4} {I : Finset σ}

variable [Tree.Theory] [FineTheory] [RecipeTheory] [SW.Theory]
    [ArcTheory] [IntegrationTheory] [GenericTheory]

/-! ## Closing the cheapness bootstrap -/

namespace Damping

theorem gain [Nonempty ι] : Gain s c b := by
  intro l h hi hw
  have r := h.scene.tariff
  have dpos : 0 ≤ c.damp := by unfold Tariff.damp; sfee r
  have w : Warm s c b l :=
    ⟨h, fun _ pr _ hz => (hw pr hz).mono (by sfee r [dpos])⟩
  have cap : 2 * c.damp ≤ c.h := by unfold Tariff.damp; sfee r
  have fc {z} (hz : z ∈ c.D) :
      Forecast s c b l z (fun t => idle (c.m z) ((b t).mom c z))
        (2 * c.damp) (-10 * c.g) := by
    refine ⟨hz, w, le_rfl, by unfold Tariff.damp; sfee r, cap,
      fun _ pr => (hw pr hz).mono (by sfee r [dpos]), fun _ => idle_empty ..,
      fun i => ?_, fun t I v => ?_⟩
    · simp only [idle_eq_zero _ _ (w.singleton i).ne_empty, sub_zero]
      exact (h.scene.room_cyan s hz).render (h.v i) (hi i hz)
    · rw [topple_idle _ _ v.proper.ne_empty, Band.prev_zero,
        idle_eq_zero _ _ v.proper.ne_empty]
  intro I pr z hz
  by_cases e : I.card = 23
  · rcases pr.cases w.size with v | ⟨i, rfl⟩ | ⟨sz, i, rfl⟩
    · unfold Virtual at v; have := w.size; omega
    · rw [Finset.card_singleton] at e; omega
    have cur ⦃x⦄ (hx : x ∈ c.D) := (fc hx).current pr
    simp only [topple_idle _ _ pr.ne_empty, sub_zero] at cur
    exact (w.opp_zero sz (by rarith [dpos]) (by rarith [cap, dpos]) cur hz).mono
      (by unfold Tariff.damp; sfee r)
  have pred := (fc hz).wave ⟨pr.ne_univ, e⟩
  simp only [idle_eq_zero _ _ pr.ne_empty, sub_zero] at pred
  exact pred.mono (by rarith [dpos])

end Damping

namespace Inked

theorem warm (h : Inked s c b l) : Warm s c b l := by
  refine ⟨h, ?_⟩
  cases isEmpty_or_nonempty ι
  · exact fun _ _ _ _ => Cyan.empty
  · exact Damping.cheap h Damping.gain

theorem regular (h : Inked s c b l) : Regular s c l :=
  h.warm.split.regular

end Inked

omit [Zoom] in
theorem provide_builder : BuilderTheory where
  built := Band.Good.built_aux
  called := Line.Good.called_aux
  cheap h := (h.inked Swatch.dot).warm.cheap.get ()

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Solo.provide_builder

/-! ## Leading tree -/

namespace Inked

variable [Nonempty ι]

private theorem forecast (h : Inked s c b l) (hz : z ∈ c.D) (ht : c.taper z = 1) :
    Forecast s c b l z (fun t => (l t).build c (b t) z) c.h (-(10 ^ 20 * c.p)) where
  here := hz
  warm := h.warm
  unit := by sfee h.scene.tariff
  wage := by sfee h.scene.tariff
  cap := le_rfl
  y _ pr := h.warm.cheap pr hz
  head _ := Tree.build_empty ..
  seed _ := Cyan.zero.congr fun _ => by rw [Line.build, Tree.build_singleton, sub_self]
  virtual t _ := (h.good t).band.virtual_build hz ht _

theorem leading_build (h : Inked s c b l) (hz : z ∈ c.D) (ht : c.taper z = 1) (hi : Free I) :
    Cyan s (c.h/2) (fun t => (l t).y c I z - (l t).build c (b t) z I) :=
  ((h.forecast hz ht).wave hi).mono (by sfee h.scene.tariff)

theorem leading_echo (h : Inked s c b l) (hz : z ∈ c.D) (ht : c.clean z)
    (size : Fintype.card σ = 24) (i : σ) :
    Cyan s (c.h/2) (fun t => (l t).yOpp c i z - (l t).echo c (b t) i z) := by
  have r := h.scene.tariff
  have w := h.warm
  have pr := w.proper_rest i
  have cur (u) (hu : u ∈ c.chord z) :=
    (h.forecast (h.scene.slab.maps hz hu) (ht u hu)).current pr
  simp only [Line.topple_rest size] at cur
  have hit := w.opp size (fun _ => w.rough pr) hz
    (x := fun t x => (l t).builtCurrent c (b t) x (rest i))
    (by sfee r) (fun t => (h.good t).lifts_call i) cur
  have t := ht _ (c.here_mem z)
  rw [put_self] at t
  simp only [t, one_smul] at hit
  exact hit.mono (by sfee r)

end Inked

theorem Line.Good.leading {p : Band σ} {a : Line σ} (h : a.Good c p) : a.Leading c p :=
  have stencil := h.inked Swatch.dot
  ⟨fun _ hz => h.band.shell hz a,
    fun _ _ e ne hz ht => (stencil.leading_build hz ht ⟨e, ne⟩).price (),
    fun size i _ hz ht => (stencil.leading_echo hz ht size i).price (),
    fun _ hz hi I => ((h.band.built_aux a).long hz hi I).1,
    fun _ => h.long_echo⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
