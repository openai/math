module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Finite
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
## Stone envelope of an ultraproduct

Given nonempty spaces `X i` and an ultrafilter, we form a Stone space
containing profiles of sequences densely. Locally constant labels with
finite alphabet are exactly the ultraproduct of locally constant labels,
compatibly with pullbacks.

We use the concrete Boolean cube of all sequences of binary observables,
instead of formal Stone duality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Probe.Stone.Ultra

variable {ι : Type*} (l : Ultrafilter ι) (X : ι → Type*) [∀ i, TopologicalSpace (X i)]

open Classical in
def profile (x : ∀ i, X i) (b : ∀ i, LocallyConstant (X i) Bool) : Bool :=
  decide (∀ᶠ i in (l : Filter ι), b i (x i) = true)

def Envelope := ↥(closure (Set.range (profile l X)))

instance : TopologicalSpace (Envelope l X) := by unfold Envelope; infer_instance
instance : CompactSpace (Envelope l X) := by
  exact isCompact_iff_compactSpace.mp isClosed_closure.isCompact
instance : T2Space (Envelope l X) :=
  inferInstanceAs (T2Space (closure (Set.range (profile l X))))
instance : TotallyDisconnectedSpace (Envelope l X) :=
  inferInstanceAs (TotallyDisconnectedSpace (closure (Set.range (profile l X))))

def point (x : ∀ i, X i) : Envelope l X :=
  ⟨_,subset_closure (Set.mem_range_self x)⟩

instance [∀ i, Nonempty (X i)] : Nonempty (Envelope l X) :=
  ⟨point l X (fun _ => Classical.ofNonempty)⟩

theorem denseRange_point : DenseRange (point l X) :=
  ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

theorem induction (p : Envelope l X → Prop) (hp : IsClosed {x | p x})
    (h : ∀ x, p (point l X x)) (y) : p y :=
  closure_minimal (by rintro _ ⟨x,rfl⟩; exact h x) hp (denseRange_point l X y)

def bit (b : ∀ i, LocallyConstant (X i) Bool) : LocallyConstant (Envelope l X) Bool :=
  ⟨fun y => y.val b, by
    rw [IsLocallyConstant.iff_continuous]
    let k : Envelope l X → _ := fun y => y.val
    have hk : Continuous k := continuous_subtype_val
    exact (continuous_apply b).comp hk⟩

variable {l X} {A A' : Type*}

theorem bit_ext {y z : Envelope l X}
    (h : ∀ b, bit l X b y = bit l X b z) : y = z :=
  Subtype.ext (funext h)

/-- Label represented by a sequence. -/
def Rep (f : LocallyConstant (Envelope l X) A)
    (g : ∀ i, LocallyConstant (X i) A) : Prop :=
  ∀ x, ∀ᶠ i in (l : Filter ι), f (point l X x) = g i (x i)

theorem rep_bit (b : ∀ i, LocallyConstant (X i) Bool) : Rep (bit l X b) b := by
  classical
  intro x
  change ∀ᶠ i in (l : Filter ι), profile l X x b = _
  unfold profile
  by_cases h : ∀ᶠ i in (l : Filter ι), b i (x i) = true
  · rw [decide_eq_true h]
    exact h.mono fun _ => Eq.symm
  · rw [decide_eq_false h]
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at h
    exact h.mono fun i hi => by symm; simpa using hi

variable {f f' : LocallyConstant (Envelope l X) A}
variable {g g' : ∀ i, LocallyConstant (X i) A}

theorem eventually_forall_of_forall_seq {D : ι → Type*} [∀ i, Nonempty (D i)]
    {p : ∀ i, D i → Prop}
    (h : ∀ x : ∀ i, D i, ∀ᶠ i in (l : Filter ι), p i (x i)) :
    ∀ᶠ i in (l : Filter ι), ∀ a, p i a := by
  classical
  choose! x hx using fun i => show (∃ a, ¬ p i a) → ∃ a, ¬ p i a from id
  filter_upwards [h x] with i hi a
  exact not_not.mp fun hn => hx i ⟨a,hn⟩ hi

theorem Rep.congr (h : Rep f g) (e : ∀ᶠ i in (l : Filter ι), g i = g' i) : Rep f g' :=
  fun x => ((h x).and e).mono fun _ ⟨hx,he⟩ => by rw [hx,he]

theorem Rep.map (h : Rep f g) (k : A → A') :
    Rep (f.map k) (fun i => (g i).map k) :=
  fun x => (h x).mono fun _ => congrArg k

theorem Rep.unique (h : Rep f g) (h' : Rep f' g) : f = f' := by
  let : TopologicalSpace A := ⊥
  let := discreteTopology_bot A
  apply LocallyConstant.ext
  refine induction l X _ (isClosed_eq f.continuous f'.continuous) ?_
  intro x
  obtain ⟨_,h₁,h₂⟩ := ((h x).and (h' x)).exists
  exact h₁.trans h₂.symm

theorem Rep.eq_iff [∀ i, Nonempty (X i)] (h : Rep f g) (h' : Rep f' g') :
    f = f' ↔ ∀ᶠ i in (l : Filter ι), g i = g' i := by
  refine ⟨?_,fun e => (h.congr e).unique h'⟩
  rintro rfl
  have hh : ∀ᶠ i in (l : Filter ι), ∀ u, g i u = g' i u :=
    eventually_forall_of_forall_seq fun x => ((h x).and (h' x)).mono
      fun _ ⟨hx,hx'⟩ => hx.symm.trans hx'
  exact hh.mono fun _ hi => LocallyConstant.ext hi

theorem Rep.forall_iff [∀ i, Nonempty (X i)] (h : Rep f g) (p : A → Prop) :
    (∀ y, p (f y)) ↔ ∀ᶠ i in (l : Filter ι), ∀ u, p (g i u) := by
  refine ⟨fun hp => eventually_forall_of_forall_seq fun x => (h x).mono fun _ hi => hi ▸ hp _,
    fun hp => induction l X _ ?_ ?_⟩
  · exact ⟨f.isLocallyConstant {a | ¬ p a}⟩
  · intro x
    obtain ⟨_,hi,hp⟩ := ((h x).and hp).exists
    exact hi.symm ▸ hp _

private def tuple {D : Type*} [TopologicalSpace D] {J : Type*} [Finite J]
    (k : J → LocallyConstant D Bool) : LocallyConstant D (J → Bool) where
  toFun x j := k j x
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    simp only [funext_iff, eventually_all]
    exact fun j => (k j).isLocallyConstant.eventually_eq x

theorem exists_rep [∀ i, Nonempty (X i)] (f : LocallyConstant (Envelope l X) A) :
    ∃ g, Rep f g := by
  obtain ⟨s,k,hk⟩ := finite_factor (bit l X) f (fun _ _ h => congrArg f (bit_ext h))
  refine ⟨fun i => (tuple fun b : s => b.val i).map k, fun x => ?_⟩
  rw [hk]
  have h : ∀ᶠ i in (l : Filter ι), ∀ b : s, bit l X b (point l X x) = b.val i (x i) :=
    eventually_all.mpr fun b => rep_bit b x
  exact h.mono fun _ hi => congrArg k (funext hi)

theorem of_finite [∀ i, Nonempty (X i)] [Finite A]
    (g : ∀ i, LocallyConstant (X i) A) :
    ∃ f : LocallyConstant (Envelope l X) A, Rep f g := by
  classical
  let i₀ : ι := (show Nonempty ι from l.neBot.nonempty).some
  have : Nonempty A := ⟨g i₀ Classical.ofNonempty⟩
  let k (a : A) (b : A) := decide (a = b)
  have hk : Function.Injective k := fun a b e => by simpa [k] using congrFun e b
  let tests (b : A) := bit l X (fun i => (g i).map (fun a => k a b))
  refine ⟨(tuple tests).map (Function.invFun k), fun x => ?_⟩
  have h : ∀ᶠ i in (l : Filter ι), ∀ b, tests b (point l X x) = k (g i (x i)) b :=
    eventually_all.mpr fun b => rep_bit _ x
  exact h.mono fun _ hi =>
    (congrArg (Function.invFun k) (funext hi)).trans (Function.leftInverse_invFun hk _)

theorem point_eq {x y : ∀ i, X i} (h : ∀ᶠ i in (l : Filter ι), x i = y i) :
    point l X x = point l X y := by
  refine bit_ext fun b => ?_
  obtain ⟨_,hi,hx,hy⟩ := (h.and ((rep_bit (l := l) b x).and (rep_bit b y))).exists
  rw [hx,hy,hi]

variable {Y Z : ι → Type*}
  [∀ i, TopologicalSpace (Y i)] [∀ i, TopologicalSpace (Z i)]

theorem exists_map (a : ∀ i, C(X i, Y i)) :
    ∃ F : C(Envelope l X, Envelope l Y), ∀ x,
      F (point l X x) = point l Y (fun i => a i (x i)) := by
  let k (x : Envelope l X) (b : ∀ i, LocallyConstant (Y i) Bool) :=
    bit l X (fun i => (b i).comap (a i)) x
  have hk : Continuous k := continuous_pi fun b => (bit l X _).continuous
  have hp (x) : k (point l X x) = profile l Y (fun i => a i (x i)) := rfl
  have hr : ∀ x, k x ∈ closure (Set.range (profile l Y)) :=
    induction l X _ (isClosed_closure.preimage hk) fun x =>
      hp x ▸ subset_closure (Set.mem_range_self _)
  exact ⟨⟨fun x => ⟨k x,hr x⟩, hk.subtype_mk _⟩,fun _ => rfl⟩

variable (l)

def map (a : ∀ i, C(X i, Y i)) : C(Envelope l X, Envelope l Y) :=
  (exists_map a).choose

@[simp] theorem map_point (a : ∀ i, C(X i, Y i)) (x) :
    map l a (point l X x) = point l Y (fun i => a i (x i)) :=
  (exists_map a).choose_spec x

theorem ext {F G : C(Envelope l X, Envelope l Y)}
    (h : ∀ x, F (point l X x) = G (point l X x)) : F = G :=
  ContinuousMap.ext (induction l X _ (isClosed_eq F.continuous G.continuous) h)

theorem map_congr {a b : ∀ i, C(X i, Y i)} (h : ∀ᶠ i in (l : Filter ι), a i = b i) :
    map l a = map l b := by
  refine ext l fun x => ?_
  rw [map_point,map_point]
  exact point_eq (h.mono fun i hi => ContinuousMap.congr_fun hi (x i))

@[simp] theorem map_id :
    map l (fun i => .id (X i)) = .id (Envelope l X) :=
  ext l fun _ => map_point ..

theorem map_comp (a : ∀ i, C(X i, Y i)) (b : ∀ i, C(Y i, Z i)) :
    map l (fun i => (b i).comp (a i)) = (map l b).comp (map l a) :=
  ext l fun _ => by simp

variable {l}

theorem Rep.comap (h : Rep f g) (a : ∀ i, C(Y i, X i)) :
    Rep (f.comap (Ultra.map l a)) (fun i => (g i).comap (a i)) := by
  intro x
  change ∀ᶠ i in (l : Filter ι), f (Ultra.map l a (point l Y x)) = g i (a i (x i))
  rw [map_point]
  exact h _

end BSD.Probe.Stone.Ultra

end OAI.NumberTheory.BirchSwinnertonDyer
