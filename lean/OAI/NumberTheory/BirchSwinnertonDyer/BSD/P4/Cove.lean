module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Design
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Paddle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open BSD.Bound P3.Stars

namespace Wide

variable {V I J : Type}

/-- Size of a finite set of places, on exponential-linear scale. -/
def BasicSet (h : V → ℝ) (v : I → ℝ) (s : I → Finset V) : Prop :=
  ExpLin v (fun i => placeHeight h (s i))

namespace BasicSet
variable {h : V → ℝ} {u v v' : I → ℝ} {s t : I → Finset V}

lemma cost (hs : BasicSet h v s) : ExpLin v (fun i => placeHeight h (s i)) := hs

lemma small (hs : BasicSet h v s) (hu : Poly u v) : SmallSet h u s :=
  hs.cost.moderate.mono hu

lemma const (h : V → ℝ) (v : I → ℝ) (s) : BasicSet h v (fun _ => s) :=
  ExpLin.const ..

lemma mono (hs : BasicSet h v s) (e : Lin v' v) : BasicSet h v' s :=
  hs.cost.mono e

lemma comp (hs : BasicSet h v s) (r : J → I) :
    BasicSet h (v ∘ r) (fun j => s (r j)) :=
  hs.cost.comp r

lemma subset (hs : BasicSet h v s) (e : ∀ i, t i ⊆ s i) : BasicSet h v t :=
  hs.cost.of_le' fun _ =>
    (abs_of_nonneg (placeHeight_nonneg ..)).le.trans (placeHeight_mono h (e _))

lemma union [DecidableEq V] (hs : BasicSet h v s) (ht : BasicSet h v t) :
    BasicSet h v (fun i => s i ∪ t i) :=
  (hs.cost.add ht.cost).of_le' fun _ =>
    (abs_of_nonneg (placeHeight_nonneg ..)).le.trans (placeHeight_union ..)

lemma card (hs : BasicSet h v s) : ExpLin v (fun i => (s i).card) :=
  hs.cost.of_le' fun _ =>
    (abs_of_nonneg (Nat.cast_nonneg _)).le.trans (card_le_placeHeight ..)

lemma mem (hs : BasicSet h v s) {p : I → V} (e : ∀ i, p i ∈ s i) :
    ExpLin v (fun i => h (p i)) :=
  hs.cost.of_le' fun _ => abs_le_placeHeight h (e _)

lemma joint (hs : BasicSet h v s) :
    ExpLin (fun x : Σ i, ↥(s i) => v x.1) (fun x => h x.2.val) :=
  (hs.comp Sigma.fst).mem (fun x => x.2.property)

lemma singleton {p : I → V} (hp : ExpLin v (fun i => h (p i))) :
    BasicSet h v (fun i => {p i}) :=
  ((ExpLin.const _ 1).add hp.abs).congr fun _ => (placeHeight_singleton ..).symm

lemma of_bound {s : I → Finset (Place ℚ)} {g : I → ℝ}
    (hg : ExpLin v g) (e : ∀ i, ∀ p ∈ s i, p.size ≤ g i) :
    BasicSet (fun p => p.size) v s := by
  let h (p : Place ℚ) : ℝ := p.size
  apply (hg.abs.mul ((ExpLin.const _ 1).add hg.abs)).of_le'
  intro i
  have e' : s i ⊆ Place.small |g i| :=
    fun _ hp => Place.mem_small.mpr ((e i _ hp).trans (le_abs_self _))
  have c : ((s i).card : ℝ) ≤ |g i| :=
    (Nat.cast_le.mpr ((Finset.card_le_card e').trans (Place.card_small_le _))).trans
      (Nat.floor_le (abs_nonneg _))
  rw [abs_of_nonneg (placeHeight_nonneg ..)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
  simpa only [placeHeight,h,nsmul_eq_mul] using Finset.sum_le_card_nsmul (s i) (fun p => 1+|h p|) (1+|g i|)
    (by simpa [h] using fun p hp => (e i p hp).trans (le_abs_self _))

end BasicSet
end Wide

variable {I J : Type}

lemma Paddle.Control.of_palette {b : ℝ} {v : I → ℝ} {m : I → Paddle b}
    {s : Set (Paddle b)} (hs : s.Finite) (h : ∀ i, m i ∈ s) :
    Control v m := by
  classical
  suffices ∃ n, Control v n ∧ ∀ i, m i ∈ s → n i = m i from
    let ⟨_,hn,e⟩ := this; hn.congr (fun i => e i (h i))
  clear h
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,.const _ Classical.ofNonempty,by simp⟩
  | @insert w _ _ _ ih =>
    obtain ⟨_,hn,e⟩ := ih
    refine ⟨_,(const _ w).ite hn (fun i => m i = w),?_⟩
    intro i hi; split
    · exact (by assumption : m i = w).symm
    · exact e i (hi.resolve_left (by assumption))

namespace OpenPort

/-- Which stars and which removal labels? -/
structure Cove (B : Basin) where
  h : ℝ
  S : Finset Nat.Primes
  spaced : Spaced h S
  guarded : Guarded S
  M : Type
  [finite : Finite M]
  paddle : M → Paddle B.R.b
  allowed (m : M) : (paddle m).Allowed S

attribute [instance] Cove.finite

namespace Cove
variable {B : Basin} (c : Cove B)

abbrev domain := B.stars.Short c.h
abbrev W (m : c.M) := (c.paddle m).w
abbrev Test := Slice.Test c.domain
abbrev Step := Pond.Step c.domain c.W

lemma domain_le : c.domain ≤ B.stars.Valid := fun _ ha => ha.1

@[instance_reducible] def narrow {h' : ℝ} (le : h' ≤ c.h) : Cove B :=
  { c with h := h', spaced := c.spaced.mono le }

lemma narrow_le {h' : ℝ} (le : h' ≤ c.h) : (c.narrow le).domain ≤ c.domain :=
  fun _ ha => ⟨ha.1,fun i hi => (ha.2 i hi).mono le⟩

@[instance_reducible] def puncture (p : Nat.Primes) : Cove B :=
  let sub : (c.S : Set Nat.Primes) ⊆ ↑(insert p c.S) := fun _ => Finset.mem_insert_of_mem
  { c with S := insert p c.S,
           spaced := c.spaced.subset sub,
           guarded := c.guarded.subset sub,
           allowed m := (c.allowed m).subset sub }

@[instance_reducible] def relabel {N : Type} [Finite N] (s : N → c.M) : Cove B :=
  { c with M := N, finite := inferInstance, paddle := c.paddle ∘ s, allowed n := c.allowed (s n) }

/-- Entry after adding a puncture. -/
@[instance_reducible] def further (p : Nat.Primes) (Y : Entries c.S) : Entries (c.puncture p).S :=
  ⟨Y.obj,Y.property.subset (fun _ => Finset.mem_insert_of_mem)⟩


/-- Price of punctures and removals on exponential-linear scale.
No upper bound needed on span parameter itself. -/
structure Control (v : I → ℝ) (c : I → Cove B) : Prop where
  places : Wide.BasicSet (fun p => p.size) v (fun i => opens (c i).S)
  labels : Paddle.Control (fun x : Σ i, (c i).M => v x.1) (fun x => (c x.1).paddle x.2)

namespace Control
variable {v v' : I → ℝ} {c : I → Cove B}

lemma label (hc : Control v c) (m : ∀ i, (c i).M) :
    Paddle.Control v (fun i => (c i).paddle (m i)) :=
  hc.labels.comp (fun i => ⟨i,m i⟩)

lemma comp (hc : Control v c) (r : J → I) :
    Control (v ∘ r) (c ∘ r) :=
  ⟨hc.places.comp r,hc.labels.comp (fun x : Σ j, (c (r j)).M => ⟨r x.1,x.2⟩)⟩

lemma mono (hc : Control v c) (h : Lin v' v) : Control v' c :=
  ⟨hc.places.mono h,hc.labels.mono (h.comp Sigma.fst)⟩

lemma const (v : I → ℝ) (c : Cove B) : Control v (fun _ => c) :=
  ⟨.const .., .of_palette (Set.finite_range c.paddle) (fun _ => ⟨_,rfl⟩)⟩

lemma priced (hc : Control v c) (m : ∀ i, Option (c i).M) :
    Paddle.Priced v (fun i => (m i).map (c i).paddle) := by
  intro J r k hk
  choose x _ he using fun j => Option.map_eq_some_iff.mp (hk j)
  exact ((hc.comp r).label x).congr he

lemma narrow (hc : Control v c) {h' : I → ℝ} (le : ∀ i, h' i ≤ (c i).h) :
    Control v (fun i => (c i).narrow (le i)) :=
  ⟨hc.places,hc.labels⟩

lemma relabel (hc : Control v c) {N : I → Type} [∀ i, Finite (N i)]
    (s : ∀ i, N i → (c i).M) :
    Control v (fun i => (c i).relabel (s i)) :=
  ⟨hc.places,hc.labels.comp (fun x : Σ i, N i => ⟨x.1,s x.1 x.2⟩)⟩

end Control
end Cove

@[instance_reducible] def home (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Cove B where
  h := 5*T₀
  S := S
  spaced := hs.spaced.mono (by nlinarith [T₀_large])
  guarded := hs
  M := Unit
  paddle _ := ⟨P₀.F,.infinite ratInf,B.width.trans_lt P₀.lt_mass⟩
  allowed _ _ e := by cases e

/-- Span sufficient as a common reference for comparisons. -/
@[instance_reducible] def inlet (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Cove B :=
  (home B S hs).narrow (h' := 1/2) (by change _ ≤ 5*T₀; linarith [T₀_large])

end OpenPort
end BSD.P4

namespace BSD.P4.OpenPort
open P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound CategoryTheory

structure Fleet (B : Basin) where
  d : Design
  S : Finset Nat.Primes
  spaced : Spaced (5*d.P.T) S
  guarded : Guarded S
  M : Type
  [finite : Finite M]
  paddle : M → Paddle B.R.b
  allowed (m : M) : (paddle m).Allowed S
  bridge : Rope.Bridge d.P (B.route le_rfl) (fun m => (paddle m).w)
  quality : bridge.Quality
  valid : ∀ {C : Type 1} [Category.{0} C] [Preadditive C] {X : Pond _ _ C},
    X.Laws → bridge.Valid X

attribute [instance] Fleet.finite

namespace Fleet

variable {B : Basin} (f : Fleet B)

abbrev P := f.d.P

@[instance_reducible] def cove : Cove B :=
  ⟨5*f.P.T,f.S,f.spaced,f.guarded,f.M,f.paddle,f.allowed⟩

abbrev route : Renaming (Rope.short f.P) f.cove.domain := B.route le_rfl

/-- As a star on the actual axes. -/
abbrev cell (k : ℕ) (n : ℤ) (i : Rope.Center n) : f.cove.Test :=
  (f.P.cell k n i).rename f.route

variable {I J : Type}

/-- For cross-configuration *endpoint* estimates; does not ask
for any uniformity on the bridge itself, or higher tier windows. -/
structure Control (v : I → ℝ) (f : I → Fleet B) : Prop where
  design : Design.Control v (fun i => (f i).d)
  cove : Cove.Control v (fun i => (f i).cove)

namespace Control
variable {v v' : I → ℝ} {f : I → Fleet B}

lemma comp (hf : Control v f) (r : J → I) : Control (v ∘ r) (f ∘ r) :=
  ⟨hf.design.comp r,hf.cove.comp r⟩

lemma mono (hf : Control v f) (h : Lin v' v) : Control v' f :=
  ⟨hf.design.mono h,hf.cove.mono h⟩

lemma const (v : I → ℝ) (f : Fleet B) : Control v (fun _ => f) :=
  ⟨.const .., .const ..⟩

end Control
end Fleet

@[instance_reducible] def shortFleet (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Fleet B where
  d := D₀
  S := S
  spaced := (home B S hs).spaced
  guarded := hs
  M := Unit
  paddle := (home B S hs).paddle
  allowed := (home B S hs).allowed
  bridge := .atomic _ _ () rfl
  quality := Rope.Bridge.quality_atomic _ _ _ _
  valid l := Rope.Bridge.valid_atomic _ _ _ _ l

lemma shortFleet_cove (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    (shortFleet B S hs).cove = home B S hs := rfl

end BSD.P4.OpenPort

end OAI.NumberTheory.BirchSwinnertonDyer
