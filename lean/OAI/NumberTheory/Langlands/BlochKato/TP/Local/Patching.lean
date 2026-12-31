module

public import Mathlib.Algebra.Ring.Subring.Basic

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Patching from germs with seams

We record a noncommutative interpolation-and-limiting tool used for local
phase construction. An operator ring S has germs on a compact space X, such
that equality on stalks persists locally. Assume pairs of points can be
separated by operators. Then sections locally realizable on closed sets
can be patched. Even if not locally realizable everywhere, we sometimes
patch except along collars of seams.

A net agrees in the limit if it agrees eventually on each seam and
uniformly away from finitely many seam collars. This convergence criterion
is purely algebraic. Nevertheless it implies Cauchy in any action that
kills operators with empty support and satisfies a rank-packing bound.
No estimates for possible atoms on seams are needed.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v

/-- A simple germ system. -/
structure Patching (X : Type) [TopologicalSpace X] (S : Type u) [Ring S] where
  germ : X → Type v
  [ring : ∀ x, Ring (germ x)]
  at_ : ∀ x, S →+* germ x
  closed (a : S) : IsClosed {x | at_ x a ≠ 0}

attribute [instance] Patching.ring

namespace Patching

variable {X : Type} [TopologicalSpace X] {S : Type*} [Ring S] (p : Patching X S)

def sectionOf : S →+* (∀ x, p.germ x) where
  toFun a := fun x => p.at_ x a
  map_zero' := funext (fun _ => map_zero _)
  map_one' := funext (fun _ => map_one _)
  map_add' _ _ := funext (fun _ => map_add _ _ _)
  map_mul' _ _ := funext (fun _ => map_mul _ _ _)

def supp (a : S) : Set X := {x | p.at_ x a ≠ 0}

def Separates (R : Subring S) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ a ∈ R, p.at_ x a = 1 ∧ p.at_ y a = 0

lemma open_zero (a : S) : IsOpen {x | p.at_ x a = 0} :=
  isClosed_compl_iff.mp (p.closed a)

lemma open_one (a : S) : IsOpen {x | p.at_ x a = 1} := by
  simpa [sub_eq_zero] using p.open_zero (a - 1)

variable {p} {R : Subring S}

lemma Separates.from_compact (h : p.Separates R)
    {x : X} {K : Set X} (hK : IsCompact K) (hx : x ∉ K) :
    ∃ a ∈ R, p.at_ x a = 1 ∧ ∀ y ∈ K, p.at_ y a = 0 := by
  refine hK.induction_on (p := fun K =>
    ∃ a ∈ R, p.at_ x a = 1 ∧ ∀ y ∈ K, p.at_ y a = 0)
    ⟨1,R.one_mem,map_one _, by simp⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨a,ha,e,k⟩
    exact ⟨a,ha,e,fun y hy => k y (h hy)⟩
  · rintro _ _ ⟨a,ha,e,k⟩ ⟨b,hb,e',k'⟩
    refine ⟨a*b, R.mul_mem ha hb, by simp [e,e'], ?_⟩
    rintro y (hy|hy)
    · simp [k y hy]
    · simp [k' y hy]
  · intro y hy
    obtain ⟨a,ha,e,e'⟩ := h (ne_of_mem_of_not_mem hy hx).symm
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((p.open_zero a).mem_nhds e'),
      a,ha,e,fun _ => id⟩

theorem Separates.patch (h : p.Separates R)
    {K : Set X} (hK : IsCompact K) (f : ∀ x, p.germ x)
    (hloc : ∀ x ∈ K, ∃ a ∈ R, ∀ᶠ y in 𝓝[K] x, p.at_ y a = f y) :
    ∃ a ∈ R, ∀ x ∈ K, p.at_ x a = f x := by
  let P (T : Set X) : Prop := ∀ b ∈ R, ∃ a ∈ R, ∀ x ∈ K,
    x ∈ T ∨ p.at_ x b = f x → p.at_ x a = f x
  suffices H : P K by
    obtain ⟨a,ha,k⟩ := H 0 R.zero_mem
    exact ⟨a,ha, fun x hx => k x hx (.inl hx)⟩
  refine hK.induction_on (p := P) (fun b hb => ⟨b,hb,by simp⟩) ?_ ?_ ?_
  · intro _ _ i h b hb
    obtain ⟨a,ha,k⟩ := h b hb
    exact ⟨a,ha, fun x hx h' => k x hx (h'.imp_left (fun hx => i hx))⟩
  · intro _ _ h h' b hb
    obtain ⟨a,ha,k⟩ := h b hb
    obtain ⟨c,hc,k'⟩ := h' a ha
    refine ⟨c,hc, fun x hx hx' => k' x hx ?_⟩
    rcases hx' with (hx'|hx')|hx'
    · exact .inr (k x hx (.inl hx'))
    · exact .inl hx'
    · exact .inr (k x hx (.inr hx'))
  · intro x hx
    obtain ⟨a,ha,he⟩ := hloc x hx
    obtain ⟨U,hU,hx',he⟩ := mem_nhdsWithin.mp he
    obtain ⟨e,hmem,hx'',hvan⟩ := h.from_compact (hK.diff hU)
      (show x ∉ K \ U from fun hy => hy.2 hx')
    refine ⟨_, mem_nhdsWithin_of_mem_nhds
      (inter_mem (hU.mem_nhds hx') ((p.open_one e).mem_nhds hx'')), fun b hb =>
        ⟨b + e*(a-b), R.add_mem hb (R.mul_mem hmem (R.sub_mem ha hb)), ?_⟩⟩
    rintro y hy (⟨hy',he'⟩|hb)
    · have hay : p.at_ y a = f y := he ⟨hy',hy⟩
      change p.at_ y e = 1 at he'
      simp [he',hay]
    · by_cases hy' : y ∈ U
      · have hay : p.at_ y a = f y := he ⟨hy',hy⟩
        simp [hay,hb]
      · simp [hvan y ⟨hy,hy'⟩,hb]

lemma Separates.cut (h : p.Separates R)
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L) :
    ∃ a ∈ R, (∀ x ∈ K, p.at_ x a = 1) ∧ (∀ y ∈ L, p.at_ y a = 0) := by
  refine hK.induction_on (p := fun K =>
    ∃ a ∈ R, (∀ x ∈ K, p.at_ x a = 1) ∧ (∀ y ∈ L, p.at_ y a = 0))
    ⟨0,R.zero_mem,by simp,by simp⟩ ?_ ?_ ?_
  · rintro _ _ i ⟨a,ha,e,k⟩
    exact ⟨a,ha, fun x hx => e x (i hx), k⟩
  · rintro _ _ ⟨a,ha,e,k⟩ ⟨b,hb,e',k'⟩
    refine ⟨1 - (1-a)*(1-b), R.sub_mem R.one_mem
      (R.mul_mem (R.sub_mem R.one_mem ha) (R.sub_mem R.one_mem hb)), ?_, ?_⟩
    · rintro y (hy|hy)
      · simp [e y hy]
      · simp [e' y hy]
    · intro y hy
      simp [k y hy,k' y hy]
  · intro x hx
    obtain ⟨a,ha,e,e'⟩ := h.from_compact hL (disjoint_left.mp hd hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((p.open_one a).mem_nhds e),
      a,ha,fun _ => id,e'⟩

variable {ι Y : Type*} (p)

/-- Convergence in germs, allowing seams. -/
structure Near (seam : Y → Set X) (l : Filter ι) (a : ι → S)
    (f : ∀ x, p.germ x) : Prop where
  on_seam (y : Y) : ∀ᶠ i in l, ∀ x ∈ seam y, p.at_ x (a i) = f x
  away : ∃ s : Finset Y, ∀ K : Set X, IsClosed K → (∀ y ∈ s, Disjoint K (seam y)) →
    ∀ᶠ i in l, ∀ x ∈ K, p.at_ x (a i) = f x

variable {p} {seam : Y → Set X} {l : Filter ι}
    {a b : ι → S} {f g : ∀ x, p.germ x}

namespace Near

lemma op (ha : p.Near seam l a f) (hb : p.Near seam l b g)
    (c : ι → S) (k : ∀ x, p.germ x)
    (h : ∀ i x, p.at_ x (a i) = f x → p.at_ x (b i) = g x → p.at_ x (c i) = k x) :
    p.Near seam l c k := by
  classical
  constructor
  · intro y
    exact ((ha.on_seam y).and (hb.on_seam y)).mono
      (fun i ⟨e,e'⟩ x hx => h i x (e x hx) (e' x hx))
  · obtain ⟨s,hs⟩ := ha.away
    obtain ⟨t,ht⟩ := hb.away
    exact ⟨s ∪ t, fun K hK hd =>
      ((hs K hK (fun y hy => hd y (Finset.mem_union_left _ hy))).and
        (ht K hK (fun y hy => hd y (Finset.mem_union_right _ hy)))).mono
          (fun i ⟨e,e'⟩ x hx => h i x (e x hx) (e' x hx))⟩

lemma const (a : S) :
    p.Near seam l (fun _ => a) (p.sectionOf a) :=
  ⟨fun _ => Eventually.of_forall (fun _ _ _ => rfl),
    ∅, fun _ _ _ => Eventually.of_forall (fun _ _ _ => rfl)⟩

lemma zero : p.Near seam l (fun _ => 0) 0 := p.sectionOf.map_zero ▸ const _
lemma one : p.Near seam l (fun _ => 1) 1 := p.sectionOf.map_one ▸ const _

lemma add (ha : p.Near seam l a f) (hb : p.Near seam l b g) :
    p.Near seam l (fun i => a i + b i) (f + g) :=
  ha.op hb _ _ (fun _ _ ea eb => by rw [map_add, ea, eb]; rfl)

lemma sub (ha : p.Near seam l a f) (hb : p.Near seam l b g) :
    p.Near seam l (fun i => a i - b i) (f - g) :=
  ha.op hb _ _ (fun _ _ ea eb => by rw [map_sub, ea, eb]; rfl)

lemma mul (ha : p.Near seam l a f) (hb : p.Near seam l b g) :
    p.Near seam l (fun i => a i * b i) (f * g) :=
  ha.op hb _ _ (fun _ _ ea eb => by rw [map_mul, ea, eb]; rfl)

lemma comp (ha : p.Near seam l a f)
    {κ : Type*} {m : Filter κ} {u : κ → ι} (h : Tendsto u m l) :
    p.Near seam m (fun i => a (u i)) f :=
  ⟨fun y => h.eventually (ha.on_seam y),
    ha.away.imp fun _ hs K hc hd => h.eventually (hs K hc hd)⟩

end Near

lemma Near.select (ha : p.Near seam l a 0) {P : ι → Prop} (hp : ∃ᶠ i in l, P i)
    (n : ℕ) :
    ∃ t : Fin n → ι, (∀ i, P (t i)) ∧
      Pairwise fun i j => Disjoint (p.supp (a (t i))) (p.supp (a (t j))) := by
  obtain ⟨s,hs⟩ := ha.away
  suffices h : ∀ K : Set X, IsClosed K → (∀ y ∈ s, Disjoint K (seam y)) →
      ∃ t : Fin n → ι, (∀ i, P (t i)) ∧ (∀ i, Disjoint K (p.supp (a (t i)))) ∧
        Pairwise fun i j => Disjoint (p.supp (a (t i))) (p.supp (a (t j))) by
    obtain ⟨t,ht,-,ht'⟩ := h ∅ isClosed_empty (by simp)
    exact ⟨t,ht,ht'⟩
  induction n with
  | zero => exact fun _ _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    intro K hc hd
    obtain ⟨i,hi,e,e'⟩ := (hp.and_eventually ((hs K hc hd).and
      ((eventually_all_finset s).mpr (fun y _ => ha.on_seam y)))).exists
    obtain ⟨t,ht,htd,hpw⟩ := ih (K ∪ p.supp (a i)) (hc.union (p.closed _))
      (fun y hy => disjoint_union_left.mpr ⟨hd y hy, disjoint_left.mpr
        (fun x hx hy' => hx (e' y hy x hy'))⟩)
    refine ⟨Fin.cons i t, Fin.cases hi ht,
      Fin.cases (disjoint_left.mpr (fun x hx hy => hy (e x hx)))
        (fun j => (disjoint_union_left.mp (htd j)).1), ?_⟩
    intro j k hjk
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact False.elim (hjk rfl)
    · exact (disjoint_union_left.mp (htd _)).2
    · exact (disjoint_union_left.mp (htd _)).2.symm
    · exact hpw (fun h => hjk (congrArg Fin.succ h))

/-- A topological packing condition. E.g. in finite-rank actions with
the rank topology, if finitely many endomorphisms admit right multipliers
isolating each, their image lengths sum to at most the full length. -/
def Packed (B : Type*) [Ring B] [TopologicalSpace B] : Prop :=
  ∀ U ∈ 𝓝 (0 : B), ∃ n : ℕ, ∀ a : Fin n → B,
    (∀ i, ∃ e : B, a i * e = a i ∧ ∀ j, i ≠ j → a j * e = 0) → ∃ i, a i ∈ U

variable [CompactSpace X]
variable {B : Type*} [Ring B] [UniformSpace B]

structure Works (p : Patching X S) (φ : S →+* B) : Prop where
  sep : p.Separates ⊤
  factors {a b : S} : (∀ x, p.at_ x a = p.at_ x b) → φ a = φ b
  pack : Packed B

namespace Works

variable {φ : S →+* B}

theorem vanishes (h : p.Works φ) (ha : p.Near seam l a 0) :
    Tendsto (fun i => φ (a i)) l (𝓝 0) := by
  intro U hU
  obtain ⟨n,hn⟩ := h.pack U hU
  by_contra! e
  have freq : ∃ᶠ i in l, φ (a i) ∉ U :=
    fun h' => e (h'.mono (fun _ => not_not.mp))
  obtain ⟨t,ht,hpw⟩ := ha.select freq n
  refine (not_exists.mpr ht) (hn (fun i => φ (a (t i))) ?_)
  intro i
  let L := ⋃ j : {j // i ≠ j}, p.supp (a (t j.val))
  obtain ⟨e,-,he,he'⟩ := h.sep.cut (p.closed (a (t i))).isCompact
    (show IsCompact L from isCompact_iUnion (fun _ => (p.closed _).isCompact))
    (disjoint_iUnion_right.mpr (fun j => hpw j.property))
  refine ⟨φ e, ?_, ?_⟩
  · rw [← map_mul]
    apply h.factors
    intro x
    rw [map_mul]
    by_cases hx : p.at_ x (a (t i)) = 0
    · rw [hx,zero_mul]
    · rw [he x hx,mul_one]
  · intro j hij
    rw [← map_mul, ← map_zero φ]
    apply h.factors
    intro x
    rw [map_mul,map_zero]
    by_cases hx : p.at_ x (a (t j)) = 0
    · rw [hx,zero_mul]
    · rw [he' x (mem_iUnion.mpr ⟨⟨j,hij⟩,hx⟩),mul_zero]

variable [IsUniformAddGroup B] [CompleteSpace B] [l.NeBot]

theorem limit (h : p.Works φ) (ha : p.Near seam l a f) :
    ∃ y, Tendsto (fun i => φ (a i)) l (𝓝 y) := by
  rw [← cauchy_map_iff_exists_tendsto, IsUniformAddGroup.cauchy_map_iff_tendsto]
  have e := (ha.comp (tendsto_fst (g := l))).sub (ha.comp tendsto_snd)
  rw [sub_self] at e
  exact ⟨inferInstance, by simpa only [map_sub] using h.vanishes e⟩

variable [T2Space B]

omit [CompleteSpace B] in
theorem eq (h : p.Works φ) (ha : p.Near seam l a f) (hb : p.Near seam l b f)
    {y z} (hy : Tendsto (fun i => φ (a i)) l (𝓝 y))
    (hz : Tendsto (fun i => φ (b i)) l (𝓝 z)) : y = z := by
  have e := ha.sub hb
  rw [sub_self] at e
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique (hy.sub hz) (by simpa only [map_sub] using h.vanishes e)

/-- A ring action realized approximately (with seams) acts on the target
by taking limits. All identities in germs transport as well (`Works.eq`). -/
theorem realize [ContinuousMul B] {A : Type*} [Ring A]
    (h : p.Works φ) (σ : A →+* (∀ x, p.germ x))
    (F : A → ι → S) (hF : ∀ r, p.Near seam l (F r) (σ r)) :
    ∃ ψ : A →+* B, ∀ r, Tendsto (fun i => φ (F r i)) l (𝓝 (ψ r)) := by
  choose g hg using fun r => h.limit (hF r)
  refine ⟨{ toFun := g
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ }, hg⟩
  · exact h.eq (hF _) (by rw [map_one]; exact Near.one)
      (hg _) (by simpa only [map_one] using tendsto_const_nhds (x := (1 : B)))
  · intro r s
    have e := hF (r*s)
    rw [map_mul] at e
    exact h.eq e ((hF r).mul (hF s)) (hg _)
      (by simpa only [map_mul] using (hg r).mul (hg s))
  · exact h.eq (hF _) (by rw [map_zero]; exact Near.zero)
      (hg _) (by simpa only [map_zero] using tendsto_const_nhds (x := (0 : B)))
  · intro r s
    have e := hF (r+s)
    rw [map_add] at e
    exact h.eq e ((hF r).add (hF s)) (hg _)
      (by simpa only [map_add] using (hg r).add (hg s))
