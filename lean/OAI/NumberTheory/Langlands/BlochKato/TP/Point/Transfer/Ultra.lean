module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

/-!
# Transferring predicates and functions

Basic API for `T : Transfer src u s κ`.

* `T.set A` for any family of subsets. Stable if eventually stable.
* `T.map f`: for eventually equivariant `f`, see `rep_map`.
* `T.pair` forms pairs in a transferred product.

We can compute freely with representatives by filter arguments:
for instance, to show a transferred operation is associative,
use `apply T.ext; filter_upwards [...]` with representative rules,
then compute pointwise.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter
open scoped Topology

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
variable {κ : I → Cardinal.{0}} (T : Transfer src u s κ)
variable {X Y : I → Type}
variable [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, MulAction (src i).M (Y i)] [∀ i, Nonempty (Y i)]

theorem eventually_iff {p : I → Prop} :
    (∀ᶠ i in u, p i) ↔ ∀ᶠ ω in T.env, p (T.idx ω) := by
  rw [← T.projection]; rfl

theorem eventually {p : I → Prop} (hp : ∀ᶠ i in u, p i) :
    ∀ᶠ ω in T.env, p (T.idx ω) := T.eventually_iff.mp hp

instance : T.env.NeBot := by
  have : (Filter.map T.idx T.env).NeBot := by rw [T.projection]; infer_instance
  exact ⟨fun h => this.ne (by rw [h, map_bot])⟩

theorem ext {x y : T.Obj X} (h : ∀ᶠ ω in T.env, T.rep x ω = T.rep y ω) : x = y :=
  T.eq_of_eventually h

/-- Transfer of predicates. -/
def set (A : ∀ i, Set (X i)) : Set (T.Obj X) :=
  {x | ∀ᶠ ω in T.env, T.rep x ω ∈ A (T.idx ω)}

variable {A B : ∀ i, Set (X i)}

theorem mem_set {x : T.Obj X} :
    x ∈ T.set A ↔ ∀ᶠ ω in T.env, T.rep x ω ∈ A (T.idx ω) := Iff.rfl

theorem set_mono (h : ∀ᶠ i in u, A i ⊆ B i) : T.set A ⊆ T.set B := by
  intro x hx
  rw [mem_set] at hx ⊢
  filter_upwards [hx, T.eventually h] with _ ha hab using hab ha

theorem set_congr (h : ∀ᶠ i in u, A i = B i) : T.set A = T.set B :=
  Subset.antisymm (T.set_mono (h.mono fun _ => Eq.subset)) (T.set_mono (h.mono fun _ => Eq.superset))

theorem set_univ : T.set (fun i => (univ : Set (X i))) = univ := by
  ext; simp [mem_set]

theorem set_empty : T.set (fun i => (∅ : Set (X i))) = ∅ := by
  ext; simp [mem_set, NeBot.ne (inferInstance : T.env.NeBot)]

theorem set_inter (A B : ∀ i, Set (X i)) :
    T.set (fun i => A i ∩ B i) = T.set A ∩ T.set B := by
  ext; simp [mem_set, eventually_and]

theorem set_singleton_of {a : ∀ i, X i} {x : T.Obj X}
    (hx : ∀ᶠ ω in T.env, T.rep x ω = a (T.idx ω)) :
    T.set (fun i => {a i}) = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (T.mem_set.mpr hx))
  intro y hy
  change y = x
  apply T.ext
  filter_upwards [T.mem_set.mp hy, hx] with _ hy hx using Eq.trans hy hx.symm

theorem stable_set (h : ∀ᶠ i in u, (src i).Stable (A i)) : T.target.Stable (T.set A) := by
  intro m x hx
  have hs := T.preserve (Y := X) (fun i => Prod.fst ⁻¹' A i)
    (h.mono fun _ hi => hi.preimage equivar_fst)
  exact hs m (x := (x, x)) hx

theorem set_nonempty_iff (h : ∀ᶠ i in u, (src i).Stable (A i)) :
    (T.set A).Nonempty ↔ ∀ᶠ i in u, (A i).Nonempty := by
  rw [T.eventually_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact (T.mem_set.mp hx).mono fun _ hw => ⟨_, hw⟩
  · intro hn
    exact T.solve (fun i => Prod.snd ⁻¹' A i)
      (h.mono fun _ hi => hi.preimage equivar_snd) (Classical.ofNonempty : T.Obj X) hn

theorem tendsto_h (ha : ∀ᶠ i in u, (src i).Stable (A i)) (hb : ∀ᶠ i in u, (src i).Stable (B i)) :
    Tendsto (fun i => s i * (src i).h (A i) (B i)) u
      (𝓝 (T.target.h (T.set A) (T.set B))) :=
  T.tendsto A B ha hb

theorem set_subset_iff (ha : ∀ᶠ i in u, (src i).Stable (A i))
    (hb : ∀ᶠ i in u, (src i).Stable (B i)) :
    T.set A ⊆ T.set B ↔ T.target.h (T.set A) (T.set B) = 0 :=
  ⟨(T.stable_set ha).h_subset, T.reflect A B ha hb⟩

theorem set_subset_iff_tendsto (ha : ∀ᶠ i in u, (src i).Stable (A i))
    (hb : ∀ᶠ i in u, (src i).Stable (B i)) :
    T.set A ⊆ T.set B ↔ Tendsto (fun i => s i * (src i).h (A i) (B i)) u (𝓝 0) := by
  rw [T.set_subset_iff ha hb]
  exact ⟨fun h => h ▸ T.tendsto_h ha hb, tendsto_nhds_unique (T.tendsto_h ha hb)⟩

/-- Transfer a family of functions, provided pointwise application
on representatives can be realized (in particular, this holds for
eventually equivariant maps). -/
def map (f : ∀ i, X i → Y i) (x : T.Obj X) : T.Obj Y :=
  Classical.epsilon fun y => ∀ᶠ ω in T.env, T.rep y ω = f (T.idx ω) (T.rep x ω)

variable {f : ∀ i, X i → Y i}

omit [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
private theorem stableGraph (hf : ∀ᶠ i in u, (src i).Equivar (f i)) :
    ∀ᶠ i in u, (src i).Stable {p : X i × Y i | p.2 = f i p.1} := by
  filter_upwards [hf] with i hi
  rintro m ⟨x, y⟩ (h : y = f i x)
  subst y
  exact (hi m x).symm

theorem rep_map (hf : ∀ᶠ i in u, (src i).Equivar (f i)) (x : T.Obj X) :
    ∀ᶠ ω in T.env, T.rep (T.map f x) ω = f (T.idx ω) (T.rep x ω) := by
  have h : ∃ y : T.Obj Y, ∀ᶠ ω in T.env, T.rep y ω = f (T.idx ω) (T.rep x ω) :=
    T.solve _ (stableGraph hf) x (Eventually.of_forall fun ω => ⟨f _ (T.rep x ω), rfl⟩)
  exact Classical.epsilon_spec h

theorem map_eq (hf : ∀ᶠ i in u, (src i).Equivar (f i)) {x : T.Obj X} {y : T.Obj Y}
    (h : ∀ᶠ ω in T.env, f (T.idx ω) (T.rep x ω) = T.rep y ω) : T.map f x = y := by
  apply T.ext
  filter_upwards [T.rep_map hf x, h] with _ h₁ h₂ using h₁.trans h₂

theorem equivar_map (hf : ∀ᶠ i in u, (src i).Equivar (f i)) :
    T.target.Equivar (T.map f) := by
  intro m x
  apply T.map_eq hf
  have h := T.preserve _ (stableGraph hf) m (x := (x, T.map f x)) (T.rep_map hf x)
  exact (show ∀ᶠ ω in T.env, T.rep (m • T.map f x) ω = f _ (T.rep (m • x) ω) from h).mono
    fun _ => Eq.symm

theorem injective_map (hf : ∀ᶠ i in u, (src i).Equivar (f i))
    (hi : ∀ᶠ i in u, Function.Injective (f i)) :
    Function.Injective (T.map f) := by
  intro x y h
  have hx := T.rep_map hf x
  rw [h] at hx
  apply T.ext
  filter_upwards [hx, T.rep_map hf y, T.eventually hi] with _ a b c using c (a.symm.trans b)

theorem set_preimage (hf : ∀ᶠ i in u, (src i).Equivar (f i)) (B : ∀ i, Set (Y i)) :
    T.set (fun i => f i ⁻¹' B i) = T.map f ⁻¹' T.set B := by
  ext x
  rw [mem_preimage, mem_set, mem_set]
  simp only [mem_preimage]
  apply eventually_congr
  filter_upwards [T.rep_map hf x] with _ e
  rw [e]

theorem set_image (hf : ∀ᶠ i in u, (src i).Equivar (f i))
    (ha : ∀ᶠ i in u, (src i).Stable (A i)) :
    T.set (fun i => f i '' A i) = T.map f '' T.set A := by
  apply Subset.antisymm
  · intro y hy
    let R i := {p : Y i × X i | p.2 ∈ A i ∧ f i p.2 = p.1}
    have hs : ∀ᶠ i in u, (src i).Stable (R i) := by
      filter_upwards [hf, ha] with i fi ai
      intro m p h
      exact ⟨ai m h.1, (fi m p.2).trans (congrArg (m • ·) h.2)⟩
    obtain ⟨x, hx⟩ := T.solve R hs y hy
    exact ⟨x, hx.mono fun _ => And.left, T.map_eq hf (hx.mono fun _ => And.right)⟩
  · rw [image_subset_iff, ← T.set_preimage hf]
    exact T.set_mono (Eventually.of_forall fun _ => subset_preimage_image _ _)

theorem set_range (hf : ∀ᶠ i in u, (src i).Equivar (f i)) :
    T.set (fun i => range (f i)) = range (T.map f) := by
  simpa [set_univ] using T.set_image hf (A := fun _ => univ) (Eventually.of_forall fun _ => stable_univ)

theorem surjective_map (hf : ∀ᶠ i in u, (src i).Equivar (f i))
    (hs : ∀ᶠ i in u, Function.Surjective (f i)) :
    Function.Surjective (T.map f) := by
  rw [← range_eq_univ, ← T.set_range hf, ← T.set_univ]
  exact T.set_congr (hs.mono fun _ => Function.Surjective.range_eq)

/-- Lift a family of (eventually) invariant constants. -/
def val (a : ∀ i, X i) : T.Obj X :=
  T.map (X := X) (fun i _ => a i) Classical.ofNonempty

theorem rep_val {a : ∀ i, X i} (h : ∀ᶠ i in u, ∀ m : (src i).M, m • a i = a i) :
    ∀ᶠ ω in T.env, T.rep (T.val a) ω = a (T.idx ω) :=
  T.rep_map (X := X) (f := fun i _ => a i) (h.mono fun _ hi m _ => (hi m).symm) _

theorem smul_val {a : ∀ i, X i} (h : ∀ᶠ i in u, ∀ m : (src i).M, m • a i = a i)
    (m : T.target.M) : m • T.val a = T.val a := by
  have hs : T.target.Stable (T.set (fun i => {a i})) :=
    T.stable_set (h.mono fun i hi n x (hx : x = a i) => by rw [hx, hi]; rfl)
  rw [T.set_singleton_of (T.rep_val h)] at hs
  exact hs m rfl

/-! ### Products -/

/-- Pair transferred points. -/
def pair (x : T.Obj X) (y : T.Obj Y) : T.Obj (fun i => X i × Y i) :=
  (T.pairing x y).choose

theorem rep_pair (x : T.Obj X) (y : T.Obj Y) :
    ∀ᶠ ω in T.env, T.rep (T.pair x y) ω = (T.rep x ω, T.rep y ω) :=
  (T.pairing x y).choose_spec

/-- Split transferred pairs. -/
def split (z : T.Obj (fun i => X i × Y i)) : T.Obj X × T.Obj Y :=
  (T.map (fun _ => Prod.fst) z, T.map (fun _ => Prod.snd) z)

theorem rep_split (z : T.Obj (fun i => X i × Y i)) :
    ∀ᶠ ω in T.env, (T.rep (T.split z).1 ω, T.rep (T.split z).2 ω) = T.rep z ω := by
  filter_upwards [T.rep_map (f := fun _ => Prod.fst) (Eventually.of_forall fun _ => equivar_fst) z,
    T.rep_map (f := fun _ => Prod.snd) (Eventually.of_forall fun _ => equivar_snd) z]
    with _ h₁ h₂ using Prod.ext h₁ h₂

theorem equivar_split : T.target.Equivar (T.split (X := X) (Y := Y)) :=
  (T.equivar_map (Eventually.of_forall fun _ => equivar_fst)).prodMk
    (T.equivar_map (Eventually.of_forall fun _ => equivar_snd))

@[simp] theorem pair_split (z : T.Obj (fun i => X i × Y i)) :
    T.pair (T.split z).1 (T.split z).2 = z := by
  apply T.ext
  filter_upwards [T.rep_pair (T.split z).1 (T.split z).2, T.rep_split z]
    with _ h₁ h₂ using h₁.trans h₂

@[simp] theorem split_pair (x : T.Obj X) (y : T.Obj Y) :
    T.split (T.pair x y) = (x, y) := by
  have h := (T.rep_split (T.pair x y)).and (T.rep_pair x y)
  exact Prod.ext (T.ext (h.mono fun _ e => congrArg Prod.fst (e.1.trans e.2)))
    (T.ext (h.mono fun _ e => congrArg Prod.snd (e.1.trans e.2)))

def splitEquiv : T.Obj (fun i => X i × Y i) ≃ T.Obj X × T.Obj Y :=
  ⟨T.split, fun p => T.pair p.1 p.2, T.pair_split, fun p => T.split_pair p.1 p.2⟩

theorem smul_pair (m : T.target.M) (x : T.Obj X) (y : T.Obj Y) :
    m • T.pair x y = T.pair (m • x) (m • y) := by
  have hi : Function.Injective (T.split (X := X) (Y := Y)) := T.splitEquiv.injective
  apply hi
  rw [T.equivar_split, split_pair, split_pair]; rfl

theorem set_prod (A : ∀ i, Set (X i)) (B : ∀ i, Set (Y i)) :
    T.set (fun i => A i ×ˢ B i) = T.split ⁻¹' (T.set A ×ˢ T.set B) := by
  ext z
  rw [mem_preimage, mem_prod, mem_set, mem_set, mem_set, ← eventually_and]
  apply eventually_congr
  filter_upwards [T.rep_split z] with _ h
  rw [← h]; rfl

variable {Z : I → Type} [∀ i, MulAction (src i).M (Z i)] [∀ i, Nonempty (Z i)]

/-- Lift a binary operation. -/
def map₂ (g : ∀ i, X i × Y i → Z i) (x : T.Obj X) (y : T.Obj Y) : T.Obj Z :=
  T.map g (T.pair x y)

variable {g : ∀ i, X i × Y i → Z i}

theorem rep_map₂ (hg : ∀ᶠ i in u, (src i).Equivar (g i)) (x : T.Obj X) (y : T.Obj Y) :
    ∀ᶠ ω in T.env, T.rep (T.map₂ g x y) ω = g (T.idx ω) (T.rep x ω, T.rep y ω) := by
  filter_upwards [T.rep_map hg (T.pair x y), T.rep_pair x y]
    with _ h₁ h₂ using h₁.trans (congrArg _ h₂)

theorem smul_map₂ (hg : ∀ᶠ i in u, (src i).Equivar (g i))
    (m : T.target.M) (x : T.Obj X) (y : T.Obj Y) :
    m • T.map₂ g x y = T.map₂ g (m • x) (m • y) := by
  rw [map₂, ← T.equivar_map hg, smul_pair]; rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
