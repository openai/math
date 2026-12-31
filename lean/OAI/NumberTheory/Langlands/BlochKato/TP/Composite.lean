module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-! # Composing transfers -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace TanShift

variable {E : Point} (T : TanShift E)

theorem stable_cset {X : Type} [MulAction E.M X] [Nonempty X] {s : Set X}
    (hs : E.Stable s) : T.target.Stable (T.cset s) :=
  T.stable_set (Eventually.of_forall fun _ => hs)

theorem h_cset {X : Type} [MulAction E.M X] [Nonempty X] {s t : Set X}
    (hs : E.Stable s) (ht : E.Stable t) :
    T.target.h (T.cset s) (T.cset t) = E.h s t := by
  apply tendsto_nhds_unique
    (T.tendsto_h (Eventually.of_forall fun _ => hs) (Eventually.of_forall fun _ => ht))
  simpa only [one_mul] using tendsto_const_nhds

namespace Composite

/-- Wrapper to avoid addition diamonds (`Point.Transfer` supplies
additive structure using choices). -/
structure Wrap (X : Type) where val : X

instance {X : Type} [Nonempty X] : Nonempty (Wrap X) := Nonempty.map Wrap.mk inferInstance

instance {X M : Type} [Monoid M] [MulAction M X] : MulAction M (Wrap X) where
  smul m x := ⟨m • x.val⟩
  one_smul x := congrArg Wrap.mk (one_smul M x.val)
  mul_smul m n x := congrArg Wrap.mk (mul_smul m n x.val)

lemma Wrap.bijective (X : Type) : Function.Bijective (Wrap.val : Wrap X → X) :=
  ⟨fun _ _ h => congrArg Wrap.mk h, fun x => ⟨⟨x⟩,rfl⟩⟩

lemma Wrap.equivar_val {X : Type} [MulAction E.M X] :
    E.Equivar (Wrap.val : Wrap X → X) := fun _ _ => rfl

lemma Wrap.h {X : Type} [MulAction E.M X] (s t : Set X) :
    E.h (Wrap.val ⁻¹' s) (Wrap.val ⁻¹' t) = E.h s t := by
  rw [equivar_val.h_preimage, image_preimage_eq _ (bijective X).surjective]

lemma stone_small {X : Type} [MulAction E.M X] [Nonempty X]
    (h : E.Stone X) : Cardinal.mk X ≤ Cardinal.mk E.M := by
  rcases h.compact with e | ⟨x,hx⟩
  · exact (Set.univ_nonempty.ne_empty e).elim
  · exact Cardinal.mk_le_of_surjective (f := fun m : E.M => m • x) (fun y =>
      show y ∈ MulAction.orbit E.M x by rw [hx]; trivial)

variable {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable (U : Point.Transfer (fun _ => T.target) u s κ)

variable {X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]
variable {Y : ℕ → Type} [∀ n, MulAction E.M (Y n)] [∀ n, Nonempty (Y n)]

variable (X) in
abbrev Carrier := Wrap (U.Obj fun n => T.copy (X n))

abbrev rep (x : Carrier T U X) (p : U.Ω × T.Ω) : X (U.idx p.1) :=
  T.rep (U.rep x.val p.1) p.2

abbrev env : Filter (U.Ω × T.Ω) := U.env.curry T.env

theorem pairing (x : Carrier T U X) (y : Carrier T U Y) :
    ∃ z : Carrier T U (fun n => X n × Y n),
      ∀ᶠ p in env T U, rep T U z p = (rep T U x p, rep T U y p) := by
  let f (n : ℕ) : T.copy (X n) × T.copy (Y n) → T.copy (X n × Y n) :=
    fun p => T.pair p.1 p.2
  have hf (n) : T.target.Equivar (f n) :=
    fun _ _ => (T.smul_pair ..).symm
  refine ⟨⟨U.map₂ f x.val y.val⟩, ?_⟩
  rw [eventually_curry_iff]
  exact (U.rep_map₂ (Eventually.of_forall hf) x.val y.val).mono fun ω h => by
    unfold rep
    dsimp only
    rw [h]
    exact T.rep_pair _ _

abbrev rel (R : ∀ n, Set (X n × Y n)) (n : ℕ) :
    Set (T.copy (X n) × T.copy (Y n)) :=
  {p | ∀ᶠ σ in T.env, (T.rep p.1 σ, T.rep p.2 σ) ∈ R n}

lemma rel_stable {R : ∀ n, Set (X n × Y n)} (h : ∀ᶠ n in u, E.Stable (R n)) :
    ∀ᶠ n in u, T.target.Stable (rel T R n) :=
  h.mono fun n hn => T.preserve (fun _ => R n) (Eventually.of_forall fun _ => hn)

theorem solve (R : ∀ n, Set (X n × Y n)) (hs : ∀ᶠ n in u, E.Stable (R n))
    (x : Carrier T U X)
    (h : ∀ᶠ p in env T U, ∃ y, (rep T U x p, y) ∈ R (U.idx p.1)) :
    ∃ y : Carrier T U Y, ∀ᶠ p in env T U,
      (rep T U x p, rep T U y p) ∈ R (U.idx p.1) := by
  rw [eventually_curry_iff] at h
  obtain ⟨y,hy⟩ := U.solve (rel T R) (rel_stable T hs) x.val (by
    filter_upwards [U.eventually hs,h] with ω hω h
    exact T.solve (fun _ => R (U.idx ω)) (Eventually.of_forall fun _ => hω) _ h)
  exact ⟨⟨y⟩, hy⟩

variable (X) in
theorem stone
    (big : ∀ᶠ n in u, Cardinal.mk T.target.M ≤ κ n)
    (h : ∀ᶠ n in u, Cardinal.mk (X n) ≤ size E) :
    U.target.Stone (Carrier T U X) := by
  apply Point.Stone.of_bijective _ Wrap.equivar_val (Wrap.bijective _)
  apply U.stone
  exact (h.and big).mono fun _ ⟨hx,hκ⟩ =>
    (stone_small (T.stone _ (Eventually.of_forall fun _ => hx))).trans hκ

abbrev inner (A : ∀ n, Set (X n)) (n) := T.cset (A n)

theorem reflects (A B : ∀ n, Set (X n)) (ha : ∀ᶠ n in u, E.Stable (A n))
    (hb : ∀ᶠ n in u, E.Stable (B n)) :
    U.target.h (Wrap.val ⁻¹' U.set (inner T A)) (Wrap.val ⁻¹' U.set (inner T B)) = 0 →
      Wrap.val ⁻¹' U.set (inner T A) ⊆ Wrap.val ⁻¹' U.set (inner T B) := by
  rw [Wrap.h]
  intro h
  exact preimage_mono (U.reflect (inner T A) (inner T B)
    (ha.mono fun _ => T.stable_cset)
    (hb.mono fun _ => T.stable_cset) h)

open scoped Topology in
theorem costs (A B : ∀ n, Set (X n)) (ha : ∀ᶠ n in u, E.Stable (A n))
    (hb : ∀ᶠ n in u, E.Stable (B n)) :
    Tendsto (fun n => s n * E.h (A n) (B n)) u
      (𝓝 (U.target.h (Wrap.val ⁻¹' U.set (inner T A)) (Wrap.val ⁻¹' U.set (inner T B)))) := by
  rw [Wrap.h]
  refine (U.tendsto (inner T A) (inner T B)
    (ha.mono fun _ => T.stable_cset)
    (hb.mono fun _ => T.stable_cset)).congr' ?_
  exact (ha.and hb).mono fun n h => congrArg (s n * ·) (T.h_cset h.1 h.2)

end Composite

open Composite

variable {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable (U : Point.Transfer (fun _ => T.target) u s κ)

variable (k : ℕ → Cardinal.{0})

/-- Compose T (unscaled, constant index input) then U.
All projections reduce at instances transparency. In particular
`.target` is definitionally `U.target`. See `TargetRingTC` to cope with
typeclass synthesis between these two presentations.
-/
@[instance_reducible]
def composed (big : ∀ᶠ n in u, Cardinal.mk T.target.M ≤ κ n)
    (small : ∀ᶠ n in u, k n ≤ size E) :
    Point.Transfer (fun _ => E) u s k where
  target := U.target
  Ω := U.Ω × T.Ω
  idx p := U.idx p.1
  env := Composite.env T U
  projection := by
    refine Eq.trans ?_ U.projection
    refine Filter.ext fun S => ?_
    change (∀ᶠ ω in U.env, ∀ᶠ _ in T.env, U.idx ω ∈ S) ↔ ∀ᶠ ω in U.env, U.idx ω ∈ S
    simp
  Obj := Carrier T U
  action := inferInstance
  inh := inferInstance
  rep := Composite.rep T U
  eq_of_eventually h := by
    apply (Wrap.bijective _).injective
    apply U.ext
    rw [eventually_curry_iff] at h
    exact h.mono fun _ h => by apply T.ext; exact h
  pairing := pairing T U
  preserve R h m x hx :=
    U.preserve (rel T R) (rel_stable T h) m (x := (x.1.val,x.2.val)) hx
  solve := solve T U
  stone X _ _ h := stone T U X big ((h.and small).mono fun _ h => h.1.trans h.2)
  reflect := reflects T U
  tendsto := costs T U

end TanShift

/-! ### Definitional equality bridge for typeclass synthesis

Use `open scoped OAI.NumberTheory.Langlands.BlochKato.TP.TargetRingTC` when modules in two different
presentations of a target Point interact. The scoped instances let us
resolve `Module U.target.R (Z.Obj X)` when `Z.target` is definitionally
`U.target` (at instances transparency), with instance also defeq.
No change of instance is intended. Don't supply hypotheses using
`Same` yourself; it's just for delaying unification.

This does not in general deal with inference of an implicit transfer.
E.g., a lemma with arguments `(v : Z.target.R) (x : Z.Obj X)` may need
the argument Z specified explicitly when v is typed over U's ring.

And in dependent rewriting, as always, expressions mentioning U
need not mention Z and vice versa; avoid trying to abstract on the transfer.
-/

namespace TargetRingTC

class Same (P Q : Point) : Prop where eq : P = Q

scoped instance (P : Point) : Same P P := ⟨rfl⟩

variable {I : Type} {src : I → Point} {u' : Ultrafilter I} {s' : I → ℝ≥0∞} {κ' : I → Cardinal.{0}}
variable (P : Point) (F : Point.Transfer src u' s' κ') [h : Same P F.target]
variable (X : I → Type) [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]

scoped instance (priority := low) : MulAction P.M (F.Obj X) :=
  h.eq.symm ▸ inferInstanceAs (MulAction F.target.M (F.Obj X))

variable [∀ i, AddCommGroup (X i)] [∀ i, Point.ActsAdd (src i) (X i)]

scoped instance (priority := low) : DistribMulAction P.M (F.Obj X) :=
  h.eq.symm ▸ inferInstanceAs (DistribMulAction F.target.M (F.Obj X))

scoped instance (priority := low) : Module P.R (F.Obj X) :=
  h.eq.symm ▸ inferInstanceAs (Module F.target.R (F.Obj X))

end TargetRingTC

end OAI.NumberTheory.Langlands.BlochKato.TP
