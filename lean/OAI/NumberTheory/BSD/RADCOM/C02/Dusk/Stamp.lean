module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Asset

/-! # Reading ledgers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter Topology OAI.NumberTheory.RankCircuits

variable {α β X Y : Type}
variable (S : Scene) (p : Nat.Primes)

/-- Stamp f at site s. Use only for nonempty finite label types. -/
def stamp (s : S.Site) (f : α → X) : Ledger S p α :=
  pack fun i => Aero.stamp i.market s f

variable [Finite α] [Nonempty α]

instance (s : S.Site) (f : α → X) : Token (stamp S p s f) :=
  pack_token (.of_forall fun _ => token_stock (Aero.stock_stamp ..))

omit [Nonempty α] in
@[simp] lemma pre_stamp [Finite β] [Nonempty β] (k : β → α) (s) (f : α → X) :
    pre k (stamp S p s f) = stamp S p s (f ∘ k) := by
  simp [stamp]

variable (s : S.Site)

lemma stamp_le {f : α → X} {g : α → Y} (h : ∀ a b, g a = g b → f a = f b) :
    stamp S p s f ≤ stamp S p s g :=
  pack_mono (.of_forall fun _ => Aero.stamp_mono _ h)

lemma stamp_congr {f : α → X} {g : α → Y} (h : ∀ a b, f a = f b ↔ g a = g b) :
    stamp S p s f = stamp S p s g :=
  pack_congr (.of_forall fun _ => Aero.stamp_congr _ h)

lemma stamp_le_id (f : α → X) : stamp S p s f ≤ stamp S p s id :=
  stamp_le _ _ _ (fun _ _ h => congrArg _ h)

@[simp] lemma stamp_const (x : X) : stamp S p s (fun _ : α => x) = 0 := by
  rw [stamp, ← pack_zero]
  refine pack_congr (.of_forall fun i => ?_)
  rw [← Aero.labels_zero]
  exact Aero.labels_eq (by simp)

lemma stamp_add (f : α → X) (g : α → Y) :
    stamp S p s f + stamp S p s g = stamp S p s (fun a => (f a, g a)) := by
  unfold stamp Aero.stamp
  rw [← pack_add]
  refine pack_congr (.of_forall fun i => ?_)
  rw [Aero.labels_add]
  refine Aero.labels_eq (fun t a b => ?_)
  by_cases h : t = s <;> simp [h,Subtype.ext_iff]

lemma stamp_sum {ι : Type} [Fintype ι] {X : ι → Type} (f : ∀ i, α → X i) :
    ∑ i, stamp S p s (f i) = stamp S p s (fun a i => f i a) := by
  unfold stamp
  rw [← pack_sum]
  simp only [Aero.stamp_sum]


lemma stamp_le_add {Z : Type} {f : α → X} {g : α → Y} {k : α → Z}
    (h : ∀ a b, g a = g b → k a = k b → f a = f b) :
    stamp S p s f ≤ stamp S p s g + stamp S p s k := by
  rw [stamp_add]
  exact stamp_le _ _ _ fun _ _ e => h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2

lemma stamp_le_sum {ι : Type} [Fintype ι] {Y : ι → Type}
    {f : α → X} {g : ∀ i, α → Y i}
    (h : ∀ a b, (∀ i, g i a = g i b) → f a = f b) :
    stamp S p s f ≤ ∑ i, stamp S p s (g i) := by
  rw [stamp_sum]
  exact stamp_le _ _ _ fun _ _ e => h _ _ (congrFun e)

variable {S s}

lemma stamp_copy {t d} (h : Scene.Step s t d) (f : α → X) :
    stamp S p s f + stamp S p t f ≤
    stamp S p s f + cash (d * Real.log (Nat.card (Set.range f))) := by
  unfold stamp
  rw [← pack_add, ← pack_coin_lim ((metric S p h).mul_const
    (Real.log (Nat.card (Set.range f)))), ← pack_add]
  refine pack_mono (.of_forall fun i => ?_)
  exact Aero.stamp_copy (P:=i.market) s t f

lemma stamp_move {t d} (h : Scene.Step s t d) (f : α → X) :
    stamp S p t f ≤ stamp S p s f + cash (d * Real.log (Nat.card (Set.range f))) :=
  (le_add_of_nonneg_left (token_nn _)).trans (stamp_copy p h f)


variable {p} (day : Day S p)
open scoped Classical

lemma cost_stamp_pair {t d} (h : Scene.Step s t d) :
    cost day (stamp S p s (@id α) + stamp S p t id) =
    ↑(d * Real.log (Nat.card α)) := by
  unfold stamp
  rw [← pack_add]
  apply tendsto_nhds_unique (cost_spec ..)
  refine (EReal.tendsto_coe.mpr (((metric S p h).mono_left day.dawn).mul_const
    (Real.log (Nat.card α)))).congr (fun i => ?_)
  symm
  simpa [QPrice.dist] using Aero.cost_stamps (P:=i.market) (α:=α)
    (fun b : Bool => if b then s else t)

@[simp] lemma cost_stamp_id (s : S.Site) :
    cost day (stamp S p s (@id α)) = 0 := by
  simpa only [token_sq, zero_mul, EReal.coe_zero] using
    cost_stamp_pair (α:=α) day (.refl s)
