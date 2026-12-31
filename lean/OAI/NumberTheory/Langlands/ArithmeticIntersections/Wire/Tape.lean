module

public import OAI.NumberTheory.Langlands.Tensor.Price.Law.Placement
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Sparse arrays on lists of rows
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

/-- Format with scores. We mostly use rows supported everywhere,
either unit array or unit array with signs. -/
structure Tape (X α : Type) where
  fmt : Format X α
  score : α → ℝ
  valid : fmt.LocalSum score

/-- A price on the plane, with trivial metric law. Also bundles
two API hypotheses as fields for convenience. -/
structure Fare (K : Type) [Field K] where
  price : Price ℂ K
  law : price.MetricLaw .trivial
  scores : ScoreAPI
  placement : PlacementAPI

variable {K X Y α β : Type} [Field K]

namespace Tape

@[ext (iff := false)]
lemma ext {T U : Tape X α}
    (hf : ∀ x a b, T.fmt.eqAt x a b ↔ U.fmt.eqAt x a b)
    (hs : ∀ a, T.score a = U.score a) : T = U := by
  have := Format.ext hf
  have := funext hs
  cases T; cases U; congr

@[simps]
def map (T : Tape X α) (f : X → Y) : Tape Y α where
  fmt := T.fmt.map f
  score := T.score
  valid := T.valid.map _

@[simps]
def bump (T : Tape X α) (c : ℝ) : Tape X α where
  fmt := T.fmt
  score i := T.score i + c
  valid := T.valid.add (.const _)

@[simps]
def pull (T : Tape X α) (f : β ↪ α) : Tape X β where
  fmt := T.fmt.pull f
  score i := T.score (f i)
  valid := T.valid.pull _

@[simps]
def prod (T : Tape X α) (U : Tape X β) : Tape X (α × β) where
  fmt := T.fmt.prod U.fmt
  score i := T.score i.1 + U.score i.2
  valid := T.valid.prod U.valid

@[simp]
lemma map_prod (T : Tape X α) (U : Tape X β) (f : X → Y) :
    (T.prod U).map f = (T.map f).prod (U.map f) := by
  refine ext ?_ (fun _ => rfl)
  simp only [prod_fmt, map_fmt, Format.prod_eqAt, Format.map_eqAt]
  simp only [forall_and, implies_true]

@[simp]
lemma map_map {Z : Type} (T : Tape X α) (f : X → Y) (g : Y → Z) :
    (T.map f).map g = T.map (g ∘ f) := by
  refine ext ?_ (fun _ => rfl)
  intro x a b
  exact ⟨fun h z hz => h _ hz z rfl,
    fun h y hy z hz => h z (by simp [hz, hy])⟩

end Tape

namespace Fare

variable (p : Fare K) [Finite α] [Finite β]

lemma sc : p.price.ScoreLaw .trivial :=
  @ScoreAPI.score p.scores _ _ _ _ _ p.law.toLaw

/-- Real price on array of units. Use with nonempty row type. -/
@[no_expose] def toll (T : Tape ℂ α) (t : α → Kˣ) : ℝ :=
  (p.price.score T.fmt (fun i => (t i : K)) T.score).unbotD 0

/-- Price on unsigned array. -/
def cost (T : Tape ℂ α) : ℝ :=
  p.toll T (fun _ => 1)

variable [Nonempty α] [Nonempty β]

lemma coe_toll (T : Tape ℂ α) (t : α → Kˣ) :
    (p.toll T t : WithBot ℝ) =
      p.price.score T.fmt (fun i => (t i : K)) T.score := by
  have h : p.price.score T.fmt (fun i => (t i : K)) T.score ≠ ⊥ := by
    rw [Ne, p.sc.bot_iff]
    exact fun h => Units.ne_zero _ (congrFun h (Classical.ofNonempty))
  unfold toll
  generalize p.price.score T.fmt (fun i => (t i : K)) T.score = z at *
  cases z
  · exact (h rfl).elim
  · rfl

lemma coe_cost (T : Tape ℂ α) :
    (p.cost T : WithBot ℝ) =
      p.price.score T.fmt (fun _ => 1) T.score :=
  p.coe_toll _ _

lemma toll_prod (T : Tape ℂ α) (U : Tape ℂ β) (t : α → Kˣ) (u : β → Kˣ) :
    p.toll (T.prod U) (fun i => t i.1 * u i.2) =
      p.toll T t + p.toll U u := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, coe_toll, coe_toll, coe_toll]
  exact p.sc.prod (fun i => (t i : K)) (fun i => (u i : K)) T.valid U.valid

lemma cost_prod (T : Tape ℂ α) (U : Tape ℂ β) :
    p.cost (T.prod U) = p.cost T + p.cost U := by
  simpa only [cost, one_mul] using p.toll_prod T U (fun _ => 1) (fun _ => 1)

lemma toll_site (T : Tape ℂ α) (t d : α → Kˣ) (x : ℂ)
    (hd : ∀ i j, T.fmt.eqAt x i j → d i = d j) :
    p.toll T (fun i => d i * t i) = p.toll T t := by
  rw [← WithBot.coe_eq_coe, coe_toll, coe_toll]
  exact p.sc.site_scale x _ (fun i => d i)
    (fun i j h => by rw [hd i j h]) T.valid T.valid
    (fun i _ => by rw [Tariff.charge_trivial (Units.ne_zero _), zero_add])

lemma toll_eq_cost (T : Tape ℂ α) (d : α → Kˣ) (x : ℂ)
    (hd : ∀ i j, T.fmt.eqAt x i j → d i = d j) :
    p.toll T d = p.cost T := by
  simpa only [cost, mul_one] using p.toll_site T (fun _ => 1) d x hd

lemma cost_le (T U : Tape ℂ α) (c : ℝ)
    (hf : T.fmt = U.fmt)
    (hs : ∀ i, T.score i ≤ U.score i + c) :
    p.cost T ≤ p.cost U + c := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, coe_cost, coe_cost, hf]
  exact p.sc.mono U.valid c (fun i _ => hs i)

lemma cost_bump (T : Tape ℂ α) (c : ℝ) :
    p.cost (T.bump c) = p.cost T + c := by
  have h := p.cost_le T (T.bump c) (-c) rfl (by simp)
  exact le_antisymm (p.cost_le _ _ _ rfl (fun _ => le_rfl)) (by linarith)

lemma cost_read (T U : Tape ℂ α)
    (hf : ∀ x i j, U.fmt.eqAt x i j → T.fmt.eqAt x i j)
    (hs : ∀ i, T.score i ≤ U.score i) :
    p.cost T ≤ p.cost U := by
  rw [← WithBot.coe_le_coe, coe_cost, coe_cost]
  have h := p.sc.push_le rfl T.fmt (fun _ => 1) (fun i => i) T.score
    U.valid (fun x i j _ _ => hf x i j) (fun i _ => hs i)
  have f (j : α) : ∑ᶠ _i : {i // i = j}, (1 : K) = 1 := by
    let : Unique {i // i = j} := ⟨⟨⟨j,rfl⟩⟩, fun i => Subtype.ext i.2⟩
    simp [finsum_eq_sum_of_fintype]
  simpa only [f] using h

omit [Nonempty β] in
lemma cost_piece (T : Tape ℂ α) (U : Tape ℂ β) (s : Set β) (f : α → β)
    (hr : ∀ i, i ∈ s ↔ i ∈ Set.range f)
    (hf : ∀ x i j, U.fmt.eqAt x (f i) (f j) ↔ T.fmt.eqAt x i j)
    (hs : ∀ i, T.score i = U.score (f i)) :
    p.price.score U.fmt (s.indicator fun _ => 1) U.score =
      (p.cost T : WithBot ℝ) := by
  rw [coe_cost]
  refine (p.sc.pad f ⟨hf, ?_, ?_⟩ T.valid U.valid (fun i _ => hs i)).symm
  · exact fun i => Set.indicator_of_mem ((hr _).mpr ⟨i,rfl⟩) _
  · exact fun i h => Set.indicator_of_notMem (mt (hr _).mp h) _

/-- Select face of U, then weaken the information at sites. -/
lemma cost_face (T : Tape ℂ α) (U : Tape ℂ β) (f : α → β) (z : β → ℝ)
    (hv : U.fmt.LocalSum z) (hz : ∀ i, 0 ≤ z i)
    (hr : ∀ i, z i = 0 ↔ i ∈ Set.range f)
    (hf : ∀ x i j, U.fmt.eqAt x (f i) (f j) → T.fmt.eqAt x i j)
    (hs : ∀ i, T.score i ≤ U.score (f i)) :
    p.cost T ≤ p.cost U := by
  have hi : Function.Injective f := by
    intro i j e
    exact T.fmt.sep (fun x => hf x i j (by rw [e]))
  let A := U.pull ⟨f,hi⟩
  refine (p.cost_read _ A hf hs).trans ?_
  rw [← WithBot.coe_le_coe, ← p.cost_piece A U {i | z i = 0} f hr
    (fun _ _ _ => Iff.rfl) (fun _ => rfl), coe_cost]
  exact p.sc.face_le _ U.valid hv _ (fun i _ => hz i)

lemma cost_equiv (T : Tape ℂ α) (U : Tape ℂ β) (f : α → β)
    (hr : Function.Surjective f)
    (hf : ∀ x i j, U.fmt.eqAt x (f i) (f j) ↔ T.fmt.eqAt x i j)
    (hs : ∀ i, T.score i = U.score (f i)) :
    p.cost T = p.cost U := by
  rw [← WithBot.coe_eq_coe, ← p.cost_piece T U Set.univ f
    (fun i => iff_of_true trivial (hr i)) hf hs, Set.indicator_univ, coe_cost]

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
