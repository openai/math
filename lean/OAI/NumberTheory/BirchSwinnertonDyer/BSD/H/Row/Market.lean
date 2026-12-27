module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Decks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ordinary

/-!
# Market: ultralimit deck pricing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J P K : Type} [Field K] {A B C D : Shape J}
  {F : Deck P A} {G : Deck P B} {H : Deck P C} {I : Deck P D}

/-- Market common to endpoint pricing and the auxiliary spectator
argument. Metric and atmospheric assumptions come later. -/
structure Market (J P K : Type) [Field K] where
  u : Ultrafilter J
  p : J → TF P K

namespace Market

variable (m : Market J P K)

def scalar (r : J → K) (j : J) := (m.p j).logVal (r j)

def Small (r : J → K) : Prop := Cheap m.u (m.scalar r)

/-- Scalar family paying a named cost at every index. -/
def Pays (r : J → K) (n : J → ℝ) : Prop :=
  ∀ j, m.scalar r j = ↑(n j)

/-- Free maps. -/
def Free (F : Deck P A) (G : Deck P B) (x : Mat A B K) : Prop :=
  Cheap m.u (F.cost G m.p x)

/-- Suitable as a column. -/
def Plain (F : Deck P A) : Prop := m.Free F F 1

/-- Edge weight. -/
def w (d : ℝ) (s : J → ℝ) (F : Deck P A) (G : Deck P B) (x : Mat A B K) :=
  weight m.u d s (F.cost G m.p x)

@[simp] theorem scalar_one : m.scalar 1 = 0 := funext fun _ => LogVal.map_one _

@[simp] theorem scalar_mul (r r') :
    m.scalar (r*r') = m.scalar r + m.scalar r' := funext fun _ => LogVal.map_mul ..


private theorem val_neg_one (v : LogVal K) : v (-1) = 0 := by
  have e : v (-1) + v (-1) = 0 := by rw [← v.map_mul]; simp
  generalize v (-1) = z at *
  induction z with
  | bot => simp at e
  | coe a =>
    rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_eq_coe] at e
    rw [show a = 0 by linarith, WithBot.coe_zero]

@[simp] theorem scalar_neg (r) : m.scalar (-r) = m.scalar r := by
  rw [← neg_one_mul, scalar_mul, show m.scalar (-1) = 0 from
    funext fun _ => val_neg_one _, zero_add]

theorem pays_one : m.Pays 1 0 := fun j => by simp

theorem small_one : m.Small 1 := by rw [Small,scalar_one]; exact .zero

variable {m} {r r' : J → K} {s t : J → ℝ} {d : ℝ}

theorem Pays.mul (h : m.Pays r s) (g : m.Pays r' t) :
    m.Pays (r*r') (s+t) := fun j => by
  rw [scalar_mul,Pi.add_apply,h,g,Pi.add_apply,WithBot.coe_add]

theorem Pays.ne_zero (h : m.Pays r s) (j) : r j ≠ 0 := by
  intro he
  have := h j
  simp [scalar,he] at this

theorem Pays.inv (h : m.Pays r s) : m.Pays r⁻¹ (-s) := by
  intro j
  refine WithBot.add_left_cancel (x:=↑(s j)) WithBot.coe_ne_bot ?_
  rw [← WithBot.coe_add,Pi.neg_apply,add_neg_cancel,← h j]
  simp [scalar,← LogVal.map_mul,h.ne_zero]


theorem Pays.inv_mul (h : m.Pays r s) : r⁻¹ * r = 1 :=
  funext fun j => inv_mul_cancel₀ (h.ne_zero j)

theorem Pays.mul_inv (h : m.Pays r s) : r * r⁻¹ = 1 :=
  (mul_comm ..).trans h.inv_mul

theorem Pays.neg (h : m.Pays r s) : m.Pays (-r) s :=
  fun _ => by rw [scalar_neg,h]

theorem Pays.small (h : m.Pays r s) (g : s ≤ 0) : m.Small r :=
  Cheap.zero.mono fun j => by rw [h,Pi.zero_apply,← WithBot.coe_zero,WithBot.coe_le_coe]; exact g j

theorem Small.mul (h : m.Small r) (g : m.Small r') : m.Small (r*r') := by
  rw [Small,scalar_mul]; exact Cheap.add h g

theorem Small.neg (h : m.Small r) : m.Small (-r) := by rw [Small,scalar_neg]; exact h

theorem Small.add (h : m.Small r) (g : m.Small r') : m.Small (r+r') :=
  (Cheap.sup h g).mono fun _ => LogVal.map_add_le_max ..

variable (m F G)

@[simp] theorem w_zero : m.w d s F G 0 = 0 := by
  rw [w,show _ = _ from funext (F.cost_zero G m.p), weight_bot]

theorem free_zero : m.Free F G 0 :=
  show m.w 1 0 F G 0 ≤ 1 by simp

theorem w_tr (x : Mat A B K) : m.w d s G F x.tr = m.w d s F G x := by
  rw [w,w,Deck.cost_tr]


theorem w_rpow (hd : 0 < d) {e} (he : 0 < e) (x) :
    m.w d s F G x ^ (d/e) = m.w e s F G x := weight_rpow hd he

variable {m F G} {x : Mat A B K}

theorem Free.w_le (hx : m.Free F G x) (hd : 0 < d) :
    m.w d 0 F G x ≤ 1 := Cheap.weight_le hx hd

theorem Free.tr (hx : m.Free F G x) : m.Free G F x.tr := by
  rw [Free, Deck.cost_tr]; exact hx

theorem Free.mm (hx : m.Free F G x) {y} (hy : m.Free G H y) :
    m.Free F H (x ◆ y) :=
  (Cheap.add hx hy).mono (F.cost_mm G _ _ _ _)

theorem Free.left (hx : m.Free F G x) (hd : 0 < d) (H : Deck P C) (y) :
    m.w d s F H (x ◆ y) ≤ m.w d s G H y :=
  (weight_mono hd.le (F.cost_mm G _ _ _ _)).trans (Cheap.add_left hx hd)

theorem Free.right (hx : m.Free F G x) (hd : 0 < d) (H : Deck P C) (y) :
    m.w d s H G (y ◆ x) ≤ m.w d s H F y :=
  (weight_mono hd.le (H.cost_mm F _ _ _ _)).trans (Cheap.add_right hx hd)

theorem w_mm (hd : 0 < d) (hx : m.w d s F G x ≠ ∞)
    {y} (hy : m.w d t G H y ≠ ∞) :
    m.w d (s+t) F H (x ◆ y) ≤ m.w d s F G x * m.w d t G H y :=
  (weight_mono hd.le (F.cost_mm G _ _ _ _)).trans (weight_add_finite hx hy).le


theorem Free.kron (hx : m.Free F G x) {y} (hy : m.Free H I y) :
    m.Free (F.prod H) (G.prod I) (x ⍟ y) := by
  rw [Free,Deck.cost_kron]; exact Cheap.add hx hy

theorem w_kron (hx : m.w d s F G x ≠ ∞) {y} (hy : m.w d t H I y ≠ ∞) :
    m.w d (s+t) (F.prod H) (G.prod I) (x ⍟ y) =
      m.w d s F G x * m.w d t H I y := by
  rw [w,Deck.cost_kron]; exact weight_add_finite hx hy

theorem Plain.prod (hf : m.Plain F) (hg : m.Plain G) : m.Plain (F.prod G) := by
  rw [Plain,← kron_one]; exact Free.kron hf hg

theorem plain_full (m : Market J P K) (f : ∀ j, Format P (A j)) : m.Plain (.full f) :=
  Cheap.zero.mono (Deck.cost_full_one f m.p)

theorem Plain.id (hf : m.Plain F) : m.Free F F 1 := hf

theorem plain_leg (m : Market J P K) (p) (A : Shape J) :
    m.Plain (.leg p A) := m.plain_full _

theorem Plain.inlay (hf : m.Plain F) {g} (hg : F.Inlay G g) :
    m.Free G F (graph K g) := by
  rw [Free, ← mm_one (graph K g), Deck.cost_inlay_left m.p hg]; exact hf


theorem Plain.of_reindex (hf : m.Plain F) (e : Reindex A B) (he : F.Inlay G (fun j => e j)) :
    m.Plain G := by
  have h : m.Free G F (e.mat K) := hf.inlay he
  simpa [Plain] using h.mm h.tr

theorem cost_smul (m : Market J P K) (F : Deck P A) (G : Deck P B) (r : J → K) (x) :
    F.cost G m.p (r • x) = m.scalar r + F.cost G m.p x :=
  funext fun j => F.cost_smul G m.p r x j

theorem Free.smul (hx : m.Free F G x) (hr : m.Small r) : m.Free F G (r • x) := by
  rw [Free,m.cost_smul]; exact Cheap.add hr hx

theorem Free.neg (hx : m.Free F G x) : m.Free F G (-x) := by
  simpa using hx.smul m.small_one.neg

variable (F G x) in
theorem Pays.w_smul (h : m.Pays r t) :
    m.w d (t+s) F G (r • x) = m.w d s F G x := by
  rw [w,m.cost_smul,funext h]; exact weight_add_real _

variable (F G x) in
theorem Pays.w_smul_const {c} (h : m.Pays r (fun _ => c)) :
    m.w d s F G (r • x) = fire d (↑c) * m.w d s F G x := by
  rw [w,m.cost_smul,funext h]; exact weight_add_const _

@[simp] theorem w_neg :
    m.w d s F G (-x) = m.w d s F G x := by
  simpa using m.pays_one.neg.w_smul (d:=d) (s:=s) F G x


/-- Bound when both decks are supported at one point (e.g. legs). -/
theorem cost_local {q : P} {j} (hf : F.On j {q}) (hg : G.On j {q}) {z}
    (h : ∀ a b, (m.p j).logVal (x j a b) ≤ z) :
    F.cost G m.p x j ≤ z := by
  have h' (i) : (m.p j).logVal ((F.tensor G x j).val i) ≤ z := by
    rcases i with ⟨i,k⟩
    change (m.p j).logVal (F.pad G x j i k) ≤ z
    by_cases e : F.pad G x j i k = 0
    · simp [e]
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := F.pad_support G e
    rw [Deck.pad_apply]; exact h ..
  have ht : (F.tensor G x j).On {q} := by
    unfold Box.On
    rw [Finset.coe_singleton]
    exact hf.prod hg
  simpa [Deck.cost] using (m.p j).entry_bound _ ht h'

theorem free_local {q : P} (hf : ∀ j, F.On j {q}) (hg : ∀ j, G.On j {q})
    (h : ∀ᶠ j in m.u, ∀ a b, (m.p j).logVal (x j a b) ≤ 0) :
    m.Free F G x :=
  Cheap.zero.mono' (h.mono fun _ hj => cost_local (hf _) (hg _) hj)

theorem free_leg (q : P) (h : ∀ᶠ j in m.u, ∀ a b, (m.p j).logVal (x j a b) ≤ 0) :
    m.Free (.leg q A) (.leg q B) x :=
  free_local (Deck.on_leg (Set.mem_singleton _) _) (Deck.on_leg (Set.mem_singleton _) _) h


section

variable {y : Mat A B K}

/-- Support at width d. -/
def Band (m : Market J P K) (F : Deck P A) (G : Deck P B) (d : ℝ) : Prop :=
  ∃ T : J → Finset P, (∀ᶠ j in m.u, F.On j (T j) ∧ G.On j (T j)) ∧
    Tendsto (fun j => (m.p j).width (T j)) m.u (𝓝 d)

private theorem add_bound (j) (T : Finset P) (hf : F.On j T) (hg : G.On j T) :
    F.cost G m.p (x+y) j ≤ lse ((m.p j).width T)
      (cond · (F.cost G m.p x j) (F.cost G m.p y j)) := by
  rw [Deck.cost]
  unfold Deck.tensor
  rw [Deck.pad_add]
  exact (m.p j).add_le_lse (b := (F.tensor G x j).toBox) (hf.prod hg)
    (F.tensor G x j).val (F.tensor G y j).val

theorem Band.add_le (h : m.Band F G d) (hd : 0 < d) (x y) :
    m.w d s F G (x+y) ≤ m.w d s F G x + m.w d s F G y := by
  obtain ⟨T,on,lim⟩ := h
  unfold w
  rw [← weight_lse_bool hd lim]
  exact weight_mono' hd.le <| on.mono fun j hj => add_bound j (T j) hj.1 hj.2


theorem Band.free_add (h : m.Band F G 0) (hx : m.Free F G x) (hy : m.Free F G y) :
    m.Free F G (x+y) := by
  obtain ⟨T,on,lim⟩ := h
  have he : Tendsto (fun j => (m.p j).width (T j) * Real.log (Nat.card Bool))
      m.u (𝓝 0) := by simpa using lim.mul_const (Real.log (Nat.card Bool))
  refine ((Cheap.sup hx hy).add (Cheap.of_zero he)).mono' <| on.mono fun j hj => ?_
  exact (add_bound j (T j) hj.1 hj.2).trans <|
    lse_le ((m.p j).width_nonneg _) fun
    | true => le_max_left ..
    | false => le_max_right ..

end
end Market
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
