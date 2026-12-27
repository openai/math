module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Upgrade

@[expose] public section
noncomputable section

/-!
Tickets on a stock.

A wire is a function on the infinite-fiber thickening of the initial
alphabet. During a purchase we maintain infinitely many address options per
current symbol, all disjoint. When faced with splitting a new bounded integer
wire, we can thin to an infinite subset on which it is constant in each fiber.
Then we open an ordinary side split on the symbol and route the resulting
symbols (including a pad) with infinite subfibers of their own.

Tickets guarantee the purchased spectral promises at all chosen-address
tests from the resulting stock and any ready continuation. Also they
guarantee persistent recovery via agreement.

Once the purchase is finalized, we choose one representative address per
final symbol and use the output wire as a signal.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wiring

open NumberField Gates

variable {F K A B C : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {X : Stock F A} {Y : Stock F B} {Z : Stock F C} {e : Axis}
variable {R : Type} [CommRing R] {β : ℝ}

abbrev Wire (A R : Type) := A × ℕ → R

variable (ν : R →+* 𝓞 K)

def route (f : C → A × ℕ) : Wire A R →+* (C → 𝓞 K) where
  toFun x c := ν (x (f c))
  map_mul' _ _ := funext fun _ => map_mul ν ..
  map_add' _ _ := funext fun _ => map_add ν ..
  map_one' := funext fun _ => map_one ν
  map_zero' := funext fun _ => map_zero ν

def test (r : Z.Ready e) (v : FPlace F) (f : C → A × ℕ) : Test (Wire A R) where
  R := Spectral.Ring K (Z.alg v) e
  eval := (r.read v).comp (route ν f)

def booth (X : Stock F A) (e : Axis) : Ticket (Test (Wire A R)) where
  holds β u := ∃ (B : Type) (Y : Stock F B) (p : B → A) (addr : (B × ℕ) ↪ (A × ℕ)),
    X.Upgrade e Y p β ∧ (∀ b, (addr b).1 = p b.1) ∧
    ∀ {C : Type} {Z : Stock F C} {q : C → B} (k : Y.Yields e Z q) (v) (i : C → ℕ),
      test ν k.ready v (fun c => addr (q c, i c)) ∈ u
  mono := by
    rintro _ _ _ _ ⟨B,Y,p,addr,h,g,r⟩ le hs
    exact ⟨B,Y,p,addr,h.mono le,g,fun k v i => hs (r k v i)⟩

lemma open_booth (r : X.Ready e) : (booth ν X e).holds 0 Set.univ :=
  ⟨A,X,id,.refl _,r.upgrade,fun _ => rfl, fun _ _ _ => Set.mem_univ _⟩

variable {ν}

lemma sell {P} (r : X.Ready e) (h : (booth ν X e).Buys β P) :
    ∃ (B : Type) (Y : Stock F B) (p : B → A) (ρ : B → ℕ),
      X.Upgrade e Y p β ∧ ∃ u, P u ∧
        ∀ {C : Type} {Z : Stock F C} {q : C → B} (k : Y.Yields e Z q) (v),
          test ν k.ready v (fun c => (p (q c), ρ (q c))) ∈ u := by
  obtain ⟨u,⟨B,Y,p,f,g,eq,t⟩,ok⟩ := h (open_booth ν r)
  rw [zero_add] at g
  refine ⟨B,Y,p,fun b => (f (b,0)).2,g,u,ok,?_⟩
  intro C Z q k v
  have e' : ∀ b, (p b,(f (b,0)).2) = f (b,0) := fun b => Prod.ext (eq (b,0)).symm rfl
  simp_rw [e']
  exact (t k v (fun _ => 0)).2

/-- A bound on an integer wire. -/
def Thin (x : Wire A ℤ) (w : ℝ) : Prop :=
  ∀ i, |(x i : ℝ)| ≤ w

variable {x : Wire A ℤ} {w : ℝ}

lemma Thin.mono (h : Thin x w) {b} (le : w ≤ b) : Thin x b :=
  fun i => (h i).trans le

/-- Pigeonhole each fiber, then carve out infinite fibers for a new pad. -/
private lemma branch (h : Thin x w) (addr : (B × ℕ) ↪ (A × ℕ)) :
    ∃ (f : B → ℤ) (next : ((B × ℤ) × ℕ) ↪ (B × ℕ)),
      (∀ b, |(f b : ℝ)| ≤ w) ∧
      (∀ i, (next i).1 = i.1.1) ∧
      (∀ i, x (addr (next i)) = f i.1.1) := by
  have one (b : B) : ∃ (z : ℤ) (j : (ℤ × ℕ) ↪ ℕ),
      ∀ i, x (addr (b,j i)) = z := by
    let g (n : ℕ) : Set.Icc (-⌊w⌋) ⌊w⌋ :=
      ⟨x (addr (b,n)), abs_le.mp (Int.le_floor.mpr (by rw [Int.cast_abs]; exact h _))⟩
    obtain ⟨z,hz⟩ := Finite.exists_infinite_fiber g
    obtain ⟨r,hr⟩ := Countable.exists_injective_nat (ℤ × ℕ)
    let t := Infinite.natEmbedding (g ⁻¹' {z})
    refine ⟨z.val, ⟨fun i => (t (r i)).val,
      Subtype.val_injective.comp (t.injective.comp hr)⟩,fun i => ?_⟩
    exact congrArg Subtype.val (show g (t (r i)) = z from (t (r i)).property)
  choose f j hj using one
  refine ⟨f,⟨fun i => (i.1.1,j i.1.1 (i.1.2,i.2)),?_⟩,?_,fun _ => rfl,fun i => hj _ _⟩
  · rintro ⟨⟨b,z⟩,n⟩ ⟨⟨b',z'⟩,n'⟩ e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((j b).injective e)
    rfl
  · intro b
    rw [← hj b (0,0)]
    exact h _

private lemma place (h : Thin x w) (addr : (B × ℕ) ↪ (A × ℕ))
    {s : Set B} {pad : B → ℤ} (hp : ∀ i : B × ℕ, i.1 ∈ s →
      |(pad i.1 : ℝ)| ≤ w ∧ |(↑(x (addr i) - pad i.1 : ℤ) : ℝ)| ≤ w) :
    ∃ z : Wire A ℤ, Thin z w ∧ Thin (x-z) w ∧
      ∀ i : B × ℕ, i.1 ∈ s → z (addr i) = pad i.1 := by
  have one (j) : ∃ c : ℤ,
      |(c : ℝ)| ≤ w ∧ |(↑(x j - c : ℤ) : ℝ)| ≤ w ∧
      ∀ i : B × ℕ, i.1 ∈ s → addr i = j → c = pad i.1 := by
    by_cases hi : ∃ i : B × ℕ, i.1 ∈ s ∧ addr i = j
    · obtain ⟨i,hi,rfl⟩ := hi
      exact ⟨_,(hp i hi).1,(hp i hi).2,fun i' _ e => by rw [addr.injective e]⟩
    · exact ⟨0,by simpa using (abs_nonneg _).trans (h j), by simpa using h j,
        fun i hi' e => (hi ⟨i,hi',e⟩).elim⟩
  choose z hz hy hf using one
  exact ⟨z,hz,hy,fun i hi => hf _ i hi rfl⟩

variable (ν X e)

/-- Split a thin integer wire. The spectral cut holds on reading with
any chosen additive coefficients. -/
theorem cut (h : Thin x w) (hw : 1 ≤ w) (hβ : 0 < β) (hu : β ≤ 1)
    {w' T} (hw' : 20*w/β ≤ w') (hT : Stock.Side.window w β ≤ T)
    (l : Line) (a : ℝ) (s : ℤ →+ R) :
    (booth ν X e).Buys β (fun u =>
      ∃ y z, x = y + z ∧ Thin y w' ∧ Thin z w' ∧
        ∀ t ∈ u, CutPair l a T (t (s ∘ x)) (t (s ∘ y)) (t (s ∘ z))) := by
  rintro γ u ⟨B,Y,p,addr,g,ea,promise⟩
  obtain ⟨f,next,hf,en,pick⟩ := branch h addr
  obtain ⟨J,j,split,pad⟩ := Y.split_step K e f hw (fun b _ => hf b) hβ hu l a
  have le : w ≤ 20*w/β := (le_div_iff₀ hβ).mpr (by nlinarith only [hu,hw])
  let α := next.trans addr
  obtain ⟨z,hz,hy,ok⟩ := place (s := J.values) (pad := Prod.snd)
    (h.mono le) α (fun i hi => by
      rw [show x (α i) = _ from pick i]
      exact pad _ hi)
  refine ⟨{t | CutPair l a T (t (s ∘ x)) (t (s ∘ (x-z))) (t (s ∘ z))},
    ⟨_,J,_,α,g.trans j,?_,?_⟩, x-z,z,(sub_add_cancel _ _).symm,
    hy.mono hw',hz.mono hw',fun _ ht => ht⟩
  · intro i
    exact (ea _).trans (congrArg _ (en i))
  · intro C Z q k v i
    constructor
    · let i' c := (next (q c,i c)).2
      have eq : (fun c => α (q c,i c)) = fun c => addr ((q c).1,i' c) :=
        funext fun c => congrArg addr (Prod.ext (en _) rfl)
      rw [eq]
      exact promise (j.toYields.trans k) v i'
    · let pull c := α (q c,i c)
      let read (w : Wire A ℤ) := k.ready.read v (route ν pull (s ∘ w))
      change CutPair _ _ _ (read x) (read (x-z)) (read z)
      let m := ν.toAddMonoidHom.comp s
      have eq (w) (r : C → ℤ) (e : Z.values.EqOn (w ∘ pull) r) :
          read w = k.ready.read v (m ∘ r) :=
        k.ready.read_congr v (fun _ h => congrArg m (e h))
      let f' c := f (q c).1
      let b c := (q c).2
      have ef : Z.values.EqOn (x ∘ pull) f' := fun _ _ => pick _
      have eb : Z.values.EqOn (z ∘ pull) b := fun _ hc => ok _ (k.mem hc)
      have ey : Z.values.EqOn ((x-z) ∘ pull) (f'-b) := fun _ h => congrArg₂ (· - ·) (ef h) (eb h)
      rw [eq _ _ ef,eq _ _ eb,eq _ _ ey]
      exact (split k v m).mono hT

variable {X e}

/-- Inputs clipped outside support. -/
def seed (X : Stock F A) (x : A → R) : Wire A R :=
  X.values.indicator x ∘ Prod.fst

lemma seed_mk (x : A → R) {a} (ha : a ∈ X.values) (n) : seed X x (a,n) = x a :=
  Set.indicator_of_mem ha _

lemma seed_bound {P : R → Prop} (zero : P 0) {x} (h : ∀ a ∈ X.values, P (x a)) :
    ∀ i, P (seed X x i) := by
  rintro ⟨a,n⟩
  by_cases ha : a ∈ X.values
  · rw [seed_mk _ ha]
    exact h _ ha
  · simpa [seed,ha]

lemma test_seed {p : B → A} (g : X.Yields e Y p) (ρ : B → ℕ)
    {q : C → B} (k : Y.Yields e Z q) (v) (x : A → R) :
    test ν k.ready v (fun c => (p (q c),ρ (q c))) (seed X x) =
      k.ready.read v (fun c => ν (x (p (q c)))) := by
  change k.ready.read v (fun c => ν (seed X x (p (q c),ρ (q c)))) = _
  exact k.ready.read_congr _ (fun _ h => congrArg ν (seed_mk x (g.mem (k.mem h)) _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wiring
