module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.Tracing

/-!
# Exceptional checker: certifying the contact test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray

/-!
A probe is a test point with rational inner products on the simple roots.
We track its integer hits as a mask (on ray indices); to control all conjugates
we supply a small Weyl-stable family of masks.
-/

structure Probe where
  top : ℕ → ℕ
  den : ℕ
  size : ℕ
  mask : ℕ → ℕ → Bool
  next : ℕ → ℕ → ℕ   -- transition under simple reflection

variable (b : Book) (d : Index)

/-- Index entry `a` against test mask `f`. Count one per positive-root hit. -/
def score (a : ℕ) (f : ℕ → Bool) :=
  tally b.m fun r => bif bit (d.entry a) r && f r then 1 else 0

def start (p : Probe) :=
  lt 0 p.den && lt 0 p.size &&
  every b.m fun r =>
    p.mask 0 r == eqn (Nat.mod (b.dot r p.top) p.den) 0

def loop (p : Probe) :=
  every p.size fun i => every b.n fun j =>
    lt (p.next i j) p.size &&
    every b.m fun r => p.mask (p.next i j) r == p.mask i (b.up j r)

def win (a : ℕ) (p : Probe) :=
  every d.length fun c => !lt a c ||
    every p.size fun i => lt (score b d a (p.mask 0)) (score b d c (p.mask i))

def panel (ps : ℕ → Probe) :=
  every d.length fun a => start b (ps a) && loop b (ps a) && win b d a (ps a)

def Cleared (n : ℕ) : Prop :=
  ∃ b : Book, b.n = n ∧ b.Valid ∧
  ∃ d : Index, Cover b d ⟨0,0⟩ ∧ ∃ ps, panel b d ps = true

open scoped RealInnerProductSpace
open Classical

variable {b d}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {x y z : V}

def Hit (x y : V) : Prop := ∃ z : ℤ, ⟪y, x⟫ = z

theorem hit_neg : Hit x (-y) ↔ Hit x y := by
  constructor <;> rintro ⟨z, h⟩ <;> refine ⟨-z, ?_⟩ <;> simp [← h]

theorem PM.hit (p : PM y z) : Hit x y ↔ Hit x z := by
  rcases p with rfl | rfl
  · rfl
  · exact hit_neg

theorem contact_act (x : V) (g : V ≃ₗᵢ[ℝ] V) (T : Finset V) :
    contact (g x) (act g T) = contact x T := by
  simp [contact, act, Finset.filter_map]

namespace World

variable (w : World b R)

def Entry (d : Index) (S : Finset V) (a : ℕ) : Prop :=
  ∀ r < b.m, w.ray r ∈ S ↔ bit (d.entry a) r

def Pattern (x : V) (f : ℕ → Bool) : Prop :=
  ∀ r < b.m, Hit x (w.ray r) ↔ f r

theorem unique {a} (hs : Full R S) (ht : Full R T)
    (es : w.Entry d S a) (et : w.Entry d T a) : S = T := by
  ext x
  by_cases hx : x ∈ R
  · obtain ⟨r, hr, p⟩ := w.exhaust x hx
    rw [p.mem hs.roots, p.mem ht.roots, es r hr, et r hr]
  · exact iff_of_false (fun h => hx (hs.sub h)) (fun h => hx (ht.sub h))

theorem stable {P : V → Prop} (gen : ∀ j x, P x → P (refl (w.a j) x))
    (h : P x) : ∀ g ∈ W R, P (g x) := by
  have all : ∀ v ∈ R, ∀ y, P y → P (refl v y) := by
    refine w.shape.induction _ gen ?_
    intro j v _ ih y hy
    rw [refl_map_eq, refl_inv]
    exact gen j _ (ih _ (gen j _ hy))
  exact w_induction _ h (fun v hv _ _ ih => all v hv _ ih)

variable [FiniteDimensional ℝ V]

theorem count {a f} (hs : Full R S) (es : w.Entry d S a) (hx : w.Pattern x f) :
    contact x S = score b d a f * 2 := by
  let M : Finset (Fin b.m) := Finset.univ.filter
    (fun i => (bit (d.entry a) i && f i) = true)
  have num : (M ×ˢ (Finset.univ : Finset Bool)).card = score b d a f * 2 := by
    have : M.card = score b d a f := by
      rw [score, tally_fin]
      unfold M
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases bit (d.entry a) i && f i <;> rfl
    simp [this]
  have mem (i : Fin b.m) : i ∈ M ↔ w.ray i ∈ S ∧ Hit x (w.ray i) := by
    simp [M, hx i i.isLt, es i i.isLt]

  rw [← num, contact]
  symm
  apply Finset.card_bij (fun z _ => bif z.2 then -w.ray z.1 else w.ray z.1)
  · rintro ⟨i, sign⟩ hi
    have h := (mem i).mp (Finset.mem_product.mp hi).1
    apply Finset.mem_filter.mpr
    cases sign
    · exact h
    · exact ⟨hs.roots.neg h.1, hit_neg.mpr h.2⟩
  · rintro ⟨i, s⟩ _ ⟨j, t⟩ _ e
    obtain ⟨inj, ne⟩ := w.distinct i.isLt j.isLt
    cases s <;> cases t <;> simp only [Bool.cond_false, Bool.cond_true, neg_inj] at e
    · rw [Fin.ext (inj e)]
    · exact (ne e).elim
    · exact (ne (by rw [← e, neg_neg])).elim
    · rw [Fin.ext (inj e)]
  · intro y hy
    obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
    obtain ⟨r, hr, p⟩ := w.exhaust y (hs.sub hyS)
    have hm := (mem ⟨r,hr⟩).mpr ⟨(p.mem hs.roots).mp hyS, p.hit.mp hyx⟩
    rcases p with rfl | rfl
    · exact ⟨(⟨r,hr⟩, false), Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨(⟨r,hr⟩, true), Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩

lemma integer_iff (m n : ℕ) (hn : 0 < n) :
    (∃ z : ℤ, (n:ℝ)⁻¹ * m = z) ↔ m % n = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast]
  have : (n:ℝ) ≠ 0 := by positivity
  simp only [inv_mul_eq_iff_eq_mul₀ this]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨z, by exact_mod_cast h⟩
  · rintro ⟨z, h⟩
    exact ⟨z, by exact_mod_cast h⟩

lemma probe {p} (s : start b p) (l : loop b p) :
    ∃ x : V, w.Pattern x (p.mask 0) ∧
      ∀ g ∈ W R, ∃ i < p.size, w.Pattern (g x) (p.mask i) := by
  simp only [start, Bool.and_eq_true, lt_iff, every_iff, beq_iff_eq] at s
  simp only [loop, Bool.and_eq_true, lt_iff, every_iff, beq_iff_eq] at l
  obtain ⟨y, _, dy⟩ := w.realize p.top
  let x := (p.den:ℝ)⁻¹ • y
  have hx : w.Pattern x (p.mask 0) := by
    intro r hr
    rw [s.2 r hr, eqn_iff]
    simp only [x, Hit, real_inner_smul_right, dy]
    exact integer_iff _ _ s.1.1
  refine ⟨x, hx, w.stable (P := fun z => ∃ i < p.size, w.Pattern z (p.mask i))
    ?_ ⟨0, s.1.2, hx⟩⟩
  rintro j z ⟨i, hi, h⟩
  obtain ⟨hn, hm⟩ := l i hi j j.isLt
  refine ⟨_, hn, ?_⟩
  intro r hr
  rw [hm r hr, ← h _ (w.up_bound j hr), ← (w.simple j hr).hit]
  unfold Hit
  rw [← (refl (w.a j)).inner_map_map (w.ray r), refl_refl]

include w

theorem test (h : Cover b d ⟨0,0⟩) {ps} (hp : panel b d ps) : ContactTest R := by
  intro A ha hne
  let P a := a < d.length ∧ ∃ S ∈ A, w.Entry d S a
  have repr : ∀ T ∈ A, ∃ g ∈ W R, ∃ c < d.length, w.Entry d (act g T) c := by
    intro T hT
    obtain ⟨_, ⟨g, hg, rfl⟩, lead⟩ := w.leader (ha.full hT)
    exact ⟨g, hg, h.entries lead⟩
  have ex : ∃ a, P a := by
    obtain ⟨T, hT⟩ := hne
    obtain ⟨g, hg, c, hc, he⟩ := repr T hT
    exact ⟨c, hc, _, ha.stable hg hT, he⟩

  -- Least occurring entry a. We only need an actual subsystem at that entry;
  -- we never claim all placeholders are realized.
  let a := Nat.find ex
  obtain ⟨had, S, hS, es⟩ := (Nat.find_spec ex : P a)
  simp only [panel, every_iff, Bool.and_eq_true] at hp
  obtain ⟨⟨startOk, loopOk⟩, wins⟩ := hp a had
  obtain ⟨x, hx, hall⟩ := w.probe startOk loopOk
  refine ⟨x, S, hS, ?_⟩
  intro T hT le
  obtain ⟨g, hg, c, hc, et⟩ := repr T hT
  have ht := ha.stable hg hT
  have hac : a ≤ c := Nat.find_min' ex ⟨hc, _, ht, et⟩
  rcases hac.eq_or_lt with e | hac
  · apply Conj.symm
    rw [← e] at et
    exact ⟨g, hg, w.unique (ha.full ht) (ha.full hS) et es⟩
  exfalso
  obtain ⟨i, hi, hi'⟩ := hall g hg
  simp only [win, every_iff, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, or_iff_not_imp_left, not_not, lt_iff] at wins
  have gap := wins c hc hac i hi
  rw [← contact_act x g T, w.count (ha.full ht) et hi', w.count (ha.full hS) es hx] at le
  exact (Nat.mul_lt_mul_of_pos_right gap (by decide : 0 < 2)).not_ge le

end World

theorem Cleared.sound [FiniteDimensional ℝ V] {n} (c : Cleared n)
    {a : Fin n → V} (e : Exceptional R a) (h : Roots R) : ContactTest R := by
  obtain ⟨b, rfl, v, d, cover, ps, ok⟩ := c
  exact World.test ⟨v, h, a, e⟩ cover ok


/-! ### Helpers to display the certificates compactly -/

namespace Format

/-- Byte i of x (least significant first). -/
def bytes (x i : ℕ) := Nat.land 255 (Nat.shiftRight x (Nat.mul 8 i))

def table (rows : ℕ → ℕ) (r : ℕ) := bytes (rows r)

/-- Binary tree node and leaf for table lookup. -/
def B {α : Type} (k : ℕ) (l r : ℕ → α) (i : ℕ) :=
  bif lt i k then l i else r i
def K {α : Type} (a : α) (_ : ℕ) := a

def weights (n i : ℕ) :=
  Nat.add (Nat.pow 10 n) (Nat.pow 10 (n-1-i))

def center : Probe :=
  ⟨K 0, 1, 1, K (K true), K (K 0)⟩

/-- Positive and negative unit propagation. -/
def P (b : Book) (i j : ℕ) (thenDo : Tree) :=
  Tree.fork (b.perm i j) thenDo (.clash i j)

def N (i j : ℕ) (thenDo : Tree) :=
  Tree.fork j (.clash i j) thenDo

def thinBytes (j f g : ℕ) := Tree.thin j (bytes f) (bytes g)

end Format

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray
