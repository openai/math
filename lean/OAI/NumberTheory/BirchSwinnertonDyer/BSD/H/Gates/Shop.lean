module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Spectrum

@[expose] public section
noncomputable section

/-!
# Split shop model

Finite executions, assessed in any final spectral ring; one capability,
splitting at prescribed slope for bounded cost. This is a small interface
between Desk and the gate engine.

`Ticket X`: sells claims (`Set X`) at some costs. `Buys b post` means even
after any claim already bought, for additional cost b we can buy a claim
satisfying `post`. These can be adaptive! Iterate via `Buys.bind`. Actual
application: tickets evaluated at spectral tests compatible with current
desk, including after continuation.

`Shop` additionally has a fixed ring of "wires" (candidate signals). A
spectral test evaluates them homomorphically. The primitive buyable
instruction is split.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

structure Ticket (X : Type*) where
  holds : ℝ → Set X → Prop
  mono : ∀ {b c s t}, holds b s → b ≤ c → s ⊆ t → holds c t

namespace Ticket

variable {X : Type*} (T : Ticket X)

/-- Even after any ticket bought, can buy a further one. -/
def Buys (b : ℝ) (post : Set X → Prop) : Prop :=
  ∀ ⦃c s⦄, T.holds c s → ∃ u, T.holds (c+b) (s ∩ u) ∧ post u

namespace Buys

variable {T} {b c : ℝ} {p q : Set X → Prop}

protected lemma pure (hb : 0 ≤ b) (hp : p Set.univ) : T.Buys b p :=
  fun _ _ h => ⟨_, T.mono h (le_add_of_nonneg_right hb) (by simp), hp⟩

protected lemma map (h : T.Buys b p) (f : ∀ u, p u → q u) : T.Buys b q := by
  intro _ _ t
  obtain ⟨u,tu,r⟩ := h t
  exact ⟨_,tu,f u r⟩

protected lemma le (h : T.Buys b p) (l : b ≤ c) : T.Buys c p := by
  intro _ _ t
  obtain ⟨u,tu,r⟩ := h t
  exact ⟨_, T.mono tu (by gcongr) le_rfl, r⟩

protected lemma bind (h : T.Buys b p)
    (f : ∀ u, p u → T.Buys (c-b) (fun v => q (u ∩ v))) :
    T.Buys c q := by
  intro _ _ t
  obtain ⟨u,tu,r⟩ := h t
  obtain ⟨v,tv,e⟩ := f u r tu
  rw [Set.inter_assoc, add_assoc, add_sub_cancel] at tv
  exact ⟨_,tv,e⟩

variable {ι : Type*} {β : ι → ℝ} {P : ι → Set X → Prop}

lemma finset (s : Finset ι) (h : ∀ i ∈ s, T.Buys (β i) (P i)) :
    T.Buys (∑ i ∈ s, β i) (fun u => ∀ i ∈ s, ∃ v, u ⊆ v ∧ P i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .pure (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (h i (by simp)).bind fun u r => ?_
    rw [add_sub_cancel_left]
    refine (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).map ?_
    intro v t j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨_, Set.inter_subset_left, r⟩
    · obtain ⟨w,e,g⟩ := t j hj
      exact ⟨_,Set.inter_subset_right.trans e,g⟩

lemma many [Fintype ι] (h : ∀ i, T.Buys (β i) (P i)) :
    T.Buys (∑ i, β i) (fun u => ∀ i, ∃ v, u ⊆ v ∧ P i v) :=
  (finset Finset.univ (fun i _ => h i)).map fun _ f i => f i (Finset.mem_univ i)

lemma several [Fintype ι] (h : ∀ i, T.Buys b (P i)) :
    T.Buys (Fintype.card ι * b) (fun u => ∀ i, ∃ v, u ⊆ v ∧ P i v) := by
  simpa using (many (β := fun _ => b) h)

end Buys

end Ticket

/-- A test. -/
structure Test (W : Type) [CommRing W] where
  R : Type
  [ring : CommRing R]
  [spectra : Spectra R]
  [spectral : Spectral R]
  eval : W →+* R

attribute [instance] Test.ring Test.spectra Test.spectral

instance {W} [CommRing W] : CoeFun (Test W) (fun e => W → e.R) := ⟨fun e => e.eval⟩

/-- Spectral split at slope `a`, away from it by `1/T`. -/
structure CutPair {R} [CommRing R] [Spectra R] (l : Line) (a T : ℝ) (x y z : R) : Prop where
  eq_add : x = y + z
  pos : 0 < T
  high : Below l y (a + 1/T)
  low : Above l z (a - 1/T)
  short_y : Short y T
  short_z : Short z T

class Shop (W : Type) [CommRing W] where
  /-- Archimedean wire-size bound -/
  Small : W → ℝ → Prop
  /-- Background constants -/
  base : ℝ
  base_ge : 1000 ≤ base
  zero : Small 0 0
  mono {x B C} : Small x B → B ≤ C → Small x C
  add {x y B C} : Small x B → Small y C → Small (x+y) (B+C)
  neg {x B} : Small x B → Small (-x) B
  mul {x y B C} : Small x B → Small y C → Small (x*y) (B*C)
  tickets : Ticket (Test W)
  split (l a) {x B N} : Small x B → 1 ≤ B → base ≤ N → Real.log B ≤ N →
    tickets.Buys (1/N) (fun u =>
      ∃ y z : W, x = y + z ∧ Small y (B*N^8) ∧ Small z (B*N^8) ∧
        ∀ e ∈ u, CutPair l a (N^8) (e x) (e y) (e z))

export Shop (Small base tickets)

namespace Shop.Small

variable {W : Type} [CommRing W] [Shop W]
variable {x y : W} {B C : ℝ} {ι : Type*}

protected lemma mono (h : Small x B) (e : B ≤ C) : Small x C := Shop.mono h e

protected lemma add (h : Small x B) (g : Small y C) : Small (x+y) (B+C) :=
  Shop.add h g

protected lemma neg (h : Small x B) : Small (-x) B := Shop.neg h

protected lemma sub (h : Small x B) (g : Small y C) : Small (x-y) (B+C) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

protected lemma mul (h : Small x B) (g : Small y C) : Small (x*y) (B*C) :=
  Shop.mul h g

protected lemma sum {s : Finset ι} {f : ι → W} {b : ι → ℝ}
    (h : ∀ i ∈ s, Small (f i) (b i)) : Small (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Shop.zero (W := W))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma total [Fintype ι] {f : ι → W}
    (h : ∀ i, Small (f i) B) : Small (∑ i, f i) (Fintype.card ι * B) := by
  simpa using Small.sum (s := Finset.univ) (b := fun _ => B) (fun i _ => h i)

lemma natCast_mul (h : Small x B) (n : ℕ) : Small ((n : W)*x) (n*B) := by
  induction n with
  | zero => simpa using (Shop.zero (W := W))
  | succ n ih => simpa [add_mul] using ih.add h

end Shop.Small

/-! Cut inherits spectral restrictions; agrees with common projection rule. -/

namespace CutPair

open Spectral Filter Topology
variable {R : Type} [CommRing R] [Spectra R] [Spectral R]
variable {l : Line} {a T : ℝ} {x y z : R}

lemma mono (c : CutPair l a T x y z) {U} (e : T ≤ U) : CutPair l a U x y z :=
  ⟨c.eq_add, c.pos.trans_le e, c.high.mono (by gcongr; exact c.pos),
    c.low.mono (by gcongr; exact c.pos), c.short_y.mono e, c.short_z.mono e⟩

omit [Spectral R] in
lemma disjoint (c : CutPair l a T x y z) {q} (hy : Live {l} y q)
    (hz : Live {l} z q) (hp : 0 < q.r) : False := by
  have h := (c.high q hy).trans (c.low q hz)
  rw [EReal.coe_le_coe_iff] at h
  have : a + 1 / T ≤ a - 1 / T := le_of_mul_le_mul_right h hp
  linarith [one_div_pos.mpr c.pos]

lemma live_on (c : CutPair l a T x y z) {L q} (hl : l ∈ L)
    (h : Live L y q ∨ Live L z q) (hp : 0 < q.r) : Live L x q := by
  have d (hy : Live L y q) (hz : Live L z q) : False :=
    c.disjoint (live_restrict (Set.singleton_subset_iff.mpr hl) hy)
      (live_restrict (Set.singleton_subset_iff.mpr hl) hz) hp
  rcases h with hy|hz
  · have hx : Live L (x-z) q := by simpa [c.eq_add]
    exact (live_sub hx).resolve_right (d hy)
  · have hx : Live L (x-y) q := by simpa [c.eq_add]
    exact (live_sub hx).resolve_right fun hy => d hy hz

lemma live (c : CutPair l a T x y z) {L q} (hl : Compat (insert l L))
    (h : Live L y q ∨ Live L z q) (hp : 0 < q.r) : Live L x q := by
  have hs : L ⊆ insert l L := Set.subset_insert _ _
  rcases h with h|h
  · obtain ⟨u,er,es,v⟩ := live_extend h hs hl
    exact live_congr (live_restrict hs (c.live_on (Set.mem_insert _ _)
      (.inl v) (er.symm ▸ hp))) er es
  · obtain ⟨u,er,es,v⟩ := live_extend h hs hl
    exact live_congr (live_restrict hs (c.live_on (Set.mem_insert _ _)
      (.inr v) (er.symm ▸ hp))) er es

lemma zone (c : CutPair l a T x y z) {k : Line} {b d}
    (hk : Compat {l,k}) (h : Zone k x b d) :
    Zone k y b d ∧ Zone k z b d :=
  ⟨c.short_y.inherit h fun _ v => c.live hk (.inl v),
    c.short_z.inherit h fun _ v => c.live hk (.inr v)⟩

lemma listen_eq (c : CutPair l a T x y z) (I : Band) {δ}
    (hδ : 0 < δ) (hd : δ < (1/T)*I.a) :
    up l a δ (listen I x) = listen I y ∧
    down l a δ (listen I x) = listen I z := by
  have hy : listen I (up l a δ y) = listen I y := by
    refine listen_up_full hδ ?_
    intro q v hz
    apply lt_of_lt_of_le _ (c.high q v)
    rw [EReal.coe_lt_coe_iff, add_mul]
    exact add_lt_add_right (hd.trans_le
      (mul_le_mul_of_nonneg_left hz.1 (one_div_pos.mpr c.pos).le)) _
  have hz : listen I (up l a δ z) = 0 := by
    refine listen_up_zero hδ ?_
    intro q v _
    apply lt_of_le_of_lt (c.low q v)
    rw [EReal.coe_lt_coe_iff, sub_mul]
    linarith [mul_nonneg (one_div_pos.mpr c.pos).le (live_nonneg v)]
  rw [down_apply, ← listen_up, c.eq_add]
  simp [hy,hz]

lemma eventually_listen (c : CutPair l a T x y z) (I : Band) :
    ∀ᶠ δ in 𝓝[>] 0,
      up l a δ (listen I x) = listen I y ∧
      down l a δ (listen I x) = listen I z := by
  filter_upwards [Ioo_mem_nhdsGT
    (mul_pos (one_div_pos.mpr c.pos) I.pos)] with δ d
  exact c.listen_eq I d.1 d.2

end CutPair

variable {W : Type} [CommRing W] [Shop W]

theorem buyHigh (l a) {x : W} {B N} (hx : Small x B) (hB : 1 ≤ B)
    (hN : base W ≤ N) (hb : Real.log B ≤ N) :
    tickets.Buys (1/N) (fun u =>
      ∃ y : W, Small y (B*N^8) ∧
        ∀ e ∈ u, CutPair l a (N^8) (e x) (e y) (e x - e y)) :=
  (Shop.split l a hx hB hN hb).map (by
    rintro u ⟨y,z,-,wy,-,h⟩
    refine ⟨y,wy,fun e he => ?_⟩
    have c := h e he
    rw [show e x - e y = e z from by rw [c.eq_add]; abel]
    exact c)

lemma CutPair.short {R : Type} [CommRing R] [Spectra R] [Spectral R]
    {l a T} {x y z : R} (c : CutPair l a T x y z) :
    Short x T := by
  rw [c.eq_add]
  intro m
  exact (c.short_y m).add (c.short_z m)

theorem buyShort {x : W} {B N} (hx : Small x B) (hB : 1 ≤ B)
    (hN : base W ≤ N) (hb : Real.log B ≤ N) :
    tickets.Buys (1/N) (fun u => ∀ e ∈ u, Short (e x) (N^8)) :=
  (buyHigh ⟨0,default⟩ 0 hx hB hN hb).map (by
    rintro u ⟨y,-,h⟩ e he
    exact (h e he).short)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
