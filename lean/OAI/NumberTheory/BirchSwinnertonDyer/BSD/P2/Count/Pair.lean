module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rate


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter
open scoped ENNReal

namespace Count

structure Pair (I : ℕ → Type) where
  n : ℕ
  i : I n
  j : I n

variable {σ : Scale} {I A B : ℕ → Type}

/-- Difference of two rows. -/
def delta [∀ n, Sub (A n)] (x : ∀ n, I n → A n) (r : Pair I) : A r.n :=
  x r.n r.i - x r.n r.j

theorem delta_add [∀ n, AddCommGroup (A n)] (x y : ∀ n, I n → A n) (r : Pair I) :
    delta (x+y) r = delta x r + delta y r :=
  add_sub_add_comm ..

theorem delta_sub [∀ n, AddCommGroup (A n)] (x y : ∀ n, I n → A n) (r : Pair I) :
    delta (x-y) r = delta x r - delta y r :=
  sub_sub_sub_comm ..

def pairs (σ : Scale) (I : ℕ → Type) [∀ n, Finite (I n)] : Filter (Pair I) where
  sets := {s | ∃ (B : ℕ → Type) (z : ∀ n, I n → B n), cost σ z = 0 ∧
    ∀ᶠ n in σ.f, ∀ i j, z n i = z n j → (⟨n,i,j⟩ : Pair I) ∈ s}
  univ_sets := ⟨_, _, cost_const σ I (fun _ => ()), by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨B,z,hz,h⟩ hs
    exact ⟨B,z,hz,h.mono fun _ hn i j h => hs (hn i j h)⟩
  inter_sets := by
    rintro _ _ ⟨B,z,hz,h⟩ ⟨C,y,hy,h'⟩
    refine ⟨fun n => B n × C n, fun n i => (z n i,y n i), ?_, ?_⟩
    · exact le_antisymm ((cost_map₂_le σ z y fun _ => Prod.mk).trans
        (by rw [hz,hy,add_zero])) zero_le
    filter_upwards [h,h'] with n h h' i j e
    exact ⟨h i j (Prod.mk.inj e).1, h' i j (Prod.mk.inj e).2⟩

variable [∀ n, Finite (I n)]

theorem eventually_pairs {P : Pair I → Prop} :
    (∀ᶠ r in pairs σ I, P r) ↔
      ∃ (B : ℕ → Type) (z : ∀ n, I n → B n), cost σ z = 0 ∧
        ∀ᶠ n in σ.f, ∀ i j, z n i = z n j → P ⟨n,i,j⟩ := Iff.rfl

theorem pairs_tendsto (σ : Scale) (I : ℕ → Type) [∀ n, Finite (I n)] :
    Tendsto Pair.n (pairs σ I) σ.f :=
  fun s h => ⟨_,_,cost_const σ I (fun _ => ()),
    Eventually.mono (show ∀ᶠ n in σ.f, n ∈ s from h) (fun _ hn _ _ _ => hn)⟩

theorem pairs_tag {x : ∀ n, I n → A n} (hx : cost σ x = 0) :
    ∀ᶠ r in pairs σ I, x r.n r.i = x r.n r.j :=
  ⟨_,x,hx,Eventually.of_forall fun _ _ _ => id⟩

theorem cost_le_of_fibers {x : ∀ n, I n → A n} {y : ∀ n, I n → B n}
    (h : ∀ᶠ n in σ.f, ∀ i j, y n i = y n j → x n i = x n j) :
    cost σ x ≤ cost σ y := by
  refine rate_mono (h.mono fun n hn => ?_)
  dsimp only
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have rep (a : Set.range (x n)) := a.2
  choose r hr using rep
  refine Nat.card_le_card_of_injective (fun a => ⟨y n (r a), r a, rfl⟩) ?_
  intro a b hab
  exact Subtype.ext ((hr a).symm.trans ((hn _ _ (congrArg Subtype.val hab)).trans (hr b)))

theorem cost_le_of_pairs {x : ∀ n, I n → A n} {y : ∀ n, I n → B n}
    (h : ∀ᶠ r in pairs σ I, y r.n r.i = y r.n r.j → x r.n r.i = x r.n r.j) :
    cost σ x ≤ cost σ y := by
  obtain ⟨C,z,hz,h⟩ := h
  refine le_trans (b := cost σ (fun n i => (y n i,z n i))) (cost_le_of_fibers ?_)
    ((cost_map₂_le σ y z fun _ => Prod.mk).trans (by rw [hz, add_zero]))
  exact h.mono fun _ hn i j e => hn i j (Prod.mk.inj e).2 (Prod.mk.inj e).1

theorem cost_zero_iff_pairs (x : ∀ n, I n → A n) :
    cost σ x = 0 ↔ ∀ᶠ r in pairs σ I, x r.n r.i = x r.n r.j := by
  refine ⟨pairs_tag, ?_⟩
  rintro ⟨C,z,hz,h⟩
  exact le_antisymm ((cost_le_of_fibers h).trans hz.le) zero_le

theorem cost_sub_zero_iff_pairs [∀ n, AddCommGroup (A n)] (x y : ∀ n, I n → A n) :
    cost σ (x-y) = 0 ↔ ∀ᶠ r in pairs σ I, delta x r = delta y r :=
  (cost_zero_iff_pairs _).trans (eventually_congr (Eventually.of_forall fun r => by
    rw [← sub_eq_zero]
    change delta (x-y) r = 0 ↔ _
    rw [delta_sub, sub_eq_zero]))

/-- There is a negligible-cost choice of sample rows to subtract in order to
recenter all the members of any finite system represented in the event. -/
theorem pairs_center {P : Pair I → Prop} (h : ∀ᶠ r in pairs σ I, P r) :
    ∃ g : ∀ n, I n → I n, cost σ g = 0 ∧
      ∀ᶠ n in σ.f, ∀ i, P ⟨n,i,g n i⟩ := by
  obtain ⟨C,z,hz,h⟩ := h
  choose r hr using show ∀ n (b : Set.range (z n)), ∃ i, z n i = b from fun n b => b.2
  refine ⟨fun n i => r n ⟨_, i, rfl⟩, le_antisymm ((cost_le_of_fibers ?_).trans hz.le) zero_le,
    h.mono fun n hn i => hn i _ (hr n ⟨_, i, rfl⟩).symm⟩
  exact Eventually.of_forall fun n _ _ e => congrArg (r n) (Subtype.ext e)

def center [∀ n, Sub (A n)] (g : ∀ n, I n → I n) (x : ∀ n, I n → A n) :
    ∀ n, I n → A n :=
  fun n i => delta x ⟨n,i,g n i⟩

theorem cost_sub_center [∀ n, AddCommGroup (A n)]
    {g : ∀ n, I n → I n} (h : cost σ g = 0) (x : ∀ n, I n → A n) :
    cost σ (x - center g x) = 0 := by
  change cost σ (x - (x - (fun n i => x n (g n i)))) = 0
  rw [sub_sub_cancel]
  exact le_antisymm ((cost_map_le σ g x).trans h.le) zero_le

theorem pairs_reindex {J : ℕ → Type} [∀ n, Finite (J n)] (f : ∀ n, J n → I n)
    {P : Pair I → Prop} (h : ∀ᶠ r in pairs σ I, P r) :
    ∀ᶠ r in pairs σ J, P ⟨r.n, f r.n r.i, f r.n r.j⟩ := by
  obtain ⟨C,z,hz,h⟩ := h
  exact ⟨_, _, le_antisymm ((cost_reindex_le σ z f).trans hz.le) zero_le,
    h.mono fun _ hn _ _ => hn _ _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
