module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Diagonal

/-!
# Budget calculus over worlds

No rules about extraction used. In particular reflection and renaming of
costs are treated separately. All diagonal arguments are done explicitly:
we use a countably closed filter of diagonal choices and can therefore
combine countably many eventual properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter

/-- Diagonal of representatives. -/
def splice {Ω : Type} {X : Ω → Sort*} (g : Ω → ℕ) (x : ℕ → ∀ n, X n) : ∀ n, X n :=
  fun n => x (g n) n

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}

/-- The diagonal filter in this stage. -/
abbrev Stage.diagonal (D : Stage p N κ) := slow D.U.toFilter

instance (D : Stage p N κ) : D.diagonal.NeBot := slow_neBot D.tail

namespace World

variable {u v w : World D} {a b : ℝ} {S R : D.Basket}

instance : OrderBot (World D) where
  bot := ⟨fun _ => Kit.empty, .of_forall fun _ => Kit.good_empty⟩
  bot_le _ := Eventually.of_forall (fun _ => Kit.empty_sub)

@[simp] theorem bot_k (n) : (⊥ : World D).k n = Kit.empty := rfl

theorem sub (h : u ≤ v) : ∀ᶠ n in D.U, (u.k n).Sub (v.k n) := h

theorem Cost.le (h : u.Cost v a) : u ≤ v :=
  (h _ (lt_add_one a)).mono (fun _ h => h.sub)

theorem Cost.mono (h : u.Cost v a) (hab : a ≤ b) : u.Cost v b :=
  fun _ hr => h _ (hab.trans_lt hr)

theorem Cost.refl : w.Free w :=
  fun _ hr => w.good.mono fun _ h => (Spend.refl h).mono hr.le

theorem Cost.trans (h : u.Cost v a) (h' : v.Cost w b) : u.Cost w (a+b) := by
  intro r hr
  obtain ⟨s, ha, hs⟩ := exists_between (show a < r - b by linarith)
  filter_upwards [h s ha, h' (r-s) (by linarith)] with _ h₁ h₂
  exact (h₁.trans h₂).mono (by linarith)

theorem Free.trans (h : u.Free v) (h' : v.Free w) : u.Free w :=
  (Cost.trans h h').mono (by simp)

theorem Legal.mono (h : w.Legal S) (hs : R ≤ S) : w.Legal R :=
  Eventually.mono h fun n h => h.mono (hs n)

theorem Legal.union (h : w.Legal S) (h' : w.Legal R) : w.Legal (S ⊔ R) :=
  (Eventually.and h h').mono fun _ g => g.1.union g.2

theorem Legal.extend (h : u.Legal S) (hs : u ≤ v) : v.Legal S := by
  filter_upwards [h, sub hs, u.good, v.good] with _ h₁ h₂ h₃ h₄
  exact h₁.extend h₂ h₃ h₄

/-- Add the offers of a legal basket. -/
def add (w : World D) (S : D.Basket) (h : w.Legal S) : World D where
  k n := (w.k n).add (S n)
  good := (w.good.and h).mono fun _ g => g.1.add g.2

theorem le_add (h : w.Legal S) : w ≤ w.add S h :=
  Eventually.of_forall fun _ => Kit.sub_add

theorem Afford.mono (h : w.Afford S a) (hab : a ≤ b) : w.Afford S b :=
  fun _ hr => h _ (hab.trans_lt hr)

theorem Afford.legal (h : w.Afford S a) : w.Legal S :=
  (h _ (lt_add_one a)).mono fun _ h => h.legal

theorem Afford.extend (h : u.Afford S a) (hs : u ≤ v) : v.Afford S a := by
  intro r hr
  filter_upwards [h r hr, sub hs, v.good] with _ h₁ h₂ h₃
  exact h₁.extend h₂ h₃

theorem Afford.add (h : w.Afford S a) : w.Cost (w.add S h.legal) a :=
  fun r hr => (h r hr).mono fun _ h => h.spend

theorem Afford.subset_eventually (h : w.Afford S a) (hs : ∀ᶠ n in D.U, R n ⊆ S n) :
    w.Afford R a :=
  fun r hr => ((h r hr).and hs).mono fun _ g => g.1.subset g.2

theorem Afford.subset (h : w.Afford S a) (hs : R ≤ S) : w.Afford R a :=
  h.subset_eventually (.of_forall hs)

theorem Afford.of_stock (h : ∀ᶠ n in D.U, S n ⊆ (w.k n).stock) : w.Has S :=
  fun _ hr => (w.good.and h).mono fun _ g => (Charge.of_stock g.1 g.2).mono hr.le

theorem has_add (h : w.Legal S) : (w.add S h).Has S :=
  Afford.of_stock (.of_forall fun _ => Set.subset_union_right)

theorem Afford.trans (h : w.Afford S a) (h' : (w.add S h.legal).Afford R b) :
    w.Afford (S ⊔ R) (a+b) := by
  intro r hr
  obtain ⟨s, ha, hs⟩ := exists_between (show a < r - b by linarith)
  filter_upwards [h s ha, h' (r-s) (by linarith)] with _ h₁ h₂
  exact (h₁.trans h₂).mono (by linarith)

theorem Afford.union (h : w.Afford S a) (h' : w.Afford R b) :
    w.Afford (S ⊔ R) (a+b) :=
  h.trans (h'.extend (le_add h.legal))

theorem Has.union (h : w.Has S) (h' : w.Has R) : w.Has (S ⊔ R) :=
  (Afford.union h h').mono (by simp)

theorem has_bot : w.Has ⊥ := Afford.of_stock (.of_forall fun _ => Set.empty_subset _)

theorem has_finset {ι : Type*} (s : Finset ι) {S : ι → D.Basket} (h : ∀ i ∈ s, w.Has (S i)) :
    w.Has (s.sup S) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty]; exact has_bot
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact Has.union (h _ (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem has_iSup {ι : Type*} [Finite ι] {S : ι → D.Basket} (h : ∀ i, w.Has (S i)) :
    w.Has (⨆ i, S i) := by
  cases nonempty_fintype ι
  simpa [Finset.sup_eq_iSup] using has_finset Finset.univ (fun i _ => h i)

theorem compat_of_apart (hu : w ≤ u) (hv : w ≤ v) (ha : w.Apart u v) :
    ∀ᶠ n in D.U, (u.k n).Compat (v.k n) := by
  filter_upwards [sub hu, sub hv, ha] with _ h₁ h₂ h₃
  exact h₃.compat h₁ h₂

def union (u v : World D) (hc : ∀ᶠ n in D.U, (u.k n).Compat (v.k n)) : World D where
  k n := (u.k n).union (v.k n)
  good := by
    filter_upwards [u.good, v.good, hc] with _ h₁ h₂ h₃
    exact h₁.union h₂ h₃

theorem le_union_left (hc) : u ≤ u.union v hc :=
  Eventually.of_forall fun _ => Kit.sub_union_left

theorem le_union_right (hc) : v ≤ u.union v hc :=
  hc.mono fun _ h => h.sub_union_right

theorem Cost.union (h : w.Cost v a) (hu : w ≤ u) (ha : w.Apart u v) :
    u.Cost (u.union v (compat_of_apart hu h.le ha)) a := by
  intro r hr
  filter_upwards [h r hr, u.good, sub hu, ha] with _ h₁ h₂ h₃ h₄
  exact h₁.union h₂ h₃ h₄

def rename (u : World D) (e : Perms Ω) : World D where
  k n := (u.k n).rename (e n)
  good := u.good.mono fun _ h => h.rename _

theorem rename_mono (e : Perms Ω) : Monotone (fun u : World D => u.rename e) :=
  fun _ _ h => (sub h).mono fun _ h => h.rename _

theorem Fixes.mono {e} (h : v.Fixes e) (hs : u ≤ v) : u.Fixes e :=
  ((sub hs).and h).mono fun _ g => g.2.mono g.1

theorem Fixes.k_eq {e} (h : w.Fixes e) : ∀ᶠ n in D.U, (w.rename e).k n = w.k n :=
  (w.good.and h).mono fun _ g => g.2.rename_eq g.1

theorem Fixes.le {e} (h : w.Fixes e) : w ≤ w.rename e :=
  h.k_eq.mono fun _ h => h.symm ▸ Kit.Sub.refl _

theorem exists_apart (w u v : World D) : ∃ e, w.Fixes e ∧ w.Apart v (u.rename e) := by
  choose e he ha using fun n => (w.k n).exists_apart (u.k n) (v.k n)
  exact ⟨e, Eventually.of_forall he, Eventually.of_forall fun n => (ha n).symm⟩

open Classical in
/-- A world from a sequence of kits; defaults to the empty world on invalid input. -/
def ofKits (k : ∀ n, Kit (D.c n).s p N (Ls n)) : World D :=
  if h : ∀ᶠ n in D.U, (k n).Good then ⟨k,h⟩ else ⊥

theorem ofKits_k {k : ∀ n, Kit (D.c n).s p N (Ls n)} (h : ∀ᶠ n in D.U, (k n).Good) :
    (ofKits k).k = k := by simp [ofKits, h]

/-- Diagonal of worlds. -/
def diag (g : Ω → ℕ) (w : ℕ → World D) : World D :=
  ofKits (splice g (fun i => (w i).k))

@[simp] theorem diag_const (g : Ω → ℕ) (w : World D) : diag g (fun _ => w) = w :=
  World.ext (ofKits_k w.good)

theorem diag_k (w : ℕ → World D) :
    ∀ᶠ g in D.diagonal, (diag g w).k = splice g (fun i => (w i).k) := by
  have h : ∀ᶠ g in D.diagonal, ∀ᶠ n in D.U, ((w (g n)).k n).Good :=
    eventually_slow (.of_forall fun i => (w i).good)
  exact h.mono fun _ hg => ofKits_k hg

theorem diag_le {u v : ℕ → World D} (h : ∀ᶠ i in atTop, u i ≤ v i) :
    ∀ᶠ g in D.diagonal, diag g u ≤ diag g v := by
  filter_upwards [diag_k u, diag_k v, eventually_slow (h.mono fun _ => sub)] with g hu hv h
  change ∀ᶠ n in D.U, ((diag g u).k n).Sub ((diag g v).k n)
  rwa [hu, hv]

/-- For inequalities with strict margin, countability in the real bound is automatic. -/
theorem eventually_gt {α : Type*} {F : Filter α} [CountableInterFilter F]
    {p : α → ℝ → Prop} {b : ℝ} (hm : ∀ x, Monotone (p x))
    (h : ∀ r, b < r → ∀ᶠ x in F, p x r) :
    ∀ᶠ x in F, ∀ r, b < r → p x r := by
  have : ∀ᶠ x in F, ∀ q : {q : ℚ // b < (q : ℝ)}, p x q.val :=
    eventually_countable_forall.mpr fun q => h q.val q.property
  filter_upwards [this] with x hx r hr
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr
  exact hm x hq'.le (hx ⟨q,hq⟩)

theorem diag_cost_of_gt {u v : ℕ → World D}
    (h : ∀ r, a < r → ∀ᶠ i in atTop, (u i).Cost (v i) r) :
    ∀ᶠ g in D.diagonal, (diag g u).Cost (diag g v) a := by
  apply eventually_gt (fun _ _ _ hr ht => ht.mono fun _ h => h.mono hr)
  intro r hr
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  filter_upwards [diag_k u, diag_k v, eventually_slow ((h s hs).mono fun _ h => h _ hs')]
    with g hu hv h
  rw [hu, hv]
  exact h

theorem diag_cost {u v : ℕ → World D} (h : ∀ᶠ i in atTop, (u i).Cost (v i) a) :
    ∀ᶠ g in D.diagonal, (diag g u).Cost (diag g v) a :=
  diag_cost_of_gt fun _ hr => h.mono fun _ h => h.mono hr.le

theorem chain_free (f : ℕ → World D) (h : ∀ i, (f i).Free (f (i+1))) :
    ∃ w, ∀ i, (f i).Free w := by
  have mono : ∀ i j, i ≤ j → (f i).Free (f j) := by
    intro i j hij
    induction j,hij using Nat.le_induction with
    | base => exact Cost.refl
    | succ j _ ih => exact ih.trans (h j)
  have : ∀ᶠ g in D.diagonal, ∀ i, (f i).Free (diag g f) := by
    refine eventually_countable_forall.mpr fun i => ?_
    simpa only [diag_const] using diag_cost (u := fun _ => f i)
      ((eventually_ge_atTop i).mono fun j => mono i j)
  obtain ⟨g,hg⟩ := this.exists
  exact ⟨_,hg⟩

theorem diag_afford_of_gt {u : ℕ → World D} {S : ℕ → D.Basket}
    (h : ∀ r, a < r → ∀ᶠ i in atTop, (u i).Afford (S i) r) :
    ∀ᶠ g in D.diagonal, (diag g u).Afford (splice g S) a := by
  apply eventually_gt (fun _ _ _ hr ht => ht.mono fun _ h => h.mono hr)
  intro r hr
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  filter_upwards [diag_k u, eventually_slow ((h s hs).mono fun _ h => h _ hs')]
    with g hu h
  rw [hu]
  exact h

theorem diag_afford {u : ℕ → World D} {S : ℕ → D.Basket}
    (h : ∀ᶠ i in atTop, (u i).Afford (S i) a) :
    ∀ᶠ g in D.diagonal, (diag g u).Afford (splice g S) a :=
  diag_afford_of_gt fun _ hr => h.mono fun _ h => h.mono hr.le

end World
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

