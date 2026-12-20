module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Complete filtrations on abelian groups
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

structure Complete (F : ℕ → AddSubgroup X) (i : ℕ) : Prop where
  dec ⦃n⦄ : i ≤ n → F (n+1) ≤ F n
  sep (x : X) (hx : ∀ n, i ≤ n → x ∈ F n) : x = 0
  lim (x : ℕ → X) (hx : ∀ n, i ≤ n → x (n+1) - x n ∈ F n) :
    ∃ a, ∀ n, i ≤ n → a - x n ∈ F n

namespace Complete

variable {F : ℕ → AddSubgroup X} {G : ℕ → AddSubgroup Y}
    {H : ℕ → AddSubgroup Z} {i j : ℕ}

lemma anti_of_dec (d : ∀ n, i ≤ n → F (n+1) ≤ F n)
    {n m} (hn : i ≤ n) (h : n ≤ m) : F m ≤ F n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (d _ (hn.trans hm)).trans ih

lemma anti (e : Complete F i) {n m} (hn : i ≤ n) (h : n ≤ m) : F m ≤ F n :=
  anti_of_dec @e.dec hn h

lemma trans (A : AddSubgroup X) {x y z} (h : x-y ∈ A) (h' : y-z ∈ A) : x-z ∈ A := by
  simpa using A.add_mem h h'

lemma far (d : ∀ n, i ≤ n → F (n+1) ≤ F n)
    {x : ℕ → X} (hx : ∀ n, i ≤ n → x (n+1) - x n ∈ F n)
    {n m} (hn : i ≤ n) (h : n ≤ m) : x m - x n ∈ F n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => exact trans _ (anti_of_dec d hn hm (hx _ (hn.trans hm))) ih

lemma cofinal (e : Complete F i) {F' : ℕ → AddSubgroup X}
    (d : ∀ n, j ≤ n → F' (n+1) ≤ F' n)
    (fd : ∀ n, i ≤ n → ∃ m, j ≤ m ∧ F' m ≤ F n)
    (df : ∀ n, j ≤ n → ∃ m, i ≤ m ∧ F m ≤ F' n) :
    Complete F' j where
  dec := d
  sep x hx := e.sep x fun n hn => by
    obtain ⟨m,hm,h⟩ := fd n hn
    exact h (hx m hm)
  lim x hx := by
    choose l hl hfl using fun n => fd (max n i) (le_max_right ..)
    have fl (n) (hn : i ≤ n) : F' (l n) ≤ F n := by simpa [hn] using hfl n
    obtain ⟨a,ha⟩ := e.lim (x ∘ l) (by
      intro n hn
      rcases le_total (l n) (l (n+1)) with h|h
      · exact fl n hn (far d hx (hl n) h)
      · have := e.dec hn (fl _ (Nat.le_succ_of_le hn) (far d hx (hl _) h))
        simpa using (F n).neg_mem this)
    refine ⟨a, fun n hn => ?_⟩
    obtain ⟨m,hm,h⟩ := df n hn
    apply trans _ (h (ha m hm))
    rcases le_total n (l m) with k|k
    · exact far d hx hn k
    · have := h (fl _ hm (far d hx (hl m) k))
      simpa using (F' n).neg_mem this

lemma mono (e : Complete F i) (h : i ≤ j) : Complete F j :=
  e.cofinal (fun _ hn => e.dec (h.trans hn))
    (fun n hn => ⟨_, le_max_right n j, e.anti hn (le_max_left ..)⟩)
    fun n hn => ⟨n, h.trans hn, le_rfl⟩

lemma solve (e : Complete F i) (P : ℕ → X → Prop)
    (base : P i 0)
    (step : ∀ n, i ≤ n → ∀ x, P n x → ∃ y ∈ F n, P (n+1) (x+y))
    (stable : ∀ n, i ≤ n → ∀ x, P n x → ∀ y ∈ F n, P n (x+y)) :
    ∃ x ∈ F i, ∀ n, i ≤ n → P n x := by
  classical
  let δ (n : ℕ) (x : X) := if h : i ≤ n ∧ P n x then (step n h.1 x h.2).choose else 0
  let x : ℕ → X := Nat.rec 0 fun n x => x + δ n x
  have sc (n) : x (n+1) = x n + δ n (x n) := rfl
  have low (n) (hn : n ≤ i) : x n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sc, ih (by omega)]; simp [δ, show ¬ i ≤ n by omega]
  have hx (n) (hn : i ≤ n) : P n (x n) := by
    induction n, hn using Nat.le_induction with
    | base => rwa [low _ le_rfl]
    | succ n h ih => simpa [sc n, δ, h, ih] using (step n h _ ih).choose_spec.2
  obtain ⟨a,ha⟩ := e.lim x (fun n h => by
    simpa [sc n,δ,h,hx n h] using (step n h _ (hx n h)).choose_spec.1)
  exact ⟨a, by simpa [low i le_rfl] using ha i le_rfl, fun n h => by
    simpa using stable n h _ (hx n h) _ (ha n h)⟩

lemma onto_subgroup (e : Complete F i) (d : Complete G i) (f : X →+ Y)
    (mem : ∀ n, i ≤ n → ∀ x ∈ F n, f x ∈ G n)
    (B : AddSubgroup Y) (land : ∀ x, f x ∈ B)
    (onto : ∀ n, i ≤ n → ∀ y ∈ B, y ∈ G n → ∃ x ∈ F n, y - f x ∈ G (n+1))
    (y : Y) (yb : y ∈ B) (yi : y ∈ G i) :
    ∃ x ∈ F i, f x = y := by
  obtain ⟨x,hx,h⟩ := e.solve (fun n x => y - f x ∈ G n) (by simpa using yi)
    (fun n hn x h => by
      obtain ⟨a,ha,ha'⟩ := onto n hn _ (B.sub_mem yb (land x)) h
      exact ⟨a,ha,by simpa [sub_add_eq_sub_sub] using ha'⟩)
    (fun n hn x h a ha => by
      simpa [sub_add_eq_sub_sub] using (G n).sub_mem h (mem n hn _ ha))
  exact ⟨x,hx,(sub_eq_zero.mp (d.sep _ h)).symm⟩

lemma onto (e : Complete F i) (d : Complete G i) (f : X →+ Y)
    (mem : ∀ n, i ≤ n → ∀ x ∈ F n, f x ∈ G n)
    (step : ∀ n, i ≤ n → ∀ y ∈ G n, ∃ x ∈ F n, y - f x ∈ G (n+1)) :
    ∀ y ∈ G i, ∃ x ∈ F i, f x = y :=
  fun y => e.onto_subgroup d f mem ⊤ (by simp) (by simpa) y trivial

lemma map (e : Complete F i) (f : X →+ Y) (inj : Function.Injective f) :
    Complete (fun n => (F n).map f) i where
  dec _ h := AddSubgroup.map_mono (e.dec h)
  sep y hy := by
    obtain ⟨x,_,rfl⟩ := hy i le_rfl
    rw [e.sep x (fun n h => by
      obtain ⟨_,ha,ea⟩ := hy n h
      exact inj ea ▸ ha),map_zero]
  lim y hy := by
    have near (n) (h : i ≤ n) : y n - y i ∈ (F i).map f :=
      far (F := fun n => (F n).map f) (fun _ h => AddSubgroup.map_mono (e.dec h)) hy le_rfl h
    choose! x _ hx using show ∀ n, i ≤ n → ∃ x ∈ F i, f x = y n - y i from near
    obtain ⟨a,ha⟩ := e.lim x (fun n h => by
      obtain ⟨b,hb,eb⟩ := hy n h
      have : x (n+1) - x n = b := inj (by
        rw [map_sub,hx _ (by omega),hx _ h,eb]; simp)
      exact this ▸ hb)
    exact ⟨f a + y i, fun n h => ⟨_,ha n h, by rw [map_sub,hx n h,sub_sub_eq_add_sub]⟩⟩


lemma extension (d : ∀ n, i ≤ n → G (n+1) ≤ G n)
    (e : Complete F i) (q : Complete H i)
    (f : X →+ Y) (g : Y →+ Z)
    (inj : Function.Injective f)
    (ker : ∀ n, i ≤ n → ∀ y, y ∈ G n ∧ g y = 0 ↔ y ∈ (F n).map f)
    (surj : ∀ n, i ≤ n → (G n).map g = H n) :
    Complete G i := by
  have k := e.map f inj
  have mem (n) (h : i ≤ n) (y) (hy : y ∈ G n) : g y ∈ H n := by
    rw [← surj n h]
    exact ⟨_,hy,rfl⟩
  refine ⟨d,fun y hy => ?_,fun y hy => ?_⟩
  · have hz := q.sep (g y) (fun n h => mem n h _ (hy n h))
    exact k.sep y (fun n h => (ker n h y).mp ⟨hy n h,hz⟩)
  · obtain ⟨a,ha⟩ := q.lim (fun n => g (y n)) (fun n h => by
      simpa using mem n h _ (hy n h))
    choose! b hb eb using show ∀ n, i ≤ n → ∃ b ∈ G n, g b = a - g (y n) from fun n h =>
      show a - g (y n) ∈ (G n).map g from surj n h ▸ ha n h
    have eq (n) (h : i ≤ n) : g (b n + y n) = a := by simp [eb n h]
    obtain ⟨c,hc⟩ := k.lim (fun n => b n + y n) (fun n h => (ker n h _).mp ⟨by
      rw [add_sub_add_comm]
      exact add_mem (sub_mem (d n h (hb _ (by omega))) (hb n h)) (hy n h),
      by rw [map_sub,eq _ (by omega),eq n h,sub_self]⟩)
    exact ⟨c,fun n h => trans _ ((ker n h _).mpr (hc n h)).1 (by simpa using hb n h)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Complete
