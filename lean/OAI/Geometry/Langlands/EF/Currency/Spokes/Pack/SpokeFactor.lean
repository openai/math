module

public import OAI.Geometry.Langlands.EF.Currency.Spokes
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.CurrencyVolume
import OAI.Geometry.Langlands.EF.DSLOps

/-!
Factoring gates by sending speaking payloads.

Hub fixes all crossing wires. Each node fixes the wires touching its column;
the spoke matches with hub on the rim. These factors suffice to recover the
gate value.
-/

public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

namespace Spokes.Pack

open Template

variable {I V E D : Type} {q : E → Bool → I × V} {p : D → Bool → I × V}
    {x : D → ℕ} {y : E → ℕ} [Finite E] {K v : ℕ}
    (s : Pack q y K v)

private def say (a : Load y (Cross q)) (i : I) : Msg K v :=
  s.send i (fun e => a ⟨e, e.2.1⟩)

private def hear (i : I) (b : Load y (Touch q i)) : Msg K v :=
  s.send i (fun e => b ⟨e, e.2.2⟩)

open Classical in
private def fill (i : I) (b : Load y (Touch q i)) : Pegs y :=
  fun e _ => if h : Touch q i e then b ⟨e,h⟩ else fun _ => false

def hub (m : I → Msg K v) : ℤ :=
  ∑ᶠ a, iv (s.say a = m)

variable (g : Gates p q x y)

def node (i : I) (u : Pegs x) (m : Msg K v) : ℤ :=
  ∑ᶠ b, iv (s.hear i b = m) * ∏ᶠ z, g.table (i,z) u (fill i b)

lemma active_hub {m} (h : s.hub m ≠ 0) (i : I) : Active q y i (m i) := by
  obtain ⟨a, ha⟩ := FS.exists_ne_of_sum_ne h
  unfold iv at ha
  split at ha
  · subst m
    exact s.active _ _
  · contradiction

lemma active_node {i u m} (h : s.node g i u m ≠ 0) : Active q y i m := by
  obtain ⟨b, hb⟩ := FS.exists_ne_of_sum_ne h
  have e := left_ne_zero_of_mul hb
  unfold iv at e
  split at e
  · subst m
    exact s.active _ _
  · contradiction

private lemma height {P : E → Prop} {f : Load y P → ℤ} (h : ∀ z, |f z| ≤ 1) :
    (∑ᶠ z, f z).natAbs ≤ 2 ^ total y := by
  have h := (FS.abs_sum_le _).trans (FS.sum_le h)
  rw [FS.sum_const, nsmul_eq_mul, mul_one, Bits.card] at h
  exact (Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])).trans
    (Nat.pow_le_pow_right (by decide) (width_le y P))

lemma height_hub (m) : (s.hub m).natAbs ≤ 2 ^ total y :=
  height fun _ => by unfold iv; split <;> simp

lemma height_node [Finite V] (i u m) :
    (s.node g i u m).natAbs ≤ 2 ^ total y := by
  refine height fun _ => ?_
  unfold iv
  split
  · rw [one_mul, FS.abs_prod]
    exact (FS.prod_le (fun _ => abs_nonneg _) fun _ => g.bound ..).trans (by simp)
  · simp

section

private abbrev Pairing (q : E → Bool → I × V) (y : E → ℕ) :=
  Load y (Cross q) × (∀ i, Load y (Touch q i))

private def up (z : Strings y) : Pairing q y :=
  (fun e => z e, fun _ e => z e)

private def down (r : Pairing q y) : Strings y :=
  fun e => r.2 (q e false).1 ⟨e, .inl rfl⟩

private lemma right (r : Pairing q y) (h : ∀ i, s.hear i (r.2 i) = s.say r.1 i) :
    up (down r) = r := by
  have e i a (hc : Cross q a) (ht : Touch q i a) :
      r.2 i ⟨a,ht⟩ = r.1 ⟨a,hc⟩ :=
    congrFun (s.inj i (h i)) ⟨a,hc,ht⟩
  have c a (hc : Cross q a) : down r a = r.1 ⟨a,hc⟩ := e _ a hc (.inl rfl)
  refine Prod.ext (funext fun a => c a a.2) (funext fun i => funext ?_)
  rintro ⟨a, ht⟩
  by_cases h' : (q a false).1 = i
  · subst i; rfl
  · have hc : Cross q a := fun hn => h' (hn.trans (Or.resolve_left ht h'))
    exact (c a hc).trans (e i a hc ht).symm

lemma factor [Finite I] [Finite V] (u : Pegs x) (localPegs : I → Pegs x)
    (h : ∀ i z, Agree p (i,z) u (localPegs i)) :
    g.value u = ∑ᶠ m, s.hub m * ∏ᶠ i, s.node g i (localPegs i) (m i) := by
  simp only [hub, FS.sum_mul]
  rw [FS.sum_comm (ι := I → Msg K v)]
  let f (r : Pairing q y) :=
    ∏ᶠ i, iv (s.hear i (r.2 i) = s.say r.1 i) *
      ∏ᶠ z, g.table (i,z) (localPegs i) (fill i (r.2 i))
  trans ∑ᶠ r, f r
  · have eq b : (∏ᶠ w, g.table w u (paired b)) = f (up b) := by
      rw [FS.prod_prod_type]
      apply finprod_congr
      intro i
      rw [iv, ite_eq_left (by rfl), one_mul]
      refine finprod_congr fun z => g.agree (h i z) ?_
      intro e t he
      have ht : Touch q i e := by
        cases t
        · exact .inl (congrArg Prod.fst he)
        · exact .inr (congrArg Prod.fst he)
      unfold fill
      rw [dite_eq_left ht]
      rfl
    refine FS.sum_bij_inv (fun z _ => up z) (fun r _ => down r)
      (fun z _ => ⟨eq z, fun _ => rfl⟩) ?_
    intro r hr
    have e : up (down r) = r := by
      refine s.right r fun i => ?_
      have hj := left_ne_zero_of_mul (FS.ne_of_prod_ne hr i)
      unfold iv at hj
      split at hj
      · assumption
      · contradiction
    exact ⟨by rw [eq, e]; exact hr, e⟩
  · rw [FS.sum_prod_type]
    refine finsum_congr fun a => ?_
    rw [finsum_eq_single _ (s.say a)]
    · rw [iv, ite_eq_left rfl, one_mul]
      simp only [node, FS.prod_sum]
      rfl
    · intro m hm
      rw [iv, ite_eq_right (Ne.symm hm), zero_mul]

end

lemma tv_hub [Finite I] :
    TV (Nat.card I * (K*v) + total y) s.hub := by
  have r : Rewire s.say :=
    .pi fun i => (s.rewire i).comp (.pi fun _ => .eval _)
  refine (TV.trace (tv_same (r.comp .snd) .fst)).mono ?_
  rw [width_fun, width_fun, Nat.card_fin, width_bitVec]
  exact Nat.add_le_add_left (width_le _ _) _

lemma tv_node [Finite V] [Finite D] {A : Type} [Bits A]
    {G : A → Gates p q x y} {vol : ℕ} (i : I)
    (h : ∀ w, TV vol (fun t : A × Pegs x × Pegs y => (G t.1).table w t.2.1 t.2.2)) :
    TV (K*v + Nat.card V * vol + total y)
      (fun t : A × Pegs x × Msg K v => s.node (G t.1) i t.2.1 t.2.2) := by
  have r : Rewire (s.hear i) := (s.rewire i).comp (.pi fun _ => .eval _)
  have rf : Rewire (fill (y := y) (q := q) i) := by
    refine .pi fun e => .pi fun _ => ?_
    unfold fill
    split
    · exact .eval _
    · exact .const _
  have e := wires ((A × Pegs x × Msg K v) × Load y (Touch q i))
  refine (TV.trace ((tv_same (r.comp .snd) e.cfst.csnd.csnd).mul
      (tv_prod fun z => (h (i,z)).rewire (.pair e.cfst.cfst
        (.pair e.cfst.csnd.cfst (rf.comp .snd)))))).mono ?_
  rw [width_fun, Nat.card_fin, width_bitVec]
  exact Nat.add_le_add_left (width_le _ _) _

end Spokes.Pack

end OAI.Geometry.Langlands.EF.Currency
