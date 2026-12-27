module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.Shannon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
public import Mathlib.Data.ZMod.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.H.BitDeck
open Obs Real Score

variable {A : Arith} (D : BitDeck A)
variable {α β γ : Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]

theorem inner_prod (o p : Obs α) (o' p' : Obs β) :
    (D.read (o.prod o')).inner (D.read (p.prod p')) =
      (D.read o).inner (D.read p) + (D.read o').inner (D.read p') := by
  rw [read_prod, read_prod, inner_slideIso,
    inner_boxtimes (D.read_l2 _) (D.read_l2 _) (D.read_l2 _) (D.read_l2 _)]
  simp

theorem inner_full (p : Obs α) :
    (D.read p).inner (D.read full) = p.entropy := by
  obtain ⟨U, V, _, _, e, rfl⟩ := p.exists_split
  have h : full = ((full (α := U)).prod full).comap e := by ext; simp [← Prod.ext_iff]
  rw [h, read_comap, read_comap, inner_slideIso, ← prod_blank, inner_prod]
  simp

theorem inner_finer {o p : Obs α} (h : Finer p o) :
    (D.read o).inner (D.read p) = o.entropy := by
  obtain ⟨U, V, _, _, e, rfl⟩ := p.exists_split
  obtain ⟨o', he⟩ := exists_fst (o.comap e.symm)
    (fun _ _ k => h _ _ (by simpa using k))
  have : o = o'.fst.comap e := by rw [← he]; ext; simp
  rw [this, read_comap, read_comap, inner_slideIso, ← prod_blank, ← prod_blank, inner_prod]
  simp [inner_full]

theorem dist_finer {o p : Obs α} (h : Finer p o) :
    (D.read o).d₂ (D.read p) = √(p.entropy - o.entropy) := by
  rw [← sqrt_sq (d₂_nonneg ..), d₂_sq_inner (D.read_l2 _) (D.read_l2 _),
    inner_finer D h, inner_read_self, inner_read_self]
  congr 1; ring

private theorem double {X : A.C} (f : Score (Cut X)) : f + f = f.scale 2 := by
  refine Score.ext fun a => ?_
  rw [level_scale _ (by norm_num)]
  have h : a/2 + a/2 = a := by ring
  exact le_antisymm ((level_add_le_sup h.le).trans (sup_le le_rfl le_rfl))
    ((le_inf le_rfl le_rfl).trans (inf_le_level_add h.ge))

/-- + on observed part, − on ignorance. -/
def swing (o : Obs α) := D.read o + D.read o + D.minus α

theorem swing_full : D.swing full = D.read (full (α := α)) :=
  D.add_full_cancel _

theorem swing_blank : D.swing blank = D.minus α := by simp [swing]

theorem swing_prod (o : Obs α) (p : Obs β) :
    D.swing (o.prod p) = D.pair α β ▶ₛ (D.swing o ⊠ₛ D.swing p) := by
  unfold swing
  rw [read_prod, ← pair_minus, ← slideIso_add, ← slideIso_add,
    ← boxtimes_add_add, ← boxtimes_add_add]

theorem swing_comap (e : β ≃ α) (o : Obs α) :
    D.swing (o.comap e) = D.move e.symm ▶ₛ D.swing o := by
  simp only [swing, slideIso_add, read_comap, move_minus]

theorem swing_l2 (o : Obs α) : (D.swing o).L2 :=
  ((D.read_l2 _).add (D.read_l2 _)).add (D.minus_l2 _)

theorem swing_shift {o p : Obs α} (h : Finer p o) :
    (D.swing o).d₂ (D.swing p) ≤ 2 * √(p.entropy - o.entropy) := by
  unfold swing
  rw [double, double]
  apply (d₂_add ((D.read_l2 o).scale 2) ((D.read_l2 p).scale 2) (D.minus_l2 _)).trans
  rw [d₂_scale (D.read_l2 _) (D.read_l2 _) (by norm_num), dist_finer D h]

theorem swing_fst (o p : Obs α) :
    (D.swing (o.fst (β := β))).d₂ (D.swing p.fst) =
      (D.swing o).d₂ (D.swing p) := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
  rw [← prod_blank, ← prod_blank, swing_prod, swing_prod, d₂_slideIso,
    d₂_boxtimes_sq (D.swing_l2 _) (D.swing_l2 _) (D.swing_l2 _) (D.swing_l2 _)]
  simp

variable [AddCommGroup γ]

abbrev mask (w : α → γ) (x : α × γ) := w x.1 + x.2

def shear (w : α → γ) : α × γ ≃ α × γ :=
  Equiv.prodShear (Equiv.refl α) fun a => Equiv.addLeft (w a)

omit [FinAlphabet γ] in
theorem slice_mask (w : α → γ) : Slice (mask w) :=
  (Slice.snd ..).comp (Slice.equiv (shear w))

/-- Displacement. -/
def jam (w : α → γ) : ℝ :=
  (D.peek Prod.snd).d₂ (D.peek (mask w))

theorem jam_slice (w : α → γ) {r : β → α} (h : Slice r) :
    D.jam (fun x => w (r x)) = D.jam w :=
  (D.d₂_peek_slice (h.prod (Slice.equiv (Equiv.refl γ)))
    (Slice.snd α γ) (slice_mask w))

private theorem mask_add {f : α → γ} (h : Slice f) :
    D.peek (mask f) + D.peek Prod.snd =
      D.pair α γ ▶ₛ (D.peek f ⊠ₛ D.peek id) := by
  let e : γ × γ ≃ γ × γ :=
    ⟨fun p => (p.1 + p.2, p.2), fun p => (p.1-p.2, p.2), by intro; simp, by intro; simp⟩
  have hi : Slice (@id γ) := Slice.equiv (Equiv.refl _)
  have h' : Slice (fun x => (mask f x, x.2)) := (Slice.equiv e).comp (h.prod hi)
  rw [D.peek_add (f := mask f) (g := Prod.snd) h']
  exact (D.peek_same (h.prod hi) _ (fun _ _ => e.injective.eq_iff)).trans (D.peek_prod h hi)

/-- Mask both observations and zoom in on the disagreement. -/
theorem d₂_le_jam {f g : α → γ} (hf : Slice f) (hg : Slice g) :
    (D.peek f).d₂ (D.peek g) ≤ D.jam (fun x => g x - f x) := by
  have k := pow_le_pow_left₀ (d₂_nonneg ..)
    (d₂_add (D.peek_l2 (mask f)) (D.peek_l2 (mask g)) (D.peek_l2 Prod.snd)) 2
  rw [mask_add D hf, mask_add D hg, d₂_slideIso,
    d₂_boxtimes_sq (D.peek_l2 _) (D.peek_l2 _) (D.peek_l2 _) (D.peek_l2 _)] at k
  simp at k
  apply (le_of_sq_le_sq k (d₂_nonneg ..)).trans
  apply le_of_eq
  unfold jam
  rw [← d₂_slideIso (D.peek Prod.snd) _ (D.move (shear f).symm),
    ← peek_equiv, ← peek_equiv]
  simp [mask, shear, Equiv.prodShear_apply, ← add_assoc]

lemma jam_zero : D.jam (0 : α → γ) = 0 := by
  unfold jam
  rw [show mask (0 : α → γ) = Prod.snd from funext fun _ => zero_add _, d₂_self]

lemma jam_add (w v : α → γ) : D.jam (w + v) ≤ D.jam w + D.jam v := by
  apply (d₂_triangle (D.peek_l2 _) (D.peek_l2 (mask w)) (D.peek_l2 _)).trans
  refine add_le_add le_rfl (le_of_eq ?_)
  unfold jam
  rw [← d₂_slideIso (D.peek Prod.snd) _ (D.move (shear w).symm),
    ← peek_equiv, ← peek_equiv]
  rw [add_comm w v]
  simp [mask, shear, Equiv.prodShear_apply, ← add_assoc]
  rfl

private lemma twice (o m p A₁ A₂ : Obs α)
    (h₁ : Finer A₁ o) (h₂ : Finer A₁ m) (h₃ : Finer A₂ m) (h₄ : Finer A₂ p)
    (H L : ℝ) (e : o.entropy = H) (f : m.entropy = H) (g : p.entropy = H)
    (a : A₁.entropy = H + L) (b : A₂.entropy = H + L) :
    (D.swing o).d₂ (D.swing p) ≤ 8 * √L := by
  have tr (x y z : Obs α) :=
    d₂_triangle (D.swing_l2 x) (D.swing_l2 y) (D.swing_l2 z)
  have k₁ := D.swing_shift h₁
  have k₂ := D.swing_shift h₂
  have k₃ := D.swing_shift h₃
  have k₄ := D.swing_shift h₄
  rw [d₂_comm] at k₂ k₄
  simp [a, b, e, f, g] at k₁ k₂ k₃ k₄
  linarith [tr o A₁ m, tr m A₂ p, tr o m p]

variable (q : ℕ) [NeZero q] [Module (ZMod q) γ]

local instance : FinAlphabet (ZMod q) := FinAlphabet.of _

/-- Cost of the two control switches, each via the refinement revealing the
controlling digit. -/
private theorem row_fee (o : Obs α) (w v : α → γ)
    (hv : ∀ x y, o x y → v x = v y)
    (hw : ∀ x, w x = 0 ∨ w x = v x) :
    (D.swing (o.prod full)).d₂ (D.swing ((o.prod full).comap (shear w))) ≤
      8 * √(log q) := by
  classical
  rw [← swing_fst (β := ZMod q)]
  let d (x) : ZMod q := if w x = 0 then 0 else 1
  have dv (x) : d x • v x = w x := by
    by_cases hx : w x = 0
    · simp [d, hx]
    · rw [show d x = 1 from _root_.ite_eq_right hx, one_smul]
      exact ((hw x).resolve_left hx).symm
  let σ : Equiv.Perm ((α × γ) × ZMod q) :=
    ⟨fun ((x, z), e) => ((x, z-e • v x), e),
     fun ((x, z), e) => ((x, z + e • v x), e),
     by intro; simp, by intro; simp⟩
  let τ := Equiv.prodShear (shear w) (fun x => Equiv.addRight (d x.1))
  let s := o.prod (full (α := γ))
  let r := s.prod (full (α := ZMod q))
  have step x z e : z - e • v x = (w x + z) - (e + d x) • v x := by
    rw [add_smul, dv]; abel
  refine twice D _ (s.fst.comap σ) _ r (r.comap τ)
    (fun _ _ h => h.1) ?_ ?_ (fun _ _ h => h.1)
    s.entropy _ (entropy_fst _) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, z⟩, e⟩ ⟨⟨x', z'⟩, e'⟩ h
    have hx : o x x' := h.1.1
    have hz : z = z' := h.1.2
    have he : e = e' := h.2
    exact ⟨hx, show z-e • v x = z'-e' • v x' by rw [hv x x' hx, hz, he]⟩
  · rintro ⟨⟨x, z⟩, e⟩ ⟨⟨x', z'⟩, e'⟩ h
    have hx : o x x' := h.1.1
    have hz : w x + z = w x' + z' := h.1.2
    have he : e + d x = e' + d x' := h.2
    refine ⟨hx, show z-e • v x = z'-e' • v x' from ?_⟩
    rw [step x, step x', hz, he, hv x x' hx]
  all_goals simp [r, s, entropy_full, ZMod.card]

private def row : Obs (α × β) := full.prod blank
private def col : Obs (α × β) := blank.prod full

omit [AddCommGroup γ] in
private theorem midpoint :
    D.swing ((row (α := α) (β := β)).prod (full (α := γ))) + D.swing (col.prod full) =
      D.read (blank.prod full) + D.read (blank.prod full) := by
  have h : D.swing (row (α := α) (β := β)) + D.swing col = 0 := by
    rw [row, col, swing_prod, swing_prod, swing_blank, swing_blank, swing_full, swing_full,
      ← slideIso_add, ← boxtimes_add_add, full_add_minus, add_comm (D.minus _), full_add_minus]
    simp
  rw [swing_prod, swing_prod, swing_full, ← slideIso_add, ← boxtimes_add_add, h,
    read_prod, ← slideIso_add, ← boxtimes_add_add, read_blank, zero_add]

theorem matrix (w : α × β → γ) (f : α → γ) (g : β → γ)
    (hf : ∀ x, w x = 0 ∨ w x = f x.1) (hg : ∀ x, w x = 0 ∨ w x = g x.2) :
    D.jam w ≤ 8 * √(log q) := by
  let s := (row (α := α) (β := β)).prod (full (α := γ))
  let t := (col (α := α) (β := β)).prod (full (α := γ))
  let s' := s.comap (shear w)
  let t' := t.comap (shear w)
  have S := D.row_fee q row w (fun x => f x.1) (fun _ _ h => congrArg f h.1) hf
  have T := D.row_fee q col w (fun x => g x.2) (fun _ _ h => congrArg g h.2) hg
  have h : (D.swing s + D.swing t).d₂ (D.swing s' + D.swing t') ≤ 2 * (8 * √(log q)) := by
    have u := D.swing_l2 s
    have v := D.swing_l2 t
    have u' := D.swing_l2 s'
    have v' := D.swing_l2 t'
    rw [two_mul]
    apply (d₂_triangle (u.add v) (u'.add v) (u'.add v')).trans
    refine add_le_add ((d₂_add u u' v).trans S) ?_
    rw [add_comm, add_comm (D.swing s')]
    exact (d₂_add v v' u').trans T
  dsimp only [s, t, s', t'] at h
  rw [swing_comap, swing_comap, ← slideIso_add, midpoint,
    slideIso_add, ← read_comap, double, double, d₂_scale (D.read_l2 _) (D.read_l2 _) (by norm_num)] at h
  rw [jam, peek, peek, watch_eq (blank.prod full) (by simp),
    watch_eq ((blank.prod full).comap (shear w)) (by simp [mask, shear, Equiv.prodShear_apply])]
  exact le_of_mul_le_mul_left h (by norm_num)

end BSD.P2.H.BitDeck

/-! ## Square placement and block translations
-/

namespace BSD.P2.H.BitDeck
open Obs Real Score
open scoped Classical

attribute [local instance] FinAlphabet.finite FinAlphabet.nonempty

variable {A : Arith} (D : BitDeck A)
variable {α β γ : Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]
variable (q : ℕ) [NeZero q]

/-- Reserve equally many rows and columns for each block value. The
block length is chosen small enough that `Pr(bad) ≤ 1/(block alphabet
size) ^ 2`, so every reserved square can house all occurrences of that value
on the bad set. -/
theorem placement [AddCommGroup γ] [Module (ZMod q) γ] (P : α → Prop)
    (h : Nat.card (Subtype P) * Nat.card β ^ 2 ≤ Nat.card α)
    (v : α → β) (w : β → γ) (hv : ∀ x, ¬ P x → w (v x) = 0) :
    D.jam (fun x => w (v x)) ≤ 8 * √(log q) := by
  let X := α × β
  let S := Subtype P × β × X
  have hS : Nat.card S ≤ Nat.card (α × α) := by
    simp only [X, S, Nat.card_prod]
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ h)
    ring
  obtain ⟨u⟩ : Nonempty (S ↪ α × α) := by
    let := Fintype.ofFinite α
    let := Fintype.ofFinite S
    exact Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let old (s : S) : X × X := ((s.1, s.2.1), s.2.2)
  let new (s : S) : X × X := (((u s).1, v s.1), ((u s).2, v s.1))
  have inew : Function.Injective new := by
    intro s t h
    simp only [new, X, Prod.mk.injEq] at h
    exact u.injective (Prod.ext h.1.1 h.2.1)
  have iold : Function.Injective old := by
    intro s t h
    simp only [old, X, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1.1) (Prod.ext h.1.2 h.2)
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair new old inew iold
  have coords (x : X × X) (hx : P (e x).1.1) :
      v (e x).1.1 = x.1.2 ∧ v (e x).1.1 = x.2.2 := by
    let s : S := (⟨_, hx⟩, (e x).1.2, (e x).2)
    have : x = new s := e.injective (by rw [he])
    rw [this, he]
    exact ⟨rfl, rfl⟩
  rw [← jam_slice D _ ((Slice.fst α β).comp ((Slice.fst X X).comp (Slice.equiv e)))]
  refine D.matrix q _ (fun x => w x.2) (fun x => w x.2) ?_ ?_ <;>
    (intro x; by_cases hx : P (e x).1.1; swap; exact .inl (hv _ hx))
  · exact .inr (congrArg w (coords x hx).1)
  · exact .inr (congrArg w (coords x hx).2)

private lemma jam_sum [AddCommGroup γ] {ι : Type} (s : Finset ι) (w : ι → α → γ) :
    D.jam (∑ i ∈ s, w i) ≤ ∑ i ∈ s, D.jam (w i) := by
  induction s using Finset.induction with
  | empty => simp [jam_zero]
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (jam_add ..).trans (add_le_add le_rfl ih)

local instance (m : ℕ) : FinAlphabet (Fin m → β) := FinAlphabet.of _

theorem block [AddCommGroup β] [Module (ZMod q) β] {m : ℕ}
    {f g : α → Fin m → β} (hf : Slice f) (hg : Slice g)
    (h : Nat.card {x // f x ≠ g x} * Nat.card β ^ 2 ≤ Nat.card α) :
    (D.peek f).d₂ (D.peek g) ≤ m * (8 * √(log q)) := by
  refine (d₂_le_jam D hf hg).trans ?_
  let v i x := g x i - f x i
  let w i x : Fin m → β := Pi.single i (v i x)
  have e : (∑ i, w i) = fun x => g x - f x := by
    ext x i
    simp [w, Pi.single_apply, v]
  rw [← e]
  have u (i) : D.jam (w i) ≤ 8 * √(log q) :=
    placement D q _ h (v i) (fun x => (Pi.single i x : Fin m → β)) (fun x hx => by push Not at hx; simp [v, hx])
  simpa using (D.jam_sum Finset.univ w).trans (Finset.sum_le_sum fun i _ => u i)

local instance : FinAlphabet (ZMod q) := FinAlphabet.of _

/-- The two binned refinements with bounded (number-of-blocks)
distance. -/
theorem exists_refinements [Fintype α] (o p : Obs α) (m n : ℕ)
    (ho : Nat.card o.Output ∣ q ^ (m * n)) (hp : Nat.card p.Output ∣ q ^ (m * n))
    (k : q ^ (m * n) ∣ Nat.card α) (r t : ℝ) (hr : r ≤ (m * n : ℕ) * log q)
    (ht : t ∈ Set.Ioc 0 1) (hs : o.chernoff p r t * ((q : ℝ) ^ n) ^ 2 ≤ 1) :
    ∃ u v : Obs α, Finer u o ∧ Finer v p ∧
      u.entropy = (m * n : ℕ) * log q ∧ v.entropy = (m * n : ℕ) * log q ∧
      (D.read u).d₂ (D.read v) ≤ m * (8 * √(log q)) := by
  have b : Nat.card (Fin n → ZMod q) = q ^ n := by simp [ZMod.card]
  have e : Nat.card (Fin m → Fin n → ZMod q) = q ^ (m * n) := by
    rw [Nat.card_fun, b, Nat.card_fin, mul_comm, pow_mul]
  have e' : log (Nat.card (Fin m → Fin n → ZMod q)) = (m * n : ℕ) * log q := by
    rw [e, Nat.cast_pow, log_pow]
  rw [← e] at ho hp k
  obtain ⟨f, g, hf, hg, fo, gp, h⟩ := binning o p ho hp k r t (hr.trans e'.ge) ht
  refine ⟨_, _, fo, gp, hf.entropy_watch.trans e', hg.entropy_watch.trans e', block D q hf hg ?_⟩
  have H := (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast FinAlphabet.card_pos α), one_mul] at H
  rw [b]; exact_mod_cast H

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
