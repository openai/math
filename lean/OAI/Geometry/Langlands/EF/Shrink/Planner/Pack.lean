module

public import OAI.Geometry.Langlands.EF.Shrink.Planner.Normal

/-!
# Packing the normal form as page descriptors

Pure mathematics.
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner

open Page Filter
open scoped Classical

variable {s : Scale} {p : ℕ}

abbrev Root (s : Scale) (p : ℕ) := Form (Bank.init s) p

abbrev Seat (u : Root s p) := u.P ⊕ Bool × u.S

/-- Port and key space allocation, along with relevant fit hypotheses. -/
structure Pack (u : Root s p) where
  seat : Seat u ↪ Port s
  key : pos u.T ↪ pos (Key s)
  pins : p < 2^(s.h^2)
  fits : edges s < 2^(s.h^2)
  len : s.P * s.b^80 < 2^(s.h^2)
  small : ∀ t r x q o i, |u.tab t r x q o i| ≤ 1

namespace Pack

variable {u : Root s p} (A : Pack u)

def encode (t : u.T) : Key s :=
  bits.symm (Function.extend A.key (bits t) (fun _ => false))

def decode (k : Key s) : u.T :=
  bits.symm (bits k ∘ A.key)

lemma codec (t) : A.decode (A.encode t) = t := by
  rw [decode, encode, Equiv.apply_symm_apply]
  exact bits.symm_apply_eq.mpr (funext fun i => A.key.injective.extend_apply ..)

def offset (i : u.S) : ℕ := (A.seat (.inr (false, i))).val * pages s

def edge (x : Node s × u.S) : Edge s :=
  ⟨x.1.val + A.offset x.2, by
    have h := Nat.mul_le_mul_right (pages s) (Nat.succ_le_of_lt
      (A.seat (.inr (false, x.2))).isLt)
    rw [Nat.succ_mul, Nat.mul_comm (ports s)] at h
    rw [add_comm]
    exact (Nat.add_lt_add_left x.1.isLt _).trans_le h⟩

lemma injective : Function.Injective A.edge := by
  rintro ⟨v, i⟩ ⟨w, j⟩ e
  have h : v.val + A.offset i = w.val + A.offset j := congrArg Fin.val e
  unfold offset at h
  have eq := congrArg (· % pages s) h
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at eq
  rw [eq] at h
  have e' := A.seat.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right
    (Nat.zero_le _ |>.trans_lt v.isLt) (Nat.add_left_cancel h)))
  exact Prod.ext (Fin.ext eq) (show i = j from congrArg Prod.snd (Sum.inr.inj e'))

def dict : Dict s where
  read k r a :=
    u.tab (A.decode k) r () (fun i => a (A.seat (.inl i)))
      (fun i => a (A.seat (.inr (false, i)))) (fun i => a (A.seat (.inr (true, i))))
  small _ _ _ := A.small ..

abbrev FieldCode (s : Scale) := Bool × Bool × s.Cost × Bool × Row s

def blank (s : Scale) : FieldCode s := (false, false, 0, false, 0)

variable (j₀ : s.Cost) (d : u.D)

/-- Descriptor field at an allocated port. Outgoing taps at side false,
incoming at side true. -/
def field (n : Node s) : Seat u → FieldCode s
  | .inl i =>
    let f := encodePins (u.pins j₀ d) n i
    (f.1, false, f.2.1, false, f.2.2)
  | .inr (false, i) => (true, true, .ofNat _ (A.edge (n, i)).val, false, 0)
  | .inr (true, i) =>
    let l := u.links j₀ d
    (true, true, .ofNat _ (A.edge (l.pull (n, i))).val, true, l.mask (n, i))

def header (n : Node s) : Key s × (Port s → FieldCode s) :=
  (A.encode (u.tag j₀ d n), Function.extend A.seat (A.field j₀ d n) (fun _ => blank s))

def limit (e : Edge s) : ℕ :=
  if e ∈ Set.range A.edge then s.P * s.b^80 else 0

lemma limit_le (e) : A.limit e ≤ s.P * s.b^80 := by
  unfold limit
  split
  exact le_rfl
  exact Nat.zero_le _

/-- Predicate on control and descriptor; coefficient counts control choices.
Lengths not fixed by header: they match aggregate row lengths when contributing. -/
def allow (j : s.Cost) (g : Desc s) : Prop :=
  u.ok j₀ d ∧ u.j j₀ d = j ∧ g.1 = A.header j₀ d ∧
    (∀ e, g.len e ≤ A.limit e) ∧ ∑ e, g.len e ≤ u.cap

def output : Output s where
  dict := A.dict
  coeff x := ∑ d, iv (A.allow x.1 d x.2.1 x.2.2)

variable {A j₀ d} {g : Desc s}

section
variable (h : g.1 = A.header j₀ d)
include h

lemma get (n i) : (g.1 n).2 (A.seat i) = A.field j₀ d n i := by
  rw [h]
  dsimp [header]
  rw [A.seat.injective.extend_apply]

lemma pin (n i) :
    g.src p n (A.seat (.inl i)) =
      ((u.pins j₀ d).addr (n, i)).elim .empty .pin := by
  rw [Desc.src, get h]
  dsimp [field, encodePins]
  cases (u.pins j₀ d).addr (n, i) with
  | none => rfl
  | some q =>
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (q.isLt.trans A.pins)]

lemma empty (n i) (hi : i ∉ Set.range A.seat) :
    g.src p n i = .empty := by
  have e : (g.1 n).2 i = blank s := by
    rw [h]
    dsimp [header]
    rw [Function.extend_apply' _ _ _ hi]
  rw [Desc.src, e]
  rfl

lemma tap (b : Bool) (n i) :
    g.src p n (A.seat (.inr (b, i))) =
      .tap (A.edge ((cond b (u.links j₀ d).pull (Equiv.refl _)) (n, i))) b := by
  have e (x) : (BitVec.ofNat (s.h^2) (A.edge x).val).toNat = (A.edge x).val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((A.edge x).isLt.trans A.fits)]
  rw [Desc.src, get h]
  cases b <;> simp [field, e]

lemma pin_origin {n i q} (hq : g.src p n i = .pin q) :
    ∃ k, i = A.seat (.inl k) ∧ (u.pins j₀ d).addr (n, k) = some q := by
  by_cases mem : i ∈ Set.range A.seat
  · obtain ⟨k | ⟨b, k⟩, rfl⟩ := mem
    · refine ⟨k, rfl, ?_⟩
      rw [pin h] at hq
      revert hq
      cases (u.pins j₀ d).addr (n, k) <;> simp
    · rw [tap h] at hq
      contradiction
  · rw [empty h _ _ mem] at hq
    contradiction

lemma tap_unique (x) (b : Bool) :
    ∃! y : Node s × Port s, g.src p y.1 y.2 = .tap (A.edge x) b := by
  let e := cond b (u.links j₀ d).pull (Equiv.refl _)
  obtain ⟨⟨n, i⟩, rfl⟩ := e.surjective x
  refine ⟨(n, A.seat (.inr (b, i))), tap h b n i, ?_⟩
  rintro ⟨v, j⟩ eq
  change g.src p v j = _ at eq
  by_cases mem : j ∈ Set.range A.seat
  · obtain ⟨k | ⟨b', k⟩, rfl⟩ := mem
    · rw [pin h] at eq
      revert eq
      cases (u.pins j₀ d).addr (v, k) <;> simp
    · rw [tap h] at eq
      obtain ⟨eq', eb⟩ := Source.tap.inj eq
      subst b'
      cases e.injective (A.injective eq')
      rfl
  · rw [empty h _ _ mem] at eq
    contradiction

end

variable (A)

lemma support {k budget : ℕ}
    (bound : u.cap ≤ budget)
    (ok : ∀ x y, u.ok x y → (s.exp (u.j x y)).natAbs ≤ k)
    (j₀ j : s.Cost) (g : Desc s)
    (h : A.output.coeff (j₀, j, g) ≠ 0) :
    g.Valid p budget ∧ (s.exp j).natAbs ≤ k := by
  obtain ⟨d, h⟩ : ∃ d, A.allow j₀ d j g := by
    by_contra! hn
    exact h (by simp [output, hn])
  obtain ⟨ho, rfl, hd, hl, hw⟩ := h
  refine ⟨⟨fun e => (hl e).trans (A.limit_le e), ?_, ?_, ?_⟩, ok _ _ ho⟩
  · rw [finsum_eq_sum_of_fintype]; exact hw.trans bound
  · rintro q ⟨v, i⟩ ⟨w, j⟩ hx hy
    obtain ⟨a, e, hx⟩ := pin_origin hd hx
    obtain ⟨b, e', hy⟩ := pin_origin hd hy
    cases (u.pins j₀ d).inj (v, a) (w, b) q hx hy
    exact Prod.ext rfl (e.trans e'.symm)
  · intro e b he
    by_cases mem : e ∈ Set.range A.edge
    · obtain ⟨x, rfl⟩ := mem
      exact tap_unique hd x b
    · exact False.elim ((he.trans_le (hl e)).ne (by simp [limit, mem]))

end Pack
end OAI.Geometry.Langlands.EF.Shrink.Planner
