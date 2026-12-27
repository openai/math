module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Install
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Critical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Belfry

/-!
# The beat of a cycle and its signal

Supplies the lacuna and signal of `Belfry`.
The constructions are exposed, in particular the beat.
For an algebra satisfying `Tip`, `has_lacuna` supplies a model
quasi-isomorphic to it through the prescribed rank. Under the slope
hypothesis, the signal ties the critical coefficients of a cycle
to the triangular resolution.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

open Font

namespace Sheet

variable {F : Font} {S : Sheet F} {r : ℕ} {m : ℤ}

/-- A cycle to be evaluated and a finite choice of letters. -/
structure Chart (S : Sheet F) (r : ℕ) (m : ℤ) where
  hb : F.Bound
  hm : 2 ≤ m
  hr : m ≤ r
  c : F.Page
  pure : F.g.Pure c r (2*m - 2)
  cycle : S.d c = 0
  T : Set F.X
  fin : T.Finite
  onT : F.On T c
  closed : S.Closed T
  low : ∀ x ∈ T, F.deg x ≤ 2*m - 2

theorem chart (S : Sheet F) (hb : F.Bound) (hm : 2 ≤ m) (hr : m ≤ r)
    (c : F.Page) (hp : F.g.Pure c r (2*m - 2)) (hc : S.d c = 0) :
    ∃ b : Chart S r m, b.c = c := by
  obtain ⟨T, h₁, h₂, h₃, h₄⟩ := S.close hp
  exact ⟨⟨hb, hm, hr, c, hp, hc, T, h₁, h₂, h₃, h₄⟩, rfl⟩

namespace Chart

variable (b : Chart S r m)

abbrev Index := Option (F.Label b.T)

def wt : b.Index → ℤ
  | none => m
  | some x => F.rk x.1

def power : b.Index → ℕ
  | none => ((r : ℤ)-m).toNat
  | some _ => 0

def row : b.Index → F.Page
  | none => b.c
  | some x => S.flaw x.1

def q (x : b.Index) : b.Index → b.Index → ℚ
  | some y, some z => b.row x (b.power x, [y.1, z.1])
  | _, _ => 0

theorem row_pure (x) :
    F.g.Pure (b.row x) (b.wt x + b.power x) (2 * b.wt x - 2) := by
  rcases x with _|x
  · exact b.pure.change (by rw [wt, power]; have := b.hr; omega) rfl
  · have hc := x.2.2
    unfold Crit at hc
    exact (S.pure x.1).change (by simp [wt, power]) (by rw [wt]; omega)

theorem row_on (x) : F.On b.T (b.row x) := by
  rcases x with _|x
  · exact b.onT
  · exact b.closed _ x.2.1

theorem row_cycle (x) : S.d (b.row x) = 0 := by
  rcases x with _|x
  · exact b.cycle
  · exact S.square _

theorem weight {x y z} (h : b.q x y z ≠ 0) : b.wt x = b.wt y + b.wt z := by
  rcases y with _|y
  · exact (h rfl).elim
  rcases z with _|z
  · exact (h rfl).elim
  rw [q] at h
  have := (b.row_pure x _ h).1
  simp at this
  change b.wt x = F.rk y.1 + F.rk z.1
  omega

theorem bound (x : F.Label b.T) : F.rk x.1 < m := by
  have := b.low _ x.2.1
  have hc := x.2.2
  unfold Crit at hc
  omega

theorem q_none (x y) : b.q x y none = 0 := by cases y <;> rfl
theorem q_none' (x y) : b.q x none y = 0 := rfl

theorem assoc [Fintype (F.Label b.T)] (x y z w) :
    ∑ t, b.q x t w * b.q t y z = ∑ t, b.q x y t * b.q t z w := by
  rcases y with _|y
  · simp [q_none']
  rcases z with _|z
  · simp [q_none, q_none']
  rcases w with _|w
  · simp [q_none]
  rw [Fintype.sum_option, Fintype.sum_option, q_none', q_none, zero_mul, zero_mul]
  exact congrArg (0 + ·) (S.quadratic_identity b.hb (b.row_pure x) (b.row_on x)
    (b.row_cycle x) (add_sub_cancel_right ..) y z w)

@[instance_reducible] def beat : Beat m :=
  letI := F.labelsFinite b.fin
  { X := b.Index
    wt := b.wt
    star := none
    pos := by
      rintro (_|x)
      · exact lt_of_lt_of_le (by decide : (0:ℤ)<2) b.hm
      · exact F.rp _
    top := rfl
    bound := by
      rintro (_|x) hx
      · exact (hx rfl).elim
      · exact b.bound x
    q := b.q
    weight := b.weight
    assoc := b.assoc }

theorem evaluation [Fintype (F.Label b.T)] :
    F.part (· = ((r : ℤ)-m).toNat) b.c =
      ∑ y : F.Label b.T, ∑ z : F.Label b.T,
        b.beat.q b.beat.star (some y) (some z) • dot (((r : ℤ)-m).toNat, [y.1, z.1]) :=
  F.quadratic b.pure b.onT (by have := b.hr; omega)

theorem quadratic [Fintype (F.Label b.T)] (x : F.Label b.T) :
    F.proj (S.flaw x.1) =
      ∑ y : F.Label b.T, ∑ z : F.Label b.T,
        b.beat.q (some x) (some y) (some z) • dot (0, [y.1, z.1]) :=
  S.proj_quadratic b.hb b.closed x.2.2 x.2.1

/-! ## Slots -/

def key : b.Index → F.Θ := Option.map Subtype.val

def γ : b.Index → F.Θ → F.Tape
  | none => fun _ => 0
  | some y => S.arc y.1

def k : b.Index → F.Tape
  | none => -slot none (F.u (((r : ℤ)-m).toNat))
  | some y => F.turn b.c y.1

theorem effect_zero (z) : S.P.reg.effect (b.γ none) z = 0 := by
  induction z using slotsInd <;> simp_all [γ]

theorem low_none : b.beat.low none = 0 := _root_.ite_eq_left rfl
theorem low_some (z) : b.beat.low (some z) = F.rk z.1 :=
  _root_.ite_eq_right (show some z ≠ none by simp)

open Classical

theorem head_none (x y : b.Index) :
    b.beat.head x y none = if x = y then 1 else 0 := by
  rw [Beat.head, _root_.ite_eq_left (show none = b.beat.star from rfl)]
  congr

theorem head_some (x y : b.Index) (z) :
    b.beat.head x y (some z) = b.q x y (some z) :=
  _root_.ite_eq_right (show some z ≠ none by simp)

theorem coeff (x y z) (hx : x ≠ none) (h : b.wt x = b.wt y + b.beat.low z) :
    coord (b.key z) (b.γ y (b.key x)) = b.beat.head x y z • F.u 0 := by
  rcases x with _|x
  · exact (hx rfl).elim
  rcases y with _|y
  · rcases z with _|z
    · simp [γ, head_none]
    · simp [γ, head_some, q_none']
  rcases z with _|z
  · rw [head_none]
    change coord none (S.arc y.1 (some x.1)) = _
    rw [peg_arc]
    by_cases hxy : x = y <;> simp [Subtype.val_inj, hxy]
  rw [low_some] at h
  rw [head_some]
  exact S.coeff_arc x.2.2 y.2.2 z.2.2 h

theorem coeff_k (y z) (h : m = b.wt y + b.beat.low z) :
    coord (b.key z) (b.k y) = -b.beat.head none y z • F.u ((r : ℤ)-m).toNat := by
  rcases y with _|y
  · rcases z with _|z
    · simp [key, k, head_none]
    · simp [key, k, head_some, q_none', coord_slot]
  rcases z with _|z
  · simp [key, k, head_none, turn]
  rw [low_some] at h
  rw [head_some]
  exact F.coeff_turn b.pure y.2.2 z.2.2 h

theorem δ_h : S.δ (F.H b.c) = slot none b.c :=
  S.fill_peg (F.pos_in b.pure (by have := b.hm; omega)) b.cycle

theorem δ_γ (y i) : S.δ (b.γ y i) = S.P.reg.effect (b.γ y) (S.C.pitch i) := by
  rcases y with _|y
  · rw [effect_zero, γ, map_zero]
  · exact S.δ_arc b.hb y.2.2 _

theorem δ_k (y) : S.δ (b.k y) = S.P.reg.effect (b.γ y) (F.H b.c) := by
  rcases y with _|y
  · rw [effect_zero]; simp [k]
  · exact S.δ_turn b.hb b.pure b.cycle b.hm y.2.2

theorem k_pure (y) : F.total.Pure (b.k y) (r-b.wt y) (2*m - 2*b.wt y) := by
  rcases y with _|y
  · rw [wt, k, sub_self]
    exact ((F.peg_pure (F.u_pure _)).change (by have := b.hr; omega) rfl).neg
  · rw [wt]
    exact (F.turn_pure b.pure y.2.2).change rfl (by omega)

theorem rk_key (x) : F.tg.rk (b.key x) = b.beat.low x := by
  rcases x with _|x
  · exact b.low_none.symm
  · exact (b.low_some x).symm

theorem deg_key (x) : F.tg.deg (b.key x) = 2 * b.beat.low x := by
  rcases x with _|x
  · rw [low_none, mul_zero]; rfl
  · rw [low_some]; exact x.2.2

theorem range_key (i) (hi : F.latch b.T i) (he : F.tg.deg i = 2 * F.tg.rk i) :
    ∃ x, b.key x = i := by
  rcases i with _|x
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨x, hi, he⟩, rfl⟩

end Chart
namespace Stage

variable {α : Type} {A : Alg α} (s : Stage A r)

@[instance_reducible] def lacuna : Lacuna A r where
  β := s.F.Mn
  P := s.S.P
  φ := s.F.ev A s.f
  maps := s.maps
  qi := s.qi
  Θ := s.F.Θ
  C := s.S.C
  full := s.S.full
  peg := none
  rk_peg := rfl
  deg_peg := rfl
  pitch_peg := rfl
  other := by
    rintro (_|x) hx
    · exact (hx rfl).elim
    · exact ⟨s.F.rp _, show 2 ≤ s.F.deg x + 1 by have := s.F.dp x; omega⟩
  rk_le := by
    rintro (_|x)
    · exact Int.natCast_nonneg _
    · exact s.bound x
  resolve n _ := s.S.resolve n

theorem slope (h : s.lacuna.Blocked) : s.F.Bound := fun x => h (some x)

def signal (b : Chart s.S r m) : s.lacuna.Signal m b.c where
  latch := s.F.latch b.T
  latch_pitch := s.S.latch_pitch b.closed
  B := b.beat
  key := b.key
  latch_key := by
    rintro (_|x)
    · exact True.intro
    · exact x.2.1
  injective_key := Option.map_injective Subtype.val_injective
  key_star := rfl
  rk_key := b.rk_key
  deg_key := b.deg_key
  range_key i hi he _ := b.range_key i hi he
  h := s.F.H b.c
  h_pure := (s.F.H_pure b.pure).change rfl (by omega)
  latch_h := s.F.latch_H b.onT
  δ_h := b.δ_h
  γ := b.γ
  γ_peg := by
    rintro (_|y)
    · rfl
    · exact s.S.arc_none _
  γ_pure := by
    rintro (_|y) i
    · exact Over.zero
    · exact s.S.arc_pure y.2.2 i
  latch_γ := by
    rintro (_|y) i hi
    · exact Over.zero
    · exact s.S.latch_arc b.closed _ i hi
  δ_γ := b.δ_γ
  k := b.k
  k_pure := b.k_pure
  latch_k := by
    rintro (_|y)
    · exact Over.neg (Along.slot (s.F.latch_none _))
    · exact s.F.latch_turn b.onT _
  δ_k := b.δ_k
  coeff := b.coeff
  coeff_k := b.coeff_k

theorem signal_beat (b : Chart s.S r m) : (s.signal b).B = b.beat := rfl

theorem sends : s.lacuna.Sends := by
  intro h m hm hr c hp hc
  obtain ⟨b, rfl⟩ := s.S.chart (s.slope h) hm hr c hp hc
  exact ⟨s.signal b⟩

end Stage
end Sheet

theorem has_lacuna {α : Type} (A : Alg α) (r : ℕ) (ha : A.Tip) :
    ∃ L : Lacuna A r, L.Sends := by
  obtain ⟨s⟩ := sheetModel A ha r
  exact ⟨s.lacuna, s.sends⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
