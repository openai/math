module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Fare

/-! Retiling lemma. Decompose a twisted sum by recording the tile
colors chosen at each bundle, also recording the colored pattern as
seen on each output page. Thus on each piece we have a smaller
permutation problem, on sub-jobs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real

variable {P R K : Type} {page : P → R} {s : Scene P}

namespace Plan

variable (A : Plan page s) (L : A.J → ℕ)

/-- One color per bundle. -/
abbrev Paint := (j : A.J) → A.B j → Fin (L j + 1)

/-- Jobs after retiling (allow empty). -/
abbrev Tile := (j : A.J) × Fin (L j + 1) -- sigma

/-- Group by source colors and destination colors. -/
abbrev Group := A.Paint L × (R → A.Paint L)

/-- Retiling datum, indexed by source colors and a reference letter -/
structure Retile where
  y : A.Paint L
  w : A.W

variable {A L}

def output (y : A.Paint L) (w : A.W) (r : R) : A.Paint L :=
  fun j b => y j ((A.perm w r j).symm b)

namespace Retile
variable (m : A.Retile L)

abbrev fiber (t : A.Tile L) := {b : A.B t.1 // m.y t.1 b = t.2}

open Classical in
def move (w : A.W) (r : R) (t : A.Tile L) : Perm (m.fiber t) :=
  if h : output m.y w = output m.y m.w then
    ((A.perm w r t.1).trans (A.perm m.w r t.1).symm).subtypeEquiv (by
      intro b
      have := congrFun (congrFun (congrFun h r) t.1) (A.perm w r t.1 b)
      simp only [output, symm_apply_apply] at this
      exact ⟨fun a => this.symm.trans a, fun a => this.trans a⟩)
  else Equiv.refl _

lemma moved {w : A.W} (h : output m.y w = output m.y m.w)
    (r : R) (t : A.Tile L) (b : m.fiber t) :
    A.perm m.w r t.1 (m.move w r t b) = A.perm w r t.1 b := by
  rw [move, _root_.dite_eq_left h]
  exact apply_symm_apply _ _

@[instance_reducible] def plan : Plan page s where
  W := A.W
  J := A.Tile L
  label t := A.label t.1
  B := m.fiber
  perm := m.move

lemma product [CommMonoid K] (f : ∀ j, A.B j → K) :
    ∏ t : A.Tile L, ∏ b : m.fiber t, f t.1 b = ∏ j, ∏ b, f j b := by
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ => Fintype.prod_fiberwise (m.y j) (f j)

lemma total (f : A.J → ℝ) :
    ∑ t : A.Tile L, ∑ _ : m.fiber t, f t.1 = ∑ j, ∑ _ : A.B j, f j := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_fiberwise (m.y j) (fun _ => f j)

def len (t : m.plan.J) := L t.1

lemma mass_eq : m.plan.mass m.len = A.mass L :=
  m.total (fun j => L j)

lemma penalty_eq : m.plan.penalty m.len = A.penalty L :=
  congrArg (fun x => log (Fintype.card A.W) + Fintype.card s.U * x)
    (m.total (fun j => 1 + log (L j + 1)))

variable {d : A.J → Box P}

/-- Restore the reference pattern; read new indices from old indices. -/
def tile (x : (A.box d).I) : (m.plan.box fun t => d t.1).I :=
  (x.1,fun t b => play (d t.1) (A.g m.w t.1) (x.2 t.1) b.1)

lemma tile_morph : (A.box d).fmt.Morph (m.plan.box fun t => d t.1).fmt m.tile := by
  intro q x y h
  refine ⟨h.1,fun t b p e => ?_⟩
  exact (d t.1).fmt.trans (play_at (d t.1) (A.g m.w t.1) (x.2 t.1) b.1 p)
    ((d t.1).fmt.trans (h.2 t.1 _ p e) ((d t.1).fmt.symm (play_at (d t.1) (A.g m.w t.1) (y.2 t.1) b.1 p)))

lemma tile_play (x : (A.box d).I) (h : output m.y x.1 = output m.y m.w)
    (t : A.Tile L) (b : m.fiber t) :
    play (d t.1) (m.plan.g x.1 t) ((m.tile x).2 t) b =
      play (d t.1) (A.g x.1 t.1) (x.2 t.1) b := by
  apply (d t.1).fmt.sep; intro p
  refine (d t.1).fmt.trans (play_at ..) ?_
  refine (d t.1).fmt.trans
    (play_at (d t.1) (A.g m.w t.1) (x.2 t.1) ((m.move x.1 (page p) t) b) p) ?_
  rw [g, m.moved h]
  exact (d t.1).fmt.symm (play_at ..)

end Retile

variable [Field K]

lemma filter_read (F : TF P K) {t u : Ten P K}
    (f : t.I → u.I) (hf : t.fmt.Morph u.fmt f)
    (z : t.I → Prop) [DecidablePred z] {p : P} (hz : t.fmt.Local p z)
    (hv : ∀ i, t.val i = if z i then u.val (f i) else 0) :
    F t ≤ F u := by
  classical
  let c (i) := if z i then (1:K) else 0
  have hc : t.fmt.Local p c := fun _ _ h => by simp only [c,hz h]
  let k : Ker u.toBox t.toBox K :=
    ⟨fun j i => (if j = f i then 1 else 0) * c i,
      (Format.Sep.delta _ _ Format.morph_fst (fun _ _ _ h => hf h.2)).mul hc.sep.snd⟩
  refine F.restrict ⟨k, fun j i => ?_, funext fun i => ?_⟩
  · dsimp [k,c]; split_ifs <;> simp
  · let := Fintype.ofFinite u.I
    simp [hv, Ker.act_apply, k, c, finsum_eq_sum_of_fintype]

section
variable (A L)
variable (d : A.J → Box P)
variable (u : ∀ j, Fin (L j + 1) → (d j).I → K)

open Classical in
def piece (g : A.Group L) (x : (A.box d).I) : K :=
  if output g.1 x.1 = g.2 then
    ∏ j, ∏ b, u j (g.1 j b) (play (d j) (A.g x.1 j) (x.2 j) b)
  else 0

lemma piece_retiled (F : TF s.Q K) (m : A.Retile L) :
    F ((A.box d).tensor (A.piece L d u (m.y, output m.y m.w))) ≤
      F (m.plan.film fun t => (d t.1).tensor (u t.1 t.2)) := by
  classical
  refine filter_read F m.tile m.tile_morph (fun x => output m.y x.1 = output m.y m.w)
    (p := s.o) (fun _ _ h => by dsimp only; rw [h.1 rfl]) (fun x => ?_)
  rw [film_val]
  unfold Box.tensor
  simp only [piece]
  split
  case isFalse => rfl
  case isTrue h =>
    rw [← m.product]
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun b _ => ?_
    rw [b.property, ← m.tile_play x h]
    rfl

lemma piece_le (F : TF s.Q K) {C : WithBot ℝ}
    (hm : ∀ m : A.Retile L, F (m.plan.film fun t => (d t.1).tensor (u t.1 t.2)) ≤ C)
    (g : A.Group L) :
    F ((A.box d).tensor (A.piece L d u g)) ≤ C := by
  obtain ⟨y,v⟩ := g
  by_cases h : ∃ w, output y w = v
  · obtain ⟨w,rfl⟩ := h
    exact (A.piece_retiled L d u F ⟨y,w⟩).trans (hm _)
  · push Not at h
    rw [(F.eq_bot_iff _).mpr ?_]
    · exact bot_le
    · simp [Ten.nz_iff, Box.tensor, piece, h]

lemma film_sum [Finite R] :
    A.film (fun j => (d j).tensor (∑ i, u j i)) =
      (A.box d).tensor (∑ᶠ g, A.piece L d u g) := by
  classical
  let := Fintype.ofFinite R
  refine congrArg (A.box d).tensor (funext fun x => ?_)
  rw [finsum_eq_sum_of_fintype, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  simp only [Box.tensor,Finset.sum_apply,Fintype.prod_sum,piece]
  simp

end

lemma cardlog_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul, log_mul (by exact_mod_cast Nat.card_pos.ne')
    (by exact_mod_cast Nat.card_pos.ne')]

lemma cardlog_pi {X : Type} [Fintype X] (Y : X → Type)
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] :
    log (Nat.card (∀ i, Y i)) = ∑ i, log (Nat.card (Y i)) := by
  rw [Nat.card_pi, Nat.cast_prod, log_prod (fun _ _ => by exact_mod_cast Nat.card_pos.ne')]

lemma cardlog_arr (X Y : Type) [Finite X] [Finite Y] [Nonempty Y] :
    log (Nat.card (X → Y)) = Nat.card X * log (Nat.card Y) := by
  let := Fintype.ofFinite X
  rw [cardlog_pi]
  simp [Nat.card_eq_fintype_card]

variable (A L)

lemma cardlog_paint :
    log (Nat.card (A.Paint L)) ≤ A.bits L := by
  rw [Paint, cardlog_pi]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [cardlog_pi]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Nat.card_fin, Nat.cast_add, Nat.cast_one]
  exact le_add_of_nonneg_left zero_le_one

variable [Finite R]

lemma cardlog_group :
    log (Nat.card (A.Group L)) ≤ (1 + Nat.card R)*A.bits L := by
  rw [Group,cardlog_prod,cardlog_arr,← one_add_mul]
  exact mul_le_mul_of_nonneg_left (A.cardlog_paint L) (by positivity)

/-- Retiling lemma with explicit penalty. -/
lemma retiling (F : TF s.Q K) {rad : P → ℝ} (h₀ : ∀ p, 0 ≤ rad p)
    (hb : ∀ i p, F.dist s.o (s.fold i p) ≤ rad p)
    {t : A.J → Ten P K} {s₀} (ht : ∀ j, (t j).On s₀)
    (u : ∀ j, Fin (L j + 1) → (t j).I → K)
    (hu : ∀ j, (t j).val = ∑ i, u j i)
    {C : ℝ} (hm : ∀ m : A.Retile L,
      F (m.plan.film fun a => (t a.1).tensor (u a.1 a.2)) ≤ (C : WithBot ℝ)) :
    F (A.film t) ≤
      ((C + ((1 + Nat.card R) * ∑ p : s₀, rad p) * A.penalty L : ℝ) : WithBot ℝ) := by
  obtain ⟨S,hS,hW⟩ := A.film_width F hb ht
  rw [show t = fun j => (t j).tensor (∑ i, u j i) from
    funext fun j => congrArg (t j).tensor (hu j), film_sum, WithBot.coe_add]
  refine (F.finsum_le hS _ (A.piece_le L _ u F hm)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  refine (mul_le_mul hW (A.cardlog_group L) (log_card_nonneg _)
    ((F.width_nonneg S).trans hW)).trans ?_
  have hr : 0 ≤ ∑ p : s₀, rad p := Finset.sum_nonneg fun _ _ => h₀ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.penalty_ge L) (by positivity))
  exact le_of_eq (by ring)

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
