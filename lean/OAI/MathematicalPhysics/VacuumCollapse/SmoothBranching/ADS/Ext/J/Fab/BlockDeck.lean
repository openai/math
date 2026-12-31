module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Tile

/-!
# Lamps on the Tanner graph

One matching for each key (slot in the internal lock template).
There's a bundle of keys for each of the five matchings on the
checkerboard (`Grid`). The bundle contains one of the principal
keys, and enough extras for tuning and pairing.

For each bundle on the Hamiltonian cycle, we reserve one extra key
for pairing. Pair up the cycle edges in that matching and use
paired carriers there. All other internal carriers have private
partners.

For recovering vertex data, we use the cuts at tree edges, i.e.
the prefixes of the tour up to before the last vertex. Summing the
locks over the vertices of such a cut gives a short-coefficient word.
More specifically, each tree edge is detected only by its own cut;
with a choice of sign on the cut, we get coefficient +1 for all
the keys at that edge.

Here we construct this hardware, apply expansion, and invert its
swap matrix by a calculation on the cycle. Our pairing within
one cycle plays the role of pairing two copies of a tree in ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Code.Tile
open Det ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

/-! ## Key layout -/

def mult (s : Stage) := s.m.v 230.1
abbrev extras (s : Stage) := mult s - 1
abbrev Bundle (s : Stage) := Option (Fin (extras s))

theorem ten_mult : 10 ≤ mult s := by unfold mult; eprice []

theorem bundle_size : Fintype.card (Bundle s) = mult s := by
  rw [Fintype.card_option, Fintype.card_fin, extras, Nat.sub_add_cancel]
  exact le_trans (by decide) ten_mult

theorem knob_room : knobs s < extras s := by
  exact Nat.lt_sub_of_add_lt (by unfold knobs mult; eprice [])

def stripe (s : Stage) : Match × Fin (extras s) ≃ Fin (Ha s) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, extras, Nat.mul_sub, Nat.mul_one]
    rfl)

def color : Keys s → Match
  | .inl j => j
  | .inr k => ((stripe s).symm k).1

def place : Keys s → Bundle s
  | .inl _ => none
  | .inr k => some ((stripe s).symm k).2

def key (j : Match) : Bundle s → Keys s
  | none => .inl j
  | some k => .inr (stripe s (j,k))

theorem color_key (j) (b : Bundle s) : color (key j b) = j := by
  cases b <;> simp [color, key]

theorem place_key (j) (b : Bundle s) : place (key j b) = b := by
  cases b <;> simp [place, key]

theorem key_eq (i : Keys s) : key (color i) (place i) = i := by
  cases i <;> simp [key, place, color]

def keyEquiv (s : Stage) : Match × Bundle s ≃ Keys s where
  toFun i := key i.1 i.2
  invFun i := (color i, place i)
  left_inv _ := Prod.ext (color_key ..) (place_key ..)
  right_inv := key_eq

def mark (s : Stage) : Bundle s := some ⟨knobs s, knob_room⟩

def tap (k : Dial s) : Bundle s :=
  if h : k = 0 then none else some ⟨k.val - 1,
    lt_of_lt_of_le (by simp only [Fin.ext_iff, Fin.val_zero] at h; omega) knob_room.le⟩

theorem tap_zero : tap (0 : Dial s) = none := dite_eq_left rfl

theorem tap_inj : Function.Injective (tap (s := s)) := by
  intro k l h
  unfold tap at h
  split_ifs at h with a b b
  · exact a.trans b.symm
  · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_zero] at h a b ⊢
    omega

theorem tap_ne (k : Dial s) : tap k ≠ mark s := by
  unfold tap mark
  split
  · intro h; cases h
  · rename_i a; intro h
    simp only [Option.some.injEq, Fin.ext_iff, Fin.val_zero] at h a
    omega

theorem markSign_dir (x : V s) (b : Bundle s) : markSign (key (dir x) b) = 1 := by
  rcases dir_choice x with h | h <;> rw [h] <;> cases b <;> rfl

/-! ## Carrier addresses -/

def spot (x : V s) : Keys s := key (dir x) (mark s)

theorem spot_opp (x : V s) : spot (opp x) = spot x := by unfold spot; rw [dir_opp]

theorem spot_extra (x : V s) (j) : Sum.inl j ≠ spot x := by intro h; cases h

def badges (s : Stage) := Fintype.card (Keys s × V s)
abbrev Patch (s : Stage) := Fin (badges s) × Bool

def iden (s : Stage) : Keys s × V s ≃ Fin (badges s) := Fintype.equivFin _

instance : NeZero (badges s) :=
  ⟨Fintype.card_ne_zero⟩

def hue (b : Fin (badges s)) := ((iden s).symm b).1

/-- The address of the edge with key `i` starting at `x`. At a
paired key we use the same badge as at the antipode, and each uses
one arm of the pair; elsewhere we just use the first arm. -/
def emit (x : V s) (i : Keys s) : Patch s :=
  if i = spot x ∧ opp x < x then (iden s (i,opp x), true)
  else (iden s (i,x), false)

theorem emit_hue (x : V s) (i) : hue (emit x i).1 = i := by
  unfold emit hue; split <;> simp

theorem emit_arm (x : V s) {i} (h : i ≠ spot x) : (emit x i).2 = false := by
  rw [emit, ite_eq_right (by exact fun p => h p.1)]

def decode (p : Patch s) : V s :=
  let x := ((iden s).symm p.1).2
  if p.2 then opp x else x

theorem decode_emit (x : V s) (i) : decode (emit x i) = x := by
  unfold emit; split <;> simp [decode, opp_opp]

theorem emit_eq {x y : V s} {i j} (h : emit x i = emit y j) :
    x = y ∧ i = j := by
  constructor
  · rw [← decode_emit x i, h, decode_emit]
  · rw [← emit_hue x i, h, emit_hue]

/-! ## The deck -/

def source (v : V s) (i : Keys s) :=
  if shade v = tail (color i) then v else (hop s (color i)).symm v

abbrev deck (s : Stage) : Deck s where
  v := size s
  k := badges s
  vertex := inferInstance
  keys := inferInstance
  hue := hue
  lamps := shade
  lamp v i := emit (source v i) i
  hue_lamp _ _ := emit_hue ..
  principal _ _ := emit_arm _ (spot_extra _ _)

theorem flip_spot (x : V s) :
    (deck s).flip (emit x (spot x)) = emit (opp x) (spot (opp x)) := by
  unfold emit
  rw [opp_opp, spot_opp]
  rcases lt_or_gt_of_ne (opp_ne x) with h | h
  · rw [ite_eq_left ⟨rfl,h⟩, ite_eq_right (fun a => h.not_gt a.2)]; rfl
  · rw [ite_eq_right (fun a => h.not_gt a.2), ite_eq_left ⟨rfl,h⟩]; rfl

theorem flip_miss {x : V s} {i} (hi : i ≠ spot x) (y : V s) (j) :
    emit y j ≠ (deck s).flip (emit x i) := by
  have t : emit x i = (iden s (i,x), false) := ite_eq_right (fun h => hi h.1)
  rw [t]
  change emit y j ≠ (iden s (i,x), true)
  unfold emit
  split
  · rename_i h
    intro e
    have e' : (j,opp y) = (i,x) := (iden s).injective (congrArg Prod.fst e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
    exact hi ((spot_opp y).trans h.1.symm).symm
  · simp

def Start (x : V s) (i : Keys s) := shade x = tail (color i)
def dst (x : V s) (i : Keys s) := hop s (color i) x

theorem shade_dst (x : V s) (i) : shade (dst x i) = !shade x := shade_hop ..

theorem dst_ne (x : V s) (i) : dst x i ≠ x := by
  intro h
  have := shade_dst x i
  rw [h] at this
  simp at this

theorem start_key (x : V s) (b) : Start x (key (dir x) b) := by
  rw [Start, color_key, tail_dir]

theorem source_start (v : V s) (i) : Start (source v i) i := by
  unfold Start source
  split
  · assumption
  · have t := shade_hop ((hop s (color i)).symm v) (color i)
    rw [Equiv.apply_symm_apply] at t
    grind

theorem source_eq {x : V s} {i} (h : Start x i) : source x i = x := ite_eq_left h

theorem lamp_eq {x : V s} {i} (h : Start x i) : (deck s).lamp x i = emit x i :=
  congrArg (emit · i) (source_eq h)

theorem source_iff {x : V s} {i} (h : Start x i) (v) :
    source v i = x ↔ v = x ∨ v = dst x i := by
  constructor
  · unfold source
    split
    · exact Or.inl
    · exact fun e => Or.inr ((hop s _).symm_apply_eq.mp e)
  · rintro (rfl|rfl)
    · exact source_eq h
    · rw [source, ite_eq_right]
      · exact Equiv.symm_apply_apply _ _
      · unfold Start at h
        rw [shade_dst, h]
        simp

theorem vacancy {x : V s} {i} (hi : i ≠ spot x) (v) :
    (deck s).pulse v ((deck s).flip (emit x i)) = 0 := ite_eq_right (flip_miss hi _ _)

def sign (v : V s) (i : Keys s) : ℤ := ((deck s).sign v i).val

theorem sign_abs (v : V s) (i) : (sign v i).natAbs = 1 := Int.units_natAbs _

theorem sign_dst (x : V s) (i) : sign (dst x i) i = - sign x i := by
  change (flipSign (shade _) * markSign i).val = - (flipSign (shade _) * markSign i).val
  rw [shade_dst]
  cases shade x <;> simp [flipSign]

theorem lamp_emit {x : V s} {i} (h : Start x i) (v) :
    emit (source v i) i = emit x i ↔ v = x ∨ v = dst x i := by
  rw [← source_iff h]
  exact ⟨fun e => (emit_eq e).1, congrArg (emit · i)⟩

theorem pulse_emit {x : V s} {i} (h : Start x i) (v) :
    (deck s).pulse v (emit x i) =
      (if v = x then sign x i else 0) - if v = dst x i then sign x i else 0 := by
  simp only [Deck.pulse, emit_hue, lamp_emit h]
  by_cases e : v = x
  · subst v
    rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right (dst_ne x i).symm, sub_zero]
    rfl
  by_cases f : v = dst x i
  · subst v
    rw [ite_eq_left (Or.inr rfl), ite_eq_right e, ite_eq_left rfl, zero_sub]
    exact sign_dst ..
  · rw [ite_eq_right (not_or.mpr ⟨e,f⟩), ite_eq_right e, ite_eq_right f, sub_zero]

/-! ## Internal words -/

theorem flow_emit {x : V s} {i} (h : Start x i) (z) :
    (deck s).flow z (emit x i) = sign x i * (z x - z (dst x i)) := by
  simp only [Deck.flow, pulse_emit h, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem active {p} {z} (h : (deck s).flow z p ≠ 0) :
    ∃ x i, Start x i ∧ emit x i = p := by
  contrapose! h
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Deck.pulse]
  exact mul_eq_zero_of_right _ (ite_eq_right (h _ _ (source_start v _)))

theorem cancel (i) : ∑ x, (deck s).pulse x i = 0 := by
  have h : (deck s).flow (fun _ => 1) i = 0 := by
    by_contra hf
    obtain ⟨x,j,h,rfl⟩ := active hf
    rw [flow_emit h, sub_self, mul_zero] at hf
    contradiction
  simpa only [Deck.flow, one_mul] using h

theorem cost_bound (z : V s → ℤ) : mult s * perimeter z ≤ (deck s).cost z := by
  have he : Function.Injective (fun p : V s × Keys s => emit p.1 p.2) :=
    fun _ _ h => Prod.ext (emit_eq h).1 (emit_eq h).2
  refine (Nat.mul_le_mul_left _ (perimeter_le z)).trans
    (le_trans ?_ (subsum he (fun i => ((deck s).flow z i).natAbs)))
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, ← (keyEquiv s).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show mult s * loadEdge z x j = ∑ _ : Bundle s, loadEdge z x j by
    rw [Finset.sum_const, Finset.card_univ, bundle_size, smul_eq_mul]]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold loadEdge
  split
  · rename_i h
    have hs : Start x (key j b) := by rwa [Start, color_key]
    change _ ≤ ((deck s).flow z (emit x (key j b))).natAbs
    rw [flow_emit hs, Int.natAbs_mul, sign_abs, one_mul, dst, color_key]
  · exact Nat.zero_le _

theorem singleton_cost (d : Deck s) {z : d.V → ℤ} (h : Brace.bulk z = 1) :
    s.H ≤ d.cost z := by
  unfold Brace.bulk at h
  obtain ⟨x,hx⟩ : ∃ x, (z x).natAbs ≠ 0 := by
    by_contra! h0
    simp [h0] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h
  have hx' : (z x).natAbs = 1 := by omega
  have hz : ∑ y ∈ Finset.univ.erase x, (z y).natAbs = 0 := by omega
  refine le_trans ?_ (subsum (d.injective x) (fun i => (d.flow z i).natAbs))
  rw [show s.H = ∑ _ : Keys s, (1 : ℕ) by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, card_quire, Ha_size]]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Deck.flow, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp only [Deck.pulse, d.hue_lamp, ↓reduceIte, Int.natAbs_mul, hx', Int.units_natAbs,
      mul_one, le_refl]
  · intro y hy hn
    have := Finset.single_le_sum (f := fun y => (z y).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hn,hy⟩)
    rw [hz] at this
    rw [Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero this), zero_mul]

/-! ## Tour cuts -/

abbrev Index (s : Stage) := Fin (tree s)

def orient (x : V s) : ℤ := (flipSign (shade x)).val

theorem orient_cases (x : V s) : orient x = 1 ∨ orient x = -1 := by
  unfold orient
  cases shade x
  · exact .inl rfl
  · exact .inr rfl

theorem orient_self (x : V s) : orient x * orient x = 1 := by
  rcases orient_cases x with h|h <;> rw [h] <;> rfl

def cut (p : Index s) (x : V s) : ℤ :=
  if x ≤ p.castSucc then orient p.castSucc else 0

theorem small (p : Index s) (x) : (cut p x).natAbs ≤ 1 := by
  unfold cut orient; split
  · exact (Int.units_natAbs _).le
  · decide

theorem entry (p : Index s) (i) : ((deck s).flow (cut p) i).natAbs ≤ 1 := by
  by_cases h : (deck s).flow (cut p) i = 0
  · rw [h]; decide
  obtain ⟨x,j,hj,rfl⟩ := active h
  rw [flow_emit hj, Int.natAbs_mul, sign_abs, one_mul]
  unfold cut
  have := orient_cases p.castSucc
  split_ifs <;> omega

theorem prefix_zero {A : Type} [AddCommGroup A] (u : V s → A) (p : Index s)
    (h : ∑ x, cut p x • u x = 0) :
    ∑ x, (if x ≤ p.castSucc then u x else 0) = 0 := by
  calc
    _ = orient p.castSucc • ∑ x, cut p x • u x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_smul, cut]
      split <;> simp [orient_self]
    _ = 0 := by rw [h, smul_zero]

theorem detect {A : Type} [AddCommGroup A] (u : V s → A) (h : ∑ x, u x = 0)
    (hc : ∀ p, ∑ x, cut p x • u x = 0) (x) : u x = 0 := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have s0 : ∑ y, (if y ≤ x then u y else 0) = 0 := by
      cases x using Fin.lastCases with
      | last => simpa [Fin.le_last] using h
      | cast p => exact prefix_zero u p (hc p)
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _), ite_eq_left le_rfl] at s0
    · exact s0
    · intro y _ hne
      split
      · exact ih _ (lt_of_le_of_ne (by assumption) hne)
      · rfl

/-- Cut gradients on the tour. -/
def diff (p : Index s) (x : V s) := cut p x - cut p (finRotate _ x)

theorem diff_edge (p q : Index s) :
    diff p q.castSucc = if p = q then orient p.castSucc else 0 := by
  rw [diff, step_cast, cut, cut]
  simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  split_ifs <;> omega

theorem diff_last (p : Index s) :
    diff p (Fin.last _) = -orient p.castSucc := by
  rw [diff, finRotate_last, cut, cut, ite_eq_right (not_le.mpr p.castSucc_lt_last),
    ite_eq_left (Fin.zero_le _), zero_sub]

theorem tour_flow (p : Index s) (x : V s) (b) :
    (deck s).flow (cut p) (emit x (key (dir x) b)) = orient x * diff p x := by
  rw [flow_emit (start_key x b), dst, color_key, hop_dir, sign, Deck.sign,
    markSign_dir, mul_one]
  rfl

/-! ## The brace -/

def tune (p : Index s) (k : Dial s) :=
  emit p.castSucc (key (dir p.castSucc) (tap k))

theorem tune_inj (p : Index s) : Function.Injective (tune p) := by
  intro k l h
  have he := congrArg place (emit_eq h).2
  rw [place_key, place_key] at he
  exact tap_inj he

theorem tuned (p : Index s) : ∃ x i, tune p 0 = (deck s).lamp x (.inl i) ∧
    ∀ k, tune p k ∈ Set.range ((deck s).lamp x) := by
  refine ⟨p.castSucc, dir p.castSucc, ?_, fun k => ⟨_, lamp_eq (start_key _ _)⟩⟩
  rw [tune, tap_zero]
  exact (lamp_eq (start_key _ none)).symm

theorem unpaired (x : V s) (k) : key (dir x) (tap k) ≠ spot x := by
  intro h
  have he := congrArg place h
  rw [spot, place_key, place_key] at he
  exact tap_ne _ he

theorem own (p q : Index s) (k) :
    (deck s).flow (cut p) (tune q k) = if p = q then 1 else 0 := by
  rw [tune, tour_flow, diff_edge]
  split
  · subst q
    exact orient_self _
  · rw [mul_zero]

abbrev brace (s : Stage) : Brace (deck s) where
  park := park s
  n := tree s
  exists_cut := inferInstance
  cut := cut
  tune := tune

/-! ### Expansion for deck costs -/

theorem surface {z : V s → ℤ} {a} (h : Center z a) :
    10 * (brace s).surface (fun x => z x - a) ≤ (deck s).cost z :=
  (Nat.mul_le_mul ten_mult h.boundary).trans (cost_bound z)

theorem trim (z : (deck s).V → ℤ) (h : (deck s).cost z ≤ horizon s) :
    ∃ a : ℤ, Brace.bulk (d := deck s) (fun x => z x - a) ≤ 10 * (deck s).cost z ^ 3 ∧
      10 * (brace s).surface (fun x => z x - a) ≤ (deck s).cost z := by
  have hp : perimeter z ≤ (deck s).cost z :=
    (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) ten_mult)).trans (cost_bound z)
  obtain ⟨a,ha⟩ := center_exists z ((hp.trans h).trans_lt (by unfold width; omega))
  refine ⟨a, ?_, surface ha⟩
  calc
    _ ≤ perimeter z ^ 2 := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ha.volume
    _ ≤ (deck s).cost z ^ 2 := Nat.pow_le_pow_left hp 2
    _ ≤ 10 * (deck s).cost z ^ 3 := by
      rcases Nat.eq_zero_or_pos ((deck s).cost z) with e|e
      · simp [e]
      · exact (Nat.pow_le_pow_right e (by decide : 2 ≤ 3)).trans
          (Nat.le_mul_of_pos_left _ (by decide))

theorem expansion (z : (deck s).V → ℤ) (h : Brace.bulk z ≤ 2 * Book.limit s.storeCap) :
    10 * (brace s).surface z ≤ (deck s).cost z ∧
    (1 ≤ Brace.bulk z → s.H ≤ (deck s).cost z) ∧
    (2 ≤ Brace.bulk z → 6 * s.H ≤ 5 * (deck s).cost z) := by
  have h0 := center_zero z (h.trans_lt (by unfold width; omega))
  constructor
  · simpa only [sub_zero] using surface h0
  by_cases hb : 2 ≤ Brace.bulk z

  · have hv : 16 * Brace.bulk z ≤ perimeter z ^ 2 := by
      simpa only [sub_zero, Brace.bulk] using h0.volume
    have hp : 6 ≤ perimeter z := by
      by_contra! hlo
      have := Nat.pow_le_pow_left (show perimeter z ≤ 5 by omega) 2
      omega
    have := (Nat.mul_le_mul_left (mult s) hp).trans (cost_bound z)
    rw [show s.H = 5 * mult s from rfl]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · exact ⟨fun _ => singleton_cost _ (by omega), fun h => (hb h).elim⟩

theorem valid (h : (brace s).Inversion) : (brace s).Valid where
  cancel := cancel
  detect := detect
  small := small
  entry := entry
  own := own
  tune_inj := tune_inj
  tuned := tuned
  first _ k := emit_arm _ (unpaired _ k)
  vacant _ k := vacancy (unpaired _ k)
  trim := trim
  expansion := expansion
  invert := h

/-! ## The restricted matrix -/

def gem (x : V s) := emit x (spot x)

theorem flip_gem (x : V s) : (deck s).flip (gem x) = gem (opp x) := flip_spot _

theorem gram_support (p q : Index s) (m : (deck s).Patch → K) (i)
    (h : ((deck s).flow (cut p) i : K) *
      (m i * ((deck s).flow (cut q) ((deck s).flip i) : K)) ≠ 0) :
    ∃ x, gem x = i := by
  have h₁ : (deck s).flow (cut p) i ≠ 0 := by intro e; simp [e] at h
  have h₂ : (deck s).flow (cut q) ((deck s).flip i) ≠ 0 := by intro e; simp [e] at h
  obtain ⟨x,j,_,rfl⟩ := active h₁
  obtain ⟨y,k,_,e⟩ := active h₂
  have : j = spot x := by
    by_contra hn
    exact flip_miss hn y k e
  exact ⟨x, (congrArg (emit x) this).symm⟩

theorem gem_flow (p : Index s) (x : V s) :
    (deck s).flow (cut p) (gem x) = orient x * diff p x :=
  tour_flow ..

theorem gram_tour (p q : Index s) (m : (deck s).Patch → K) :
    (brace s).gram m p q = ∑ x, (diff p x : K) * m (gem x) * (diff q (opp x) : K) := by
  have he : Function.Injective (gem (s := s)) := fun _ _ h => (emit_eq h).1

  unfold Brace.gram
  symm
  apply Fintype.sum_of_injective gem he
  · intro i hi
    by_contra h
    exact hi (gram_support p q m i h)
  · intro x
    have e : orient (opp x) = orient x := by unfold orient; rw [shade_opp]
    rw [flip_gem, gem_flow, gem_flow, e]
    rcases orient_cases x with h|h <;> rw [h] <;> push_cast <;> ring

/-! ## Inverting the cycle pairing

The gradients (`diff`) span the space of tour edge values with
sum zero. The operator is a weighted antipode permutation. Solve
it by allowing an additive constant in the RHS, which doesn't
affect tests against gradients. The constant gets fixed by the
sum-zero condition. Thus a rank-one correction to the inverse of
the weighted permutation.

Here is our formula in gradient coordinates.
-/

variable (w : V s → K)

def total := ∑ x, (w x)⁻¹
def ratio (y : V s) := (w y)⁻¹ * (total w)⁻¹
def eqK (x y : V s) : K := if x = y then 1 else 0
def coeff (x y : V s) := (w x)⁻¹ * (eqK x (opp y) - ratio w y)

def spin (p : Index s) : K := (orient p.castSucc : K)
def delta (p : Index s) (x : V s) : K := (diff p x : K)

def inverse (p q : Index s) :=
  spin p * spin q * coeff w p.castSucc q.castSucc

structure Suitable (b : ℝ) : Prop where
  symm (x) : w (opp x) = w x
  pos (x y) : 0 < w x * w y
  low (x) : Low b (w x)

theorem opp_eq (x y : V s) : x = opp y ↔ y = opp x :=
  ⟨by rintro rfl; rw [opp_opp], by rintro rfl; rw [opp_opp]⟩

theorem spin_self (p : Index s) : spin p * spin p = 1 := by
  rw [spin, ← Int.cast_mul, orient_self, Int.cast_one]

theorem delta_edge (p q : Index s) : delta p q.castSucc = if p = q then spin p else 0 := by
  rw [delta, diff_edge]; split
  · rfl
  · rw [Int.cast_zero]

theorem delta_last (p : Index s) : delta p (Fin.last _) = -spin p := by
  rw [delta, diff_last, Int.cast_neg]; rfl

theorem sum_delta (p : Index s) : ∑ x, delta p x = 0 := by
  rw [Fin.sum_univ_castSucc, delta_last]
  simp [delta_edge]

namespace Suitable
variable {w} {b : ℝ} (h : Suitable w b)
include h

theorem substantial (y) : 1 ≤ w y * total w := by
  rw [total, Finset.mul_sum, ← mul_inv_cancel₀ (h.low y).ne_zero]
  refine Finset.single_le_sum (f := fun x => w y * (w x)⁻¹)
    (fun x _ => ?_) (Finset.mem_univ y)
  rcases mul_pos_iff.mp (h.pos y x) with ⟨a,c⟩ | ⟨a,c⟩
  · positivity
  · exact (mul_pos_of_neg_of_neg a (inv_neg''.mpr c)).le

theorem total_ne : total w ≠ 0 :=
  right_ne_zero_of_mul (zero_lt_one.trans_le (h.substantial 0)).ne'

theorem price (p q) : Price (-b) (inverse w p q) := by
  have hr (y) : Price 0 (ratio w y) := by
    rw [ratio, ← mul_inv]
    exact Price.one.of_le (inv_nonneg.mpr (zero_le_one.trans (h.substantial y)))
      (inv_le_one_of_one_le₀ (h.substantial y))
  have hc (x y) : Price (-b) (coeff w x y) := by
    have he : Price 0 (eqK x (opp y)) := by
      unfold eqK; split
      · exact .one
      · exact .zero
    simpa only [add_zero, coeff] using (h.low x).inv.mul (he.sub (hr y))
  have hp (p : Index s) : Price 0 (spin p) := .intCast _
  simpa only [zero_add, inverse] using
    ((hp p).mul (hp q)).mul (hc p.castSucc q.castSucc)

theorem coeff_symm (x y) : coeff w x y = coeff w y x := by
  unfold coeff eqK ratio
  by_cases e : x = opp y
  · rw [ite_eq_left e, ite_eq_left ((opp_eq ..).mp e), e, h.symm]
  · rw [ite_eq_right e, ite_eq_right (e ∘ (opp_eq ..).mpr)]
    ring

theorem inverse_symm (p q) : inverse w p q = inverse w q p := by
  unfold inverse; rw [h.coeff_symm, mul_comm (spin p)]

theorem sum_coeff (y) : ∑ x, coeff w x y = 0 := by
  simp only [coeff, eqK, mul_sub, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    h.symm, ← Finset.sum_mul]
  change (w y)⁻¹ - total w * ratio w y = 0
  rw [ratio, mul_left_comm, mul_inv_cancel₀ h.total_ne, mul_one, sub_self]

omit h in
theorem inverse_row (p q : Index s) :
    spin p * inverse w p q = coeff w p.castSucc q.castSucc * spin q := by
  rw [inverse, ← mul_assoc, ← mul_assoc, spin_self, one_mul, mul_comm]

theorem gradient (x) (q) : ∑ j, delta j x * inverse w j q = coeff w x q.castSucc * spin q := by
  cases x using Fin.lastCases with
  | cast i =>
    simp only [delta_edge, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact inverse_row i q
  | last =>
    have hs := h.sum_coeff q.castSucc
    rw [Fin.sum_univ_castSucc] at hs
    simp only [delta_last, neg_mul, inverse_row]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← neg_mul, neg_eq_of_add_eq_zero_right hs]

theorem weighted (x y) : w x * coeff w (opp x) y = eqK x y - ratio w y := by
  rw [coeff, h.symm, ← mul_assoc, mul_inv_cancel₀ (h.low x).ne_zero, one_mul]
  have hi : Function.Injective (opp (s := s)) := Function.LeftInverse.injective opp_opp
  simp only [eqK, hi.eq_iff]

theorem solve (p q : Index s) :
    (∑ j, (∑ x, delta p x * w x * delta j (opp x)) * inverse w j q) =
      if p = q then 1 else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have row (x) : (∑ j, delta p x * w x * delta j (opp x) * inverse w j q) =
      (delta p x * eqK x q.castSucc - delta p x * ratio w q.castSucc) * spin q := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h.gradient, ← mul_assoc (w x), h.weighted]
    ring

  simp_rw [row]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_delta, zero_mul, sub_zero]
  simp only [eqK, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, delta_edge]
  split
  · subst q; exact spin_self p
  · rw [zero_mul]

end Suitable

theorem inversion : (brace s).Inversion := by
  intro I m b hm hs hp hl
  let w a x := m a (gem x)
  have h (a) : Suitable (w a) b :=
    ⟨fun x => by simp only [w, ← flip_gem, hs], fun _ _ => hp .., fun _ => hl _ _⟩
  refine ⟨fun a => inverse (w a), ?_, fun a => (h a).inverse_symm, fun a => (h a).price, ?_⟩
  · have hi (x) : Lifts (fun a => (w a x)⁻¹) :=
      (hm.apply (gem x)).inv (fun a _ => ((h a).low x).ne_zero)
    have ht : Lifts (fun a => total (w a)) := .sum fun x _ => hi x
    have hr (y) : Lifts (fun a => ratio (w a) y) :=
      (hi y).mul (ht.inv fun a _ => (h a).total_ne)
    have hc (x y) : Lifts (fun a => coeff (w a) x y) :=
      (hi x).mul (.sub (.const _) (hr y))
    exact .pi fun _ => .pi fun _ => .mul (.const _) (hc _ _)
  · intro a p q
    simp_rw [gram_tour]
    exact (h a).solve p q

end Code.Tile
end

section

open Code.Tile
variable [Request] [Design] [Forecast]

theorem blockTheory : BlockTheory where
  brace s := ⟨deck s, Code.Tile.brace s, valid inversion⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.blockTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
