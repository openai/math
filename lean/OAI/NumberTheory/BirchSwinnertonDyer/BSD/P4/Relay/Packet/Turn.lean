module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitCube

/-!
# Picard iteration in the whole cube

Instead of a separate layer perturbation argument, we apply the same
prefix contraction to the entire differential. With a fixed prefix
this yields a chain map `turn`. In degree the prefix length, off
the initial face, this map can be iterated to zero at finite horizon.
Also a version for the far (post-horizon) kernel, with prefix a bit
longer than the degree, where iterates become arbitrarily small in
the span filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
open CategoryTheory Preadditive Limits
open SharedCat SplitCube

variable {C : Type*} [Category* C] [Preadditive C] (R : Packet C)
variable {I J K : Relay.Face} {T : C} {i j n : ℕ}

/-- Split cube on leaf operations. -/
@[instance_reducible] def split : SplitCube R.X where
  u := R.unit
  ins := R.leaf
  rm := R.rm
  u_sq := R.unit_idem
  u_ins := R.unit_leaf
  ins_u := R.leaf_unit
  u_rm := R.unit_rm
  rm_u := R.rm_unit
  retract := R.retract
  square := R.leaf_leaf
  mixed := R.leaf_rm

abbrev diff : Vec R.X T →+ Vec R.X T := D R.ins
abbrev act : Vec R.X T →+ Vec R.X T := diag R.unit

variable (x : Vec R.X T)

lemma diff_sq : R.diff (R.diff x) = 0 := by
  have e : @R.toOps.ins = @edges _ _ R.cube := by
    funext i I J e
    exact (R.cube_map e).symm
  rw [diff, e]
  erw [D_edges R.cube, D_edges R.cube]
  exact funext (Cell.δ_δ _ _ _)

lemma act_diff : R.act (R.diff x) = R.diff x := by
  funext J
  rw [diag_apply, D_apply, sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [up_eq _ _ (.of_mem hi), zsmul_comp, Category.assoc, R.ins_unit]

lemma diff_act : R.diff (R.act x) = R.diff x := by
  funext J
  rw [D_apply, D_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [up_eq _ _ (.of_mem hi), up_eq _ _ (.of_mem hi), diag_apply, Category.assoc, R.unit_ins]

lemma diff_add : R.diff x = D R.split.ins x + D R.swap x :=
  D_add _ _ _ _ (fun e => R.ins_eq e)

lemma act_idem : R.act (R.act x) = R.act x := by
  funext I
  rw [diag_apply, diag_apply, Category.assoc, R.unit_idem]

lemma act_g (k : ℕ) : R.act (R.split.g k x) = R.split.g k x := by
  funext I
  rw [diag_apply, g_apply_at, sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact zero_comp
  · rw [Category.assoc, coeff, zsmul_comp, Category.assoc]
    rw [show R.unit I = R.split.u I from rfl]
    rw [R.split.rm_u]

/-- Apply the contraction step (`act - gD - Dg`). -/
def turn (k : ℕ) : Vec R.X T →+ Vec R.X T :=
  R.act - (R.split.g k).comp R.diff - R.diff.comp (R.split.g k)

lemma turn_eq (k : ℕ) :
    R.turn k x = R.act x - R.split.g k (R.diff x) - R.diff (R.split.g k x) := rfl

lemma diff_turn (k : ℕ) : R.diff (R.turn k x) = R.turn k (R.diff x) := by
  rw [turn_eq, turn_eq, map_sub, map_sub, diff_act, diff_sq, diff_sq,
    act_diff, map_zero, sub_zero, sub_zero]

lemma act_turn (k : ℕ) : R.act (R.turn k x) = R.turn k x := by
  rw [turn_eq, map_sub, map_sub, act_idem, act_g, act_diff]

lemma turn_formula (k : ℕ) :
    R.turn k x = diag (R.split.zip k) x - R.split.g k (D R.swap x) -
      D R.swap (R.split.g k x) := by
  have e := R.split.g_D x k
  have e' : R.act x = R.split.g k (D R.split.ins x) + D R.split.ins (R.split.g k x)
      + diag (R.split.zip k) x := by rw [e, sub_add_cancel]; rfl
  rw [turn_eq, diff_add, diff_add, map_add, e']
  abel

/-- Iterate the turn. -/
def spin (k : ℕ) : ℕ → Vec R.X T →+ Vec R.X T
  | 0 => AddMonoidHom.id _
  | n+1 => (R.turn k).comp (spin k n)

lemma spin_zero (k : ℕ) : R.spin k 0 x = x := by rw [spin]; rfl

lemma spin_succ (k n : ℕ) : R.spin k (n+1) x = R.turn k (R.spin k n x) := by rw [spin]; rfl

lemma diff_spin (k n : ℕ) : R.diff (R.spin k n x) = R.spin k n (R.diff x) := by
  induction n with
  | zero => rw [spin_zero, spin_zero]
  | succ n ih => rw [spin_succ, spin_succ, diff_turn, ih]

lemma act_spin (hx : R.act x = x) (k n : ℕ) : R.act (R.spin k n x) = R.spin k n x := by
  cases n with
  | zero => rw [spin_zero, hx]
  | succ n => rw [spin_succ, act_turn]

/-- Homotopy from a spin. -/
def traceG (k n : ℕ) : Vec R.X T →+ Vec R.X T :=
  ∑ i ∈ Finset.range n, (R.split.g k).comp (R.spin k i)

lemma trace_apply (k n : ℕ) :
    R.traceG k n x = ∑ i ∈ Finset.range n, R.split.g k (R.spin k i x) := by
  simp [traceG]

lemma trace_act (k n : ℕ) : R.act (R.traceG k n x) = R.traceG k n x := by
  simp only [trace_apply, map_sum, act_g]

lemma trace_diff (hx : R.act x = x) (k n : ℕ) :
    R.traceG k n (R.diff x) + R.diff (R.traceG k n x) =
      x - R.spin k n x := by
  rw [trace_apply, trace_apply, map_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (R.spin k i x - R.spin k (i+1) x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [spin_succ, turn_eq, act_spin R x hx, diff_spin]
      abel
    _ = _ := by rw [Finset.sum_range_sub' (fun i => R.spin k i x), spin_zero]

lemma trace_zero {k : ℕ} (n : ℕ) (h : Finset.range k ⊆ I) : R.traceG k n x I = 0 := by
  rw [trace_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => R.split.g_zero _ h

variable {R} {G : Gauge} {l : ℕ}

/-! ### Filtration control -/

namespace Deep

variable {a : T ⟶ R.X I}

lemma zip (h : R.Deep G l a) (w : R.Window G.s.lo G.s.hi)
    (hn : n ≤ G.k) (hcard : I.card ≤ G.m) :
    R.Deep G l (a ≫ R.split.zip n I) := by
  induction n with
  | zero =>
    rw [zip_zero, show R.split.u I = R.unit I from rfl, h.unit]
    exact h
  | succ n ih =>
    have hd := ih (by omega)
    rw [zip_succ, ← Category.assoc, button]
    split
    · rw [comp_sub, show R.split.u I = R.unit I from rfl, hd.unit, ← Category.assoc]
      exact hd.sub ((hd.rm w _ hn hcard).leaf _)
    · rw [comp_zero]
      exact Inside.zero

lemma coeff {b : T ⟶ R.X J} (h : R.Deep G l b) (w : R.Window G.s.lo G.s.hi)
    (e : Adds i I J) (hi : i < G.k) (hcard : J.card ≤ G.m) :
    R.Deep G l (b ≫ R.split.coeff e) := by
  rw [SplitCube.coeff, comp_zsmul, ← Category.assoc]
  exact ((h.zip w hi.le hcard).rm w e hi hcard).smul _

end Deep

variable {x}

lemma deep_g (w : R.Window G.s.lo G.s.hi) (hc : I.card+1 ≤ G.m)
    (h : ∀ J, J.card = I.card+1 → R.Deep G l (x J)) :
    R.Deep G l (R.split.g G.k x I) := by
  rw [g_apply_at]
  refine Inside.sum fun i hi => ?_
  split
  · exact Inside.zero
  · rename_i hi'
    have e := Adds.of_notMem hi'
    exact (h _ e.card_eq).coeff w e (Finset.mem_range.mp hi) (by rwa [e.card_eq])

lemma deep_swap (h : ∀ I, I.card+1 = J.card → R.Deep G l (x I)) :
    R.Deep G (l+1) (D R.swap x J) := by
  rw [D_apply]
  refine Inside.sum fun i hi => ?_
  let e := Adds.of_mem hi
  rw [up_eq _ _ e]
  exact ((h _ e.card_eq.symm).swap e).smul _

lemma deep_turn (w : R.Window G.s.lo G.s.hi)
    (hc : n+1 ≤ G.m) (hk : n ≤ G.k) (hk' : G.high → n < G.k)
    (h : ∀ I, I.card = n → R.Deep G l (x I)) :
    ∀ I, I.card = n → R.Deep G (l+1) (R.turn G.k x I) := by
  rintro I rfl
  rw [turn_formula, Pi.sub_apply, Pi.sub_apply, diag_apply]
  refine Inside.sub (Inside.sub ?_ ?_) ?_
  · by_cases hs : Finset.range G.k ⊆ I
    · have le : G.k ≤ I.card := by simpa using Finset.card_le_card hs
      have eq : Finset.range G.k = I := Finset.eq_of_subset_of_card_le hs (by simpa using hk)
      rw [(h I rfl).low_zero (fun t => le.not_gt (hk' t)) eq.ge, zero_comp]
      exact Inside.zero
    · rw [R.split.zip_missing hs, comp_zero]
      exact Inside.zero
  · exact deep_g w hc (fun J hJ => deep_swap fun K hK => h K (by omega))
  · exact deep_swap fun J hJ => deep_g w (by omega) (fun K hK => h K (by omega))

lemma deep_spin (w : R.Window G.s.lo G.s.hi)
    (hc : n+1 ≤ G.m) (hk : n ≤ G.k) (hk' : G.high → n < G.k)
    (h : ∀ I, I.card = n → R.Deep G 0 (x I)) (l : ℕ) :
    ∀ I, I.card = n → R.Deep G l (R.spin G.k l x I) := by
  induction l with
  | zero => rw [spin_zero]; exact h
  | succ l ih =>
    rw [spin_succ]
    exact deep_turn w hc hk hk' ih

variable {s : Scale}

lemma deep_spin_low (w : R.Window s.lo s.hi)
    (hx : R.act x = x) (h₀ : x (initial n) = 0) (l : ℕ)
    (I : Relay.Face) (hI : I.card = n) :
    R.Deep (Gauge.low s (n+1) n) l (R.spin n l x I) := by
  refine deep_spin (G := .low s (n+1) n) w le_rfl le_rfl False.elim ?_ l I hI
  intro J hJ
  by_cases hj : J ⊆ Finset.range n
  · have eq : J = initial n := by
      simp only [initial, Int.toNat_natCast]
      exact Finset.eq_of_subset_of_card_le hj (by rw [Finset.card_range,hJ])
    rw [eq,h₀]
    exact Inside.zero
  · exact Deep.low id hj (congrFun hx J)

lemma spin_fuel_vanish (f : R.FitsRange s)
    (hx : R.act x = x) (h₀ : x (initial n) = 0) (hI : I.card = n) :
    R.spin n (Recipe.fuel s (n+1)) x I = 0 := by
  refine (deep_spin_low f.window hx h₀ _ I hI).vanish ?_ ?_ f
  · rw [hI]; exact Nat.le_succ _
  · simp [Recipe.fuel, Gauge.low]

lemma trace_low_zero (w : R.Window s.lo s.hi)
    (hx : R.act x = x) (h₀ : x (initial n) = 0) (l : ℕ)
    (hI : I.card+1 = n) (h : I ⊆ Finset.range n) :
    R.traceG n l x I = 0 := by
  rw [trace_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have a := deep_g (G := .low s (n+1) n) (I := I) w
    (by rw [hI]; exact Nat.le_succ _) (fun J hJ => deep_spin_low w hx h₀ i J (hJ.trans hI))
  exact a.low_zero id h


/-! ### Turn on a top face -/

variable (R x) {k : ℕ}

/-- One summand of the expansion of D after g. -/
lemma up_g_top (a : Up R.X) (s : Finset.range k ⊆ J)
    (e : Adds i I J) :
    up a i (R.split.g k x) J = if i < k then
      x J ≫ R.split.zip i J ≫ R.rm e ≫ a e else 0 := by
  rw [up_eq _ _ e, g_apply, Finset.sum_apply]
  split
  · rename_i hi
    rw [Finset.sum_eq_single i, R.split.step_eq x e, coeff, comp_zsmul,
      zsmul_comp, ← mul_smul, sign_self, one_smul]
    · rw [Category.assoc, Category.assoc]; rfl
    · exact fun _ hj ne => R.split.step_zero x (e.pred_mem_iff.mpr ⟨ne,s hj⟩)
    · exact fun h => (h (Finset.mem_range.mpr hi)).elim
  · rename_i hi
    rw [Finset.sum_eq_zero, zero_comp, smul_zero]
    exact fun _ hj => R.split.step_zero x (e.subset_pred s (hi ∘ Finset.mem_range.mp) hj)

lemma turn_universal {X : C} (s : Finset.range k ⊆ J) (B : R.X J ⟶ X)
    (hB : R.unit J ≫ B = B)
    (h : ∀ {i I} (e : Adds i I J), i < k → R.ins e ≫ B = 0) :
    R.turn k x J ≫ B = x J ≫ B := by
  rw [turn_eq, Pi.sub_apply, Pi.sub_apply, R.split.g_zero _ s, sub_zero, sub_comp,
    diag_apply, Category.assoc, hB, D_apply, sum_comp, Finset.sum_eq_zero, sub_zero]
  intro i hi
  let e := Adds.of_mem hi
  rw [R.up_g_top x _ s e]
  split
  · rw [Category.assoc, Category.assoc, Category.assoc, h e ‹_›]
    simp only [comp_zero]
  · rw [zero_comp]

lemma spin_universal (l : ℕ) {X : C} (s : Finset.range k ⊆ J) (B : R.X J ⟶ X)
    (hB : R.unit J ≫ B = B)
    (h : ∀ {i I} (e : Adds i I J), i < k → R.ins e ≫ B = 0) :
    R.spin k l x J ≫ B = x J ≫ B := by
  induction l with
  | zero => rw [spin_zero]
  | succ l ih => rw [spin_succ, R.turn_universal _ s B hB h, ih]

/-- Error on the top face. -/
def fault (k : ℕ) (J : Relay.Face) : R.X J ⟶ R.X J :=
  - ∑ i ∈ Finset.range k,
      if h : i ∈ J then
        R.split.zip i J ≫ R.rm (.of_mem h) ≫ R.swap (.of_mem h)
      else 0

lemma turn_top (s : Finset.range k ⊆ J) :
    R.turn k x J = x J ≫ (R.split.zip k J + R.fault k J) := by
  have shrink :
      ∑ i ∈ Finset.range k, up R.swap i (R.split.g k x) J =
      ∑ i ∈ J, up R.swap i (R.split.g k x) J := by
    refine Finset.sum_subset s fun i hi hk => ?_
    rw [R.up_g_top x _ s (.of_mem hi), _root_.ite_eq_right (hk ∘ Finset.mem_range.mpr)]
  rw [turn_formula, Pi.sub_apply, Pi.sub_apply, diag_apply, R.split.g_zero _ s, sub_zero,
    D_apply, ← shrink, fault, comp_add, comp_neg, ← sub_eq_add_neg, comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [R.up_g_top x _ s (.of_mem (s hi)), _root_.ite_eq_left (Finset.mem_range.mp hi), _root_.dite_eq_left (s hi)]

@[reassoc] lemma unit_fault (k : ℕ) (J : Relay.Face) :
    R.unit J ≫ R.fault k J = R.fault k J := by
  rw [fault, comp_neg, comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact R.split.u_zip_assoc ..
  · rw [comp_zero]

lemma Deep.fault {R : Packet C} {b : T ⟶ R.X J} (h : R.Deep G l b)
    (w : R.Window G.s.lo G.s.hi) (hcard : J.card ≤ G.m) :
    R.Deep G (l+1) (b ≫ R.fault G.k J) := by
  rw [Packet.fault, comp_neg, comp_sum]
  refine Inside.neg (Inside.sum fun i hi => ?_)
  rw [Finset.mem_range] at hi
  split
  · rw [← Category.assoc, ← Category.assoc]
    exact ((h.zip w hi.le hcard).rm w _ hi hcard).swap _
  · rw [comp_zero]; exact Inside.zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
