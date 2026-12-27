module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Spire

/-!
# Pointwise routing: data and positive reduction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

variable {D : Local W} {k : ℤ}

/-- Positive transfer package. -/
structure Roster (D : Local W) (k : ℤ) where
  pos : ∀ a, Spire D a
  T (a b) : Beam (pos a) (pos b)
  works (a b) : Works k (pair a b) (T a b)
  strong (a b n) : (T a b n).Strong
  comp (s a b c) : home a ⊆ s → home b ⊆ s → home c ⊆ s →
    Agree True k s (T b c * T a b) (T a c)

/-- Negative partner and coevaluation/evaluation, oriented. -/
structure Thread {i : Tri} (B : Spire D (.b i)) (A : Spire D (.c i)) where
  list : ℤ → RList
  lam (n) : Cargo W ⟨list n, midSlope n⟩ ⟨list (n+1), midSlope (n+1)⟩
  η (n) : Cargo W ⟨list n, midSlope n⟩ (B.port n)
  e (n) : Cargo W (A.port n) ⟨list n, midSlope n⟩
  local_lam (n) : Keeps D (VL i) (lam n)
  local_η (n) : Keeps D (VBL i) (η n)
  local_e (n) : Keeps D (VLC i) (e n)
  chain_η (n) : B.d n * η n = (η (n+1)).rev (lam n)
  chain_e (n) : e (n+1) * A.d n = (lam n).rev (e n)
  warm_lam (n) : (lam n).Warmth
  warm_η (n) : (η n).Warmth
  warm_e (n) : (e n).Warmth
  sq (n) : (lam (n+1)).rev (lam n) = 0
  bounded : RList.Bounded list

def Thread.turn {i : Tri} {B : Spire D (.b i)} {A : Spire D (.c i)}
    (t : Thread B A) : Beam A B :=
  fun n => (t.η n).rev (t.e n)

/-- Data at one placement. -/
structure Harbor (D : Local W) (k : ℤ) extends Roster D k where
  t (i : Tri) : Thread (pos (.b i)) (pos (.c i))
  B_thin (i n) : ((pos (.b i)).l n).Thin
  L_thin (i n) : ((t i).list n).Thin
  turn_works (i) : Works k (triple i) (t i).turn
  snakes (i) : Agree False k (triple i)
    (T (.b i) (.b i) * ((t i).turn * T (.b i) (.c i))) (T (.b i) (.b i))

/-! Lanes for the three terms out of pair i. The other pairs, in
ascending order, are earlier(i) and later(i). -/

def earlier (i : Tri) : Tri := if i = 0 then 1 else 0
def later (i : Tri) : Tri := if i = 2 then 1 else 2

lemma ne_earlier : ∀ i, i ≠ earlier i := by decide
lemma ne_later : ∀ i, i ≠ later i := by decide
lemma earlier_lt_later : ∀ i, earlier i < later i := by decide

inductive Lane
  | first
  | last
  | both

abbrev dest (i : Tri) : Lane → Tri
  | .first => earlier i
  | .last | .both => later i

lemma strays {i j : Tri} (h : i ≠ j) : Disjoint (triple i) (triple j) := by
  simp [triple,PosLabel.b,PosLabel.c,Ne.symm h]

section Scopes
variable (i : Tri)

lemma trB : VB i ⊆ triple i := (splitB_LC i).left
lemma trC : VC i ⊆ triple i := (splitBL_C i).right
lemma trL : VL i ⊆ triple i := (splitBL i).right.trans (splitBL_C i).left

lemma trX : Disjoint (triple i) VX :=
  split_aux.disjoint.symm.mono_left (aux_triple _)

/-- Incoming scope, omitting Bᵢ,Lᵢ. -/
def bay : Scope := (VBL i)ᶜ

lemma bay_BL : Disjoint (VBL i) (bay i) :=
  disjoint_compl_right

lemma bay_X : VX ⊆ bay i :=
  le_compl_iff_disjoint_left.mpr ((trX i).mono_left (splitBL_C i).left)

lemma bay_C : VC i ⊆ bay i :=
  le_compl_iff_disjoint_left.mpr (splitBL_C i).disjoint

lemma bay_wing {i j} (h : i ≠ j) : triple j ⊆ bay i :=
  le_compl_iff_disjoint_left.mpr ((strays h).mono_left (splitBL_C i).left)

end Scopes

namespace Harbor

variable (H : Harbor D k)

abbrev B (i : Tri) := H.pos (.b i)
abbrev A (i : Tri) := H.pos (.c i)
abbrev X := H.pos .x

abbrev P : Beam H.X H.X := H.T .x .x
abbrev outgoing (i) : Beam (H.B i) H.X := H.T _ _
abbrev incoming (i) : Beam H.X (H.A i) := H.T _ _
abbrev turn (i) : Beam (H.A i) (H.B i) := (H.t i).turn

def tail (i) : Beam H.X (H.B i) :=
  H.turn i * H.incoming i

def trip (i : Tri) : Beam H.X H.X :=
  H.outgoing i * H.tail i

def ghost (i : Tri) : Beam H.X H.X :=
  H.P - H.trip i

/-- Normalizing multiplier. -/
def N : Beam H.X H.X := H.P + H.ghost 0

abbrev direct (i j) : Beam (H.B j) (H.A i) := H.T _ _


def advance (i j) (g : Beam H.X (H.A j)) : Beam H.X (H.A i) :=
  H.direct i j * (H.turn j * g)

/-- Incoming segment via lane. -/
def viaIn (i : Tri) : Lane → Beam H.X (H.A i)
  | .first => H.advance i _ (H.incoming (earlier i))
  | .last => H.advance i _ (H.incoming (later i))
  | .both => H.advance i (earlier i) (H.advance _ _ (H.incoming (later i)))

/-- Discrepancy of the incoming segments. -/
def discrepancy (i) : Beam H.X (H.A i) :=
  H.incoming i - (H.viaIn i .first + H.viaIn i .last - H.viaIn i .both)

variable {i j : Tri} {s : Scope} {a b : PosLabel}

lemma works_T (ha : home a ⊆ s) (hb : home b ⊆ s) : Works k s (H.T a b) :=
  (H.works a b).grow (pair_sub ha hb)

lemma works_top (a b) : Works k Finset.univ (H.T a b) :=
  (H.works a b).grow (Finset.subset_univ _)

lemma works_P (hx : VX ⊆ s) : Works k s H.P :=
  H.works_T hx hx

lemma works_tail (hx : VX ⊆ s) (hi : triple i ⊆ s) : Works k s (H.tail i) :=
  ((H.turn_works i).grow hi).mul (H.works_T hx ((trC _).trans hi))

lemma works_trip (hx : VX ⊆ s) (hi : triple i ⊆ s) : Works k s (H.trip i) :=
  (H.works_T ((trB _).trans hi) hx).mul (H.works_tail hx hi)

lemma works_ghost (hx : VX ⊆ s) (hi : triple i ⊆ s) : Works k s (H.ghost i) :=
  (H.works_P hx).sub (H.works_trip hx hi)

lemma works_N : Works k Finset.univ H.N :=
  (H.works_top ..).add (H.works_ghost (Finset.subset_univ _) (Finset.subset_univ _))

lemma works_advance (hi : VC i ⊆ s) (hj : triple j ⊆ s)
    {g : Beam H.X (H.A j)} (hg : Works k s g) :
    Works k s (H.advance i j g) :=
  (H.works_T ((trB j).trans hj) hi).mul (((H.turn_works _).grow hj).mul hg)

lemma works_viaIn (b : Lane) : Works k (bay i) (H.viaIn i b) := by
  have hj := bay_wing (ne_earlier i); have hl := bay_wing (ne_later i)
  have cj := (trC _).trans hj
  have gl := H.works_T (bay_X i) ((trC _).trans hl)
  cases b
  · exact H.works_advance (bay_C i) hj (H.works_T (bay_X i) cj)
  · exact H.works_advance (bay_C i) hl gl
  · exact H.works_advance (bay_C i) hj (H.works_advance cj hl gl)

/-! Ghost products vanish. -/

variable {c : PosLabel}

private lemma compose (ha : home a ⊆ s) (hb : home b ⊆ s) (hc : home c ⊆ s) :
    Agree True k s (H.T b c * H.T a b) (H.T a c) :=
  H.comp _ _ _ _ ha hb hc

private lemma tail_finite (hx : VX ⊆ s) (hi : triple i ⊆ s) :
    Agree False k s (H.T (.b i) (.b i) * H.tail i) (H.T .x (.b i)) := by
  have hb := (trB _).trans hi
  have hc := (trC _).trans hi
  -- Route incoming through Bᵢ and use snake.
  have e := ((H.compose hx hb hc).symm.left ((H.turn_works i).grow hi)).left (H.works_T hb hb)
  refine e.weaken.trans ?_
  rw [← Beam.mul_assoc (H.turn i), ← Beam.mul_assoc]
  exact (((H.snakes i).grow hi).right (H.works_T hx hb)).trans (H.compose hx hb hb).weaken

lemma ghost_finite (hx : VX ⊆ s) (hi : triple i ⊆ s) :
    Agree False k s (H.ghost i) 0 := by
  have hb := (trB _).trans hi
  rw [ghost,Agree.sub_zero_iff]
  refine Agree.symm ?_
  refine ((H.compose hb hb hx).symm.right (H.works_tail hx hi)).weaken.trans ?_
  rw [Beam.mul_assoc]
  exact ((H.tail_finite hx hi).left (H.works_T hb hx)).trans (H.compose hx hb hx).weaken

private lemma absorb (hx : VX ⊆ s) (hi : triple i ⊆ s) :
    Agree True k s (H.P * H.trip i) (H.trip i) := by
  rw [trip, ← Beam.mul_assoc]
  exact (H.compose ((trB _).trans hi) hx hx).right (H.works_tail hx hi)

private lemma commute (hx : VX ⊆ s) (hi : triple i ⊆ s) :
    Agree True k s (H.P * H.trip i) (H.trip i * H.P) := by
  have hb := (trB _).trans hi
  have hc := (trC _).trans hi
  refine (H.absorb hx hi).trans ?_
  rw [trip, tail, Beam.mul_assoc, Beam.mul_assoc]
  exact ((H.compose hx hx hc).symm.left
    ((H.turn_works i).grow hi)).left (H.works_T hb hx)

lemma ghost_product (hx : VX ⊆ s) (hi : triple i ⊆ s) (hj : triple j ⊆ s) :
    Agree True (k-1) s (H.ghost i * H.ghost j) 0 := by
  refine (H.ghost_finite hx hj).square (H.ghost_finite hx hi)
    (H.works_ghost hx hj) (H.works_ghost hx hi)
    (H.works_P hx) (H.strong _ _) ?_
  rw [ghost, Beam.mul_sub]
  exact (H.compose hx hx hx).sub (H.absorb hx hi)

/-- Normalization via the first triple. -/
lemma normalize : Agree True (k-1) Finset.univ (H.N * H.trip 0) H.P := by
  have hx := Finset.subset_univ VX
  have hi := Finset.subset_univ (triple 0)
  have hk : k-1 ≤ k := by omega
  have h₁ : Agree True (k-1) Finset.univ (H.P * H.P) H.P :=
    (H.compose hx hx hx).down hk
  refine ((h₁.add ((H.commute hx hi).down hk)).sub
    (H.ghost_product hx hi hi)).of_sub_eq ?_
  simp only [N,ghost,Beam.add_mul,Beam.sub_mul,Beam.mul_sub]
  abel

/-! Routing through two other triples. -/

private lemma hop (hx : VX ⊆ s) (hi : VC i ⊆ s) (hj : triple j ⊆ s)
    (ha : home a ⊆ s) :
    Agree True k s (H.incoming i * H.ghost j * H.T a .x)
      (H.T a (.c i) - H.direct i j * (H.turn j * H.T a (.c j))) := by
  have hb := (trB _).trans hj
  have hc := (trC _).trans hj
  rw [ghost, Beam.mul_sub, Beam.sub_mul]
  refine Agree.sub ?_ ?_
  · exact ((H.compose hx hx hi).right (H.works_T ha hx)).trans (H.compose ha hx hi)
  · rw [trip, ← Beam.mul_assoc _ _ (H.tail j)]
    refine (((H.compose hb hx hi).right (H.works_tail hx hj)).right
      (H.works_T ha hx)).trans ?_
    rw [tail,Beam.mul_assoc,Beam.mul_assoc]
    exact ((H.compose ha hx hc).left ((H.turn_works j).grow hj)).left (H.works_T hb hi)

lemma double :
    Agree True k (bay i)
      (H.incoming i * (H.ghost (earlier i) * H.ghost (later i)))
      (H.discrepancy i) := by
  have hx := bay_X i
  have hi := bay_C i
  have hj := bay_wing (ne_earlier i)
  have hl := bay_wing (ne_later i)
  have g (j) : H.ghost j = H.P - H.trip j := rfl
  rw [← Beam.mul_assoc, g (later i), Beam.mul_sub, trip,
    ← Beam.mul_assoc _ _ (H.tail _), discrepancy, add_sub_assoc, ← sub_sub]
  have h := (H.hop hx hi hj hx).sub
    ((H.hop hx hi hj ((trB _).trans hl)).right (H.works_tail hx hl))
  rw [Beam.sub_mul, Beam.mul_assoc (H.direct _ _), Beam.mul_assoc (H.turn _)] at h
  exact h

/-- Incoming vanishing. -/
lemma discrepancy_zero : Agree True (k-1) (bay i) (H.discrepancy i) 0 := by
  have hx := bay_X i
  have hk : k-1 ≤ k := by omega
  refine (H.double.symm.down hk).trans ?_
  simpa only [Beam.mul_zero] using
    (H.ghost_product hx (bay_wing (ne_earlier i)) (bay_wing (ne_later i))).left
      ((H.works_T hx (bay_C i)).down hk)

end Harbor

/-! Transition segments. -/

section

variable {X Y Z U : Port} {f : Cargo W Z U} {h : Cargo W X Y} {s t : Scope}

lemma Keeps.mul_rev (hf : Keeps D s f) (hh : Keeps D t h) (hst : Disjoint s t)
    (g : Cargo W Y Z) :
    f * g.rev h = (f*g).rev h :=
  Cargo.actual_injective ((hf.comm hh hst).mul_rev g.actual)

lemma Keeps.rev_mul (hf : Keeps D s f) (hh : Keeps D t h) (hst : Disjoint s t)
    (g : Cargo W Y Z) :
    f.rev (g*h) = f.rev g * h :=
  Cargo.actual_injective ((hf.comm hh hst).rev_mul g.actual)

end

section
variable (i : Tri)


variable (j : Tri)

def highZone := pair (.b i) (.b j)
def midZone := VLC i ∪ VB j
def lowZone := VLC i ∪ VBL j

lemma highZone_aux : highZone i j ⊆ aux := pair_sub (aux_fresh _) (aux_fresh _)

lemma lowZone_aux : lowZone i j ⊆ aux :=
  Finset.union_subset ((splitB_LC i).right.trans (aux_triple _))
    ((splitBL_C _).left.trans (aux_triple _))

variable {i j}

lemma midZone_low : midZone i j ⊆ lowZone i j :=
  Finset.union_subset_union (by rfl) (splitBL _).left

lemma midZone_LC (h : i ≠ j) : Disjoint (midZone i j) (VLC j) :=
  Finset.disjoint_union_left.mpr
    ⟨(strays h).mono (splitB_LC _).right (splitB_LC _).right,
      (splitB_LC _).disjoint⟩

lemma lowZone_B (h : i ≠ j) : Disjoint (VB i) (lowZone i j) :=
  Finset.disjoint_union_right.mpr
    ⟨(splitB_LC _).disjoint,
      (strays h).mono (trB _) (splitBL_C _).left⟩

lemma pair_union (a c : PosLabel) : pair a c = home a ∪ home c := by
  simp [pair, home]

lemma highZone_LC (h : i ≠ j) : Disjoint (highZone i j) (VLC j) := by
  rw [highZone,pair_union]
  exact Finset.disjoint_union_left.mpr
    ⟨(strays h).mono (trB _) (splitB_LC _).right,(splitB_LC _).disjoint⟩


lemma mixedZone {l : Tri} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Disjoint (lowZone j l) (highZone i j) := by
  rw [highZone, pair_union]
  exact Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_left.mpr
        ⟨(strays hij.symm).mono (splitB_LC _).right (trB _),
          (strays hil.symm).mono (splitBL_C _).left (trB _)⟩,
      (lowZone_B hjl).symm⟩

lemma passZone (h : i ≠ j) {s : Scope}
    (this : Disjoint (triple i) s) (other : s ⊆ bay j) :
    Disjoint (highZone i j) (VLC j ∪ s) ∧ Disjoint (midZone i j) (VLC j ∪ s) := by
  have d := (bay_BL _).mono (splitBL j).left other
  constructor
  · refine Finset.disjoint_union_right.mpr ⟨highZone_LC h,?_⟩
    rw [highZone, pair_union]
    exact Finset.disjoint_union_left.mpr ⟨this.mono_left (trB _), d⟩
  · exact Finset.disjoint_union_right.mpr ⟨midZone_LC h,
      Finset.disjoint_union_left.mpr ⟨this.mono_left (splitB_LC _).right,d⟩⟩

end

namespace Harbor

variable (H : Harbor D k) (i : Tri) (j : Tri)

/-- Top leg, positive. -/
abbrev over : Beam (H.B i) (H.B j) := H.T _ _

abbrev L (i : Tri) (n : ℤ) : Port := ⟨(H.t i).list n,midSlope n⟩

def half (n) : Cargo W ((H.B j).port n) (H.L i n) :=
  (H.t i).e n * H.direct i j n

/-- Bottom leg, to be transposed. -/
def under (n) : Cargo W (H.L j n) (H.L i n) :=
  H.half i j n * (H.t j).η n

lemma works_over : Works k (highZone i j) (H.over i j) := H.works ..

lemma strong_over (n) : (H.over i j n).Strong := H.strong ..

lemma strong_under (n) : (H.under i j n).Strong :=
  ((H.strong ..).mul_left _).mul_right _

lemma keeps_half (n) : Keeps D (midZone i j) (H.half i j n) :=
  ((H.t i).local_e n |>.mono Finset.subset_union_left).mul
    (((H.works (.b j) (.c i)).support n).mono
      (pair_sub Finset.subset_union_right ((splitLC i).right.trans Finset.subset_union_left)))

lemma keeps_under (n) : Keeps D (lowZone i j) (H.under i j n) :=
  ((H.keeps_half i j n).mono midZone_low).mul
    (((H.t _).local_η n).mono Finset.subset_union_right)

lemma chain_half (h : i ≠ j) (n) (hn : n ≤ k) :
    H.half i j (n+1) * (H.B j).d n =
      ((H.t i).lam n).rev (H.half i j n) := by
  have hd := (bay_BL i).mono (splitBL _).right (pair_sub ((trB _).trans (bay_wing h)) (bay_C _))
  rw [half,half,Cargo.mul_assoc, ← (H.works (.b j) (.c i)).chain n hn, ← Cargo.mul_assoc,
    (H.t i).chain_e,
    ((H.t i).local_lam n).rev_mul ((H.works (.b j) (.c i)).support n) hd]

lemma chain_under (h : i ≠ j) (n) (hn : n ≤ k) :
    (H.under i j (n+1)).rev ((H.t j).lam n) =
      ((H.t i).lam n).rev (H.under i j n) := by
  have hd := (midZone_LC h).mono_right (splitLC _).left
  have hd' := (strays h).mono (trL _) (splitBL_C _).left
  rw [under,under, ← (H.keeps_half i j _).mul_rev ((H.t _).local_lam _) hd,
    ← (H.t _).chain_η, ← Cargo.mul_assoc, H.chain_half i j h n hn]

  exact (((H.t i).local_lam _).rev_mul ((H.t _).local_η _) hd' _).symm

/-! The bottom leg sends incoming to incoming. -/

lemma turn_mul (g : Beam H.X (H.A j)) (n)
    (hg : Keeps D (bay j) (g n)) :
    (H.turn j * g) n = ((H.t j).η n).rev ((H.t j).e n * g n) :=
  (((H.t j).local_η n).rev_mul hg (bay_BL j) _).symm

lemma tail_rev (n) : H.tail i n =
    ((H.t i).η n).rev ((H.t i).e n * H.incoming i n) :=
  H.turn_mul _ _ n ((H.works_T (bay_X i) (bay_C i)).support _)

lemma pass (h : i ≠ j) (g : Beam H.X (H.A j)) (n m) {s : Scope}
    (this : Disjoint (triple i) s) (other : s ⊆ bay j)
    (hg : Keeps D s (g n)) :
    let a := (H.t j).e n * g n
    a.actual.Comm (H.over i j m).actual ∧
      (H.under i j n).rev a = (H.t i).e n * H.advance i j g n := by
  have ha : Keeps D (VLC j ∪ s) ((H.t j).e n * g n) :=
    (((H.t j).local_e n).mono Finset.subset_union_left).mul
      (hg.mono Finset.subset_union_right)
  obtain ⟨p,q⟩ := passZone h this other
  refine ⟨ha.comm ((H.works_over i j).support m) p.symm, ?_⟩
  rw [under, ← (H.keeps_half i j n).mul_rev ha q,
    ← H.turn_mul j g n (hg.mono other), half, Cargo.mul_assoc]
  rfl


/-- Upper and lower segments by lane, oriented. -/
def upper : (c : Lane) → Beam (H.B i) (H.B (dest i c))
  | .first => H.over i _
  | .last => H.over i _
  | .both => H.over (earlier i) (later i) * H.over i (earlier i)

def base : (c : Lane) → (n : ℤ) → Cargo W (H.L (dest i c) n) (H.L i n)
  | .first => H.under i _
  | .last => H.under i _
  | .both => fun n => (H.under i (earlier i) n).rev (H.under (earlier i) (later i) n)

lemma upper_strong (c : Lane) (n) : (H.upper i c n).Strong := by
  cases c
  · exact H.strong_over ..
  · exact H.strong_over ..
  · exact (H.strong_over ..).mul_right _

lemma base_strong (c : Lane) (n) : (H.base i c n).Strong := by
  cases c
  · exact H.strong_under ..
  · exact H.strong_under ..
  · rw [base,Cargo.Strong,Cargo.rev_raw]
    exact (gap_rev (H.strong_under ..) (Cargo.gap_decay _) (by decide) le_rfl le_rfl).relax
      (by norm_num)

lemma outgoing_upper (c : Lane) :
    Agree True k Finset.univ
      (H.outgoing (dest i c) * H.upper i c) (H.outgoing i) := by
  have e (j l) :
      Agree True k Finset.univ (H.outgoing l * H.over j l) (H.outgoing j) :=
    H.compose (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _)
  cases c
  · exact e ..
  · exact e ..
  · rw [upper, ← Beam.mul_assoc]
    exact ((e (earlier i) _).right (H.works_top ..)).trans (e ..)

end Harbor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
