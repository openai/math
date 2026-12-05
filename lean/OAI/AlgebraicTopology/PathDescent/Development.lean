module

public import OAI.AlgebraicTopology.PathDescent.Transport
public import Mathlib.Tactic.Group

namespace OAI

@[expose] public section

/-!
# Develop a curve by means of a locally defined transport

Here we prove existence and independence of this choice, including composition for intervals.
The square argument for homotopy invariance is separate.
-/
set_option autoImplicit false

namespace AlgebraicTopology.PathDescent
open Set unitInterval

variable {X Y ι G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

/-- Gluing data for a transport defined on an open cover. -/
structure LocalTransports (X ι G : Type*) [TopologicalSpace X] [Group G] where
  chart : ι → Set X
  opens : ∀ i, IsOpen (chart i)
  cover : ∀ x : X, ∃ i, x ∈ chart i
  read : (i : ι) → Transport (chart i) G
  agree : ∀ i j (γ : Curve (chart i)) (δ : Curve (chart j)), (∀ t : I, (γ t : X) = δ t) →
    (read i).read γ = (read j).read δ

namespace LocalTransports

noncomputable section

variable (D : LocalTransports X ι G) {γ : Curve X}

def InChart (i : ι) (γ : Curve X) : Prop := ∀ t, γ t ∈ D.chart i

/-- Project a patch path into X. -/
abbrev incl (i : ι) : C(D.chart i, X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma inChart_of_eq {i : ι} (c : Curve (D.chart i)) (hc : γ = (D.incl i).comp c) : D.InChart i γ :=
  hc ▸ fun u => (c u).property

def locallyRead (i : ι) (γ : Curve X) : G := by
  classical
  exact if h : D.InChart i γ then
    (D.read i).read ⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩
  else 1 -- values never used

-- no equalities on indices here -- all local readings respect matches across any overlap
lemma locallyRead_eq (i j : ι) (hi : D.InChart i γ) (c : Curve (D.chart j))
    (hc : γ = (D.incl j).comp c) : D.locallyRead i γ = (D.read j).read c := by
  unfold locallyRead; rw [dite_eq_left hi]; apply D.agree
  intro t
  exact DFunLike.congr_fun hc t

lemma locallyRead_consistent (i j : ι) (hi : D.InChart i γ) (hj : D.InChart j γ) :
    D.locallyRead i γ = D.locallyRead j γ := by
  unfold locallyRead; rw [dite_eq_left hi, dite_eq_left hj]; exact D.agree _ _ _ _ fun _ => rfl

lemma locallyRead_const (i : ι) (x : X) : D.locallyRead i (.const I x) = 1 := by
  unfold locallyRead; split_ifs with h
  · exact (D.read i).const (⟨x, h 0⟩ : D.chart i)
  · rfl

lemma inChart_part (i : ι) {a b : I} (h : a ≤ b) :
    D.InChart i (part γ a b) ↔ Icc a b ⊆ γ ⁻¹' D.chart i := by
  rw [← image_subset_iff, ← part_range γ h, range_subset_iff]
  rfl

lemma inChart_part_sub {i : ι} {a b s t : I} (ha : a ≤ s) (hb : s ≤ t) (hc : t ≤ b)
    (h : D.InChart i (part γ a b)) : D.InChart i (part γ s t) := by
  rw [D.inChart_part _ hb]; apply (Icc_subset_Icc ha hc).trans
  exact (D.inChart_part _ (ha.trans (hb.trans hc))).1 h

lemma locallyRead_split (i : ι) (t : I) (h : D.InChart i γ) :
    D.locallyRead i γ = D.locallyRead i (part γ 0 t) * D.locallyRead i (part γ t 1) := by
  let c : Curve (D.chart i) := ⟨fun s => ⟨γ s, h s⟩, by fun_prop⟩
  have hc : γ = (D.incl i).comp c := rfl
  rw [D.locallyRead_eq i i h c hc,
    D.locallyRead_eq i i (fun s => h (Icc.convexComb 0 t s)) (part c 0 t) (by rw [hc, part_map]),
    D.locallyRead_eq i i (fun s => h (Icc.convexComb t 1 s)) (part c t 1) (by rw [hc, part_map])]
  exact (D.read i).split _ _

lemma locallyRead_part_split (i : ι) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c)
    (h : D.InChart i (part γ a c)) :
    D.locallyRead i (part γ a c) = D.locallyRead i (part γ a b) * D.locallyRead i (part γ b c) := by
  obtain ⟨t, ht⟩ := subparam hab hbc
  rw [D.locallyRead_split _ t h, part_part, part_part, ht]
  simp only [Icc.convexComb_zero, Icc.convexComb_one]

/-- A solution up to time b (no continuity condition). -/
def IsPartialTransport (γ : Curve X) (v : I → G) (b : I) : Prop :=
  v 0 = 1 ∧ ∀ (s t : I) (i : ι), s ≤ t → t ≤ b → D.InChart i (part γ s t) →
    v t = v s * D.locallyRead i (part γ s t)

lemma IsPartialTransport.extend {D : LocalTransports X ι G} {v : I → G} {a b : I}
    (h : D.IsPartialTransport γ v a)
    (_hab : a ≤ b) {i : ι} (fix : D.InChart i (part γ a b)) :
    ∃ w, D.IsPartialTransport γ w b := by
  classical
  let w := fun t : I => if t ≤ a then v t else v a * D.locallyRead i (part γ a t)
  have hw' (t : I) (ht : a ≤ t) : w t = v a * D.locallyRead i (part γ a t) := by
    dsimp [w]; split_ifs with h
    · have e : a = t := le_antisymm ht h
      simp [e, D.locallyRead_const]
    · rfl
  refine ⟨w, ?_, ?_⟩
  · show (if _ then _ else _) = _
    rw [ite_eq_left (show (0 : I) ≤ a from bot_le)]
    exact h.1
  intro s t j st tb fit
  by_cases ta : t ≤ a
  · show (if _ then _ else _) = (if _ then _ else _) * _
    rw [ite_eq_left ta, ite_eq_left (st.trans ta)]
    exact h.2 s t j st ta fit
  replace atle : a ≤ t := le_of_not_ge ta
  by_cases sa : s ≤ a
  · have fit₁ := D.inChart_part_sub (s := s) le_rfl sa atle fit
    have fit₂ := D.inChart_part_sub sa atle (s := a) (t := t) le_rfl fit
    rw [hw' _ atle]
    change v a * _ = (if _ then _ else _) * _
    rw [ite_eq_left sa, h.2 _ _ j sa le_rfl fit₁, D.locallyRead_part_split j sa atle fit,
      D.locallyRead_consistent i j (D.inChart_part_sub le_rfl atle tb fix) fit₂]
    group
  · replace asle : a ≤ s := le_of_not_ge sa
    rw [hw' _ asle, hw' _ atle,
      D.locallyRead_consistent j i fit (D.inChart_part_sub asle st tb fix),
      D.locallyRead_part_split i asle st (D.inChart_part_sub le_rfl atle tb fix)]
    group

theorem subdivide (γ : Curve X) : ∃ (t : ℕ → I), t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
    (∀ n, ∃ i, D.InChart i (part γ (t n) (t (n+1)))) := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, H⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i ↦ (D.opens i).preimage γ.continuous) (fun t _ ↦ Set.mem_iUnion.2 (D.cover (γ t)))
  exact ⟨t, ht, mon, ⟨n, hn n le_rfl⟩, fun m => by
    obtain ⟨i, hi⟩ := H m; exact ⟨i, (D.inChart_part _ (mon m.le_succ)).2 hi⟩⟩

theorem exists_solution (γ : Curve X) : ∃ v, D.IsPartialTransport γ v 1 := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, pts⟩ := D.subdivide γ
  rw [← hn]
  clear hn
  induction n with
  | zero =>
    rw [ht]
    refine ⟨fun _ => 1, rfl, ?_⟩
    intro s t i st t0 _
    have e : s = t := le_antisymm st (le_trans t0 bot_le)
    simp [e, D.locallyRead_const]
  | succ n ih =>
    obtain ⟨i, hi⟩ := pts n
    obtain ⟨v, hv⟩ := ih
    exact hv.extend (mon n.le_succ) hi

lemma solution_end_unique {v w : I → G} (hv : D.IsPartialTransport γ v 1)
    (hw : D.IsPartialTransport γ w 1) :
    v 1 = w 1 := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, pts⟩ := D.subdivide γ
  rw [← hn]
  clear hn
  induction n with
  | zero => rw [ht, hv.1, hw.1]
  | succ n ih =>
    obtain ⟨i, hi⟩ := pts n
    rw [hv.2 _ _ _ (mon n.le_succ) le_top hi, hw.2 _ _ _ (mon n.le_succ) le_top hi, ih]

/-- The reading on curve endpoints. -/
def solution (γ : Curve X) := Classical.choose (D.exists_solution γ)

theorem solution_spec (γ : Curve X) : D.IsPartialTransport γ (D.solution γ) 1 :=
  Classical.choose_spec (D.exists_solution γ)

def readGlobal (γ : Curve X) := D.solution γ 1

theorem global_of_inChart (i : ι) (h : D.InChart i γ) : D.readGlobal γ = D.locallyRead i γ := by
  unfold readGlobal
  simpa [(D.solution_spec γ).1] using
    (D.solution_spec γ).2 0 1 i bot_le le_rfl (by simpa using h)

theorem readGlobal_eq_increment {v : I → G} (hv : D.IsPartialTransport γ v 1) {a b : I}
    (hab : a ≤ b) :
    D.readGlobal (part γ a b) = (v a)⁻¹ * v b := by
  let φ := Icc.convexComb a b
  let w := fun t => (v a)⁻¹ * v (φ t)
  have hw : D.IsPartialTransport (part γ a b) w 1 := by
    refine ⟨by simp [w, φ], ?_⟩
    intro s t i hst _ hs
    have h : φ s ≤ φ t := convex_mono hab hst
    rw [part_part] at hs ⊢
    change (v a)⁻¹ * v (φ t) = _
    rw [hv.2 _ _ i h le_top hs, ← mul_assoc]
  rw [readGlobal, D.solution_end_unique (D.solution_spec _) hw]; simp [w, φ]

lemma global_split (a : I) :
    D.readGlobal γ = D.readGlobal (part γ 0 a) * D.readGlobal (part γ a 1) := by
  rw [D.readGlobal_eq_increment (D.solution_spec γ) (show (0 : I) ≤ a from bot_le),
    D.readGlobal_eq_increment (D.solution_spec γ) (show a ≤ 1 from le_top)]
  simp only [(D.solution_spec γ).1, readGlobal, inv_one, one_mul, mul_inv_cancel_left]

lemma readGlobal_consecutive {a b c : I} (h : a ≤ b) (h' : b ≤ c) : D.readGlobal (part γ a b) *
    D.readGlobal (part γ b c) = D.readGlobal (part γ a c) := by
  rw [D.readGlobal_eq_increment (D.solution_spec γ) h, D.readGlobal_eq_increment (D.solution_spec γ) h',
    D.readGlobal_eq_increment (D.solution_spec γ) (h.trans h')]
  group

lemma global_const (x : X) : D.readGlobal (.const I x) = 1 := by
  obtain ⟨i, hi⟩ := D.cover x
  rw [D.global_of_inChart i (fun _ => hi), D.locallyRead_const]

end
end LocalTransports
end AlgebraicTopology.PathDescent

end

end OAI
