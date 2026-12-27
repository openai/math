module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Frame
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}

def outer (C : Submodule F V) (w : List V) : List V := w.filter fun x ↦ x ∉ C
def inner (C : Submodule F V) (w : List V) : List V := w.filter fun x ↦ x ∈ C

lemma outer_sub (C : Submodule F V) (w : List V) : (outer C w).Sublist w := List.filter_sublist
lemma inner_sub (C : Submodule F V) (w : List V) : (inner C w).Sublist w := List.filter_sublist

lemma outer_mono (C : Submodule F V) (h : w.Sublist u) : (outer C w).Sublist (outer C u) :=
  h.filter _
lemma inner_mono (C : Submodule F V) (h : w.Sublist u) : (inner C w).Sublist (inner C u) :=
  h.filter _

lemma outer_perm (C : Submodule F V) (p : w.Perm u) : (outer C w).Perm (outer C u) :=
  p.filter _
lemma inner_perm (C : Submodule F V) (p : w.Perm u) : (inner C w).Perm (inner C u) :=
  p.filter _

lemma outer_map (e : V ≃ₗ[F] V) (C : Submodule F V) (w : List V) :
    outer (image e C) (w.map e) = (outer C w).map e := by
  simp [outer, List.filter_map, Function.comp_def]
lemma inner_map (e : V ≃ₗ[F] V) (C : Submodule F V) (w : List V) :
    inner (image e C) (w.map e) = (inner C w).map e := by
  simp [inner, List.filter_map, Function.comp_def]

lemma sorted (C : Submodule F V) (w : List V) : w.Perm (outer C w ++ inner C w) := by
  simpa [outer, inner] using (List.filter_append_perm (fun x ↦ x ∉ C) w).symm

lemma outer_cons : outer C (x :: w) = if x ∈ C then outer C w else x :: outer C w := by
  by_cases h : x ∈ C <;> simp [outer, h]
lemma inner_cons : inner C (x :: w) = if x ∈ C then x :: inner C w else inner C w := by
  by_cases h : x ∈ C <;> simp [inner, h]

lemma Valid.outer (h : Valid A B w) (C : Submodule F V) : Valid A B (outer C w) :=
  h.subset (outer_sub C w).subset

lemma Valid.inner (h : Valid A B w) (C : Submodule F V) : Valid A C (inner C w) :=
  fun x hx ↦ ⟨of_decide_eq_true (List.mem_filter.mp hx).2, (h x (List.mem_filter.mp hx).1).2⟩

lemma outer_nil (h : Valid A C i) : outer C i = [] :=
  List.filter_eq_nil_iff.mpr (fun x hx hn ↦ of_decide_eq_true hn (h x hx).1)

lemma Frame.outer_sorted (P : Frame A B D C) (hr : Valid A D r) (hi : Valid A C i) :
    outer C (r ++ i) = r := by
  have e : outer C r = r := List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (P.outside hr x hx)
  rw [show outer C (r ++ i) = outer C r ++ outer C i from List.filter_append ..,
      outer_nil hi, e, List.append_nil]

lemma Frame.inner_sorted (P : Frame A B D C) (hr : Valid A D r) (hi : Valid A C i) :
    inner C (r ++ i) = i := by
  have e : inner C r = [] :=
    List.filter_eq_nil_iff.mpr fun x hx t ↦ P.outside hr x hx (of_decide_eq_true t)
  rw [show inner C (r ++ i) = inner C r ++ inner C i from List.filter_append ..,
      e, List.nil_append]
  exact List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hi x hx).1

/-- Sign of the shuffle moving the outside first. -/
def twist (C : Submodule F V) : List V → ℚ
  | [] => 1
  | x :: w => (if x ∈ C then (-1)^(outer C w).length else 1) * twist C w

lemma twist_map (e : V ≃ₗ[F] V) (C : Submodule F V) (w : List V) :
    twist (image e C) (w.map e) = twist C w := by
  induction w with
  | nil => simp [twist]
  | cons x w ih => simp [twist, ih, outer_map]

lemma twist_inside (hi : Valid A C i) : twist C i = 1 := by
  induction i with
  | nil => rw [twist]
  | cons x i ih =>
    have hi' := (valid_cons.mp hi).2
    simp [twist, outer_nil hi', ih hi']

lemma Frame.twist_sorted (P : Frame A B D C) (hr : Valid A D r) (hi : Valid A C i) :
    twist C (r ++ i) = 1 := by
  induction r with
  | nil => exact twist_inside hi
  | cons x r ih =>
    simp [twist, P.outside hr x List.mem_cons_self, ih (valid_cons.mp hr).2]

lemma alternating_shuffle (C : Submodule F V) (f : Two V)
    (ho : ∀ i, Altern (fun r ↦ f r i)) (hi : ∀ r, Altern (f r)) :
    Altern (fun w ↦ twist C w * f (outer C w) (inner C w)) := by
  intro l x y u
  induction l generalizing f with
  | nil =>
    simp only [List.nil_append, twist, outer_cons, inner_cons]
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;>
      simp [hx, hy, pow_succ]
    · rw [(hi _).swap]; ring
    · have t := (ho (inner C u)).swap x y (outer C u)
      rw [t]; ring
  | cons z l ih =>
    have p := (List.Perm.swap y x u).append_left l
    simp only [List.cons_append, twist, outer_cons, inner_cons]
    rw [(outer_perm C p).length_eq]
    by_cases hz : z ∈ C
    · have t := ih (fun r i ↦ f r (z :: i)) (fun _ ↦ ho _) (fun _ ↦ (hi _).cons z)
      simp only [_root_.ite_eq_left hz, mul_assoc]
      dsimp only at t
      rw [t, mul_neg]
    · have t := ih (fun r i ↦ f (z :: r) i) (fun _ ↦ (ho _).cons z) (fun _ ↦ hi _)
      simp only [_root_.ite_eq_right hz, one_mul]
      exact t

/-- Outside span. -/
def exterior (A : Submodule F V) (w b : List V) : Submodule F V :=
  span A (outer (span A b) w)

def Split (A : Submodule F V) (w b : List V) : Prop :=
  exterior A w b ⊓ span A b = A

abbrev Phase := ℕ ×ₗ ℕ ×ₗ Bool ×ₗ ℕ

def mkPhase (len rk : ℕ) (bad : Bool) (last : ℕ) : Phase :=
  toLex (len, toLex (rk, toLex (bad, last)))

abbrev Phase.len (p : Phase) := (ofLex p).1
abbrev Phase.rk (p : Phase) := (ofLex (ofLex p).2).1
abbrev Phase.bad (p : Phase) := (ofLex (ofLex (ofLex p).2).2).1
abbrev Phase.last (p : Phase) := (ofLex (ofLex (ofLex p).2).2).2

/-- Filtration.
Blue length first; at fixed length, smaller blue span first; then
(a) split span, by number of inside letters; then (b) nonsplit, by outside rank.
The two last parameters keep red-deletion at a fixed phase respectively
(a) outside-only and (b) preserving the exterior span.
-/
def phase (A : Submodule F V) (w b : List V) : Phase :=
  mkPhase b.length (rank (span A b)) (!(decide (Split A w b)))
    (if Split A w b then (inner (span A b) w).length else rank (exterior A w b))

lemma phase_split (h : Split A w b) :
    phase A w b = mkPhase b.length (rank (span A b)) false (inner (span A b) w).length := by
  simp [phase, h]

lemma phase_nonsplit (h : ¬ Split A w b) :
    phase A w b = mkPhase b.length (rank (span A b)) true (rank (exterior A w b)) := by
  simp [phase, h]

lemma phase_good : (phase A w b).bad = false ↔ Split A w b := by
  change (!(decide _)) = false ↔ _
  simp

lemma exterior_le (A : Submodule F V) (w b : List V) : exterior A w b ≤ span A w :=
  span_mono le_rfl (outer_sub _ _).subset

lemma le_exterior (A : Submodule F V) (w b : List V) : A ≤ exterior A w b := le_span ..

lemma le_common (A : Submodule F V) (w b : List V) : A ≤ exterior A w b ⊓ span A b :=
  le_inf (le_exterior ..) (le_span ..)

lemma exterior_mono (A : Submodule F V) (b : List V) (h : u.Sublist w) :
    exterior A u b ≤ exterior A w b := span_mono le_rfl (outer_mono _ h).subset

lemma Split.mono (s : Split A w b) (h : u.Sublist w) : Split A u b :=
  le_antisymm ((inf_le_inf (exterior_mono A b h) le_rfl).trans s.le) (le_common ..)

lemma phase_red [FiniteDimensional F V] (A : Submodule F V) (b : List V) (h : u.Sublist w) :
    phase A u b ≤ phase A w b := by
  by_cases sw : Split A w b
  · rw [phase_split sw, phase_split (sw.mono h)]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (inner_mono _ h).length_le))
  rw [phase_nonsplit sw]
  by_cases su : Split A u b
  · rw [phase_split su]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (by decide)))
  rw [phase_nonsplit su]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (rank_mono (exterior_mono A b h))))

lemma Phase.of_len {p q : Phase} (h : p.len < q.len) : p < q := Prod.Lex.lt_iff.mpr (.inl h)

lemma Phase.of_rk {p q : Phase} (e : p.len = q.len) (h : p.rk < q.rk) : p < q :=
  Prod.Lex.lt_iff.mpr (.inr ⟨e,Prod.Lex.lt_iff.mpr (.inl h)⟩)

lemma exterior_perm (A : Submodule F V) (b : List V) (p : w.Perm u) :
    exterior A w b = exterior A u b := span_perm A (outer_perm _ p)

lemma phase_perm (A : Submodule F V) (b : List V) (p : w.Perm u) :
    phase A w b = phase A u b := by
  have t : Split A w b ↔ Split A u b := by unfold Split; rw [exterior_perm A b p]
  unfold phase
  simp only [t, exterior_perm A b p, (inner_perm _ p).length_eq]

lemma exterior_map (he : Fix e A) (w b : List V) :
    exterior A (w.map e) (b.map e) = image e (exterior A w b) := by
  unfold exterior
  rw [span_map he, outer_map, span_map he]

lemma phase_map (he : Fix e A) (w b : List V) :
    phase A (w.map e) (b.map e) = phase A w b := by
  have t : Split A (w.map e) (b.map e) ↔ Split A w b := by
    unfold Split
    rw [exterior_map he, span_map he, ← image_inf]
    simpa only [he.image] using (image_inj (e:=e) (A:=exterior A w b ⊓ span A b) (B:=A))
  simp [phase, t, exterior_map he, span_map he, inner_map]

lemma Split.frame (s : Split A w b) (h : A ≤ B) (hw : Valid A B w) (hb : Valid A B b)
    (t : Tight A B w b) : Frame A B (exterior A w b) (span A b) := by
  refine ⟨s, le_antisymm (sup_le ((exterior_le ..).trans (hw.span_le h)) (hb.span_le h))
    (t.full.trans ?_)⟩
  unfold exterior
  conv_lhs => rw [span_perm A (sorted (span A b) w), span_append_sup]
  exact sup_le_sup le_rfl ((hw.inner _).span_le (le_span ..))

lemma Frame.phase_sorted (P : Frame A B D C) (hr : Valid A D r) (hi : Valid A C i)
    (hb : span A b = C) :
    phase A (r ++ i) b = mkPhase b.length (rank C) false i.length := by
  have s : Split A (r ++ i) b := by
    unfold Split exterior
    rw [hb, P.outer_sorted hr hi]
    exact le_antisymm ((inf_le_inf (hr.span_le P.sub_left) le_rfl).trans P.inf.le)
      (le_inf (le_span ..) P.sub_right)
  rw [phase_split s, hb, P.inner_sorted hr hi]

lemma phase_finite [FiniteDimensional F V] (A : Submodule F V) (n : ℕ) :
    Set.Finite {p | ∃ w b : List V, w.length + b.length = n ∧ phase A w b = p} := by
  let R := rank (⊤ : Submodule F V)
  have h := ((Set.finite_Iic n).prod ((Set.finite_Iic R).prod
    ((Set.finite_univ (α:=Bool)).prod (Set.finite_Iic (max n R))))).image
      (fun (l,r,b,i) ↦ mkPhase l r b i)
  apply h.subset
  rintro _ ⟨w,b,l,rfl⟩
  refine ⟨(b.length, rank (span A b), (phase A w b).bad, (phase A w b).last),
    ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (rank_mono le_top), trivial, Set.mem_Iic.mpr ?_⟩, rfl⟩
  change (phase A w b).last ≤ max n R
  by_cases s : Split A w b
  · rw [phase_split s]
    exact le_max_of_le_left ((inner_sub _ _).length_le.trans (by omega))
  rw [phase_nonsplit s]
  exact le_max_of_le_right (rank_mono le_top)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
