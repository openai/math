module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Critical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Nonsplit.Nonsplit

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}
variable {p : Phase}

namespace Tile

/- Assemble primitives from the local calculation at split phases. In raw, n will be
the outside degree for which exactness is sought; f is the small cochain to be integrated
(later the obstruction tot f). -/

def raw (A B : Submodule F V) (n : ℕ) (f : Two V) (b r i : List V) : ℚ :=
  if Frame A B (span A r) (span A b)
  then liftCob A (span A r) n (slice f i b) r
  else 0

def correction (A B : Submodule F V) (n : ℕ) (f : Two V) (w b : List V) : ℚ :=
  let C := span A b
  twist C w * raw A B n f b (outer C w) (inner C w)

section
variable (n : ℕ) (h : Small A B f)
include h

lemma alt (b : List V) : Altern (fun w ↦ correction A B n f w b) := by
  apply alternating_shuffle
  · intro i l x y r
    dsimp only [raw]
    rw [span_perm A ((List.Perm.swap y x r).append_left l)]
    split
    · exact ((lift_ok ..).red _).alt l x y r
    · rw [neg_zero]
  · intro r l x y i
    dsimp only [raw]
    rw [sliced_swap h b l x y, map_neg]
    split
    · rfl
    · rw [neg_zero]

lemma raw_support (hb : Valid A B b) (hr : Valid A B r) (hi : Valid A (span A b) i)
    (ne : raw A B n f b r i ≠ 0) : Tight A B (r ++ i) b := by
  unfold raw at ne
  split at ne
  swap; · contradiction
  rename_i P
  refine P.tight (((lift_ok ..).red _).support hr.span ne) ?_ rfl
  by_contra gap
  have t : At A (span A r) n (slice f i b) 0 :=
    fun _ hw _ ↦ h.slice_zero P hi hb.span gap hw
  rw [lift_zero t] at ne
  exact ne rfl

variable [FiniteDimensional F V]

lemma raw_map (he : Fix e A) (he' : image e B = B)
    (hb : Valid A B b) (hr : Valid A B r) (hi : Valid A (span A b) i) :
    raw A B n f (b.map e) (r.map e) (i.map e) = raw A B n f b r i := by
  simp only [raw, span_map he, frame_map he he']
  split
  swap; · rfl
  rename_i P
  refine lift_natural n he rfl (h.sliced P hi hb.span).inv ?_ hr.span
  intro u hu
  unfold slice
  rw [← List.map_append]
  exact h.inv he he' (P.valid hu hi) hb

lemma small (p : Phase) : Small A B (mask A p (correction A B n f)) := by
  apply small_mask (alt n h)
  · intro e he he' w b hw hb _
    dsimp only [correction]
    rw [span_map he, twist_map, outer_map, inner_map, raw_map n h he he' hb (hw.outer _) (hw.inner _)]
  intro w b hw hb _ ne
  exact (raw_support n h hb (hw.outer _) (hw.inner _) (right_ne_zero_of_mul ne)).perm
    (sorted _ _).symm

end

lemma correction_sorted (P : Frame A B D C) (hr : Valid A D r) (hi : Valid A C i)
    (sb : span A b = C) (n : ℕ) (f : Two V) :
    correction A B n f (r ++ i) b = liftCob A D n (slice f i b) r := by
  dsimp only [correction]
  rw [sb, P.twist_sorted hr hi, P.outer_sorted hr hi, P.inner_sorted hr hi, one_mul,
      raw, sb]
  split
  · rename_i P'
    have le := hr.span_le P.sub_left
    have eq := le_antisymm le (P.covers (le_span ..) le P'.sup.ge)
    rw [eq]
  · rename_i ne
    symm
    by_contra nz
    have eq := le_antisymm (hr.span_le P.sub_left)
      (((lift_ok ..).red _).support hr nz).full
    rw [eq] at ne
    contradiction

variable [FiniteDimensional F V]

def outsideDegree (k : ℕ) (p : Phase) : ℕ := k + 1 - p.len - p.last

lemma solves_sorted (s : Stage A B k f p) (lower : Lower A B) (P : Frame A B D C)
    (hr : Valid A D r) (hi : Valid A C i) (hb : Valid A C b) (sb : span A b = C)
    (l : (r ++ i).length + b.length = k+1) (eq : phase A (r ++ i) b = p) :
    δ (fun u ↦ mask A p (correction A B (outsideDegree k p) (tot f)) u b) (r ++ i) =
      tot f (r ++ i) b := by
  have exactness := residual_eq.mp (s.shadow_zero lower P hr hi hb sb l eq)
  rw [P.phase_sorted hr hi sb] at eq
  have deg : outsideDegree k p = r.length := by
    rw [outsideDegree, ← eq]
    change k + 1 - b.length - i.length = r.length
    rw [List.length_append] at l
    omega
  rw [deg]
  let g := mask A p (correction A B r.length (tot f))
  have zero : δ (fun u ↦ g (r ++ u) b) i = 0 := by
    refine δ_eq_zero fun u t ↦ _root_.ite_eq_right ?_
    rw [← eq, P.phase_sorted hr (hi.face t) sb]
    intro e
    have : u.length = i.length := congrArg Phase.last e
    have := t.length
    omega
  rw [δ_append, zero, mul_zero, add_zero]
  refine (δ_congr ?_).trans exactness
  intro u t
  rw [mask, _root_.ite_eq_left ((P.phase_sorted (hr.face t) hi sb).trans eq)]
  exact correction_sorted P (hr.face t) hi sb _ _

lemma solved (s : Stage A B k f p) (lower : Lower A B) (good : p.bad = false) :
    Solved A B k f p := by
  have sm := small (outsideDegree k p) s.small.cob p
  refine ⟨_,sm,?_⟩
  intro w b hw hb l eq t
  have split : Split A w b := phase_good.mp ((congrArg Phase.bad eq).trans good)
  have se := sorted (span A b) w
  exact (sm.alt b).cob.agree (s.small.cob.alt b) se
    (solves_sorted s lower (split.frame s.le hw hb t) (hw.outer _).span (hw.inner _) hb.span rfl
      (by rw [← se.length_eq, l]) ((phase_perm A b se).symm.trans eq))

end Tile

lemma allSolved [FiniteDimensional F V] (A : Submodule F V) : AllSolved A := by
  intro B lower k f p s
  cases h : p.bad
  · exact Tile.solved s lower h
  · exact Nonsplit.solved s h

theorem slope_impl {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : Submodule F V) (k : ℕ) (hk : k < 2 * (Module.finrank F V - Module.finrank F A))
    (f : List V → ℚ)
    (hi : ∀ (e : V ≃ₗ[F] V), (∀ x ∈ A, e x = x) → ∀ w : List V, (∀ x ∈ w, x ∉ A) →
      f (w.map e) = f w)
    (hd : ∀ w : List V, (∀ x ∈ w, x ∉ A) → w.length = k+1 → δ f w = 0) :
    ∃ g : List V → ℚ,
      (∀ (e : V ≃ₗ[F] V), (∀ x ∈ A, e x = x) → ∀ w : List V, g (w.map e) = g w) ∧
      ∀ w : List V, (∀ x ∈ w, x ∉ A) → w.length = k → δ g w = f w := by
  have inv : Invariant A ⊤ f :=
    fun e he _ w hw ↦ hi e he w (fun x hx ↦ (hw x hx).2)
  have c : ClosedAt A ⊤ k f :=
    fun w hw ↦ hd w (fun x hx ↦ (hw x hx).2)
  obtain ⟨g,hg,eq⟩ := (allSolved A).vanishes le_top (by rw [rank_top]; exact hk) inv c
  refine ⟨fun w ↦ if Valid A ⊤ w then g w else 0, ?_, ?_⟩
  · intro e he w
    have h := image_top e
    simp only [valid_map he h]
    split
    · exact hg he h (by assumption)
    rfl
  · intro w hw l
    have v : Valid A ⊤ w := fun x hx ↦ ⟨trivial,hw x hx⟩
    rw [← eq v l]
    exact δ_congr fun _ t ↦ _root_.ite_eq_left (v.face t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
