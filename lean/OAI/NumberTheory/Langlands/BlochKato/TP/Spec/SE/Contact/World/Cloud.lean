module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World.Split
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Sky

/-!
# The sky attached to a saturated scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World

open Tap NNReal

variable {ι A Row : Type} [Ring A] [Algebra ℚ A] (W : World ι A Row)

def bar (k : Key ι) (b : ℝ) : AddSubgroup W.R := (W.edge k b).map W.Q
abbrev face (p : Page ι) (d : Dir ι) := W.bar (d.key p)

variable {p : Page ι} {d : Dir ι} {b : ℝ} {x y z : W.R}

lemma face_of {u : W.raw} (m : u ∈ W.facet p d b) : W.Q u ∈ W.face p d b := ⟨_, m, rfl⟩

lemma disjoint (s : x ∈ W.face p d b) (t : x ∈ W.face p (-d) (-b)) : x = 0 := by
  obtain ⟨u, s, rfl⟩ := s
  obtain ⟨v, t, e⟩ := t
  exact W.null_of_opposite_mod s t e.symm

lemma parts (p d b) (x : W.R) : ∃ y ∈ W.face p d b, x - y ∈ W.face p (-d) (-b) := by
  obtain ⟨u, rfl⟩ := W.onto x
  obtain ⟨_, m⟩ := W.mark_all 0 u
  obtain ⟨v, s, t, -⟩ := W.split_mark m p d b
  exact ⟨W.Q v, W.face_of s, map_sub W.Q u v ▸ W.face_of t⟩

lemma eq_part (s : y ∈ W.face p d b) (t : x - y ∈ W.face p (-d) (-b)) :
    (W.parts p d b x).choose = y := by
  obtain ⟨s', t'⟩ := (W.parts p d b x).choose_spec
  apply sub_eq_zero.mp
  refine W.disjoint (sub_mem s' s) ?_
  simpa only [sub_sub_sub_cancel_left] using sub_mem t t'

def cut (p : Page ι) (d : Dir ι) (b : ℝ) : W.R →+ W.R where
  toFun x := (W.parts p d b x).choose
  map_zero' := W.eq_part (zero_mem _) (by rw [sub_self]; exact zero_mem _)
  map_add' x y := by
    obtain ⟨s, t⟩ := (W.parts p d b x).choose_spec
    obtain ⟨s', t'⟩ := (W.parts p d b y).choose_spec
    exact W.eq_part (add_mem s s') (by rw [add_sub_add_comm]; exact add_mem t t')

lemma cut_self (s : x ∈ W.face p d b) : W.cut p d b x = x :=
  W.eq_part s (by rw [sub_self]; exact zero_mem _)

lemma cut_of {u v : W.raw} (s : v ∈ W.facet p d b) (t : u - v ∈ W.facet p (-d) (-b)) :
    W.cut p d b (W.Q u) = W.Q v :=
  W.eq_part (W.face_of s) (by rw [← map_sub]; exact W.face_of t)

lemma tagged_rep (P : Plot ι) (x : W.R)
    (t : ∀ d b, (d, b) ∈ P.tests → x ∈ W.face P.page d b) :
    ∃ u, W.Q u = x ∧ W.tagged P u := by
  rcases P with ⟨p, L⟩
  induction L with
  | nil =>
    obtain ⟨u, rfl⟩ := W.onto x
    exact ⟨_, rfl, W.tagged_nil p u⟩
  | cons hd L ih =>
    obtain ⟨u, rfl, s⟩ := ih (fun d b e => t d b (List.mem_cons_of_mem _ e))
    rcases hd with ⟨d, b⟩
    obtain ⟨_, m⟩ := W.mark_all 0 u
    obtain ⟨v, pos, neg, -, sv⟩ := W.split_tagged s m d b
    exact ⟨v, (W.cut_of pos neg).symm.trans (W.cut_self (t d b (List.mem_cons_self ..))),
      (W.tagged_cons ..).mpr ⟨pos, sv⟩⟩

lemma cut_layer {c h x} (p d b) (m : x ∈ W.layer c h) :
    W.cut p d b x ∈ W.layer c h := by
  obtain ⟨u, m, rfl⟩ := m
  apply W.layer_closed
  intro k l
  obtain ⟨v, s, t, n⟩ := W.split_mark (m k l) p d b
  change W.cut p d b (W.Q u) ∈ _
  rw [W.cut_of s t]
  exact W.Q_layer n

lemma weaken {c c' : ℝ≥0} {h h' : ℝ}
    (le : ∀ ξ : Mom ι, 0 < rad ξ → d.val ξ < b →
      h' - c' * rad ξ ≤ h - c * rad ξ)
    (s : x ∈ W.face p d b) (m : x ∈ W.layer c h) :
    x ∈ W.layer c' h' := by
  obtain ⟨u, s, rfl⟩ := s
  apply W.layer_iff.mpr
  intro k l
  apply W.transport ((W.tagged_one ..).mpr s)
    (W.layer_iff.mp m (h + k - h') (by linarith))
  intro ξ e
  linarith [le ξ e.1 (e.2 d b (by simp))]

lemma keeps (u r) (s : x ∈ W.face p d b) : W.cut p u r x ∈ W.face p d b := by
  obtain ⟨v, s, rfl⟩ := s
  obtain ⟨_, m⟩ := W.mark_all 0 v
  obtain ⟨w, pos, neg, -, tag⟩ := W.split_tagged ((W.tagged_one ..).mpr s) m u r
  change W.cut p u r (W.Q v) ∈ _
  exact (W.cut_of pos neg).symm ▸ W.face_of ((W.tagged_one ..).mp tag)

def sky : Sky ι where
  R := W.R
  bar := W.bar
  cut := W.cut
  v := W.layer
  tick_mono := W.layer_mono
  tick_closed := W.layer_closed
  tick_all := W.layer_all
  tick_unit := W.layer_scalar
  tick_mul := W.layer_mul
  tick_root := W.layer_root
  tick_cut := W.cut_layer
  weaken _ _ _ := W.weaken
  unit q k _ pos := ⟨_, W.tap_scalar q (allows_neg _ (neg_lt_zero.mpr pos)), W.Q_scalar q⟩
  mono p d _ _ l := by
    rintro _ ⟨u, s, rfl⟩
    exact ⟨u, W.tap_mono _ (neg_le_neg l) s, rfl⟩
  prod p d := by
    rintro b b' _ _ ⟨u, s, rfl⟩ ⟨v, t, rfl⟩
    refine ⟨u * v, ?_, map_mul W.Q u v⟩
    unfold edge
    rw [neg_add]
    exact W.tap_prod s t
  empty P e x t := by
    obtain ⟨u, rfl, s⟩ := W.tagged_rep P x t
    exact W.null_of_empty e s
  cut_mem p d b x := (W.parts p d b x).choose_spec.1
  cut_gap p d b x := (W.parts p d b x).choose_spec.2
  cut_keeps _ d b _ _ _ := W.keeps d b

variable {c : ℝ≥0} {h : ℝ} {u : W.raw}

/-- Being away eliminates the scalar summand. -/
lemma away_apex (m : W.sky.away (W.Q u)) : apex u.val = 0 := by
  obtain ⟨p, d, b, neg, x, t, e⟩ := m
  rw [← W.apex_of_eq e]
  exact not_ne_iff.mp fun nz => (neg_pos.mpr neg).not_ge (t.2 nz).nonpos

lemma mark_of_better (m : W.sky.better c h (W.Q u)) : u ∈ W.mark c h := by
  obtain ⟨k, l, m⟩ := m
  exact W.layer_iff.mp m h l

lemma tap_of_better (e : apex u.val = 0) (m : W.sky.better c h (W.Q u)) :
    (u.val, .mark c, h) ∈ W.scene :=
  (W.tap_iff u e).mp (W.mark_of_better m)

lemma v_of_tap (m : (u.val, .mark c, h) ∈ W.scene) : W.Q u ∈ W.sky.v c h :=
  W.Q_layer ((W.tap_iff u (apex_world m)).mpr m)

lemma has_of_tap {P : Plot ι} (t : ∀ d b, (d, b) ∈ P.tests →
    (u.val, .edge (d.key P.page), -b) ∈ W.scene) : W.sky.has P (W.Q u) := by
  intro d b e
  exact W.face_of ((W.tap_iff u (apex_world (t d b e))).mpr (t d b e))

lemma lift_charge {a} (j : W.sky.Charge a) :
    ∃ (u : W.raw), W.Q u = j.x ∧
      ∃ l, (Bundle.mk j.plot l 2 j.low).taps u.val ⊆ W.scene := by
  obtain ⟨u, e, s⟩ := W.tagged_rep j.plot j.x j.has
  refine ⟨u, e, ?_⟩
  have away : W.sky.away (W.Q u) := by rw [e]; exact j.away
  have m : W.sky.better 2 j.low (W.Q u) := by rw [e]; exact j.before
  simpa only [tail_self (W.away_apex away)] using W.bundle_tail s (W.mark_of_better m)

/-! ## Morphisms -/

variable {W} {V : World ι A Row} (l : W.scene ⊆ V.scene)

include l in
lemma le_raw : W.raw ≤ V.raw := by
  intro f m
  obtain ⟨k, b⟩ := m.1
  exact ⟨⟨k, l b⟩, m.2⟩

def inc (l : W.scene ⊆ V.scene) : W.raw →+* V.raw :=
  (Subalgebra.inclusion (le_raw l)).toRingHom

lemma inc_tap {s} (m : u ∈ W.tap s h) : inc l u ∈ V.tap s h :=
  ⟨l m.1, m.2⟩

def go (l : W.scene ⊆ V.scene) : W.R →+* V.R :=
  Ideal.Quotient.lift W.null (V.Q.comp (inc l)) (fun _ m =>
    V.null_iff.mpr (fun h => inc_tap l (m h)))

lemma go_Q (u : W.raw) : go l (W.Q u) = V.Q (inc l u) := rfl

lemma moves : Sky.Moves (X := W.sky) (Y := V.sky) (go l) where
  value := by
    rintro c h _ ⟨u, m, rfl⟩
    exact V.layer_iff.mpr (show inc l u ∈ _ from (fun k lt => inc_tap l (m k lt)))
  face := by
    rintro p d b _ ⟨u, m, rfl⟩
    exact V.face_of (inc_tap l m)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World
