module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Positive
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

/-!
# Reception and precision checks
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}
variable {b : Band} {r : ℝ≥0} {f : C.Edge x y}

namespace Cascade

variable {F : Cascade C T I} {z : C.Score} {u : C.Stream x} {v : C.Stream y}

section
omit [∀ n, Finite (I n)]

/-- Recorded on one particular fork. -/
def Tags (F : Cascade C T I) (m : Fork T I) (u : C.Stream x) (q : F.Thread x) : Prop :=
  ∀ k, Fine k → F.peek x k q = F.digit x k (blow m u k).val

theorem takes_iff :
    F.Takes S η z ↔ ∀ m : Fork T I, ∃ q, F.Lines S η q ∧ ∀ x, F.Tags m (z x) (q x) := by
  apply forall_congr' fun m => exists_congr fun q => and_congr_right fun _ =>
    forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  have eq : C.pre x k (m.act fun _ => z).val = (blow m (z x) k).val :=
    ((m.act fun _ => z).pre x k).eq_of _ (.of_forall fun _ => rfl)
  rw [eq]

theorem tagged (h : F.Takes S η z) (x) (m : Fork T I) : ∃ q, F.Tags m (z x) q :=
  let r := takes_iff.mp h m
  ⟨r.choose x,r.choose_spec.2 x⟩

theorem Takes.edge (h : F.Takes S η z) (a : F.Alive P) (g : P.Steady)
    (η' : 0 < η) (hx : x ∈ S) (hy : y ∈ S) (f' : f ∈ P.tests η x y)
    (d : P.Drive (fun _ => f) k) : F.Beep f k (z x) (z y) := by
  intro m
  obtain ⟨q,ln,tag⟩ := takes_iff.mp h m
  rw [Resonates,← tag x k d.fine,← tag y _ (g.later_fine d)]
  exact a.ride ln η' hx hy f' k d

theorem Takes.span (h : F.Takes S η z) (a : F.Alive P) {θ}
    (η' : 0 < η) (θ' : 0 < θ) (many : 2 ≤ S.card) : F.Takes S θ z := by
  intro m
  obtain ⟨q,ln,acc⟩ := h m
  exact ⟨q,a.span η' θ' many ln,acc⟩

theorem Takes.insert (h : F.Takes S η z) (a : F.Alive P) (g : P.Steady)
    (many : 2 ≤ S.card) (η' : 0 < η)
    (hx : x ∉ S) (hy : y ∈ S) (f' : f ∈ P.tests η x y) (boost : P.booster f)
    (tu : ∀ m, ∃ q, F.Tags m u q)
    (edge : ∀ k, P.Drive (fun _ => f) k → F.Beep f k u (z y)) :
    F.Takes (insert x S) η (Function.update z x u) := by
  apply takes_iff.mpr
  intro m
  obtain ⟨q,ln,old⟩ := takes_iff.mp h m
  obtain ⟨l,fresh⟩ := tu m
  refine ⟨Function.update q x l,a.insert g many η' hx hy f' boost ln ?_, ?_⟩
  · intro k d
    rw [fresh k d.fine,old y _ (g.later_fine d)]
    exact edge k d m
  · intro j
    rcases eq_or_ne j x with rfl|ne
    · rw [Function.update_self,Function.update_self]; exact fresh
    · rw [Function.update_of_ne ne,Function.update_of_ne ne]; exact old j

end

theorem Flowing.tag (a : F.Flowing P) (hu : u ∈ (C.tune x).ball r) (m : Fork T I) :
    ∃ q, F.Tags m u q :=
  a.listen (Track.Calm.lull (blow_modest (b := slow) m hu))

theorem Evaluates.beep (h : F.Evaluates P) (size : small I)
    (hu : u ∈ (C.tune x).ball r) (hv : v ∈ (C.tune y).ball r)
    (hor : C.Horizontal f u v) (d : P.Drive (fun _ => f) k) :
    F.Beep f k u v := by
  obtain ⟨s,b,c⟩ := small_set size
  intro m
  exact h.melody d _ _ (blow_modest (b := slow) m hu) (blow_modest (b := slow) m hv)
    (.of_forall fun _ => C.horizontal_move hor _) b
    (.of_forall fun _ _ ne => (ne (c ..)).elim)
    (.of_forall fun _ _ ne => (ne (c ..)).elim)

end Cascade

lemma blow_line (m : Fork T I) {u : C.Stream x} (hu : u ∈ (C.line x).ball r)
    (fin : Fine k) :
    C.Low room (blow m u k).val := by
  have bd : C.Low (slow.V k) (blow m u k).val :=
    Track.reading_low k (r := r)
      (.of_forall fun _ => (C.line x).stable _ _ hu _)
  exact (bd.mono fin.W_le_hush).relax

namespace Cascade.Flowing

variable {F : Cascade C T seats} (a : F.Flowing P) {z : C.Score} {u : C.Stream x}
include a

/-- A bounded stream whose digits are compatible must already be
compatible. The check uses only fixed stages. -/
theorem compatible (hu : u ∈ (C.line x).ball r) (h : ∀ m, ∃ q, F.Tags m u q) :
    C.Compatible u := by
  intro i j le
  let k (_ : ℕ) := j
  let l (_ : ℕ) := i
  have fk : Fine k := fine_const j
  have fl : Fine l := fine_const i
  have lk : l ≤ᶠ[uf.f] k := .of_forall fun _ => le
  apply sub_eq_zero.mp
  refine Fork.separate T (C.voice x i) _ ?_
  intro m ε ε'
  obtain ⟨q,tag⟩ := h m
  let down := (blow m u k).down l
  have bd : C.Low room down.val := a.low_down fk fl lk room_pos (blow_line m hu fk)
  have eq : F.digit x l down.val = F.digit x l (blow m u l).val :=
    (a.digit_down fk fl lk (blow_line m hu fk)).trans (by
      rw [← tag l fl, ← tag k fk,a.peek_lower fk fl lk])
  have tiny := (a.digit_eq fl bd (blow_line m hu fl)).mp eq
  filter_upwards [(down.sub (blow m u l)).small ε' tiny] with s b
  have step : down s = m s • C.lower x le (u j) :=
    ((blow m u k).down_at (s := s) (show l s.n ≤ k s.n from le)).trans
      (E.equivar_linearMap (C.lower x le) (m s) (u j))
  rw [smul_sub,← step]
  exact b

lemma zero_at (i : ℕ)
    (h : ∀ m : Fork T seats, C.Low room (blow m u (fun _ => i)).val)
    (zero : ∀ m : Fork T seats, F.digit x _ (blow m u (fun _ => i)).val = 0) :
    u i = 0 :=
  Fork.separate T (C.voice x i) _ (fun m _ pos => (blow m u (fun _ => i)).small pos
    ((a.digit_zero_iff (fine_const i) (h m)).mp (zero m)))

/-- A booster match to zero forces the whole bounded stream zero,
even in a fast band. Check once at a covering drive stage. -/
theorem boost_zero (g : P.Steady) (boost : P.booster f)
    (c : P.Covers b (fun _ => f) k)
    (hu : u ∈ ((C.atRate b).tune x).ball r) (h : F.Beep f k u 0) : u = 0 := by
  funext i
  have ik : (fun _ => i) ≤ᶠ[uf.f] k :=
    c.drive.tendsto.eventually (eventually_ge_atTop i)
  apply a.zero_at i (fun m => (blow_low m b hu ((b.V_le ik).trans c.root)).relax)
  intro m
  have d := h m
  rw [Resonates, blow_zero, a.digit_zero _ (g.later_fine c.drive)] at d
  rw [← a.digit_lower_blow m b hu c.root c.drive.fine ik, a.predict boost c.drive d, map_zero]

theorem inactive (h : F.Takes S η z) (η' : 0 < η) (hx : x ∉ S)
    (bound : z x ∈ (C.line x).ball r) : z x = 0 := by
  funext i
  apply a.zero_at i (fun m => blow_line m bound (fine_const i))
  intro m
  obtain ⟨q,ln,tag⟩ := takes_iff.mp h m
  rw [← tag x _ (fine_const i), ((a.lines η').mp ln).1 x hx,map_zero]

theorem stage (h : F.Takes S η z) (bound : ∀ x, z x ∈ (C.line x).ball r) :
    z ∈ C.stage.ball r :=
  C.stage_ball.mpr fun x => ⟨bound x,a.compatible (bound x) (tagged h x)⟩
