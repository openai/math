module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Panel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# The ideal design

* Starting from PBH, get full rank read/write taps in order by
  selecting among echoes of finite witnessing sets. Take a long
  enough period to keep all across-period contacts out of play.
* Apply the grouping/reset construction to get ideal wiring.
* Duplicate the taps to get individual directed edges, perturbing
  for strict chronology.
* Also repeat such a design, tightening across-period hygiene.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive

open Cyl

section
variable {α V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Full rank testing. -/
private def sees (T : α → V →L[ℝ] ℝ) (A : Set α) : Prop :=
  ∀ v, (∀ a ∈ A, T a v = 0) → v = 0

/-- Taking a finite, pairwise-compatible selection of tests.
Assume full rank is available even requiring compatibility with
any finite selection. -/
private lemma select [FiniteDimensional ℝ V] (T : α → V →L[ℝ] ℝ)
    (A : Set α) (g : α → α → Prop)
    (h : ∀ (S : Set α), S.Finite → S ⊆ A →
      sees T {a ∈ A | ∀ b ∈ S, g a b ∧ g b a}) :
    ∃ S : Set α, S.Finite ∧ S ⊆ A ∧ S.Pairwise g ∧ sees T S := by
  let blind (S : Set α) := ⨅ a ∈ S, (T a).ker
  have mem v S : v ∈ blind S ↔ ∀ a ∈ S, T a v = 0 := by
    simp [blind, Submodule.mem_iInf]
  let options := {S : Set α | S.Finite ∧ S ⊆ A ∧ S.Pairwise g}
  let weight S := Module.finrank ℝ (blind S)
  obtain ⟨S, ⟨fin, sub, pair⟩, low⟩ := (measure weight).wf.has_min options
    ⟨∅, finite_empty, empty_subset _, pairwise_empty _⟩
  refine ⟨S, fin, sub, pair, ?_⟩
  intro v hv
  apply h S fin sub v
  rintro a ⟨ha, both⟩
  have dim : weight S ≤ weight (insert a S) :=
    le_of_not_gt (low (insert a S)
      ⟨fin.insert a, insert_subset ha sub,
        pairwise_insert.mpr ⟨pair, fun b hb _ => both b hb⟩⟩)
  have imp : blind (insert a S) ≤ blind S := by
    intro x hx
    exact (mem ..).2 fun _ hb => (mem ..).1 hx _ (mem_insert_of_mem _ hb)
  have eq := Submodule.eq_of_le_of_finrank_le imp dim
  have hv' : v ∈ blind (insert a S) := eq.symm ▸ (mem v S).2 hv
  exact (mem ..).1 hv' _ (mem_insert ..)

private lemma finite_tests [FiniteDimensional ℝ V] {T : α → V →L[ℝ] ℝ}
    {A : Set α} (h : sees T A) :
    ∃ S : Set α, S.Finite ∧ S ⊆ A ∧ sees T S := by
  obtain ⟨S, fin, sub, _, test⟩ := select T A (fun _ _ => True)
    (fun _ _ _ v hv => h v (fun _ ha => hv _ ⟨ha, fun _ _ => ⟨trivial, trivial⟩⟩))
  exact ⟨S, fin, sub, test⟩

end

/-! ### Choosing taps -/

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ} {p : Tap}
variable {I J : Type}

private def valid (s : Station c) (R : ℝ) : Set Tap :=
  {p | p.2.Good ∧ s.Ordinary R p.port}

private def candidates (s : Station c) (R : ℝ) (P : Set (X 4)) : Set Tap :=
  {p ∈ valid s R | ∀ x ∈ P, Before s x p.1}

omit [c.Ready] in
private lemma inside (hp : p ∈ valid s R) : p.1 ∈ tube R :=
  hp.2.1.rad.le

private def compared (s : Station c) (p q : Tap) := Comparable s p.1 q.1

namespace Base

variable (hs : Base s R)
include hs

private lemma lineup_after {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : Tap → V →L[ℝ] ℝ}
    (h : sees T (valid s R)) (f : ℕ → V ≃L[ℝ] V)
    (echo : ∀ p ∈ valid s R, ∀ i v, T (copy s i p) v = T p (f i v))
    {P : Set (X 4)} (fin : P.Finite) (insideP : P ⊆ tube R) :
    ∃ S : Set Tap, S.Finite ∧ S ⊆ candidates s R P ∧
      S.Pairwise (compared s) ∧ sees T S := by
  obtain ⟨A, finA, val, test⟩ := finite_tests h
  apply select
  intro S finS sub
  -- Pick one repetition index so large it works for every tap in A.
  have eventual : ∀ᶠ i in atTop, ∀ p ∈ A,
      (∀ x ∈ P, Before s x (copy s i p).1) ∧
      (∀ b ∈ S, Before s b.1 (copy s i p).1) := by
    apply finA.eventually_all.2
    intro p hp
    have c := inside (val hp)
    rw [eventually_and, fin.eventually_all, finS.eventually_all]
    exact ⟨fun _ hx => hs.precede_copy (insideP hx) c,
      fun _ hb => hs.precede_copy (inside (sub hb).1) c⟩
  obtain ⟨i, late⟩ := eventual.exists
  intro v hv
  rw [← map_eq_zero_iff _ (f i).injective]
  apply test
  intro p hp
  have ok := val hp
  rw [← echo p ok]
  apply hv
  refine ⟨⟨⟨ok.1, hs.ordinary_copy ok.2 i⟩, (late p hp).1⟩, ?_⟩
  intro b hb
  exact ⟨.inr ((late p hp).2 b hb), .inl ((late p hp).2 b hb)⟩

end Base

private abbrev reader (s : Station c) (p : Tap) := p.onPort s.C

private abbrev writer (s : Station c) (p : Tap) :=
  ContinuousLinearMap.apply ℝ ℝ (p.onPort s.B)

private structure Arrayed (s : Station c) (R : ℝ) (A B : Set Tap) : Prop where
  recv : A ⊆ candidates s R {0}
  send : B ⊆ candidates s R {0}
  rowA : A.Pairwise (compared s)
  rowB : B.Pairwise (compared s)
  ordered : ∀ p ∈ A, ∀ q ∈ B, Before s p.1 q.1
  mono : sees (reader s) A
  epi : sees (writer s) B

omit [c.Ready] in
private lemma read_pbh (hp : s.PBH R) : sees (reader s) (valid s R) := by
  intro v hv
  have dark : v ∈ s.inDark R :=
    Station.mem_inDark.2 (fun x d hg ho => hv (x, d) ⟨hg, ho⟩)
  rw [hp.1] at dark
  exact Submodule.mem_bot ℝ |>.mp dark

omit [c.Ready] in
private lemma write_pbh (hp : s.PBH R) : sees (writer s) (valid s R) := by
  intro v hv
  have dark : v ∈ s.outDark R :=
    Station.mem_outDark.2 (fun x d hg ho => hv (x, d) ⟨hg, ho⟩)
  rw [hp.2] at dark
  exact Submodule.mem_bot ℝ |>.mp dark

private lemma Base.array (hs : Base s R) (hp : s.PBH R) :
    ∃ (A B : Set Tap), A.Finite ∧ B.Finite ∧ Arrayed s R A B := by
  let := hs.system.finite
  obtain ⟨A, fa, ha, pa, hmono⟩ :=
    hs.lineup_after (read_pbh hp) (power s) (fun _ hv => hs.C_copy hv.2)
      (finite_singleton 0) (singleton_subset_iff.mpr hs.zero)
  let P := insert 0 (Prod.fst '' A)
  have fin : P.Finite := (fa.image _).insert 0
  have ok : P ⊆ tube R :=
    insert_subset hs.zero (image_subset_iff.mpr fun _ h => inside (ha h).1)
  let f i := (power s i).arrowCongr (.refl ℝ ℝ)
  have echo (p) (hp' : p ∈ valid s R) (i) (v) :
      writer s (copy s i p) v = writer s p (f i v) := by
    change v _ = _
    rw [hs.B_copy hp'.2]
    rfl
  obtain ⟨B, fb, hb, pb, hepi⟩ := hs.lineup_after (write_pbh hp) f echo fin ok
  refine ⟨A, B, fa, fb, ha, ?_, pa, pb, ?_, hmono, hepi⟩
  · intro p h
    exact ⟨(hb h).1, by simpa using (hb h).2 0 (mem_insert ..)⟩
  · intro p hp' q hq
    exact (hb hq).2 _ (mem_insert_of_mem _ (mem_image_of_mem _ hp'))

private lemma onto_of_dual {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F)
    (h : ∀ v : F →L[ℝ] ℝ, (∀ x, v (L x) = 0) → v = 0) :
    Function.Surjective L := by
  change Function.Surjective L.toLinearMap
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro v hv
  rw [← map_eq_zero_iff _ LinearMap.toContinuousLinearMap.injective]
  exact h _ (fun x => DFunLike.congr_fun hv x)

/-! ### Rank in a short cell -/

namespace Base
variable (hs : Base s R) {A B : Set Tap}
include hs

private lemma eventual_row (fin : A.Finite)
    (h : A ⊆ candidates s R {0}) (pair : A.Pairwise (compared s)) :
    ∀ᶠ m in atTop, Row (s.tile m) R (Subtype.val : A → Tap) := by
  have ok : ∀ᶠ m in atTop, ∀ p ∈ A, Placed (s.tile m) R p :=
    fin.eventually_all.2 fun p hp =>
      hs.eventual_placed (h hp).1.1 (h hp).1.2 ((h hp).2 _ rfl)
  exact ok.mono fun _ hm => ⟨fun p => hm p p.2, fun {p q} ne =>
    pair p.2 q.2 (fun e => ne (Subtype.ext e))⟩

private lemma eventual_layout (fa : A.Finite) (fb : B.Finite) (h : Arrayed s R A B) :
    ∀ᶠ m in atTop, Layout (s.tile m) R
      (Subtype.val : A → Tap) (Subtype.val : B → Tap) := by
  have ok : ∀ᶠ m in atTop, ∀ p ∈ A, ∀ q ∈ B, Clean (s.tile m) False p q :=
    fa.eventually_all.2 fun p hp => fb.eventually_all.2 fun q hq =>
      hs.eventual_clean (h.recv hp).1.2 (h.send hq).1.2 (h.ordered p hp q hq)
  exact (((hs.eventual_row fa h.recv h.rowA).and (hs.eventual_row fb h.send h.rowB)).and
    ok).mono fun _ t => ⟨t.1.1, t.1.2, fun p q => t.2 _ p.2 _ q.2⟩

private lemma layout_full (h : Arrayed s R A B) [Fintype A] [Fintype B]
    {m : ℕ} (hm : 0 < m) (base : Base (s.tile m) R)
    (hl : Layout (s.tile m) R (Subtype.val : A → Tap) (Subtype.val : B → Tap)) :
    Full (s.tile m) R (Subtype.val : A → Tap) (Subtype.val : B → Tap) := by
  obtain ⟨e, t⟩ := hs.good.tiles hs.lobby hm
  refine ⟨hl, fun p q => (h.ordered _ p.2 _ q.2).time, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    intro hx
    rw [map_eq_zero_iff _ e.injective]
    apply h.mono
    intro p hp
    have u := congrFun hx ⟨p, hp⟩
    rw [hear_apply, hs.C_tile t (h.recv hp).1.2] at u
    exact u
  · let := base.system.finite
    apply onto_of_dual
    intro v hv
    rw [← map_eq_zero_iff _ (e.symm.arrowCongr (.refl ℝ ℝ)).injective]
    apply h.epi
    intro q hq
    have u := hv (unit ⟨q, hq⟩)
    rw [send_unit, hs.B_tile t (h.send hq).1.2] at u
    exact u

end Base

/-- Find a period with a full-rank layout. -/
theorem detect (hs : Base s R) (hp : s.PBH R) :
    ∃ (t : Station c), Base t R ∧ t.v = s.v ∧
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
        (p : I → Tap) (q : J → Tap), Full t R p q := by
  obtain ⟨A, B, fa, fb, h⟩ := hs.array hp
  obtain ⟨m, hm, base, hl⟩ := hs.tile_often (hs.eventual_layout fa fb h)
  let := fa.fintype
  let := fb.fintype
  exact ⟨_, base, rfl, A, B, inferInstance, inferInstance, _, _, hs.layout_full h hm base hl⟩

/-! ### Ideal reset -/

variable [Fintype I] [Fintype J]

private lemma Base.kit (hs : Base s R) {p : I → Tap} {q : J → Tap}
    (hp : Full s R p q) :
    Nonempty ((panel s noSkip p q).Kit) := by
  refine Net.kit_exists ?_ hp.mono hp.onto
  apply ContinuousLinearMap.ext
  apply matrix_ext
  intro j
  funext i
  rw [entry_all]
  exact hs.early (hp.receivers.placed i).ordinary (hp.senders.placed j).ordinary
    (hp.early i j)

/-- Find a period and a wiring that succeeds. -/
theorem cancel (hs : Base s R) {p : I → Tap} {q : J → Tap} (hp : Full s R p q) :
    ∃ (t : Station c), Base t R ∧ t.v = s.v ∧
      ∃ (I' J' : Type) (_ : Fintype I') (_ : Fintype J')
        (p : I' → Tap) (q : J' → Tap) (F : Wiring I' J'), Ideal t R p q F := by
  obtain ⟨k⟩ := hs.kit hp
  obtain ⟨_, ha, hd⟩ := hs.panel_decay (skip := noSkip)
    hp.receivers.placed hp.senders.placed hp.clean
  obtain ⟨m, hm, base, hc⟩ := hs.tile_often (k.estimate ha hd)
  obtain ⟨_, t⟩ := hs.good.tiles hs.lobby hm
  refine ⟨_, base, rfl, _, _, inferInstance, inferInstance, _, _, k.wiring m,
    hs.rack_layout hp.toLayout m, ?_, k.wiring_success (hs.panel_grouped t hm hp.toLayout) hc⟩
  rintro ⟨r, i⟩ ⟨u, j⟩ ne
  rcases lt_trichotomy r u with lt | rfl | lt
  · exact (hs.copy_gap (hp.receivers.placed i) (hp.senders.placed j) lt).time
  · dsimp only [rack]
    rw [copy_time, copy_time]
    exact add_lt_add_left (hp.early i j) _
  · exact (ne (k.forward u r lt i j)).elim

/-! ### Separating edges -/

namespace Base
variable (hs : Base s R)
include hs

private lemma persist {p q : I → Tap} {u v : ℋ (I → Tap)}
    (hp : ∀ i, Placed s R (p i)) (hq : ∀ j, Placed s R (q j))
    (hc : ∀ i j, Clean s False (p i) (q j))
    (early : ∀ i, (p i).time < (q i).time)
    {g : I → ℝ} (win : (panel s noSkip p q).Success (diagonal g))
    (hu : ∀ i, Cv (u i) (p i)) (hv : ∀ i, Cv (v i) (q i))
    (ru : Ev (Row s R u)) (rv : Ev (Row s R v)) :
    Ev (Edges s R u v g) := by
  have w : Ev ((panel s noSkip u v).Success (diagonal g)) :=
    win.open (hs.panel_approaches hp hq hc hu hv) cv_const
  have l : Ev (∀ i j, Clean s False (u i) (v j)) := by
    simp only [Ev.forall_finite]
    exact fun i j => hs.clean (hp i) (hq j) (hc i j) (hu i) (hv j)
  have lt : Ev (∀ i, (u i).time < (v i).time) := by
    rw [Ev.forall_finite]
    intro i
    exact (Tap.cv_time (hu i)).eventually_lt (Tap.cv_time (hv i)) (early i)
  evt [ru, rv, l, lt, w]
  exact ⟨⟨ru, rv, l⟩, lt, w⟩

lemma persist_edges {p q : I → Tap} {g : I → ℝ} (h : Edges s R p q g)
    {u v : ℋ (I → Tap)} (hu : ∀ i, Cv (u i) (p i)) (hv : ∀ i, Cv (v i) (q i))
    (gu : ∀ i, Ev (u i).2.Good) (gv : ∀ i, Ev (v i).2.Good) :
    Ev (Edges s R u v g) :=
  hs.persist h.receivers.placed h.senders.placed h.clean h.early h.success hu hv
    (hs.row h.receivers hu gu) (hs.row h.senders hv gv)

omit [Fintype I] in
private lemma separate {p : I → Tap} (h : Row s R p) (f : J → I) :
    ∃ u : ℋ (J → Tap), (∀ j, Cv (u j) (p (f j))) ∧ Ev (Row s R u) := by
  obtain ⟨δ, hδ, pos⟩ := exists_pos_cv_zero
  let i (j : J) : ℝ := ((Fintype.equivFin J j).val : ℝ)
  have inj : Function.Injective i :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin J).injective)
  let u : ℋ (J → Tap) := fun j => (p (f j)).shift (i j * δ)
  have cv j : Cv (u j) (p (f j)) := by
    have z : Cv (i j * δ) 0 := by simpa only [mul_zero] using hδ.const_mul (i j)
    have z' := Cv.post (z.prodMk_nhds (cv_const (a := (0 : X 3)))) X.continuous_cons.continuousAt
    rw [← Tap.shift_zero (p (f j))]
    exact (z'.const_add _).prodMk_nhds cv_const
  have place j := h.placed (f j)
  refine ⟨u, cv, row_ev (fun j => hs.placed (place j) (cv j) (Ev.all (place j).good)) ?_⟩
  intro j k ne
  by_cases e : f j = f k
  · evt [pos]
    dsimp only [u]
    rw [e]
    rcases (inj.ne ne).lt_or_gt with lt | lt
    · exact .inl (hs.vertical (place k).mem (mul_lt_mul_of_pos_right lt pos))
    · exact .inr (hs.vertical (place k).mem (mul_lt_mul_of_pos_right lt pos))
  · exact hs.comparable_persist (h.distinct e) (place j).mem (place k).mem
      (cv j).fst_nhds (cv k).fst_nhds

end Base

/-- Give each wire its own fresh endpoints. -/
theorem splitEdges (hs : Base s R) {p : I → Tap} {q : J → Tap} {F : Wiring I J}
    (h : Ideal s R p q F) :
    ∃ (E : Type) (_ : Fintype E) (p q : E → Tap), ∃ g, Edges s R p q g := by
  obtain ⟨E, inst, r, t, g, hg, eq⟩ := diagonalize F
  refine ⟨E, inst, ?_⟩
  have win : (panel s noSkip (p ∘ r) (q ∘ t)).Success (diagonal g) :=
    (hs.index_change h.receivers.placed h.senders.placed h.clean r t noSkip
      (fun _ _ => rfl) eq).mp h.success
  obtain ⟨u, hu, ru⟩ := hs.separate h.receivers r
  obtain ⟨v, hv, rv⟩ := hs.separate h.senders t
  have success := hs.persist (p := p ∘ r) (q := q ∘ t) (fun _ => h.receivers.placed _)
    (fun _ => h.senders.placed _) (fun _ _ => h.clean _ _)
    (fun i => h.forward _ _ (hg i)) win hu hv ru rv
  apply Ev.const_iff.mp
  evt [success]
  exact ⟨_, _, _, success⟩

/-! ### Repeating the ideal layout -/

namespace Base

variable (hs : Base s R) {m : ℕ}
include hs

lemma rack_edges {p q : I → Tap} {g : I → ℝ}
    (h : Edges s R p q g) (hm : 0 < m) :
    Edges (s.tile m) R (rack s m p) (rack s m q) (fun a => g a.2) := by
  obtain ⟨_, t⟩ := hs.good.tiles hs.lobby hm
  refine ⟨hs.rack_layout h.toLayout m, ?_,
    (hs.panel_grouped t hm h.toLayout).repeat_diagonal h.success⟩
  intro a
  dsimp only [rack]
  rw [copy_time, copy_time]
  exact add_lt_add_left (h.early _) _

private def stretch (s : Station c) (m : ℕ) (p : Pin I → Tap) :
    Pin (Fin m × I) → Tap :=
  rack s m p ∘ Equiv.prodAssoc ..

variable {p : Pin I → Tap} {g : I → ℝ}

private lemma rack_ladder (h : Ladder s R p g) (hm : 0 < m) :
    Ladder (s.tile m) R (stretch s m p) (fun a => g a.2) where
  row := (hs.rack_row h.row m).restrict _ (Equiv.prodAssoc ..).injective
  edges := hs.rack_edges h.edges hm
  triple a := hs.copy_triple (h.row.placed _) (h.row.placed _) (h.row.placed _)
    (h.triple a.2) m a.1

end Base

/-- Any one segment of the ladder is internally clean (except
the desired two contacts within a period). -/
@[expose] def Tight (s : Station c) (p : Pin I → Tap) : Prop :=
  ∀ x y : Pin I, x.1 = y.1 → Clean s (mute x y) (p x) (p y)

namespace Base

variable {p : Pin I → Tap} {g : I → ℝ}

omit [c.Ready] in
lemma ladder_order (h : Ladder s R p g) (i : I) :
    StrictMono (fun j => (p (i, j)).time) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  fin_cases j
  · exact (h.triple i).first.time
  · exact (h.triple i).second.time

private lemma tight (hs : Base s R) (h : Ladder s R p g)
    (remote : ∀ (i : I) (j k : Fin 3) (n : ℕ), 0 < n →
      ¬ s.Contact (p (i, k)).port ((p (i, j)).port.shift (n*s.L))) :
    Tight s p := by
  rintro ⟨i, j⟩ ⟨i', k⟩ e
  change i = i' at e
  subst i'
  refine ⟨fun nm => h.row.distinct (fun eq => nm (.inl eq)), ?_, remote i j k⟩
  intro nm
  rcases lt_trichotomy j k with lt | rfl | lt
  · exact hs.no_back (h.row.placed _) (h.row.placed _) (ladder_order h i lt)
  · exact (nm (.inl rfl)).elim
  · have ne : j.val ≠ k.val+1 := fun he => nm (.inr ⟨rfl, he⟩)
    have ej : j = 2 := by omega
    have ek : k = 0 := by omega
    rw [ej, ek]
    exact (h.triple i).ac

/-- Repeat the design to make each triple internally clean. -/
theorem tighten (hs : Base s R) (h : Ladder s R p g) :
    ∃ (t : Station c), Base t R ∧ t.v = s.v ∧
      ∃ (E : Type) (_ : Fintype E) (q : Pin E → Tap),
        ∃ b, Ladder t R q b ∧ Tight t q := by
  have rem : ∀ᶠ m in atTop, ∀ x y : Pin I, ∀ i n : ℕ, 0 < n →
      ¬ (s.tile m).Contact (copy s i (p y)).port
        ((copy s i (p x)).port.shift (n*(s.tile m).L)) :=
    eventually_all.mpr fun x => eventually_all.mpr fun y =>
      hs.remote_copy (h.row.placed x).ordinary (h.row.placed y).ordinary
  obtain ⟨m, hm, ht, r⟩ := hs.tile_often rem
  have hl := hs.rack_ladder h hm
  refine ⟨_, ht, rfl, Fin m × I, inferInstance, _, _, hl, ht.tight hl ?_⟩
  intro i j k
  exact r (i.2, j) (i.2, k) i.1

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
