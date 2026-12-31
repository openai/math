module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathFlightClearance

/-!
# Axis layout

* A playlist: continuous choice of directions
* Duets: contacts and exclusions
* Slot arrangement

This file + `Detune`: geometry of PRS IV.B (geometric parts). We relay across an echo via
**cycles** of ports instead of self-contact after one period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions

/-!
# A playlist of directions

Continuous selection of slots for PRS IV. We approximate directions while avoiding
poles and unintended contacts (for each slot, these exclude finitely many directions,
once earlier slots are settled).

* Over an interval, open condition with path-connected fibers: can extend a
  choice continuously. Here fibers are open convex minus parts of finitely many lines.
* Apply this slot-by-slot in a roster with exclusions of this kind.
* Induct over the legs of a schedule, extending the playlist.
-/

section
namespace PRS.Layout
open Set Filter
open scoped Topology

/-! ## Sets admitting paths -/

/-- Only finitely many directions. -/
def Thin (P : V 3 → Prop) : Prop := (dir '' {x | P x}).Finite

variable {P Q : V 3 → Prop}

lemma Thin.mono (h : Thin P) (h' : ∀ x, Q x → P x) : Thin Q :=
  h.subset (image_mono fun x => h' x)

lemma Thin.or (h : Thin P) (h' : Thin Q) : Thin (fun x => P x ∨ Q x) := by
  unfold Thin
  rw [ofPred_or, image_union]
  exact h.union h'

lemma thin_exists {ι : Type*} [Finite ι] {S : ι → V 3 → Prop}
    (h : ∀ i, Thin (S i)) : Thin (fun x => ∃ i, S i x) := by
  unfold Thin
  rw [ofPred_exists, image_iUnion]
  exact finite_iUnion h

lemma thin_one (h : ∀ x y, P x → P y → dir x = dir y) : Thin P := by
  apply Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact h x y hx hy

lemma thin_void (h : ∀ x, ¬P x) : Thin P := thin_one fun x _ hx => (h x hx).elim

private lemma off_planes (f : Bool → V 3) :
    Dense ((Submodule.span ℝ (range f) : Set (V 3))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
  intro h
  have t := finrank_range_le_card (R := ℝ) f
  rw [Set.finrank, Submodule.eq_top_of_nonempty_interior' _ h] at t
  simp [V] at t

private lemma Thin.dodge {ι : Type*} [Finite ι] (h : Thin P)
    {U : Set (V 3)} (ho : IsOpen U) (hne : U.Nonempty) (x : ι → V 3) :
    ∃ z ∈ U, ∀ i a b, b ≠ (0 : ℝ) → ¬ P ((a:ℝ) • x i + b • z) := by
  let s := dir '' {x | P x}
  have := h.fintype
  let K (j : ι × s) := Submodule.span ℝ (range fun b : Bool => if b then x j.1 else j.2.val)
  have hd : Dense (⋂ j, ((K j : Set (V 3)))ᶜ) :=
    dense_iInter_of_isOpen (fun j => (K j).closed_of_finiteDimensional.isOpen_compl)
      (fun _ => off_planes _)
  obtain ⟨z, hz, hK⟩ := hd.inter_open_nonempty U ho hne
  refine ⟨z, hz, ?_⟩
  intro i a b hb hp
  let y := a • x i + b • z
  let j : ι × s := (i, ⟨dir y, mem_image_of_mem _ hp⟩)
  have hx : x i ∈ K j := Submodule.subset_span ⟨true, rfl⟩
  have hy : y ∈ K j := by
    rw [← rad_smul_dir y]
    exact (K j).smul_mem _ (Submodule.subset_span ⟨false, rfl⟩)
  have H := (K j).sub_mem hy ((K j).smul_mem a hx)
  rw [show y = _ from rfl, add_sub_cancel_left] at H
  exact mem_iInter.mp hK j (((K j).smul_mem_iff hb).mp H)

def Silk (P : V 3 → Prop) : Prop :=
  ∃ U : Set (V 3), IsOpen U ∧ U.Nonempty ∧ Convex ℝ U ∧
    (∀ x, P x → x ∈ U) ∧ Thin fun x => x ∈ U ∧ ¬P x

lemma Silk.weave (hs : Silk P) (hp : ∀ x, Q x → P x)
    (ht : Thin fun x => P x ∧ ¬Q x) : Silk Q := by
  obtain ⟨U, ho, he, hc, hsub, h⟩ := hs
  refine ⟨U, ho, he, hc, fun x h => hsub x (hp x h), (h.or ht).mono ?_⟩
  rintro x ⟨hx, hn⟩
  by_cases h : P x
  · exact .inr ⟨h, hn⟩
  exact .inl ⟨hx, h⟩

lemma Silk.conn (hs : Silk P) : IsPathConnected {x | P x} := by
  obtain ⟨U, ho, he, hc, hsub, h⟩ := hs
  obtain ⟨x, hx, h'⟩ := h.dodge ho he (fun _ : Unit => 0)
  have xm : P x := by simpa [hx] using h' () 0 1 one_ne_zero
  refine ⟨x, xm, ?_⟩
  intro y ym
  let a (b : Bool) := if b then x else y
  have hm : ∀ b, P (a b) := by
    rintro (_ | _)
    · exact ym
    · exact xm
  obtain ⟨z, hz, H⟩ := h.dodge ho he a
  suffices g : ∀ b, JoinedIn {x | P x} (a b) z from (g true).trans (g false).symm
  intro b
  apply JoinedIn.of_segment_subset
  rintro _ ⟨c, d, hc', hd, e, rfl⟩
  by_cases d0 : d = 0
  · subst d
    rw [add_zero] at e
    simpa [e] using hm b
  by_contra Hn
  exact H b c d d0 ⟨hc (hsub _ (hm b)) hz hc' hd e, Hn⟩

open scoped unitInterval

lemma select_section {X : Type*} [TopologicalSpace X] {R : I → X → Prop}
    (ho : IsOpen {z : I × X | R z.1 z.2}) (hc : ∀ s, IsPathConnected {x | R s x})
    {x : X} (hx : R 0 x) :
    ∃ f : I → X, Continuous f ∧ f 0 = x ∧ ∀ s, R s (f s) := by
  let c (y : X) := {s | R s y}
  have oc : ∀ y, IsOpen (c y) := fun _ =>
    ho.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨t, t0, mono, ⟨N, hN⟩, covers⟩ := exists_monotone_Icc_subset_open_cover_unitInterval oc
    (fun s _ => by obtain ⟨y, h, _⟩ := hc s; exact mem_iUnion.mpr ⟨y, h⟩)
  suffices g : ∀ n, ∃ f : I → X, Continuous f ∧ f 0 = x ∧ ∀ s ≤ t n, R s (f s) by
    obtain ⟨f, hf, h0, hm⟩ := g N
    rw [hN N le_rfl] at hm
    exact ⟨f, hf, h0, fun s => hm s s.2.2⟩
  intro n
  induction n with
  | zero =>
    rw [t0]
    exact ⟨_, continuous_const, rfl, fun s hs => by rw [le_antisymm hs s.2.1]; exact hx⟩
  | succ n ih =>
    obtain ⟨f, hf, h0, hm⟩ := ih
    obtain ⟨y, hy⟩ := covers n
    obtain ⟨γ, hγ⟩ := (hc (t n)).joinedIn _ (hm _ le_rfl) y
      (hy (left_mem_Icc.mpr (mono n.le_succ)))
    obtain ⟨U, W, ou, _, ut, wγ, H⟩ := generalized_tube_lemma
      (isCompact_singleton (x := t n)) (isCompact_range γ.continuous) ho (by
        rintro ⟨_, _⟩ ⟨e, ⟨u, rfl⟩⟩
        cases e
        exact hγ u)
    obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp ou (t n) (ut rfl)
    refine ⟨fun s => if s ≤ t n then f s else γ.extend (dist s (t n) / ε), ?_, ?_, ?_⟩
    · exact hf.if_le (by fun_prop) continuous_id' continuous_const (by rintro _ rfl; simp)
    · simp only [ite_eq_left (show 0 ≤ t n from (t n).2.1), h0]
    intro s hs
    dsimp only
    split_ifs with hle
    · exact hm s hle
    rcases lt_or_ge (dist s (t n)) ε with h | h
    · apply H (a := (s, _))
      exact ⟨hU h, wγ (by rw [← γ.extend_range]; exact mem_range_self _)⟩
    rw [γ.extend_of_one_le ((one_le_div hε).mpr h)]
    exact hy ⟨(not_le.mp hle).le, hs⟩

/-! ## Assembly -/

/-- Constraints for assigning one direction variable to each unit (up to echoes).
Unary constraints will govern duets individually and binary constraints pairwise compatibility. -/
structure Diagram where
  cell : UnitID → V 3 → Prop
  bond : UnitID → V 3 → UnitID → V 3 → Prop

variable {L : I → Diagram} {p n : ℕ}

/-- Solvable diagrams along a leg. Open constraints, with codimension-two
exclusions; distant pairs automatically compatible. -/
structure Tuned (L : I → Diagram) (n p : ℕ) : Prop where
  pos : 0 < p
  cell_open {i : UnitID} : i.Active n → IsOpen {z : I × V 3 | (L z.1).cell i z.2}
  silk (s) {i : UnitID} : i.Active n → Silk ((L s).cell i)
  pair_open {i j : UnitID} : i.Active n → j.Active n → i ≠ j →
    IsOpen {z : I × V 3 × V 3 |
      (L z.1).cell i z.2.1 ∧ (L z.1).cell j z.2.2 ∧ (L z.1).bond i z.2.1 j z.2.2}
  sparse (s) {i j : UnitID} : i.Active n → j.Active n → i ≠ j →
    ∀ y, (L s).cell j y → Thin (fun x => (L s).cell i x ∧ ¬(L s).bond i x j y)
  flip {s i j x y} : (L s).bond i x j y → (L s).bond j y i x
  far {s} {i j : UnitID} {x y} : i.Active n → j.Active n → (L s).cell i x → (L s).cell j y →
    (p : ℤ) ≤ |j.slot - i.slot| → (L s).bond i x j y
  cell_echo {s} {i : UnitID} {x} : i.Active n → (L s).cell i x → ∀ k : ℤ,
    (L s).cell (i.shift (k * p)) x
  bond_echo {s} {i j : UnitID} {x y} :
    i.Active n → j.Active n → (L s).cell i x → (L s).cell j y →
    (L s).bond i x j y → ∀ k : ℤ, (L s).bond (i.shift (k * p)) x (j.shift (k * p)) y

structure Play (d : Diagram) (p : ℕ) (D : UnitID → Prop) (f : UnitID → V 3) : Prop where
  cell {i} : D i → d.cell i (f i)
  bond {i j} : D i → D j → i ≠ j → d.bond i (f i) j (f j)
  echo {i} : D i → ∀ k : ℤ, f (i.shift (k * p)) = f i

namespace Tuned
variable {a : UnitID → V 3} {f : I → UnitID → V 3} {D : UnitID → Prop}

structure Playing (L : I → Diagram) (n p : ℕ) (a : UnitID → V 3)
    (D : UnitID → Prop) (f : I → UnitID → V 3) : Prop where
  play (s) : Play (L s) p D (f s)
  cont {i} : D i → Continuous fun s => f s i
  start {i} : D i → i.cycle < n → f 0 i = a i

private lemma local_finite (i : UnitID) (n p : ℕ) :
    {j : UnitID | j.Active n ∧ |j.slot - i.slot| < (p : ℤ)}.Finite := by
  let v (j : UnitID) := ((j.cycle, j.slot), j.half, j.origin, j.sib)
  let Y := ((Iic n) ×ˢ Ioo (i.slot - p) (i.slot + p)) ×ˢ (univ : Set (Bool × Bool × Bool))
  have h : Y.Finite := ((finite_Iic _).prod (finite_Ioo ..)).prod finite_univ
  have vi : Function.Injective v := by
    rintro ⟨⟨_, _, _⟩, _, _⟩ ⟨⟨_, _, _⟩, _, _⟩ e
    cases e; rfl
  refine (h.preimage vi.injOn).subset ?_
  rintro j ⟨hj, t⟩
  refine ⟨⟨hj, ?_⟩, trivial⟩
  rw [abs_lt] at t
  change _ < j.slot ∧ j.slot < _
  omega

/-! The induction step: fill in a direction for one representative `i`.
At the initial endpoint its value may be prescribed. `hfirst` makes sure we
didn't add a new cycle first that could conflict with a prescription. -/

private lemma add_path (H : Tuned L n p)
    (ha : Play (L 0) p (fun i => i.cycle < n) a)
    (h : Playing L n p a D f) (hd : ∀ j, D j → j.Active n)
    {i : UnitID} (hi : i.Active n) (hf : ¬D i)
    (hfirst : i.cycle < n → ∀ j, D j → j.cycle < n) :
    ∃ g : I → V 3, Continuous g ∧ (i.cycle < n → g 0 = a i) ∧ ∀ s,
      (L s).cell i (g s) ∧ ∀ j, D j → (L s).bond i (g s) j (f s j) := by
  let E := {j | D j ∧ |j.slot - i.slot| < (p : ℤ)}
  have hE : E.Finite := (local_finite i n p).subset fun j e => ⟨hd j e.1, e.2⟩
  have := hE.fintype
  have he (j : E) : D j := j.2.1
  have ne (j : E) : i ≠ j := fun e => hf (by rw [e]; exact he j)
  let R (s : I) (x : V 3) := (L s).cell i x ∧ ∀ j : E, (L s).bond i x j (f s j)
  have conn (s) : IsPathConnected {x | R s x} := by
    refine ((H.silk s hi).weave (Q := R s) (fun _ h => h.1) ?_).conn
    refine (thin_exists fun j => H.sparse s hi (hd _ (he j)) (ne j) _
      ((h.play s).cell (he j))).mono ?_
    rintro x ⟨hc, hn⟩
    obtain ⟨j, hj⟩ := not_forall.mp (mt (And.intro hc) hn)
    exact ⟨j, hc, hj⟩
  have op : IsOpen {z : I × V 3 | R z.1 z.2} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨c, b⟩
    refine Filter.inter_mem ((H.cell_open hi).mem_nhds c) ?_
    change ∀ᶠ z in 𝓝 z, ∀ j : E, (L z.1).bond i z.2 j (f z.1 j)
    refine eventually_all.mpr fun j => ?_
    have C := (h.cont (he j)).comp (continuous_fst (Y := V 3))
    have O := (H.pair_open hi (hd _ (he j)) (ne j)).preimage
      (continuous_fst.prodMk (continuous_snd.prodMk C))
    exact mem_of_superset (O.mem_nhds (show z ∈ _ from
      ⟨c, (h.play _).cell (he j), b j⟩)) (fun _ m => m.2.2)
  obtain ⟨x, hx, xi⟩ : ∃ x, R 0 x ∧ (i.cycle < n → x = a i) := by
    by_cases e : i.cycle < n
    · refine ⟨_, ⟨ha.cell e, fun j => ?_⟩, fun _ => rfl⟩
      have ej := hfirst e _ (he j)
      rw [h.start (he j) ej]
      exact ha.bond e ej (ne j)
    obtain ⟨x, hx, _⟩ := conn 0
    exact ⟨x, hx, fun t => (e t).elim⟩
  obtain ⟨g, c, gx, v⟩ := select_section op conn hx
  refine ⟨g, c, gx ▸ xi, fun s => ⟨(v s).1, fun j hj => ?_⟩⟩
  rcases lt_or_ge |j.slot - i.slot| (p : ℤ) with t | t
  · exact (v s).2 ⟨j, hj, t⟩
  exact H.far hi (hd j hj) (v s).1 ((h.play s).cell hj) t

private lemma apart {i j : UnitID} (hp : 0 < p) (e : i.reduce p = j.reduce p) (ne : i ≠ j) :
    (p : ℤ) ≤ |j.slot - i.slot| := by
  have r : i.epoch p ≠ j.epoch p := by
    intro a
    apply ne
    rw [← i.shift_reduce p, e, a, UnitID.shift_reduce]
  have h : (1 : ℤ) ≤ |j.epoch p - i.epoch p| := by rw [abs_eq_max_neg]; omega
  have x (i : UnitID) : i.slot = (i.reduce p).slot + i.epoch p * p :=
    (congrArg (fun j : UnitID => j.toTag.slot) (i.shift_reduce p)).symm
  rw [x i, x j, e, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos (Int.natCast_pos.mpr hp)]
  exact le_mul_of_one_le_left (by positivity) h

private lemma grow (H : Tuned L n p)
    (ha : Play (L 0) p (fun i => i.cycle < n) a)
    (h : Playing L n p a D f) (hd : ∀ j, D j → j.Active n)
    {i : UnitID} (hi : i.Active n) (hf : ¬D i)
    (hfirst : i.cycle < n → ∀ j, D j → j.cycle < n)
    (hd' : ∀ j, D j → ∀ k : ℤ, D (j.shift (k * p))) :
    ∃ F, Playing L n p a (fun j => j.reduce p = i ∨ D j) F := by
  obtain ⟨g, c, g0, hg⟩ := H.add_path ha h hd hi hf hfirst
  let F (s : I) (j : UnitID) := if j.reduce p = i then g s else f s j
  have up {j : UnitID} (e : j.reduce p = i) : j.Active n := by rwa [← e] at hi
  have fresh {j : UnitID} (e : j.reduce p = i) : i.shift (j.epoch p * p) = j := by
    rw [← e, UnitID.shift_reduce]
  refine ⟨F, fun s => ?_, ?_, ?_⟩
  · have cel {j : UnitID} (e : j.reduce p = i) : (L s).cell j (g s) := by
      simpa only [fresh e] using H.cell_echo hi (hg s).1 (j.epoch p)
    have edge {j l : UnitID} (e : j.reduce p = i) (dl : D l) :
        (L s).bond j (g s) l (f s l) := by
      have dt := hd' l dl (-(j.epoch p))
      have b := H.bond_echo hi (hd _ dt) (hg s).1 ((h.play s).cell dt)
        ((hg s).2 _ dt) (j.epoch p)
      rw [fresh e, (h.play s).echo dl, ← UnitID.shift_add, neg_mul, neg_add_cancel,
        UnitID.shift_zero] at b
      exact b
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      dsimp only [F]
      split_ifs with e
      · exact cel e
      exact (h.play s).cell (Or.resolve_left hj e)
    · intro j l hj hl ne
      dsimp only [F]
      split_ifs with e r r
      · exact H.far (up e) (up r) (cel e) (cel r) (apart H.pos (e.trans r.symm) ne)
      · exact edge e (Or.resolve_left hl r)
      · exact H.flip (edge r (Or.resolve_left hj e))
      · exact (h.play s).bond (Or.resolve_left hj e) (Or.resolve_left hl r) ne
    · intro j hj k
      simp only [F, UnitID.reduce_shift_mul]
      split_ifs with e
      · rfl
      exact (h.play s).echo (Or.resolve_left hj e) k
  · intro j hj
    dsimp only [F]
    split_ifs with e
    · exact c
    exact h.cont (Or.resolve_left hj e)
  · intro j hj dj
    dsimp only [F]
    split_ifs with e
    · have di : i.cycle < n := by rw [← e]; exact dj
      rw [g0 di, ← fresh e, ha.echo (i := i) di]
    exact h.start (Or.resolve_left hj e) dj

lemma leg (H : Tuned L n p) (ha : Play (L 0) p (fun i => i.cycle < n) a) :
    ∃ F, Playing L n p a (fun i => i.Active n) F := by
  suffices g : ∀ E : Finset UnitID, E ⊆ UnitID.roster n p →
      ∃ F, Playing L n p a (fun i => i.reduce p ∈ E) F by
    simpa only [UnitID.mem_roster, UnitID.reduce_home _ H.pos, and_true]
      using! g _ Finset.Subset.rfl
  intro E
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    intro he
    rcases E.eq_empty_or_nonempty with rfl | ne
    · exact ⟨0, fun _ => ⟨by simp, by simp, by simp⟩, by simp, by simp⟩
    obtain ⟨i, hi, top⟩ := E.exists_max_image (fun i => i.cycle) ne
    obtain ⟨act, home⟩ := UnitID.mem_roster.mp (he hi)
    obtain ⟨f, h⟩ := ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans he)
    rw [← Finset.insert_erase hi]
    simp only [Finset.mem_insert]
    refine H.grow ha h (fun _ d =>
      (UnitID.mem_roster.mp (he (Finset.mem_of_mem_erase d))).1) act ?_ ?_ ?_
    · simp [UnitID.reduce_eq home]
    · exact fun t j d => lt_of_le_of_lt (top (j.reduce p) (Finset.mem_of_mem_erase d)) t
    · intro j d k; simpa only [UnitID.reduce_shift_mul] using d

end Tuned

structure Series (S : Schedule) (B : ℕ → I → Diagram) : Prop where
  tuned (n : ℕ) : Tuned (B n) n (S.ticks n)
  cell_join (n : ℕ) {i : UnitID} {x} : i.Active n → (B n 1).cell i x → (B (n + 1) 0).cell i x
  bond_join (n : ℕ) {i j : UnitID} {x y} : i.Active n → j.Active n →
    (B n 1).bond i x j y → (B (n + 1) 0).bond i x j y

lemma multiples {p q : ℕ} (h : p ∣ q) (k : ℤ) : ∃ l : ℤ, k * q = l * p := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨k * a, by push_cast; ring⟩

variable {S : Schedule} {B : ℕ → I → Diagram}

lemma Series.playlist (H : Series S B) : ∃ f : Cards (V 3), Cards.Match f S (fun _ => id) ∧
    ∀ n s, Play (B n s) (S.ticks n) (fun i => i.Active n) (f n s) := by
  let Seed (n : ℕ) := {a // Play (B n 0) (S.ticks n) (fun i => i.cycle < n) a}
  choose F h using (fun n (a : Seed n) => (H.tuned n).leg a.2)
  have step (n : ℕ) (a : Seed n) :
      Play (B (n + 1) 0) (S.ticks (n + 1)) (fun i => i.cycle < n + 1) (F n a 1) := by
    have p := (h n a).play 1
    have c : (fun i : UnitID => i.cycle < n + 1) = fun i => i.Active n := by
      funext i; exact propext Nat.lt_succ_iff
    rw [c]
    refine ⟨fun hi => H.cell_join _ hi (p.cell hi),
      fun hi hj ne => H.bond_join _ hi hj (p.bond hi hj ne), ?_⟩
    intro i hi k
    obtain ⟨l, e⟩ := multiples (S.dvd_succ n) k
    rw [e]
    exact p.echo hi l
  let init : Seed 0 := ⟨0, by constructor <;> simp⟩
  let a : ∀ n, Seed n := Nat.rec init (fun n b => ⟨F n b 1, step n b⟩)
  refine ⟨fun n => F n (a n),
    ⟨fun n => (h n _).cont, ?_, fun n s => ((h n _).play s).echo⟩, fun n => (h n _).play⟩
  intro n i hi
  exact ((h (n + 1) (a _)).start (hi.mono n.le_succ) (Nat.lt_succ_of_le hi)).symm

/-! ## Uniformity helpers -/

variable {α : Type*} {l : Filter α}

lemma echo_one {P : α → UnitID → Prop} (hp : 0 < p)
    (echo : ∀ᶠ t in l, ∀ i : UnitID, i.Active n → P t i → ∀ k : ℤ, P t (i.shift (k * p)))
    (near : ∀ i : UnitID, i.Active n → ∀ᶠ t in l, P t i) :
    ∀ᶠ t in l, ∀ i : UnitID, i.Active n → P t i := by
  have h : ∀ᶠ t in l, ∀ i ∈ UnitID.roster n p, P t i :=
    (eventually_all_finset _).mpr fun i hi => near i (UnitID.mem_roster.mp hi).1
  filter_upwards [echo, h] with t e g i hi
  rw [← i.shift_reduce p]
  exact e (i.reduce p) hi (g _ (UnitID.mem_roster.mpr ⟨hi, i.reduce_home hp⟩)) _

lemma echo_two {P : α → UnitID → UnitID → Prop} (hp : 0 < p)
    (echo : ∀ᶠ t in l, ∀ i j : UnitID, i.Active n → j.Active n → P t i j →
      ∀ k : ℤ, P t (i.shift (k * p)) (j.shift (k * p)))
    (near : ∀ i j : UnitID, i.Active n → j.Active n →
      ∀ᶠ t in l, ∀ k : ℤ, 0 ≤ k → P t i (j.shift (k * p))) :
    ∀ᶠ t in l, ∀ i j : UnitID, i.Active n → j.Active n → i.slot ≤ j.slot → P t i j := by
  have h : ∀ᶠ t in l, ∀ i ∈ UnitID.roster n p, ∀ j ∈ UnitID.roster n p,
      ∀ k : ℤ, 0 ≤ k → P t i (j.shift (k * p)) :=
    (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj =>
      near i j (UnitID.mem_roster.mp hi).1 (UnitID.mem_roster.mp hj).1
  filter_upwards [echo, h] with t e g i j hi hj o
  have hk : i.epoch p ≤ j.epoch p := Int.ediv_le_ediv (by exact_mod_cast hp) o
  have gp := g (i.reduce p) (UnitID.mem_roster.mpr ⟨hi, i.reduce_home hp⟩)
    (j.reduce p) (UnitID.mem_roster.mpr ⟨hj, j.reduce_home hp⟩) _ (sub_nonneg.mpr hk)
  have r := e (i.reduce p) ((j.reduce p).shift _) hi hj gp (i.epoch p)
  rwa [UnitID.shift_reduce, ← UnitID.shift_add, sub_mul, sub_add_cancel, UnitID.shift_reduce] at r

lemma knob {R : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ t in 𝓝[>] 0, R n t) :
    ∃ f : ℕ → I → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n, f n 1 = f (n + 1) 0) ∧
      ∀ n s, 0 < f n s ∧ R n (f n s) := by
  choose u hu g using fun n => mem_nhdsGT_iff_exists_Ioc_subset.mp (h n)
  let a (n : ℕ) := min (u (n - 1)) (u n)
  have hp (n : ℕ) : 0 < a n := lt_min (hu _) (hu _)
  refine ⟨fun n s => (1 - (s : ℝ)) • a n + (s : ℝ) • a (n + 1), fun _ => by fun_prop,
    by simp, fun n s => ?_⟩
  have h1 : a n ∈ Ioc 0 (u n) := ⟨hp _, min_le_right ..⟩
  have h2 : a (n + 1) ∈ Ioc 0 (u n) := ⟨hp _, min_le_left ..⟩
  have hm := convex_Ioc _ _ h1 h2 (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel ..)
  exact ⟨hm.1, g n hm⟩

lemma raise_schedule (S : Schedule) (need : ℕ → ℕ) :
    ∃ S' : Schedule, (∀ n, S.ticks n ∣ S'.ticks n) ∧ ∀ n, need n ≤ S'.ticks n := by
  let k (n : ℕ) := ∏ j ∈ Finset.range (n + 1), (need j + 1)
  let m (n : ℕ) := S.ticks n * k n
  have mp n : 0 < m n := mul_pos (S.pos n) (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  have d n : S.ticks n ∣ m n := dvd_mul_right ..
  refine ⟨⟨m, fun n => (S.two n).trans (Nat.le_of_dvd (mp n) (d n)), ?_⟩, d, ?_⟩
  · intro n
    refine mul_dvd_mul (S.dvd_succ n) ?_
    conv_rhs => unfold k; rw [Finset.prod_range_succ]
    exact dvd_mul_right ..
  intro n
  refine (Nat.le_succ _).trans (Nat.le_of_dvd (mp n) (dvd_mul_of_dvd_right ?_ _))
  unfold k
  rw [Finset.prod_range_succ]
  exact dvd_mul_left ..

end PRS.Layout
end

/-!
# Duets

We prepare the cycle layout with the aid of pairs of central vertices. One ray from
each vertex, making contact. Each choice of the first ray determines the duet;
likewise specifying the second ray. We need compatibility conditions (contact avoidance)
between duets.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

/-- Given a partner ray and a meeting chamber, this ray's direction is determined. -/
theorem pinned [ArenaAPI] [BasinAPI] [ChangeAPI]
    {c : Bool} {w : Sky} (U : Air n p g b u) (W : Air n p g b w) (V' : Air n p g c v)
    (he : u.1 = w.1) (ht : b = c → Earlier g b u.1 v.1 ∨ Earlier g b v.1 u.1)
    (h : Meet g b c d u v t) (h' : Meet g b c d w v s) :
    Linked u w := by
  have he' : (turnSky u).1 = (turnSky w).1 := congrArg taus he
  apply turn_linked_iff.mp
  by_cases e : b = c
  · subst c
    refine ⟨he', ?_⟩
    rcases ht rfl with o | o
    · cases (U.origin V' o h).symm
      have a := ((U.duo V' o).match_eq (U.clash V' h)).1
      have b := ((W.duo V' (he ▸ o)).match_eq (W.clash V' h')).1
      rw [he', b] at a
      exact congrArg Prod.snd a.symm
    · cases (V'.origin U o h.symm).symm
      have a := ((V'.duo U o).match_eq (V'.clash U h.symm)).2
      have b := ((V'.duo W (he ▸ o)).match_eq (V'.clash W h'.symm)).2
      rw [he', b] at a
      exact congrArg Prod.snd a.symm
  by_cases hd : d = b
  · subst d
    have : b = !c := by cases b <;> cases c <;> first | contradiction | rfl
    subst b
    exact (Mix.unique_home V'.cast U.cast W.cast he' (U.mix h.symm) (W.mix h'.symm)).2
  have q : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  have : c = !b := by cases c <;> cases b <;> first | contradiction | rfl
  subst d
  subst c
  exact (Mix.unique_away U.cast V'.cast W.cast he' (V'.mix h) (V'.mix h')).2

theorem Air.spot [BasinAPI] (U : Air n p g b u) {y} {d : ℝ}
    (h : Incidence (shrink b g) radius d (turnSky u).1 (turnSky u).2 y) :
    cross g b b u radius ≤ -(y 0) ∧ (sky g b b u (-(y 0))).1 = taus y := by
  rw [cross_home, neg_le_neg_iff, ← U.start.home_iff, sky_home, neg_neg]
  have g0 := h.through
  rw [shell_eq_disk] at g0
  refine ⟨g0, congrArg taus ?_⟩
  rw [home, Sky.atTime, Sky.ofPhase]
  change tx (y 0) ((ray _ _ (sp (turnSky u).1, (turnSky u).2) _).1) = y
  rw [Sky.t, h.pos, tx_sp]

end Flight

namespace Layout
open Flight

def axial (r : ℝ) (x : V 3) : Sky := (tx r 0, x)
@[simp] theorem axial_shift (r : ℝ) (x : V 3) (T : ℝ) :
    (axial r x).shift T = axial (r + T) x := by
  simp [axial, Sky.shift, ← tx_add]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.axial {x : V 3} {x' : Hy (V 3)}
    (hx : Near (𝓝 x) x') (s) : Near (𝓝 (axial s x)) (axial s x') :=
  (Near.const _).prodMk hx

/-- Partner of `x` unit between two axial vertices (time of hit, second momentum). -/
def reply (g : Fabric) (b : Bool) (s r : ℝ) (x : V 3) : ℝ × V 3 :=
  let a := partner (shrink b g) radius (-1) (taus (tx s 0)) (taus (tx r 0)) (-x)
  (-(a.1 0), -a.2)

end Layout

open Flight Layout

namespace Course
variable {n p : ℕ} {g : Fabric} {b c d : Bool} {s t r : ℝ} {x y z : V 3}
variable (H : Course n p g)
include H

theorem axis (b s) (hx : rad x = 1) : Air n p g b (axial s x) :=
  OK.air ⟨by simpa [axial] using H.track b, unit_ne hx⟩ H.toBasic

theorem axis_order (b) (h : s < r) : Earlier g b (tx s 0) (tx r 0) :=
  (Track.height (by rw [sp_tx]; exact H.track b) (by rw [sp_tx, sp_tx]) h).earlier

variable [ArenaAPI] [BasinAPI]

theorem answer (b) (h : s < r) (hx : rad x = 1) :
    rad (reply g b s r x).2 = 1 ∧
    Hit g b (axial s x) (axial r (reply g b s r x).2) (reply g b s r x).1 := by
  have U := H.axis b s hx
  have d := U.duo (H.axis b r hx) (H.axis_order b h)
  let a := partner (shrink b g) radius (-1) (taus (tx s 0)) (taus (tx r 0)) (-x)
  obtain ⟨i, j⟩ := (H.ha b).partner_spec d.pair.symm
    (show rad (-x) = 1 by rwa [rad_neg])
  have hy : rad (-a.2) = 1 := (rad_neg _).trans j.unit
  have f := U.spot i
  have e := (H.axis b r hy).spot (y := a.1) (d:=- -1) (by
    change Incidence _ _ _ _ (- -a.2) _
    rw [neg_neg a.2]
    exact j)
  exact ⟨hy, f.1, e.1, f.2.trans e.2.symm⟩

variable [ChangeAPI]

theorem pinning (hx : rad x = 1) (hy : rad y = 1) (hz : rad z = 1)
    (ht : b = c → s ≠ r) {t'}
    (h : Meet g b c d (axial s x) (axial r z) t)
    (h' : Meet g b c d (axial s y) (axial r z) t') :
    x = y := by
  rw [← dir_eq hx, ← dir_eq hy]
  refine (pinned (H.axis b s hx) (H.axis b s hy) (H.axis c r hz) rfl ?_ h h').dir
  exact fun e => (lt_or_gt_of_ne (ht e)).imp (H.axis_order b) (H.axis_order b)

theorem answer_eq (h : s < r) (hx : rad x = 1) (hy : rad y = 1)
    (hm : Hit g b (axial s x) (axial r y) t) :
    reply g b s r x = (t, y) := by
  obtain ⟨hz, hz'⟩ := H.answer b h hx
  obtain rfl := H.pinning hy hz hx (fun _ => h.ne') hm.symm hz'.symm
  exact Prod.ext (((H.axis b s hx).contact (H.axis b r hy) (H.axis_order b h) hm).unique hz') rfl

theorem answer_inj (h : s < r) (hx : rad x = 1) (hy : rad y = 1)
    (e : (reply g b s r x).2 = (reply g b s r y).2) :
    x = y := by
  obtain ⟨hz, hz'⟩ := H.answer b h hx
  exact H.pinning hx hy hz (fun _ => h.ne) hz' (e.symm ▸ (H.answer b h hy).2)

end Course

namespace Flight.Day
variable {n p : ℕ} {g : Fabric} {b c d : Bool} {s t r : ℝ} {x y z : V 3}
variable {T : ℝ} (D : Day n p g T)
include D

theorem answer [ArenaAPI] [BasinAPI] [ChangeAPI] (b) (h : s < r) (hx : rad x = 1) :
    reply g b (s + T) (r + T) x = ((reply g b s r x).1 + T, (reply g b s r x).2) := by
  obtain ⟨hy, hm⟩ := D.h.answer b h hx
  apply D.h.answer_eq (by simpa) hx hy
  rw [← axial_shift, ← axial_shift]
  exact D.meet (D.h.axis b s hx).toOK (D.h.axis b r hy).toOK hm

end Flight.Day

namespace Flight.Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable {b c d : Bool} {s t r : ℝ} {x y : V 3} {x' y' : Hy (V 3)}
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem answer (b) (h : s < r) (hx : rad x = 1)
    (hx' : Near (𝓝 x) x') (hu : Ev (rad x' = 1)) :
    Near (𝓝 (reply g b s r x)) (reply f b s r x') := by
  have ha := (H.target.and hu).mono (fun m => m.1.answer b h m.2)
  obtain ⟨y, hy, hy'⟩ := (isCompact_rad_eq 1).exists_near
    (x := (reply f b s r x').2) (ha.mono And.left)
  have U := H.wake (H.model.axis b s hx).toOK (hx'.axial _)
  have W := H.wake (H.model.axis b r hy).toOK (hy'.axial _)
  obtain ⟨t, ht, hm⟩ := U.meet W (H.target.mono fun c _ => c.axis_order b h) (ha.mono And.right)
  rw [H.model.answer_eq h hx hy hm]
  exact ht.prodMk hy'

end Flight.Halcyon

namespace Layout

/-- We can even use a fixed reference vector for framing: this forbids
at most two ray directions per vertex. -/
def fixNode (u : Sky) : Node := (u.1, u.2, angle 0)

@[simp] theorem fix_shift (u : Sky) (T) :
    fixNode (u.shift T) = (fixNode u).shift T := rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.fixNode {u : Sky} {w : Hy Sky}
    (h : Near (𝓝 u) w) : Near (𝓝 (fixNode u)) (fixNode w) :=
  h.fst.prodMk (h.snd.prodMk (Near.const _))

theorem bad_frame {u : Sky} {m : Met} (hs : Sliced (m u.1))
    (hu : u.2 ≠ 0) (hn : ¬(fixNode u).Valid m) :
    (fixNode u).pole m = angle 0 ∨ (fixNode u).pole m = -angle 0 := by
  let v := (fixNode u).pole m
  have hv : rad v = 1 := rad_dir (tip_ne (a := fixNode u) hs hu)
  have h : angle 0 = (v ⬝ᵥ angle 0) • v :=
    sub_eq_zero.mp (by_contra fun r => hn ⟨hu, r⟩)
  have h1 := congrArg rad h
  rw [rad_angle, rad_smul, hv, mul_one] at h1
  rcases (abs_eq zero_le_one).mp h1.symm with e | e
  · rw [e, one_smul] at h
    exact .inl h.symm
  · rw [e, neg_one_smul] at h
    exact .inr (by rw [h, neg_neg])

open Matrix in
theorem pole_inj {s : ℝ} {x y : V 3} {m : Met} (hs : Sliced (m (tx s 0)))
    (hx : rad x = 1) (hy : rad y = 1)
    (h : (fixNode (axial s x)).pole m = (fixNode (axial s y)).pole m) : x = y := by
  have t {z} (hz : rad z = 1) : tip m (fixNode (axial s z)) ≠ 0 :=
    tip_ne hs (unit_ne hz)
  obtain ⟨r, hr, e⟩ := dilate_of_dir (t hx) (t hy) h
  let M := (Node.base (m (tx s 0)))ᵀ
  have hinj : Function.Injective (M.mulVec) :=
    mulVec_injective_iff_det_ne.mpr (by simpa [M] using Node.base_det hs)
  change -(M *ᵥ y) = r • -(M *ᵥ x) at e
  rw [smul_neg, neg_inj, ← mulVec_smul] at e
  rw [← dir_eq hx, ← dir_eq hy, hinj e, dir_smul hr]

structure Tested (F : V 3 → V 3) : Prop where
  unit {x} : x ≠ 0 → rad (F x) = 1
  inj {x y} : x ≠ 0 → y ≠ 0 → F x = F y → dir x = dir y

structure Bright (g : Fabric) (b : Bool) (s : ℝ) (x : V 3) : Prop where
  safe : Safe g b (axial s x)
  valid : (fixNode (axial s x)).Valid (gout b g)

/-- Compatibility between unit directions from different duets. At a common vertex
(this is how we'll make the short contacts), we require distinct rays; otherwise no meeting. -/
def Compat (g : Fabric) (b : Bool) (s : ℝ) (x : V 3) (c : Bool) (r : ℝ) (y : V 3) : Prop :=
  if b = c ∧ s = r then x ≠ y else DisjointRay g b c (axial s x) (axial r y)

theorem Compat.symm {g b s x c r y} (h : Compat g b s x c r y) :
    Compat g c r y b s x := by
  unfold Compat at *
  simp only [eq_comm] at *
  split_ifs at * <;> exact h.symm

end Layout

namespace Course
variable {n p : ℕ} {g : Fabric} {b c d : Bool} {s t r : ℝ} {x y z : V 3}
variable (H : Course n p g)
include H
variable {F : V 3 → V 3} (hf : Tested F)
include hf

theorem invalid (b s) :
    Thin fun x => x ≠ 0 ∧ ¬(fixNode (axial s (F x))).Valid (gout b g) := by
  have hs : Sliced (gout b g (tx s 0)) :=
    sliced_disk H.toBasic b (Track.inside (b := b) (by rw [sp_tx]; exact H.track b) H.toBasic)
  have g0 (v) : Thin fun x => x ≠ 0 ∧ (fixNode (axial s (F x))).pole (gout b g) = v :=
    thin_one fun _ _ hx hy => hf.inj hx.1 hy.1
      (pole_inj hs (hf.unit hx.1) (hf.unit hy.1) (hx.2.trans hy.2.symm))
  refine ((g0 (angle 0)).or (g0 (-angle 0))).mono ?_
  rintro x ⟨hx, hn⟩
  exact (bad_frame (u := axial s (F x)) hs (unit_ne (hf.unit hx)) hn).imp
    (And.intro hx) (And.intro hx)

variable [BasinAPI] [ArenaAPI] [ChangeAPI]

theorem dim [LabelAPI] [RayAPI] (b s) :
    Thin fun x => x ≠ 0 ∧ ¬Bright g b s (F x) := by
  have g0 (i) : Thin fun x => x ≠ 0 ∧ Fault g b (axial s (F x)) i := by
    refine thin_one ?_
    rintro x y ⟨hx, fx⟩ ⟨hy, fy⟩
    apply hf.inj hx hy
    rw [← dir_eq (hf.unit hx), ← dir_eq (hf.unit hy)]
    exact ((H.axis b s (hf.unit hx)).unique_fault H (H.axis b s (hf.unit hy)) rfl fx fy).dir
  refine ((thin_exists g0).or (H.invalid hf b s)).mono ?_
  rintro x ⟨hx, n⟩
  by_cases h : Safe g b (axial s (F x))
  · exact .inr ⟨hx, fun v => n ⟨h, v⟩⟩
  rw [(H.axis b s (hf.unit hx)).safe_iff H] at h
  push Not at h
  exact .inl ⟨_, hx, h.choose_spec⟩

theorem incompatible (b s c r) (hy : rad y = 1) :
    Thin fun x => x ≠ 0 ∧ ¬Compat g b s (F x) c r y := by
  unfold Compat
  split_ifs with h
  · simp only [not_not, ne_eq]
    exact thin_one fun _ _ m k => hf.inj m.1 k.1 (m.2.trans k.2.symm)
  have g0 (d) : Thin fun x => x ≠ 0 ∧ ∃ t, Meet g b c d (axial s (F x)) (axial r y) t := by
    refine thin_one ?_
    rintro x z ⟨hx, _, mx⟩ ⟨hz, _, mz⟩
    exact hf.inj hx hz (H.pinning (hf.unit hx) (hf.unit hz) hy (by simpa using h) mx mz)
  refine (thin_exists g0).mono ?_
  rintro x ⟨hx, n⟩
  unfold DisjointRay at n
  push Not at n
  exact ⟨_, hx, n.choose_spec⟩

end Course

namespace Flight.Day
variable {n p : ℕ} {g : Fabric} {b c d : Bool} {s t r : ℝ} {x y z : V 3}
variable {T : ℝ} (D : Day n p g T)
include D
variable [BasinAPI]

theorem disjoint {u v} (hu : OK g b u) (hv : OK g c v) (h : DisjointRay g b c u v) :
    DisjointRay g b c (u.shift T) (v.shift T) := by
  intro d t hm
  have k := D.neg.meet (hu.shift T) (hv.shift T) hm
  simp only [shift_sky, add_neg_cancel, skyShift_zero] at k
  exact h d _ k

theorem bright (h : Bright g b s x) : Bright g b (s + T) x := by
  constructor <;> rw [← axial_shift]
  · exact D.safe h.safe
  rw [fix_shift]
  exact (D.twin ..).valid h.valid

theorem compat (hx : rad x = 1) (hy : rad y = 1) (h : Compat g b s x c r y) :
    Compat g b (s + T) x c (r + T) y := by
  simp only [Compat, add_left_inj, ← axial_shift] at *
  split_ifs at *
  · exact h
  exact D.disjoint (D.h.axis b s hx).toOK (D.h.axis c r hy).toOK h

end Flight.Day

namespace Flight.Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable {b c d : Bool} {s t r : ℝ} {x y : V 3} {x' y' : Hy (V 3)}
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

omit [ArenaAPI] in
theorem bright (h : Bright g b s x) (hx : Near (𝓝 x) x') : Ev (Bright f b s x') := by
  have P : Pointed k n p f g b (fixNode (axial s x')) (fixNode (axial s x)) :=
    ⟨H, h.safe.track, h.safe.ne, (hx.axial _).fixNode⟩
  filter_upwards [H.safe h.safe (hx.axial _), P.valid h.valid] with _ using Bright.mk

omit [DynamicsAPI] in
theorem compat (hx : rad x = 1) (hy : rad y = 1) (h : Compat g b s x c r y)
    (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') :
    Ev (Compat f b s x' c r y') := by
  unfold Compat at *
  split_ifs at * with ne
  · exact ev_not.mpr fun he => h (hx'.eq_of_eq hy' he)
  have U := H.wake (H.model.axis b s hx).toOK (hx'.axial _)
  have W := H.wake (H.model.axis c r hy).toOK (hy'.axial _)
  by_cases o : r < s
  · exact (W.disjoint U (fun _ => H.model.axis_order c o) h.symm).mono DisjointRay.symm
  exact U.disjoint W (fun e =>
    H.model.axis_order b (lt_of_le_of_ne (not_lt.mp o) fun he => ne ⟨e, he⟩)) h

theorem compat_far (hx : Bright g b s x) (hy : Bright g c r y)
    (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') {j : Hy ℤ} (hj : Near atTop j) :
    Ev (Compat f b s x' c (r + shift (j * p)) y') := by
  have lt : Ev (s < r + shift (j * p)) := by
    filter_upwards [(shift_unlimited H.model.pos hj).eventually (eventually_gt_atTop (s - r))]
      with i h
    exact (sub_lt_iff_lt_add'.mp h)
  have U := H.wake hx.safe.toOK (hx'.axial _)
  have W := H.wake hy.safe.toOK (hy'.axial _)
  have e := U.far W hx.safe hy.safe hj (by
    filter_upwards [H.target, lt] with i hi hl _
    simpa [axial, ← tx_add] using hi.axis_order b hl)
  filter_upwards [e, lt] with i hi hl
  rw [Compat, ite_eq_right (mt And.right hl.ne), ← axial_shift]
  exact hi

end Flight.Halcyon

/-! ## Duet compatibility -/

namespace Layout

def clock (i : UnitID) : ℝ := shift i.slot + (0.25 + 0.04 / ((i.cycle:ℝ) + 1))

variable {i j : UnitID}

theorem clock_slot (i) : clock i - shift i.slot ∈ Ioo 0.2 (Real.log 2 - 0.2) := by
  have h : (0:ℝ) ≤ i.cycle := by positivity
  have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have hu : (0:ℝ) < 0.04 / ((i.cycle:ℝ) + 1) := by positivity
  have hv : 0.04 / ((i.cycle:ℝ) + 1) ≤ 0.04 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [clock, add_sub_cancel_left]
  constructor <;> linarith

theorem clock_shift (i) (k) : clock (i.shift k) = clock i + shift k := by
  simp [clock, Cyl.shift_add, add_right_comm]

theorem clock_next (i) (hi : i.half = false) : clock i.succ = clock i := by
  simp [clock, hi]

theorem clock_lt (h : i.toTag < j.toTag) :
    clock i < clock j ∨
      (clock i = clock j ∧ i.half = false ∧ i.toTag.succ = j.toTag) := by
  rcases Tag.lt_iff.mp h with hs | ⟨hs, hc | ⟨hc, hb⟩⟩
  · left
    have hi := (clock_slot i).2
    have hj := (clock_slot j).1
    have h1 : (i.slot:ℝ) + 1 ≤ j.slot := by exact_mod_cast hs
    unfold shift at hi hj
    linarith [mul_le_mul_of_nonneg_right h1 (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le]
  · left
    rw [clock, clock, hs, add_lt_add_iff_left, add_lt_add_iff_left]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by gcongr)
  · right
    have he : ∀ a b : Bool, a < b → a = false ∧ b = true := by decide
    obtain ⟨hi, hj⟩ := he _ _ hb
    refine ⟨by rw [clock, clock, hs, hc], hi, ?_⟩
    ext <;> simp [hs, hc, hi, hj]

/-- True is the first player, false the reply one tick later. -/
def beat (i : UnitID) (d : Bool) := if d then clock i else clock i + shift 1

theorem beat_lt (i) : beat i true < beat i false := lt_add_of_pos_right _ (shift_pos (by decide))

theorem beat_shift (i d k) : beat (i.shift k) d = beat i d + shift k := by
  cases d <;> simp [beat, clock_shift, add_right_comm]

def response (g : Fabric) (i : UnitID) (x : V 3) : ℝ × V 3 :=
  reply g i.origin (beat i true) (beat i false) (dir x)

def tone (g : Fabric) (i : UnitID) (d : Bool) (x : V 3) : V 3 :=
  if d then dir x else (response g i x).2

/-- Unary constraints on a duet: variable nonzero; pole and framing tests on both
rays (the second is defined by the contact condition). -/
structure Song (g : Fabric) (i : UnitID) (x : V 3) : Prop where
  ne : x ≠ 0
  bright (d) : Bright g i.origin (beat i d) (tone g i d x)

def Blend (g : Fabric) (i : UnitID) (x : V 3) (j : UnitID) (y : V 3) : Prop :=
  ∀ d e, Compat g i.origin (beat i d) (tone g i d x) j.origin (beat j e) (tone g j e y)

theorem Blend.symm {g x y} (h : Blend g i x j y) : Blend g j y i x :=
  fun d e => (h e d).symm

end Layout

namespace Course
variable {n p : ℕ} {g : Fabric} {b c d : Bool} {s t r : ℝ} {x y z : V 3}
variable (H : Course n p g)
include H
variable [ArenaAPI] [BasinAPI] [ChangeAPI]

theorem test (i d) : Tested (tone g i d) := by
  cases d
  · exact ⟨fun h => (H.answer i.origin (beat_lt i) (rad_dir h)).1,
      fun hx hy => H.answer_inj (beat_lt i) (rad_dir hx) (rad_dir hy)⟩
  · exact ⟨fun h => rad_dir h, fun _ _ h => h⟩

theorem unsung [RayAPI] [LabelAPI] (i) : Thin fun x => ¬Song g i x := by
  have t0 : Thin fun x => x = 0 := thin_one (by rintro _ _ rfl rfl; rfl)
  refine (t0.or (thin_exists fun d => H.dim (H.test i d) i.origin (beat i d))).mono ?_
  intro x h
  by_cases hx : x = 0
  · exact .inl hx
  obtain ⟨d, hd⟩ := not_forall.mp (mt (Song.mk hx) h)
  exact .inr ⟨d, hx, hd⟩

theorem clash_tone (i j) (hy : y ≠ 0) :
    Thin fun x => x ≠ 0 ∧ ¬Blend g i x j y := by
  refine (thin_exists fun d => thin_exists fun e =>
    H.incompatible (H.test i d) i.origin (beat i d) j.origin (beat j e)
      ((H.test j e).unit hy)).mono ?_
  rintro x ⟨hx, h⟩
  unfold Blend at h
  push Not at h
  obtain ⟨d, e, no⟩ := h
  exact ⟨d, e, hx, no⟩

end Course

namespace Flight.Day
variable {n p : ℕ} {g : Fabric} {l : ℤ} {x y : V 3} {i j : UnitID}
  (D : Day n p g (shift l))
include D
variable [ArenaAPI] [BasinAPI] [ChangeAPI]

theorem reply_shift (i) (hx : x ≠ 0) :
    response g (i.shift l) x = ((response g i x).1 + shift l, (response g i x).2) := by
  rw [response, beat_shift, beat_shift]
  exact D.answer _ (beat_lt i) (rad_dir hx)

theorem tone_shift (i d) (hx : x ≠ 0) : tone g (i.shift l) d x = tone g i d x := by
  cases d
  · simp [tone, D.reply_shift i hx]
  · rfl

theorem song (h : Song g i x) : Song g (i.shift l) x := by
  refine ⟨h.ne, fun d => ?_⟩
  rw [D.tone_shift i d h.ne, beat_shift]
  exact D.bright (h.bright d)

theorem blend (hx : x ≠ 0) (hy : y ≠ 0) (h : Blend g i x j y) :
    Blend g (i.shift l) x (j.shift l) y := by
  intro d e
  rw [D.tone_shift i d hx, D.tone_shift j e hy, beat_shift, beat_shift]
  exact D.compat ((D.h.test i d).unit hx) ((D.h.test j e).unit hy) (h d e)

end Flight.Day

namespace Flight.Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable {b c d : Bool} {s t r : ℝ} {x y : V 3} {x' y' : Hy (V 3)}
variable {i j : UnitID}
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem reply_near (i) (hx : x ≠ 0) (hx' : Near (𝓝 x) x') :
    Near (𝓝 (response g i x)) (response f i x') :=
  H.answer _ (beat_lt i) (rad_dir hx) ((differentiableAt_dir hx).continuousAt.tendsto.comp hx')
    ((hx'.eventually_ne hx).mono fun _ => rad_dir)

theorem tone_near (i d) (hx : x ≠ 0) (hx' : Near (𝓝 x) x') :
    Near (𝓝 (tone g i d x)) (tone f i d x') := by
  cases d
  · exact (H.reply_near i hx hx').snd
  · exact (differentiableAt_dir hx).continuousAt.tendsto.comp hx'

theorem song (hx : Song g i x) (hx' : Near (𝓝 x) x') : Ev (Song f i x') := by
  have b : Ev (∀ d, Bright f i.origin (beat i d) (tone f i d x')) :=
    eventually_all.mpr fun d => H.bright (hx.bright d) (H.tone_near i d hx.ne hx')
  filter_upwards [hx'.eventually_ne hx.ne, b] with _ using Song.mk

theorem blend (hx : x ≠ 0) (hy : y ≠ 0) (h : Blend g i x j y)
    (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') :
    Ev (Blend f i x' j y') :=
  eventually_all.mpr fun d => eventually_all.mpr fun e =>
    H.compat ((H.model.test i d).unit hx) ((H.model.test j e).unit hy)
      (h d e) (H.tone_near i d hx hx') (H.tone_near j e hy hy')

theorem blend_far (hx : Song g i x) (hy : Song g j y)
    (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') {l : Hy ℤ} (hl : Near atTop l) :
    Ev (Blend f i x' (j.shift (l * p)) y') := by
  refine eventually_all.mpr fun d => eventually_all.mpr fun e => ?_
  filter_upwards [H.target, hy'.eventually_ne hy.ne, H.compat_far (hx.bright d) (hy.bright e)
    (H.tone_near i d hx.ne hx') (H.tone_near j e hy.ne hy') hl] with t ht hn c
  rw [beat_shift, (day ht l).tone_shift j e hn]
  exact c

end Flight.Halcyon
end PRS
end

/-!
# Arranging the duets

Choose continuous duets by the playlist construction, avoiding pole hazards. This
permits a delay bound for conflicts and thus a second application in longer periods,
with pairwise exclusions.
-/

namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped unitInterval

namespace Layout
open Flight

structure Tour (k : ℕ) (a : Road) : Prop extends a.Good k where
  five : 5 ≤ k

namespace Tour
variable {k n : ℕ} {a : Road} {s : I} {s' : Hy I} (T : Tour k a)
include T

theorem calm (n) (hs : Near (𝓝 s) s') :
    Halcyon (k + n) (k + n) (a.pitch n) (a.raw n s') (a.raw n s) := by
  have h : Drift (k + n) (a.pitch n) (a.raw n s') (a.raw n s) :=
    ⟨Ev.of_forall (T.course n s').echo, fun ε hε => hs.eventually (T.cont n s ε hε)⟩
  exact h.ready (T.five.trans (Nat.le_add_right ..)) (T.course n s)
    (CdBall.isCd (T.mem n s).choose_spec)

theorem longer (S : Schedule) (hd : ∀ n, a.pitch n ∣ S.ticks n) :
    Tour k (a.reschedule S) :=
  ⟨⟨T.join, T.mem, T.cont, fun n s =>
    (T.course n s).larger le_rfl (S.pos n) (hd n)⟩, T.five⟩

theorem day (n s) (j : ℤ) :
    Day (k + n) (a.pitch n) (a.raw n s) (shift (j * a.pitch n)) :=
  Flight.day (T.course n s) j

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem cell_open (n i) : IsOpen {z : I × V 3 | Song (a.raw n z.1) i z.2} := by
  rw [isOpen_iff_mem_nhds]
  intro z h
  exact eventually_iff_near.mpr fun _ hz => (T.calm n hz.fst).song h hz.snd

theorem first : Series a.schedule (fun n s =>
    ⟨Song (a.raw n s), fun _ _ _ _ => True⟩) where
  cell_join n i x _ := by dsimp only; rw [T.join]; exact id
  bond_join _ _ _ _ _ _ _ _ := trivial
  tuned n := {
    pos := a.schedule.pos n
    cell_open _ := T.cell_open ..
    silk s i _ := ⟨univ, isOpen_univ, univ_nonempty, convex_univ, fun _ _ => trivial,
      ((T.course n s).unsung i).mono (fun _ => And.right)⟩
    pair_open {i j} _ _ _ :=
      ((T.cell_open n i).preimage (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).inter
        (((T.cell_open n j).preimage (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))).inter isOpen_univ)
    sparse _ _ _ _ _ _ _ _ := thin_void fun _ m => m.2 trivial
    flip _ := trivial
    far _ _ _ _ _ := trivial
    cell_echo _ h j := (T.day n _ j).song h
    bond_echo _ _ _ _ _ _ := trivial
  }

end Tour

structure Band (k : ℕ) (a : Road) (f : Cards (V 3)) : Prop extends Tour k a where
  matching : Cards.Match f a.schedule (fun _ => id)
  song (n s) {i : UnitID} : i.Active n → Song (a.raw n s) i (f n s i)

structure Ensemble (k : ℕ) (a : Road) (f : Cards (V 3)) : Prop extends Band k a f where
  blend (n s) {i j : UnitID} : i.Active n → j.Active n → i ≠ j →
    Blend (a.raw n s) i (f n s i) j (f n s j)

/-! ## Delay bounds -/

def Guard (a : Road) (f : Cards (V 3)) (n : ℕ) (s : I) (δ : ℝ) (N : ℕ) (i j : UnitID) : Prop :=
  (N : ℤ) ≤ |j.slot - i.slot| → ∀ x y,
    dist x (f n s i) < δ → dist y (f n s j) < δ →
    x ≠ 0 → y ≠ 0 → Blend (a.raw n s) i x j y

theorem Guard.symm {a f n s δ N i j} (h : Guard a f n s δ N i j) : Guard a f n s δ N j i :=
  fun l x y hx hy ex ey => (h (by rwa [abs_sub_comm]) y x hy hx ey ex).symm

namespace Band
variable {k n : ℕ} {a : Road} {f : Cards (V 3)} {s : I} {s' : Hy I}
  {i j : UnitID} (B : Band k a f)
include B

theorem echo (s) (hi : i.Active n) (l : ℤ) :
    f n s (i.shift (l * a.pitch n)) = f n s i :=
  B.matching.echo n s hi l

theorem near (hi : i.Active n) (hs : Near (𝓝 s) s') :
    Near (𝓝 (f n s i)) (f n s' i) :=
  (B.matching.cont n hi).continuousAt.tendsto.comp hs

theorem close (hi : i.Active n) (hs : Near (𝓝 s) s')
    {δ : Hy ℝ} (hδ : Near (𝓝 0) δ)
    {x : Hy (V 3)} (hx : Ev (dist x (f n s' i) < δ)) :
    Near (𝓝 (f n s i)) x :=
  (B.near hi hs).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hx.mono fun h => (dist_comm ..).trans_le h.le) hδ)

theorem guard_echo [ArenaAPI] [BasinAPI] [ChangeAPI] (hi : i.Active n) (hj : j.Active n)
    {δ N} (h : Guard a f n s δ N i j) (l : ℤ) :
    Guard a f n s δ N (i.shift (l * a.pitch n)) (j.shift (l * a.pitch n)) := by
  unfold Guard
  rw [B.echo s hi, B.echo s hj]
  intro t x y u v hx hy
  exact (B.day n s l).blend hx hy (h (by simpa using t) x y u v hx hy)

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem guard_far (hi : i.Active n) (hj : j.Active n)
    (hs : Near (𝓝 s) s') {δ : Hy ℝ} (hδ : Near (𝓝 0) δ)
    {N : Hy ℕ} (hN : Near atTop N) {l : Hy ℤ} (hl : Ev (0 ≤ l)) :
    Ev (Guard a f n s' δ N i (j.shift (l * a.pitch n))) := by
  refine ev_imp.mpr fun gap => ?_
  rcases int_choice hl with ⟨m, _, he⟩ | large
  · let q := |(j.shift (m * a.pitch n)).toTag.slot - i.slot|
    filter_upwards [gap, he, hN.ev (eventually_gt_atTop q.toNat)] with t g e hn
    rw [e] at g
    change (N : ℤ) ≤ q at g
    omega
  refine ev_forall.mpr fun x => ev_forall.mpr fun y =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hy => ev_imp.mpr fun _ => ev_imp.mpr fun _ => ?_
  exact (B.calm n hs).blend_far (B.song n s hi) (B.song n s hj) (B.close hi hs hδ hx)
    (B.close hj hs hδ (hy.mono fun hy => by rwa [B.echo _ hj] at hy)) large

theorem delay (n : ℕ) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (s) (i j : UnitID), i.Active n → j.Active n → Guard a f n s δ N i j := by
  obtain ⟨δ, hδ⟩ := exists_near (𝓝[>] (0:ℝ))
  obtain ⟨N, hN⟩ := exists_near (atTop (α := ℕ))
  suffices h : Ev (∀ s (i j : UnitID), i.Active n → j.Active n → Guard a f n s δ N i j) by
    obtain ⟨t, hp, ht⟩ := (hδ.mem_of_within.and h).exists
    exact ⟨_, hp, _, ht⟩
  refine ev_forall.mpr fun s' => ?_
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_near (x := s') (Ev.of_forall (mem_univ _))
  have h : Ev (∀ (i j : UnitID), i.Active n → j.Active n → i.slot ≤ j.slot →
      Guard a f n s' δ N i j) :=
    echo_two (a.schedule.pos n) (.of_forall fun _ _ _ hi hj g => B.guard_echo hi hj g)
      fun _ _ hi hj => ev_forall.mpr fun _ =>
        ev_imp.mpr fun hl => B.guard_far hi hj hs hδ.of_within hN hl
  filter_upwards [h] with t h i j hi hj
  rcases le_total i.slot j.slot with o | o
  · exact h i j hi hj o
  exact (h j i hj hi o).symm

end Band

/-! ## Second playlist, avoiding contacts -/

structure Prepared (k : ℕ) (a : Road) (f : Cards (V 3)) (r : ℕ → I → ℝ) : Prop
    extends Band k a f where
  pos (n s) : 0 < r n s
  rad_cont (n) : Continuous (r n)
  rad_join (n) : r n 1 = r (n + 1) 0
  guard (n s) {i j : UnitID} : i.Active n → j.Active n →
    Guard a f n s (r n s) (a.pitch n) i j

def reprise (a : Road) (f : Cards (V 3)) (r : ℕ → I → ℝ) (n : ℕ) (s : I) : Diagram where
  cell i x := Song (a.raw n s) i x ∧ dist x (f n s i) < r n s
  bond := Blend (a.raw n s)

namespace Prepared
variable {k n : ℕ} {a : Road} {f : Cards (V 3)} {s : I} {s' : Hy I}
  {i j : UnitID} {r : ℕ → I → ℝ} (H : Prepared k a f r)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem cell_open (hi : i.Active n) :
    IsOpen {z : I × V 3 | (reprise a f r n z.1).cell i z.2} :=
  (H.toTour.cell_open n i).inter (isOpen_lt
    (continuous_snd.dist ((H.matching.cont n hi).comp continuous_fst))
    ((H.rad_cont n).comp continuous_fst))

theorem tuned (n) : Tuned (reprise a f r n) n (a.pitch n) where
  pos := a.schedule.pos n
  cell_open := H.cell_open
  silk s i _ := by
    refine ⟨Metric.ball (f n s i) (r n s), Metric.isOpen_ball,
      ⟨_, Metric.mem_ball_self (H.pos ..)⟩, convex_ball .., fun _ h => h.2,
      ((H.course n s).unsung i).mono ?_⟩
    exact fun x hx song => hx.2 ⟨song, hx.1⟩
  pair_open {i j} hi hj _ := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨x, y, b⟩
    refine eventually_iff_near.mpr fun _ hz => ?_
    apply Ev.and
    · exact (hz.fst.prodMk hz.snd.fst).ev ((H.cell_open hi).mem_nhds x)
    apply Ev.and
    · exact (hz.fst.prodMk hz.snd.snd).ev ((H.cell_open hj).mem_nhds y)
    exact (H.calm n hz.fst).blend x.1.ne y.1.ne b hz.snd.fst hz.snd.snd
  sparse s i j _ _ _ _ y := ((H.course n s).clash_tone i j y.1.ne).mono
    (fun _ h => ⟨h.1.1.ne, h.2⟩)
  flip := Blend.symm
  far hi hj x y h := H.guard _ _ hi hj h _ _ x.2 y.2 x.1.ne y.1.ne
  cell_echo hi x l := ⟨(H.day n _ l).song x.1, by rw [H.echo _ hi]; exact x.2⟩
  bond_echo _ _ x y b l := (H.day n _ l).blend x.1.ne y.1.ne b

theorem series : Series a.schedule (reprise a f r) where
  tuned := H.tuned
  cell_join n i x hi := by
    dsimp only [reprise]
    rw [H.join, H.rad_join, H.matching.join n hi]
    exact id
  bond_join n i j x y _ _ := by
    dsimp only [reprise]
    rw [H.join]
    exact id

theorem ensemble : ∃ g, Ensemble k a g := by
  obtain ⟨g, m, p⟩ := H.series.playlist
  exact ⟨g, ⟨H.toTour, m, fun n s _ hi => ((p n s).cell hi).1⟩, fun n s => (p n s).bond⟩

end Prepared

namespace Tour
variable {k n : ℕ} {a : Road} {s : I} {s' : Hy I} (T : Tour k a)
include T
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem perform : ∃ S : Schedule, (∀ n, a.pitch n ∣ S.ticks n) ∧
    ∃ g, Ensemble k (a.reschedule S) g := by
  obtain ⟨f, m, p⟩ := T.first.playlist
  have B : Band k a f := ⟨T, m, fun n s => (p n s).cell⟩
  choose δ hδ N guard using B.delay
  obtain ⟨S, dvd, need⟩ := raise_schedule a.schedule N
  obtain ⟨r, c, j, hr⟩ := knob (R := fun n x => x ≤ δ n)
    (fun n => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hδ n)))
  refine ⟨S, dvd, Prepared.ensemble (f := f) (r := r)
    ⟨⟨T.longer _ dvd, ⟨m.cont, m.join, ?_⟩, B.song⟩, fun n s => (hr n s).1, c, j, ?_⟩⟩
  · intro n s i hi l
    rw [Road.reschedule_schedule]
    obtain ⟨l', e⟩ := multiples (dvd n) l
    rw [e]
    exact m.echo n s hi l'
  · intro n s i j hi hj t x y hx hy
    exact guard n s i j hi hj ((Int.ofNat_le.mpr (need n)).trans t)
      x y (hx.trans_le (hr n s).2) (hy.trans_le (hr n s).2)

end Tour

/-! ## Reading the playlist -/

/-- Pair should have no interaction. For a common origin, listed in tag order. -/
def Apart (i j : UnitID) : Prop :=
  i.origin = j.origin → i.toTag < j.toTag ∧ i.toTag.succ ≠ j.toTag

/-- Axis-based preliminary layout. The two vertices in a slot still coincide,
with distinct ray directions there. -/
structure Score (k : ℕ) (a : Road) (u : Cards Sky) (t : Cards ℝ) : Prop extends Tour k a where
  sky_match : Cards.Match u a.schedule Sky.shift
  time_match : Cards.Match t a.schedule (fun T s => s + T)
  sky_single : Cards.Single u
  time_single : Cards.Single t
  event (n s) {i : UnitID} : i.Active n → (u n s i).1 = tx (clock i) 0
  safe (n s) {i : UnitID} : i.Active n → Safe (a.raw n s) i.origin (u n s i)
  valid (n s) {i : UnitID} : i.Active n →
    (fixNode (u n s i)).Valid (gout i.origin (a.raw n s))
  short (n s) {i : UnitID} : i.Active n → i.half = false →
    t n s i = clock i ∧ ¬Linked (u n s i) (u n s i.succ)
  hit (n s) {i : UnitID} : i.Active n →
    Hit (a.raw n s) i.origin (u n s i) (u n s i.succ) (t n s i)
  apart (n s) {i j : UnitID} : i.Active n → j.Active n → Apart i j →
    DisjointRay (a.raw n s) i.origin j.origin (u n s i) (u n s j)

/-- Which unit's duet variable do we read to get the direction for unit `i`?
B-rays (half=true) get it directly, A-rays as partners in duets starting one tick earlier.
Siblings are identical at this point. Some variables are never read. -/
def singer (i : UnitID) : UnitID :=
  { i with sib := false, half := true, slot := if i.half then i.slot else i.slot - 1 }

variable {i j : UnitID}

theorem singer_shift (i m) : singer (i.shift m) = (singer i).shift m := by
  cases h : i.half <;> ext <;> simp [singer, h, add_sub_right_comm]

theorem singer_succ (hi : i.half = true) : singer i.succ = singer i := by
  ext <;> simp [singer, hi]

theorem singer_short (hi : i.half = false) : singer i ≠ singer i.succ := by
  intro e
  have h := congrArg (fun j : UnitID => j.toTag.slot) e
  simp [singer, hi] at h

theorem singer_prev (hi : i.half = false) : (singer i).toTag = i.toTag.prev := by
  ext <;> simp [singer, hi]

theorem singer_self (hi : i.half = true) : (singer i).toTag = i.toTag := by
  ext <;> simp [singer, hi]

theorem singer_twin (h : i.Twin j) : singer i = singer j := by
  simp [singer, h.1, h.2]

theorem beat_singer (i) : beat (singer i) i.half = clock i := by
  cases h : i.half
  · have ho : shift (i.slot - 1) = shift i.slot + -shift 1 := by
      rw [sub_eq_add_neg, Cyl.shift_add, Cyl.shift_neg]
    simp [beat, clock, singer, h, ho]
    ring
  · simp [beat, clock, singer, h]

theorem Apart.singers (h : Apart i j) : singer i ≠ singer j := by
  intro e
  have e0 := congrArg UnitID.origin e
  obtain ⟨lt, ne⟩ := h e0
  have eq := congrArg UnitID.toTag e
  cases hi : i.half <;> cases hj : j.half
  · rw [singer_prev hi, singer_prev hj] at eq
    exact lt.ne (by simpa using congrArg Tag.succ eq)
  · rw [singer_prev hi, singer_self hj] at eq
    have f : j.toTag.succ = i.toTag := by rw [← eq, Tag.succ_prev]
    exact lt.not_gt (j.toTag.lt_succ.trans_eq f)
  · rw [singer_self hi, singer_prev hj] at eq
    exact ne (by rw [eq, Tag.succ_prev])
  · rw [singer_self hi, singer_self hj] at eq
    exact lt.ne eq

theorem Apart.clocks (h : Apart i j) : ¬ (i.origin = j.origin ∧ clock i = clock j) := by
  rintro ⟨e, r⟩
  obtain ⟨lt, ne⟩ := h e
  exact (clock_lt lt).elim (fun l => l.ne r) (fun j => ne j.2.2)

def note (a : Road) (f : Cards (V 3)) : Cards (V 3) := fun n s i =>
  tone (a.raw n s) (singer i) i.half (f n s (singer i))

def tap (a : Road) (f : Cards (V 3)) : Cards Sky := fun n s i =>
  axial (clock i) (note a f n s i)

def beatTime (a : Road) (f : Cards (V 3)) : Cards ℝ := fun n s i =>
  if i.half then (response (a.raw n s) (singer i) (f n s (singer i))).1 else clock i

namespace Ensemble
variable {k n : ℕ} {a : Road} {f : Cards (V 3)} (E : Ensemble k a f)
include E

theorem voice (s) (hi : i.Active n) :
    Song (a.raw n s) (singer i) (f n s (singer i)) :=
  E.song n s (i := singer i) hi

theorem color (s) (hi : i.Active n) :
    Bright (a.raw n s) i.origin (clock i) (note a f n s i) := by
  rw [← beat_singer]
  exact (E.voice s hi).bright _

theorem agree (s) (hi : i.Active n) (hj : j.Active n) (h : singer i ≠ singer j) :
    Compat (a.raw n s) i.origin (clock i) (note a f n s i) j.origin (clock j) (note a f n s j) := by
  rw [← beat_singer i, ← beat_singer j]
  exact E.blend n s (i := singer i) (j := singer j) hi hj h _ _

variable [ArenaAPI] [BasinAPI] [ChangeAPI]

theorem unit (s) (hi : i.Active n) : rad (note a f n s i) = 1 :=
  ((E.course n s).test _ _).unit (E.voice s hi).ne

theorem split (s) (hi : i.Active n) (hf : i.half = false) :
    ¬Linked (tap a f n s i) (tap a f n s i.succ) := by
  intro h
  have r := E.agree s hi (j := i.succ) hi (singer_short hf)
  rw [Compat, ite_eq_left ⟨rfl, (clock_next i hf).symm⟩] at r
  apply r
  rw [← dir_eq (E.unit s hi), ← dir_eq (E.unit s (i := i.succ) hi)]
  exact h.dir

theorem hit (s) (hi : i.Active n) :
    Hit (a.raw n s) i.origin (tap a f n s i) (tap a f n s i.succ) (beatTime a f n s i) := by
  have H := E.course n s
  unfold tap beatTime
  split_ifs with h
  · rw [← beat_singer i, ← beat_singer i.succ]
    simp only [note, singer_succ h, h, UnitID.succ_toTag, Tag.succ_half, Bool.not_true]
    exact (H.answer i.origin (beat_lt _) (rad_dir (E.voice s hi).ne)).2
  · rw [clock_next i (by simpa using h)]
    refine ⟨(H.axis i.origin (clock i) (E.unit s hi) |>.before radius_mem).le,
      (H.axis i.origin (clock i) (E.unit s (i := i.succ) hi) |>.before radius_mem).le, ?_⟩
    have e (x) : sky (a.raw n s) i.origin i.origin (axial (clock i) x) (clock i) =
        axial (clock i) x := sky_vertex
    rw [e, e]; rfl

variable [RayAPI] [TransferAPI] [GentleTransferAPI] [LensAPI] [LabelAPI] [DynamicsAPI]

theorem taps : Cards.Match (tap a f) a.schedule Sky.shift where
  cont n i hi := continuous_iff_continuousAt.mpr fun s =>
    tendsto_iff_near.mpr fun _ hs => ((E.calm n hs).tone_near _ _ (E.voice s hi).ne
      (E.near (i := singer i) hi hs)).axial _
  join n i hi := by rw [tap, note, E.join, E.matching.join n (i := singer i) hi]; rfl
  echo n s i hi l := by
    rw [tap, tap, note, clock_shift, singer_shift, E.echo s (i := singer i) hi, axial_shift,
      (E.day n s l).tone_shift _ _ (E.voice s hi).ne]
    rfl

theorem times : Cards.Match (beatTime a f) a.schedule (fun T s => s + T) where
  cont n i hi := by
    unfold beatTime
    split_ifs
    · exact continuous_iff_continuousAt.mpr fun s =>
        tendsto_iff_near.mpr fun _ hs => ((E.calm n hs).reply_near _ (E.voice s hi).ne
          (E.near (i := singer i) hi hs)).fst
    · exact continuous_const
  join n i hi := by unfold beatTime; rw [E.join, E.matching.join n (i := singer i) hi]
  echo n s i hi l := by
    simp only [beatTime, UnitID.shift_toTag, Tag.shift_half, clock_shift, singer_shift]
    rw [E.echo s (i := singer i) hi, (E.day n s l).reply_shift _ (E.voice s hi).ne]
    split_ifs <;> rfl

theorem read : Score k a (tap a f) (beatTime a f) where
  toTour := E.toTour
  sky_match := E.taps
  time_match := E.times
  sky_single := by
    intro n s i j _ e
    unfold tap note clock
    rw [e.2, singer_twin e]
  time_single := by
    intro n s i j _ e
    unfold beatTime clock
    rw [e.2, singer_twin e]
  event _ _ _ _ := rfl
  safe _ s _ hi := (E.color s hi).safe
  valid _ s _ hi := (E.color s hi).valid
  short _ s _ hi hf := ⟨by simp [beatTime, hf], E.split s hi hf⟩
  hit _ _ := E.hit _
  apart _ s i j hi hj h := by
    have c := E.agree s hi hj h.singers
    rw [Compat, ite_eq_right h.clocks] at c
    exact c

end Ensemble
end Layout
end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
