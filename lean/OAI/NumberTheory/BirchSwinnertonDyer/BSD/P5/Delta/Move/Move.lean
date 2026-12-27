module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank.Intervals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps

/-! Shifted moves

Use all edge translations by periods to earn the shifted
identifications. Divide two of these on an added critical pin
to earn rotation itself. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Move

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat

open P3.Stars

variable {s : Setting} {i j c d : ℝ}
variable {X : Scene s} {B : Chest s}

/-! ### Short, shifted and thick

We retain all pins except o; add o back by an edge **oriented
o → i** in storage (thus reverse for the move i → o). Time is
o-minus-i. -/

abbrev arc (i : ℝ) (x : s.k.Bin) : Set s.k.Sky :=
  s.k.theta i ⁻¹' s.k.range x

lemma arc_meas (i : ℝ) (x : s.k.Bin) : MeasurableSet (arc i x) :=
  s.k.measurable_theta i measurableSet_Ico

abbrev power (s : Setting) (i : ℝ) (w : ℤ) := s.hold w + s.via i

lemma tall (B : Chest s) (i : ℝ) (x : s.k.Bin) (w : ℤ) :
    ∃ (R : ℝ) (v : Window), s.Small v ∧
      ∀ r ∈ arc i x,
        -R ≤ s.span s.k.o i (-(power s i w r)) r ∧
        (B.need R : ℝ) < v (s.span s.k.o i (-(power s i w r)) r) := by
  let a := -(s.k.base x + 1 / 1000 + w * s.k.l)
  let b := -(s.k.base x + w * s.k.l)
  obtain ⟨v, high, range⟩ := Window.exists_dominant a b
    (d := 1 / 10) (by norm_num) ((B.need (-a) : ℝ) + 1)
  refine ⟨-a, v, ⟨_, _, ?_, fun _ t h => Set.Ioo_subset_Icc_self (range t h)⟩, ?_⟩
  · apply lt_of_lt_of_le _ s.k.big
    dsimp [a, b]
    linarith
  rintro r ⟨lo, hi⟩
  have hi' : s.k.theta i r ≤ _ := hi.le.trans (min_le_left ..)
  have e : s.span s.k.o i (-(power s i w r)) r = -(s.k.theta i r + w * s.k.l) := by
    unfold Setting.span Calendar.theta
    rw [show power s i w r = w + s.k.offset i r from rfl]
    push_cast; ring
  rw [e, neg_neg]
  exact ⟨neg_le_neg (by gcongr),
    lt_of_lt_of_le (lt_add_one _) (high _ ⟨neg_le_neg (by gcongr), neg_le_neg (by gcongr)⟩)⟩

lemma stage (hi : i ∈ B.face) (ho : s.k.o ∈ B.face) (h : i ≠ s.k.o)
    (x : s.k.Bin) (w : ℤ) :
    ∃ (X : Scene s) (v : Window),
      Redundant X B (s.time ⁻¹' arc i x) ∧ X.Edge s.k.o i v ∧ s.Small v ∧
      ∀ r ∈ arc i x, s.wind s.k.o i v r = -(power s i w r) := by
  obtain ⟨R, v, g, high⟩ := tall B i x w
  let U : Ground s := Ground.box (I := B.face.erase s.k.o)
    (fun _ hx => B.live (Finset.mem_of_mem_erase hx))
    B.time (fun _ hx => B.pos _ (Finset.mem_of_mem_erase hx))
  let X : Scene s :=
    { face := B.face
      live := B.live
      nonempty := B.nonempty
      cuts := .edge s.k.o i v :: U.cuts
      planted := by
        rw [← Finset.insert_erase ho]
        exact U.planted.edge (Finset.notMem_erase _ _) (Finset.mem_erase.mpr ⟨h, hi⟩) }
  refine ⟨X, v, B.thick rfl ?_ R ?_, List.mem_cons_self, g, ?_⟩
  · intro j t hj
    rcases List.mem_cons.mp hj with e|e
    · cases e
    obtain ⟨-, rfl⟩ := Ground.box_pin _ _ _ |>.mp e
    exact le_rfl
  · intro j k v' e r hr
    rcases List.mem_cons.mp e with e|e
    · cases e
      exact ⟨_, (high r hr).1, ⟨_, rfl⟩, (high r hr).2.le⟩
    · exact (Ground.box_edge _ _ _ e).elim
  · exact fun r hr => Setting.wind_match g ((Nat.cast_nonneg _).trans_lt (high r hr).2)

/-! ### Lift; restrict, switch, read -/

/-- Addresses both directions. On U the winding power equals the
desired shifted exponent. -/
lemma piece
    (A : Blank B.scene (.lead i c)) (A' : Blank X (.lead i c))
    (C : Blank B.scene (.lead j d)) (C' : Blank X (.lead j d))
    {U} (u : MeasurableSet U) (r : Redundant X B (s.time ⁻¹' U))
    (gate : s.Earns B.face (C.mask.cut U))
    {p q : s.Power} (sw : s.QEarns X.face (A'.turn C' q))
    (e : ∀ z ∈ U, q z = p z) :
    s.QEarns B.face (A.turn C p ≫ C.mask.cut U) := by
  obtain ⟨D, -, t⟩ := r.passage (s.readable u)
  let L := t.top A'
  have res : s.QEarns B.face (L.give A') :=
    (t.v.over L A').qEarns.mono r.face.le
  have done := res.comp ((sw.mono r.face.le).comp (t.earns C' C gate).q)
  rw [t.turn A' C' A C q, t.time_assoc, (A.turn_mask C q).comm u,
    A.turn_congr C u (fun z _ => e z)] at done
  exact (t.b.hasLift t.box L A).ofQEarns done

lemma box_bin (A : Blank B.scene (.lead i c)) (C : Blank B.scene (.lead s.k.o d))
    (h : i ≠ s.k.o) (w : ℤ) (x : s.k.Bin) :
    s.QEarns B.face (A.turn C (power s i w) ≫ C.mask.cut (arc i x)) ∧
    s.QEarns B.face (C.turn A (-(power s i w)) ≫ A.mask.cut (arc i x)) := by
  obtain ⟨X, v, r, edge, g, wind⟩ := stage (B := B) A.mem C.mem h x w
  let A' := X.lead edge.right c
  let C' := X.lead edge.left d
  exact ⟨piece A A' C C' (arc_meas i x) r (C.gate_bin A.mem C.mem x)
      (A'.reverse edge g C') (fun z hz => neg_eq_iff_eq_neg.mpr (wind z hz)),
    piece C C' A A' (arc_meas i x) r (A.gate_bin A.mem C.mem x)
      (C'.switch edge g A') wind⟩

lemma glue (i : ℝ) {q} (C : Blank X q) {L : s.A} {f : s.H.obj L ⟶ C.metal}
    (h : ∀ x : s.k.Bin, s.QEarns X.face (f ≫ C.mask.cut (arc i x))) :
    s.QEarns X.face f := by
  have hit r (x : s.k.Bin) : s.k.cell {i} r ⟨i, by simp⟩ = x ↔ r ∈ arc i x :=
    s.k.cell_eq_iff ..
  have cover : (⋃ x ∈ (Finset.univ : Finset s.k.Bin), arc i x) = Set.univ :=
    Set.eq_univ_of_forall fun r => Set.mem_iUnion₂.mpr ⟨_, Finset.mem_univ _, (hit ..).mp rfl⟩
  rw [← Category.comp_id f, ← C.mask.univ, ← cover,
    C.mask.biUnion (fun _ _ => arc_meas _ _), Preadditive.comp_sum]
  · exact Setting.QEarns.sum (fun _ _ => h _)
  · exact fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ a b =>
      ne (((hit ..).mpr a).symm.trans ((hit ..).mpr b))

lemma box_move (A : Blank B.scene (.lead i c)) (C : Blank B.scene (.lead s.k.o d))
    (h : i ≠ s.k.o) (w : ℤ) :
    s.QEarns B.face (A.turn C (power s i w)) ∧
    s.QEarns B.face (C.turn A (-(power s i w))) :=
  ⟨glue i C (fun x => (box_bin A C h w x).1),
    glue i A (fun x => (box_bin A C h w x).2)⟩

lemma move (A : Blank X (.lead i c)) (C : Blank X (.lead s.k.o d))
    (h : i ≠ s.k.o) (w : ℤ) :
    s.QEarns X.face (A.turn C (power s i w)) ∧
    s.QEarns X.face (C.turn A (-(power s i w))) := by
  obtain ⟨B, e, -, inc⟩ := X.deeper
  let L := B.scene.lead (i := i) (e.ge A.mem) c
  let M := B.scene.lead (i := s.k.o) (e.ge C.mem) d
  obtain ⟨f, g⟩ := box_move L M h w
  constructor
  · apply (inc.hasLift e L A).ofQEarns
    rw [← inc.turn_any L M A C _ e]
    exact (f.mono e.le).comp (inc.over M C).qEarns
  · apply (inc.hasLift e M C).ofQEarns
    rw [← inc.turn_any M L C A _ e]
    exact (g.mono e.le).comp (inc.over L A).qEarns

/-! ### Rotation and localization -/

/-- Rotate using a spare i: move back to i at shift 0 and
out at shift w, then undo the critical pin. We can even
change cutoff along the way. -/
lemma spare (A : Blank X (.lead s.k.o c)) (C : Blank X (.lead s.k.o d))
    (live : i ∈ s.k.axes) (new : i ∉ X.face) (w : ℤ) :
    s.QEarns (insert i X.face) (A.turn C (s.hold w)) := by
  have ne : i ≠ s.k.o := (ne_of_mem_of_not_mem A.mem new).symm
  have inc := X.light_inc live
  let A' := (X.light live).lead (inc.sub A.mem) c
  let C' := (X.light live).lead (inc.sub C.mem) d
  let L := (X.light live).lead (Finset.mem_insert_self ..) 0
  have rot := (move L A' ne 0).2.comp (move L C' ne w).1
  have diff : -power s i 0 + power s i w = s.hold w := by
    rw [power, power, show s.hold 0 = 0 from rfl]
    abel
  rw [Blank.turn_turn, diff] at rot
  have unit := Scene.light_unit live C C'
  have := unit.iso
  have f := (inc.over A A').qEarns.comp (rot.comp unit.earns.q)
  rwa [← inc.turn_assoc A C A' C' (.hold w), IsIso.hom_inv_id, Category.comp_id] at f

lemma intersection {I : Finset ℝ} {A C : s.A} {f : s.H.obj A ⟶ s.H.obj C}
    (hi : i ∈ s.k.axes) (hj : j ∈ s.k.axes) (ne : i ≠ j)
    (a : s.QEarns (insert i I) f) (b : s.QEarns (insert j I) f) :
    s.QEarns I f := by
  let U (k : ℝ) := s.B.model.spread (↑(insert k I))
  have exp k : U k = s.B.model.pool k ∪ s.B.model.spread I := by
    rw [← s.B.model.spread_singleton, ← s.B.model.spread_union,
      Set.singleton_union, ← Finset.coe_insert]
  have e : U i ∩ U j = s.B.model.spread I := by
    rw [exp, exp, ← Set.inter_union_distrib_right,
      (s.B.model.pool_disjoint hi hj ne).inter_eq, Set.empty_union]
  refine ⟨a.get, fun l k => ?_, a.paid⟩
  change _ ∈ s.R.aqSupport (physical (s.B.model.spread I))
  rw [← e, physical_inter, s.R.aqSupport_inter]
  exact ⟨a.over l k, b.verified a.paid l k⟩

lemma rotate_within {group : Set ℝ} (sub : group ⊆ s.k.axes) (inf : group.Infinite)
    (A : Blank X (.lead s.k.o c)) (C : Blank X (.lead s.k.o d)) (w : ℤ) :
    s.QEarns X.face (A.turn C (s.hold w)) := by
  obtain ⟨i, hi, fresh⟩ := inf.exists_notMem_finset X.face
  obtain ⟨j, hj, unused⟩ := inf.exists_notMem_finset (insert i X.face)
  rw [Finset.mem_insert, not_or] at unused
  exact intersection (sub hi) (sub hj) (Ne.symm unused.1)
    (spare A C (sub hi) fresh w) (spare A C (sub hj) unused.2 w)

lemma rotate (A : Blank X (.lead s.k.o c)) (C : Blank X (.lead s.k.o d)) (w : ℤ) :
    s.QEarns X.face (A.turn C (s.hold w)) := by
  have inf : (s.k.axes \ Set.range s.B.axis).Infinite :=
    fun f => s.B.model.not_countable_axes (f.countable.of_sdiff (Set.countable_range _))
  obtain ⟨U, sub, -, g⟩ := inf.exists_subset_countable_infinite
  exact rotate_within (Set.insert_subset s.k.has (sub.trans Set.sdiff_subset))
    (g.mono (Set.subset_insert ..)) A C w

lemma in_and_out (A : Blank X (.lead i c)) (C : Blank X (.lead s.k.o d)) (w : ℤ) :
    s.QEarns X.face (A.turn C (s.hold w + s.via i)) ∧
    s.QEarns X.face (C.turn A (-(s.hold w + s.via i))) := by
  by_cases h : i = s.k.o
  · subst i
    rw [s.via_o, add_zero]
    exact ⟨rotate A C w, rotate C A (-w)⟩
  exact move A C h w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Move
