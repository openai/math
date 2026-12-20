module
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Mesh
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Diagonal
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA
open scoped Classical

variable (H : Hall) {i d : Slots}

lemma pack_shift (k i : Slots) (x : k → H.Pt i) (t : ℝ) :
    shift (H.pack k i x) t = H.pack k i (fun a => shift (x a) t) :=
  (H.stack_shift k i x t).symm

lemma pack_sups (k i : Slots) {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (x : α → k → H.Pt i) :
    H.pack k i (fun a => s.sup' hs (fun j => x j a)) =
      s.sup' hs (fun j => H.pack k i (x j)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ h ih => rw [Finset.sup'_cons h, ← ih, ← pack_sup]; simp_rw [Finset.sup'_cons h]

lemma pack_capped (k i : Slots) {x : k → H.Pt i} (hx : ∀ a, Capped (x a)) :
    Capped (H.pack k i x) := by
  choose l u h using hx
  exact ⟨Finset.univ.inf' Finset.univ_nonempty l, Finset.univ.sup' Finset.univ_nonempty u, H.pack_cap _ _ (fun a => InCap.mono (h a)
    (Finset.inf'_le l (Finset.mem_univ a)) (Finset.le_sup' u (Finset.mem_univ a)))⟩

/-- Swap active indices on selected blocks after repetition. -/
abbrev twist (k d i : Slots) (on : k → Bool) :
    Equiv.Perm (d.prod (k.prod (d.prod i))) where
  toFun p := if on p.2.1 then (p.2.2.1, p.2.1, p.1, p.2.2.2) else p
  invFun p := if on p.2.1 then (p.2.2.1, p.2.1, p.1, p.2.2.2) else p
  left_inv := by intro p; by_cases h : on p.2.1 <;> simp [h]
  right_inv := by intro p; by_cases h : on p.2.1 <;> simp [h]

abbrev blow (k d i : Slots) (on : k → Bool) (x : H.Pt (k.prod (d.prod i))) :=
  H.perm (twist k d i on) (H.rep d x)

lemma blowRow (k d i : Slots) (on : k → Bool) :
    RowMap (H.blow k d i on) :=
  (H.permRow _).comp (H.repRow _)

abbrev flipIf (d i : Slots) (b : Bool) : Equiv.Perm (d.prod (d.prod i)) :=
  if b then swapOut d d i else .refl _

lemma blow_pack (k d i : Slots) (on : k → Bool) (x : k → H.Pt (d.prod i)) :
    H.blow k d i on (H.pack k _ x) =
      H.bp k (fun c => if on c then H.flip (H.rep d (x c)) else H.rep d (x c)) := by
  have sel (c) : (if on c then H.flip (H.rep d (x c)) else H.rep d (x c)) =
      H.perm (flipIf d i (on c)) (H.rep d (x c)) := by
    unfold flipIf
    split
    · rfl
    · exact (H.faces _).ext ((H.faces _).perm _) (fun _ _ => Iff.rfl)
  simp_rw [sel]
  apply (((Face.pack _ _ (fun _ => H.faces _)).rep _).perm _).ext
    ((Face.pack _ _ (fun _ => ((H.faces _).rep _).perm _)).perm _)
  intro n u
  refine forall_comm.trans (forall_congr' (fun c => forall_congr' (fun a => ?_)))
  by_cases hc : on c <;> simp [twist, flipIf, hc, swapOut]

lemma rep_pack (k d i : Slots) (x : k → H.Pt i) :
    H.rep d (H.pack k i x) = H.bp k (fun c => H.rep d (x c)) :=
  ((Face.pack _ _ (fun _ => H.faces _)).rep d).ext
    ((Face.pack _ _ (fun _ => (H.faces _).rep d)).perm _) (fun _ _ => forall_comm)

variable {H}

namespace Segment

variable {q : Request} (s : Segment H q) (G : Gauge q.p)
local notation "dQ" => fins q.D

abbrev blocks (_s : Segment H q) (G : Gauge q.p) := Slots.of (Bool × G.Nodes)
abbrev ids (_s : Segment H q) (G : Gauge q.p) := Slots.of (Option (G.Nodes × G.Nodes))
abbrev inner := (s.blocks G).prod ((dQ).prod s.i)

def base : s.blocks G → H.Pt ((dQ).prod s.i)
  | (true, _) => s.a
  | (false, j) => shift s.b (-G.u j)

def liftBase (t : ℝ) (c : s.blocks G) :=
  shift (s.base G c) (t * if c.1 then 0 else 40)

def target (t : ℝ) (c : s.blocks G) :=
  if c.1 then s.interpolant G t else shift (s.liftBase G t c) (t*(-20))

lemma base_capped (c) : Capped (s.base G c) := by
  rcases c with ⟨_ | _, j⟩
  · exact s.capB.shift _
  · exact s.capA

def line : (s.ids G) → ℝ → H.Pt (s.inner G)
  | none => fun t => H.pack _ _ (s.liftBase G t)
  | some (j, l) =>
    diagonal (k := s.blocks G) (a := (true, j)) (b := (false, l))
      (by simp) (s.base G) (G.u l + 20)

lemma line_literal (w) : H.Literal _ (s.line G w) := by
  rcases w with _ | ⟨j, l⟩
  · exact literal_stack ..
  · exact diagonal_literal _ _ (by linarith [(G.limits l).1])

abbrev y := H.pack _ _ (s.base G)

lemma base_le_lift {t : ℝ} (ht : 0 ≤ t) (c) : s.base G c ≤ s.liftBase G t c :=
  le_shift _ (mul_nonneg ht (by split <;> norm_num))

lemma line_bounds (w) {t : ℝ} (ht : 0 ≤ t) :
    s.y G ≤ s.line G w t ∧ s.line G w t ≤ shift (s.y G) (t*40) := by
  rcases w with _ | ⟨j, l⟩
  · rw [y, line, pack_shift]
    exact ⟨H.pack_le _ _ (s.base_le_lift G ht), H.pack_le _ _ fun c =>
      monotone_shift _ (mul_le_mul_of_nonneg_left (by split <;> norm_num) ht)⟩
  · rw [line]
    have hl := G.limits l
    exact (diagonal_bounds _ _ (by linarith [hl.1]) ht).imp id (fun h =>
      h.trans (monotone_shift _ (mul_le_mul_of_nonneg_left (by linarith [hl.2]) ht)))

abbrev down (w) (t) := shift (s.line G w t) (t * (-20))

def part (t : ℝ) : s.ids G → s.blocks G → H.Pt ((dQ).prod s.i)
  | none, c => shift (s.liftBase G t c) (t*(-20))
  | some (j, l), c =>
    let v := shift (s.liftBase G t c) (t*(-20))
    if c = (true, j) then v ⊔ Mesh.term s.a s.b t (G.u l) else v

lemma part_eq (w) {t : ℝ} (ht : 0 ≤ t) :
    s.down G w t ⊔ s.down G none t = H.pack _ _ (s.part G t w) := by
  rw [down, down, ← shift_sup]
  rcases w with _ | ⟨j, l⟩
  · rw [sup_idem, line, pack_shift]; rfl
  rw [line, line, diagonal_join _ _ _ _ _ (s.base_le_lift G ht), pack_shift]
  · congr 1
    funext c
    rw [part]
    dsimp only
    split
    · subst c
      rw [shift_sup, shift_shift, show t*(G.u l+20)+t*(-20)=t*G.u l by ring]
      rfl
    · rfl
  · refine (shift_mono _ inf_le_right).trans (monotone_shift _ ?_)
    exact mul_le_mul_of_nonneg_left (by simp; linarith [(G.limits l).2]) ht

abbrev unite (t) (c) :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => s.part G t w c)

lemma unite_eq (t) (c) : s.unite G t c = s.target G t c := by
  rcases c with ⟨_ | _, j⟩
  · apply le_antisymm
    · refine Finset.sup'_le _ _ (fun w _ => ?_)
      rcases w with _ | ⟨j', l⟩ <;> simp [part, target]
    · exact Finset.le_sup' (fun w => s.part G t w (false, j)) (Finset.mem_univ none)
  · change _ = s.interpolant G t
    have low (l) : Mesh.term s.a s.b t (G.u l) ≤ s.interpolant G t :=
      (s.interpolant_le G).mp le_rfl l
    have hbase : shift (s.liftBase G t (true, j)) (t*(-20)) ≤ s.interpolant G t := by
      have h := low 0
      change Mesh.term _ _ _ (Mesh.strike _ 0) ≤ _ at h
      rw [Mesh.first s.close.1] at h
      simpa [liftBase, base] using h
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun w _ => ?_)
      rcases w with _ | ⟨j', l⟩
      · exact hbase
      · rw [part]
        dsimp only
        split
        · exact sup_le hbase (low l)
        · exact hbase
    · rw [s.interpolant_le G]
      intro l
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (some (j, l))))
      rw [part]; simp

lemma line_sup {t} (ht : 0 ≤ t) :
    Finset.univ.sup' Finset.univ_nonempty (fun w => s.down G w t) =
      H.pack _ _ (s.target G t) := by
  rw [← show s.unite G t = s.target G t from funext (s.unite_eq G t)]
  unfold unite
  rw [pack_sups]
  simp_rw [← s.part_eq G _ ht]
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun w hw => le_sup_left.trans
      (Finset.le_sup' (fun x => s.down G x t ⊔ s.down G none t) hw))
  · have h (w) := Finset.le_sup' (fun x => s.down G x t) (Finset.mem_univ w)
    exact Finset.sup'_le _ _ (fun w _ => sup_le (h w) (h none))

abbrev up : H.Pt (s.inner G) → H.Pt ((dQ).prod (s.inner G)) :=
  H.blow _ _ _ Prod.fst

lemma up_start : s.up G (s.y G) = H.rep dQ (s.y G) := by
  rw [up, y, blow_pack, rep_pack]
  congr 1
  funext c
  rcases c with ⟨_ | _, j⟩
  · rfl
  · exact s.passive.flip_rep

lemma dp_up (k : Slots) (g : (k.prod dQ).GLQ) (t : ℝ) :
    H.dp k dQ _ g (s.up G (H.pack _ _ (s.target G t))) =
      H.dp k dQ _ g (s.interpolant G t) / Real.sqrt 2 := by
  let x (c : s.blocks G) :=
    if c.1 then H.flip (H.rep dQ (s.target G t c)) else H.rep dQ (s.target G t c)
  let f (c : Bool × G.Nodes) := H.dp k dQ _ g (x c)
  let D := H.dp k dQ _ g (s.interpolant G t)
  have prim (j) : f (true, j) = D :=
    H.dp_bp_const k dQ g (s.interpolant G t)
  have aux (j) : f (false, j) = 0 :=
    (H.passive_rep dQ (s.target G t (false, j))).dp ..
  apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by positivity))).mp
  rw [up, blow_pack, H.dp_bp, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change (∑ c, f c ^ 2) / Fintype.card (Bool × G.Nodes) = D ^ 2 / 2
  rw [Fintype.sum_prod_type]
  simp [prim, aux]
  field_simp

abbrev ray (w : s.ids G) (t : ℝ) := s.up G (s.down G w t)

lemma ray_literal (w) : H.Literal _ (s.ray G w) :=
  (((s.line_literal G w).scalar_shift (-20)).rep dQ).perm _

lemma ray_bounds (w) {t : ℝ} (ht : 0 ≤ t) :
    shift (H.rep dQ (s.y G)) (-20*t) ≤ s.ray G w t ∧
      s.ray G w t ≤ shift (H.rep dQ (s.y G)) (20*t) := by
  have r : RowMap (s.up G) := H.blowRow ..
  obtain ⟨h, k⟩ := s.line_bounds G w ht
  rw [← s.up_start G, ← r.shift_eq, ← r.shift_eq, mul_comm (-20) t]
  refine ⟨r.mono (shift_mono _ h), r.mono ((shift_mono _ k).trans ?_)⟩
  dsimp
  rw [shift_shift]
  exact monotone_shift _ (le_of_eq (by ring))

lemma ray_zero (w) : s.ray G w 0 = H.rep dQ (s.y G) := by
  have h := s.ray_bounds G w (t := 0) le_rfl
  rw [mul_zero, mul_zero, shift_zero] at h
  exact le_antisymm h.2 h.1

lemma separates_ray :
    H.Separates q (s.inner G)
      (fun t => Finset.univ.sup' Finset.univ_nonempty (fun w => s.ray G w t)) := by
  intro t ht ht'
  have r : RowMap (s.up G) := H.blowRow ..
  simp_rw [ray, ← r.sup_nonempty, s.line_sup G ht.le, s.dp_up]
  exact s.interpolant_meets G ⟨t, ht.le, ht'⟩ ht

def witness : H.Witness q where
  i := s.inner G
  y := s.y G
  capped := H.pack_capped _ _ (s.base_capped G)
  rays := s.ids G
  z := s.ray G
  zero := s.ray_zero G
  literal := s.ray_literal G
  bound w t ht := by rw [s.ray_zero]; exact s.ray_bounds G w ht
  separates := s.separates_ray G

end Segment

public theorem segment_api : SegmentAPI where
  segment {H q B} h := by
    obtain ⟨s⟩ := h.segment
    obtain ⟨G⟩ := gauge_exists q.p
    exact ⟨s.witness G⟩

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
