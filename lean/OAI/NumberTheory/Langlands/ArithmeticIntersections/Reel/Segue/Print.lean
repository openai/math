module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Canvas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Jets

/-!
# Section lattices: changes of coordinates and approximate replacement
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open CategoryTheory.Langlands

open Literal Panel BL BF Filter BLine Theater
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {A B J Y : Row (FB C)}

omit [LMS.CompletionTheory.{0}] in
lemma Shows.left {f : Wire A B} {L H} (h : Shows f L H) (T : BL J.obj) :
    Shows (A := J * A) (B := J * B) (btensor (aid _) f) (T.tensor L) (T.tensor H) := by
  obtain ⟨G, i, hi, s, rfl⟩ := h
  exact ⟨_, btensor (aid _) i, by rw [btensor_seq, hi, Mor.aid_seq, btensor_aid]; rfl,
    (sends_aid.mpr le_rfl).tensor s, (tensor_push ..).symm⟩

omit [LMS.CompletionTheory.{0}] in
lemma Shows.post {f : Wire A B} {L H} (h : Shows f L H)
    (a : IsoA (bd C B.obj) (bd C J.obj)) :
    Shows (A := A) (B := J) (f ≫ₐ a.hom) L (act a H) := by
  obtain ⟨G, i, hi, s, rfl⟩ := h
  exact ⟨act a G, a.inv ≫ₐ i, by rw [Mor.seq_assoc, ← Mor.seq_assoc i, hi, Mor.aid_seq, a.inv_hom],
    (sends_act_inv a G).seq s, (act_push ..).symm⟩

omit [LMS.CompletionTheory.{0}] in
lemma shows_change (f : Wire A J) (g : Wire B J) (s : Wire A B) (i : Wire J A)
    (L : BL A.obj) (F : BL J.obj) (K : BL B.obj)
    (mount : i ≫ₐ s ≫ₐ g = aid _) (lift : Sends i F L)
    (compare : Sends ((s ≫ₐ g) - f) L F) (bottom : Sends g K F) :
    Shows g (push s L K) (push f L F) := by
  refine ⟨F, i ≫ₐ s, by rw [Mor.seq_assoc, mount],
    lift.seq (sends_push s L K), ?_⟩
  apply le_antisymm
  · rw [push_le, sends_from_push]
    have a := le_push f L F
    exact ⟨⟨by simpa using (compare.mono le_rfl a).add (sends_push f L F),
      bottom.mono le_rfl a⟩, a⟩
  · have a := le_push g (push s L K) F
    have t := (sends_push s L K).seq (sends_push g _ F)
    exact (push_le _).mpr ⟨by simpa using t.sub (compare.mono le_rfl a), a⟩

variable {k d r ε : ℝ}
variable (t : IsoA (bd C J.obj) (bd C J.obj))

abbrev taped := btensorIso t (IsoA.refl (bd C A.obj))

omit [LMS.CompletionTheory.{0}] in
lemma taped_le {H : BL (J * A).obj} {L : BL A.obj}
    (ht : Bound t.hom k) (h : H ≤ shift (head J L) r) (e : k + r ≤ ε) :
    act (taped (A := A) t) H ≤ shift (head J L) ε := by
  apply (act_le _).mpr
  exact ((pad_sends_head (A := J) t.hom ht L).move r).mono h (by
    rw [move_move]
    exact move_mono le_rfl e)

lemma taped_gap (k0 : 0 ≤ k) (ht : Bound t.inv k) (H : BL (J * A).obj) (L : BL A.obj) :
    gap ((J * A).point (head J L)) ((J * A).point (act (taped t) H)) ≤
      k + gap ((J * A).point (head J L)) ((J * A).point H) := by
  let a := taped (A := A) t
  let G := head J L
  have l : G ≤ shift (act a G) k := by
    change G ≤ (act a G).move k
    rw [← act_move, le_act]
    exact pad_sends_head (A := J) _ ht L
  apply (gap_triangle _ ((J * A).point (act a G)) _).trans
  apply add_le_add
  · apply le_trans (gap_mono_left ((J * A).point_le_point.mpr l) _)
    rw [Row.point_shift, gap_shift_self, (FB.system C).mass, one_mul]
    exact max_le le_rfl k0
  · apply le_of_eq
    rw [Row.gap_point, Row.gap_point, gap_eq_bGap, gap_eq_bGap]
    exact congrArg ((J * A).dim⁻¹ * ·) (bGap_act a (len C) G H)

/-- For brevity in the rest of the proof we package the two
endpoint lattices and the center deficit. -/
structure Target (A : Row (FB C)) (p : ℕ) [Fact p.Prime] where
  o : BL A.obj
  d : ℝ
  u : Ground p → BL A.obj
  bill : ℝ
  nonneg : 0 ≤ d
  upper (z) : u z ≤ o
  lower (z) : shift o (-d) ≤ u z

@[expose] def Target.bottom (w : Target A p) := shift w.o (-w.d)

structure Print (c : Canvas U V) (w : Target A p)
    (r : ℝ) (i : Wire J B) (f : Ground p → Wire B J) where
  L : BL (B * A).obj
  base : L ≤ head B w.o
  lift : Sends (pad i A) (head J w.bottom) L
  bound : ∀ z ∈ c.D ∩ V.spots, Bound (f z) r
  terminal : ∀ z ∈ c.T, Sends (pad (f z) A) L (shift (head J (w.u z)) r)
  cheap : gap ((J * A).point (head J (w.u c.x))) ((J * A).point
    (push (pad (f c.x) A) L (head J w.bottom))) ≤ w.bill + r

variable {c : Canvas U V} {w : Target A p}

omit [LMS.CompletionTheory.{0}] in
lemma head_mono {L M : BL A.obj} (h : L ≤ M) : head J L ≤ head J M :=
  tensor_mono le_rfl h

omit [LMS.CompletionTheory.{0}] in
lemma head_shift (J : Row (FB C)) (L : BL A.obj) (r : ℝ) :
    head J (shift L r) = shift (head J L) r := tensor_move_right ..

variable {u : Ground p → FB.system C A} {m : Ground p → ℝ}

structure Fits (c : Canvas U V) (u : Ground p → FB.system C A)
    (m : Ground p → ℝ) (w : Target A p) : Prop where
  match_u : ∀ z ∈ c.D, A.point (w.u z) = u z
  match_m : w.bill ≤ c.b.avg (BLine.extend m) (pt c.x) - m c.x

lemma Print.copy {i : Wire J B} {f : Ground p → Wire B J} (P : Print c w r i f)
    (fit : Fits c u m w)
    (r0 : 0 ≤ r) (k0 : 0 ≤ k) (e : k + r ≤ ε)
    (g : Ground p → Wire Y J) (s : Wire B Y) (b : ℝ)
    (bg : ∀ z ∈ c.D ∩ V.spots, Bound (g z) b)
    (mount : ∀ z ∈ c.D ∩ V.spots, i ≫ₐ s ≫ₐ g z = aid _)
    (approx : ∀ z ∈ c.D ∩ V.spots, Bound ((s ≫ₐ g z) - f z) (-w.d))
    (th : Bound t.hom k) (ti : Bound t.inv k)
    (read : Ground p → Wire (Y * A) (J * A))
    (is_read : ∀ z ∈ c.D ∩ V.spots, read z = pad (g z ≫ₐ t.hom) A) :
    Nonempty (Copy c u (A.point w.o) m ε read) := by
  refine ⟨{
    L := push (pad s A) P.L ((head Y w.bottom).move (-b))
    sheet := fun z => act (taped t) (push (pad (f z) A) P.L (head J w.bottom))
    image := fun z h => ?_
    bound := fun z h => ?_
    terminal := fun z h => ?_
    gap_le := ?_
  }⟩
  · rw [is_read z h, ← pad_seq]
    refine Shows.post (J := J * A) (B := J * A) ?_ (taped t)
    apply shows_change _ _ _ (pad i A) _ _ _ _ P.lift
    · rw [pad_seq, pad_sub, Target.bottom, head_shift]
      exact (pad_sends_head _ (approx z h) _).mono P.base le_rfl
    · have n := (pad_sends_head _ (bg z h) w.bottom).move (-b)
      rwa [move_move, add_neg_cancel, move_zero] at n
    · rw [pad_seq, pad_seq, mount z h]
      exact btensor_aid _ _
  · rw [← point_head, ← Row.point_shift, Row.point_le_point]
    apply taped_le t th _ e
    rw [push_le]
    exact ⟨(pad_sends_head _ (P.bound z h) _).mono P.base le_rfl,
      (head_mono ((w.lower z).trans (w.upper z))).trans (le_shift _ r0)⟩
  · rw [← fit.match_u z (c.terminals h).1, ← point_head, ← Row.point_shift, Row.point_le_point]
    apply taped_le t th _ e
    rw [push_le]
    exact ⟨P.terminal z h, (head_mono (w.lower z)).trans (le_shift _ r0)⟩
  · rw [← fit.match_u c.x c.center.1, ← point_head]
    apply (taped_gap t k0 ti _ _).trans
    apply (add_le_add le_rfl P.cheap).trans
    rw [add_left_comm]
    exact add_le_add fit.match_m e

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
