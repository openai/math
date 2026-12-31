module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Descending
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Discount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Stroke
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BF.BFComplete

/-!
# Assaying a list with one finite set of pins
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

variable {c : Canvas U V} {w : Target A p} {r : ℝ}
variable {T : Theater (Ground p) (FB.system C)} {m : Ground p → ℝ}

/-- For use on a clipped problem. -/
structure Funded (T : Theater (Ground p) (FB.system C)) (c : Canvas U V)
    (w : Target A p) (m : Ground p → ℝ) : Prop where
  valid : T.Valid
  sub : U ⊆ T.U
  op : IsOpen U
  money : T.Money (fun z => A.point (w.u z)) m
  budget : c.b.avg (BLine.extend m) (pt c.x) - m c.x ≤ w.bill

variable {n l : ℕ}

/-- Interface on jet wires. `atSpot z` reads columns centered at
parameter z. Those actual columns needed at the center and for the
poles. Drag test in rent normalization (no loss proportional to
number of pins). -/
structure Assay (T : Theater (Ground p) (FB.system C)) (c : Canvas U V)
    (w : Target A p) (r : ℝ) (radius : PosReal → PosReal)
    (v : Fin n → Pt V.P) (f : Ground p → Wire B J) (a : Fin l → c.T) where
  pins : Row (FB C)
  out : Fin l → Wire pins J
  atSpot : Ground p → Wire J pins
  outer : Fin n → Wire J pins
  out_bound (j) : Bound (out j) 0
  bound : ∀ z ∈ V.spots, pt z ∈ U → Bound (atSpot z) r
  localize : ∀ y ∈ U, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
    ∃ g, (T.onStage W).Plays g ∧ (∀ z, Bound (g z) r) ∧
      ∀ z ∈ V.spots, pt z ∈ W → ∀ j,
        w.u z ≠ w.u (a j) → atSpot z ≫ₐ out j = g z ≫ₐ out j
  center_lift : ∃ h : Wire J B, Bound h 0 ∧ h ≫ₐ f c.x = aid _ ∧
    ∀ j, h ≫ₐ f (a j) = atSpot c.x ≫ₐ out j
  outer_lift (i) : ∃ h : Wire J B, Bound h 0 ∧ h ≫ₐ f c.x = 0 ∧
    ∀ j, h ≫ₐ f (a j) = outer i ≫ₐ out j
  wiggle : ∀ z ∈ c.E ∩ V.spots, ∀ i, ∀ η : PosReal,
    dist (V.focus z) (v i) ≤ (radius η : ℝ) →
      rent (atSpot z - outer i) (base _) (shift (base _) (-w.d)) ≤ (η : ℝ)

omit [LMS.CompletionTheory.{0}] in
private lemma reserve_mem {I : Type} (L : BL J.obj) (H : BL Y.obj) (g : I → Wire J Y)
    (i : I) (s : List I) (hi : i ∈ s) : Sends (g i) L (reserve H L g s) := by
  induction s with
  | nil => simp at hi
  | cons k s ih =>
    rw [reserve]
    rcases List.mem_cons.mp hi with e|e
    · subst k
      exact sends_push _ _ _
    · exact (ih e).mono le_rfl (le_push _ _ _)

private lemma fee_tiny (g h : Wire J Y) (z : Ground p) (G : BL (Y * A).obj)
    (fl : head Y w.bottom ≤ G) (free : Sends (pad h A) (head J w.o) G) :
    rent (pad g A) (head J (w.u z)) G ≤ rent (g - h) (base _) (shift (base _) (-w.d)) := by
  let K := shift (base Y.obj) (-w.d)
  let L := pull (g - h) (base _) K
  let N := L.tensor (w.u z)
  have n : N ≤ head J (w.u z) := tensor_mono (pull_le ..) le_rfl
  have a : Sends (pad (g - h) A) N G := by
    apply ((sends_pull (g - h) (base _) K).tensor (sends_aid.mpr le_rfl)).mono le_rfl
    apply le_trans _ fl
    rw [Target.bottom, head_shift]
    change ((base _).move _).tensor _ ≤ _
    rw [tensor_move_left]
    exact move_mono (head_mono (w.upper z)) le_rfl
  have b := free.mono (n.trans (head_mono (w.upper z))) le_rfl
  rw [← pad_sub] at a
  have inside : N ≤ pull (pad g A) (head J (w.u z)) G :=
    (le_pull _).mpr ⟨n, by simpa using a.add b⟩
  unfold rent
  apply (gap_anti_right ((J * A).point_le_point.mpr inside) _).trans
  unfold head N
  rw [Row.point_tensor, Row.point_tensor, LMS.gap_mul_left]

private lemma fee_bound {g : Wire J Y} (b : Bound g r)
    (z : Ground p) (G : BL (Y * A).obj)
    (fl : shift (head Y w.bottom) r ≤ G) :
    |rent (pad g A) (head J (w.u z)) G| ≤ w.d := by
  have l : shift (head J (w.u z)) (-w.d) ≤ head J w.bottom := by
    rw [Target.bottom, head_shift]
    exact move_mono (head_mono (w.upper _)) le_rfl
  have inside := (le_pull (pad g A)).mpr
    ⟨l.trans (head_mono (w.lower z)), (pad_sends_head g b w.bottom).mono l fl⟩
  rw [rent, abs_of_nonneg (gap_nonneg _ _)]
  apply (gap_anti_right ((J * A).point_le_point.mpr inside) _).trans
  rw [Row.point_shift, gap_self_shift, (FB.system C).mass, one_mul, neg_neg]
  exact max_le le_rfl w.nonneg

omit [LMS.CompletionTheory.{0}] in
private lemma pad_zero : pad (0 : Wire J Y) A = 0 := by
  simpa using (pad_sub (0 : Wire J Y) 0 A).symm

omit [LMS.CompletionTheory.{0}] in
private lemma through {g : Wire J Y} (b : Bound g 0) (L : BL A.obj) :
    Sends (pad g A) (head J L) (head Y L) := by
  simpa only [move_zero] using pad_sends_head g b L

variable [Rack.NatTransferWorks.{0,0}] {radius : PosReal → PosReal}
    {v : Fin n → Pt V.P} {f : Ground p → Wire B J} {a : Fin l → c.T}

private lemma Assay.play (q : Assay T c w r radius v f a)
    (r0 : 0 ≤ r) (fund : Funded T c w m)
    (G : BL (q.pins * A).obj)
    (floor : shift (head q.pins w.bottom) r ≤ G)
    (free : ∀ i, Sends (pad (q.outer i) A) (head J w.o) G)
    (screen : ∀ y ∈ shift (head q.pins w.o) r,
      (∀ j, run (pad (q.out j) A) y ∈ shift (head J (w.u (a j))) r) → y ∈ G)
    (cheap : ∀ D : Discount c m w.d radius v, D.fee c.x ≤ w.bill + r) :
    rent (pad (q.atSpot c.x) A) (head J (w.u c.x)) G ≤ w.bill + r := by
  let g z := rent (pad (q.atSpot z) A) (head J (w.u z)) G
  suffices ∃ D : Discount c m w.d radius v, D.fee c.x = g c.x by
    obtain ⟨D,h⟩ := this
    exact h.ge.trans (cheap D)
  refine discount_of_local c _ radius v g (fun z s hz => fee_bound (q.bound z s hz) z G floor)
    ?_ (fun z e i η d => (fee_tiny _ _ _ G ((le_shift _ r0).trans floor) (free i)).trans
      (q.wiggle z e i η d))
  intro y hy
  obtain ⟨W, op, yw, sub, b, plays, bound, localizes⟩ := q.localize y hy
  have t := sub.trans fund.sub
  obtain ⟨fee, ct, psh, values⟩ := audition (fund.valid.onStage op t)
    ((fund.money.pad (0 : FB.system C J)).onStage fund.valid op t) (plays.padded_right A) G
  refine ⟨W, op, yw, sub, fee, ct, psh, fun z s hz => ?_⟩
  unfold g
  rw [← values z (head J (w.u z)) (point_head ..)]
  apply rent_congr
  rw [pad_sub]
  have d := pad_sends_head _ ((q.bound z s (sub hz)).sub (bound z)) (w.u z)
  intro x hx
  refine screen _ (move_mono (head_mono (w.upper z)) le_rfl (d x hx)) (fun j => ?_)
  by_cases eqn : w.u z = w.u (a j)
  · rw [← eqn]
    exact ((through (q.out_bound j) (w.u z)).move r) _ (d x hx)
  · rw [← run_seq, pad_seq, Mor.sub_seq, localizes z s hz j eqn, sub_self, pad_zero]
    exact sends_zero (head J (w.u z)) _ x hx

lemma Assay.achieve (q : Assay T c w r radius v f a)
    (r0 : 0 ≤ r) (fund : Funded T c w m)
    (cheap : ∀ D : Discount c m w.d radius v, D.fee c.x ≤ w.bill + r) :
    Achieve f c w r l a := by
  let p j := pad (q.out j) A
  let toll j := shift (head J (w.u (a j))) r
  obtain ⟨H, check⟩ := screen (shift (head q.pins w.o) r) p toll
  let s := List.ofFn (id : Fin n → Fin n)
  let outer i := pad (q.outer i) A
  let G := reserve H (head J w.o) outer s
  have h : H ≤ G := le_reserve ..
  have base : shift (head q.pins w.bottom) r ≤ H := by
    intro x hx
    refine (check x).mpr ⟨?_, fun j => ?_⟩
    · exact move_mono (head_mono ((w.lower c.x).trans (w.upper _))) le_rfl hx
    · exact ((through (q.out_bound j) w.bottom).mono le_rfl (head_mono (w.lower _))).move r x hx
  have low := q.play r0 fund G (base.trans h)
    (fun i => reserve_mem _ _ outer i s (by simp [s]))
    (fun y hy hj => h ((check y).mpr ⟨hy,hj⟩)) cheap
  let jx := head J (w.u c.x)
  let ev z := pad (f z) A
  let incl (g : Wire (J * A) (q.pins * A)) (k : Wire (J * A) (J * A)) (L) :=
    ∃ i : Wire (J * A) (B * A), Sends i L (head B w.o) ∧ i ≫ₐ ev c.x = k ∧
      ∀ j, i ≫ₐ ev (a j) = g ≫ₐ p j
  have pole i : incl (outer i) 0 (head J w.o) := by
    obtain ⟨k,b,c0,eqn⟩ := q.outer_lift i
    refine ⟨pad k A, through b _, ?_, fun j => ?_⟩
    · unfold ev
      rw [pad_seq, c0, pad_zero]
    · unfold ev outer p
      rw [pad_seq, eqn, pad_seq]
  have center : incl (pad (q.atSpot c.x) A) (aid _) jx := by
    obtain ⟨k,b,c0,eqn⟩ := q.center_lift
    refine ⟨pad k A, (through b _).mono (head_mono (w.upper _)) le_rfl, ?_, fun j => ?_⟩
    · unfold ev
      rw [pad_seq, c0]
      exact btensor_aid ..
    · unfold ev p
      rw [pad_seq, eqn, pad_seq]
  have j : ∀ j, Sends (p j) H (toll j) := fun i x hx => ((check x).mp hx).2 i
  obtain ⟨Z, cap, tolls, gap⟩ := correct (v := fun j => ev (a j)) j s (fun i _ => pole i)
    center (head J w.bottom)
  refine ⟨Z,cap,tolls,?_⟩
  have g := gap.trans low
  rwa [bring_point, Row.gap_point, inv_mul_le_iff₀ (Row.dim_pos _)] at g

variable [Subsingleton (Eval C)] {d : Shelf p (BF C)}

lemma delivered [LengthComplete C] (h : d.Ready) (δ : PosReal)
    (r0 : 0 < r) (fund : Funded T c w m)
    (prep : ∀ n, ∀ v : Fin n → Pt V.P, (∀ i, v i ∈ c.poles) →
      (∀ y ∈ c.points, Safe (readings δ c.pin (V.focus c.x) v y) r) ∧
      (∀ l : ℕ, 0 < l → ∀ a : Fin l → c.T,
        Nonempty (Assay T c w r radius v (jetWire h c δ v) a))) :
    Delivered h c δ w r := by
  have bill := (fund.money.tender.receipt fund.valid).2.mono fund.sub
  have ok : 0 ≤ w.bill := by
    apply le_trans _ fund.budget
    have s := (bill.mono c.compare).extend_le_sum c.inside
    rw [(bill _ (c.compare c.inside)).extend_pt] at s
    exact sub_nonneg.mpr s
  obtain ⟨n,v,poles,inj,cheap⟩ := auction c fund.op bill w.d radius r0
  obtain ⟨safe,get⟩ := prep n v poles
  refine ⟨n,v,poles,inj,safe,
    produce _ (fun z e => stroke_bound h _ _ (safe _ ⟨z,e,rfl⟩)) (add_nonneg ok r0.le)
      (insert_bound ..) ?_ ?_⟩
  · exact (stroke_insert h _ _ _ (safe _ ⟨_,c.center,rfl⟩) _ _
      (readings_fills _ _ _ _)).trans (stroke_id h _)
  · intro l hl a
    obtain ⟨q⟩ := get l hl a
    exact q.achieve r0.le fund fun D => (cheap D).trans (add_le_add fund.budget le_rfl)

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
