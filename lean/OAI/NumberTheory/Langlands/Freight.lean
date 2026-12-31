module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stake
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Resize
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ReturnSlip

/-!
# Stake transport to common targets

Compare the cost of the same generic delivery using different probes:
after a small pitch slack, a more expensive probe all but contains the
delivery via the other probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open EN

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {B D E : FB C} {Q : FG C} {M : LForm Q} {z : M.Cell}

namespace Portrait
variable {P : FG C} {L : LForm P} {x y : L.Cell}
  (a : Portrait x B) (b : Portrait y D) (e : Portrait z E)
  {f : Mor P Q}

lemma inc_lift (h : x ≤ y)
    (hx : CForm.Integral x.val z.val f)
    (hy : CForm.Integral y.val z.val f) :
    a.inc b h ≫ₐ b.lift e hy = a.lift e hx := by
  rw [eq_comm, lift_eq, AF.map_seq, Mor.seq_assoc, gen_lift,
    ← Mor.seq_assoc, gen_inc]

/-- Delivery at z via portrait a and integral morphism, through width H. -/
def freight (hx : CForm.Integral x.val z.val f) (H : ℝ) (s : Sb P) :
    Sb (win H E) :=
  ((win H).map (a.lift e hx)).push (a.patch H s)

lemma freight_inc (hx : CForm.Integral x.val z.val f)
    (hy : CForm.Integral y.val z.val f)
    (h : x ≤ y) (H : ℝ) (s : Sb P) :
    a.freight e hx H s =
      ((win H).map (b.lift e hy)).push (a.carried b h H s) := by
  rw [freight, carried, ← Mor.seq_push, ← AF.map_seq, inc_lift _ _ _ _ hx]


lemma lift_shift (t : ℝ) (hf : CForm.Integral x.val z.val f)
    (hf' : CForm.Integral (BT.shift x t).val (BT.shift z t).val f) :
    (a.shift t).lift (e.shift t) hf' = a.lift e hf := by
  rw [lift_eq,shift_hom,shift_hom, ← Mor.seq_assoc,gen_lift,
    Mor.seq_assoc,Mor.seq_assoc]
  rw [tauIso_inv_nat]

end Portrait

namespace LatticeModifications.Rates.Stake

variable [VelocityKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}
  {x y : State G A} {s : Sb (R.fiber.wire A)} {f : Mor (R.fiber.wire A) Q}
  {H m k : ℝ}
  (u : Stake G A) (q : Studio V)

include q

lemma ship (hs : s ≤ u.cut V)
    {X Y : R.space A} {v w d d' : ℝ}
    (hx : shift (V.draw x) v = X) (hy : shift (V.draw y) w = Y)
    (a : Portrait X B) (b : Portrait Y D) (e : Portrait z E)
    (h : CForm.Integral X.val z.val f) (h' : CForm.Integral Y.val z.val f)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hd' : 0 ≤ d') (hk : 0 < k)
    (hm : m ≤ u.fee x y + d - d' + w - v) :
    gap (spend d (a.freight e h H s)) (spend d' (b.freight e h' H s)) ≤
      toll u.tax m (dist x y) k / k := by

  obtain ⟨_,⟨c⟩⟩ := a.joinable b
  have j : CForm.Integral (X ⊔ Y).val z.val f :=
    CForm.integral_sup.mpr ⟨h,h'⟩
  rw [a.freight_inc c _ _ j le_sup_left, b.freight_inc c _ _ j le_sup_right,
    ← push_spend, ← push_spend]
  refine (Mor.gap_push ..).trans (u.compare q hs hx hy _ _ _ _ _ hH hd hd' hk ?_)
  rw [fee,beta_comm]
  unfold fee at hm
  linarith

lemma sealed (hs : s ≤ u.cut V)
    (a : Portrait (V.draw x) B) (e : Portrait z E)
    (h : CForm.Integral (V.draw x).val z.val f)
    {p l : ℝ} (h' : CForm.Integral (shift (V.draw y) (-p)).val z.val f)
    (hH : 0 ≤ H) (hk : 0 < k)
    (hm : m ≤ u.fee x y - l - p) :
    Sealed (a.freight e h H s) l (toll u.tax m (dist x y) k / k) := by
  rcases le_total l 0 with hl | hl
  · exact .free hl (by unfold toll; positivity)
  obtain ⟨_,⟨b⟩⟩ := q.portray y
  have := u.ship q hs (shift_zero _) rfl a (b.shift _) e h h' hH le_rfl hl hk
    (m := m) (by linarith)
  rw [spend_zero] at this
  exact (gap_anti_right (spend_mono _ le_top) _).trans this

end LatticeModifications.Rates.Stake

namespace LatticeModifications.Rates

section
omit [GenericKit] [LengthComplete C]
variable [LocalCore C] {H m u v ε : ℝ} {X Y : C} {s : Sb X}

lemma Exhibit.unshift {f : Mor X Y} (h : Exhibit H (f.push s) m u ε)
    (cap : thick s ≤ m) : Exhibit H s m u ε := by
  refine exhibit_of_pos h.price cap h.err fun _ => ?_
  have g : through (f.push s) (H-u) ≤ through s (H-u) := by
    rw [through, ← push_spend]
    exact f.gap_push ..
  linarith only [g,h.test le_rfl]

lemma Exhibit.spend (h : Exhibit H s m u ε) (hv : 0 ≤ v) :
    Exhibit H (Rates.spend v s) m (u+v) ε := by
  refine exhibit_of_pos (add_nonneg h.price hv) ((thick_push_le ..).trans h.cap) h.err
    fun le => ?_
  rw [through_shift s hv (sub_nonneg.mpr le.le), show H-(u+v)+v = H-u by ring]
  have z := through_cap h.cap v
  rw [max_eq_left hv] at z
  linarith only [h.test le_rfl,z]

end

variable [LocalCore C]

lemma thick_freight {P : FG C} {L : LForm P} {x : L.Cell}
    (a : Portrait x B) (e : Portrait z E)
    {f : Mor P Q} (hf : CForm.Integral x.val z.val f) (s : Sb P) (H : ℝ) :
    thick (a.freight e hf H s) ≤ rk s :=
  (thick_push_le ..).trans (thick_patch ..)

variable [VelocityKit.{0}] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}
  {x y : State G A} {s : Sb (R.fiber.wire A)}
  {f : Mor (R.fiber.wire A) (R.fiber.wire A)}
  {H m k : ℝ}
  (u : Stake G A) (q : Studio V)

lemma Stake.deliver (q : Studio V) (hs : s ≤ u.cut V)
    (a : Portrait (V.draw x) B) (b : Portrait (V.draw y) D)
    (hx : CForm.Integral (V.draw x).val (V.draw x).val f)
    (hy : CForm.Integral (V.draw y).val (V.draw y).val f)
    {e : ℝ}
    (ex : Exhibit H (b.freight b (hy.seq hy) H s) (rk s) 0 e)
    {r v : ℝ}
    (hf : CForm.Integral (shift (V.draw x) r).val (V.draw y).val f)
    (hH : 0 ≤ H) (hv : 0 ≤ v) (hk : 0 < k)

    (hm : u.fee x y - r + m ≤ v) :
    Exhibit H (a.freight a hx H s) (rk s) v
      (e + toll u.tax m (dist x y) k / k) := by
  have hx' : CForm.Integral (shift (V.draw x) r).val (shift (V.draw x) r).val f :=
    ((CForm.integral_eshift r).mpr hx)
  have z := u.ship q hs (shift_zero _) rfl b (a.shift r) b
    (hy.seq hy) (hx'.seq hf) hH hv le_rfl hk
    (m := m) (by unfold Stake.fee at *; rw [beta_comm]; linarith only [hm])
  rw [dist_comm,spend_zero] at z
  have g := ex.spend hv
  rw [zero_add] at g
  have f' := g.edit (thick_freight ..) z
  rw [Portrait.freight, ← (a.shift r).lift_seq (a.shift r) b hx' hf,
    Portrait.lift_shift _ _ _ hx,
    Portrait.patch_move,AF.map_seq,Mor.seq_push] at f'
  exact f'.unshift (thick_freight ..)

end LatticeModifications.Rates
end OAI.NumberTheory.Langlands
