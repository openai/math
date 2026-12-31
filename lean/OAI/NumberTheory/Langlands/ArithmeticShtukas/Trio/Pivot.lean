module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Border.Bite
public import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# Prior shifts on a ribbon
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

open Border

variable {c} in
lemma Tracks.cost [HaveTight] {x : c.S.pred (bip X Y)} {u}
    (h : c.Tracks x u) (z) {t : ℝ} (ht : 0 < t) :
    c.cost t (u z) ≤ t * rk (c.S.ker (c.residue x)) := by
  apply le_of_add_le_add_right (a := t * rk (c.S.ran (c.residue x)))
  rw [← mul_add, show rk (c.S.ker _) + rk (c.S.ran _) = _ from
    c.S.len.ker_add_ran (c.residue x)]
  refine le_trans (add_le_add_right (h.first z ht) _) (le_of_eq ?_)
  change _ = t * rk (c.residue x)
  rw [c.residue_rank, ← c.rk_sp z ht h.cover, h.sp]
  exact ((len _).ker_add_rk _).trans ((c.ev t).len_graphSb _ _).symm

/-- A suitable angle for slots. -/
structure Ribbon where
  b : Bite c.T.K
  stable : b.Stable c.d.good
  narrow : b.δ < c.d.P

namespace Ribbon
variable {c} (r : c.Ribbon)

def panel (a : ℝ) : c.Plate :=
  ⟨r.b.layer a,0,fun {_} h => r.stable.right (c.d.rung_good _ h) _⟩

lemma le {a d} (h : a ≤ d) : r.panel a ≤ r.panel d :=
  r.b.layer_mono h

abbrev slot (V) (a) := (r.panel a).slot V
abbrev snip (V) (a d) := (r.panel a).snip V (r.panel d)
abbrev needle (V) (a s) := (r.panel a).needle V s
abbrev side (V) (a z) {t : ℝ} (ht : 0 < t) (x : c.S.pred X) := (r.panel a).side V z ht x

/-- Shift by a specified prior; normalized absolute cost per spectator rank. -/
structure Pivot (V : c.A.N) (b ε : ℝ) where
  slide (a : ℝ) : c.Loop (r.slot V a) (r.slot V (a+b))
  poly {a : ℝ} (ha : 0 ≤ a) : c.Polynomial (slide a)
  cheap {a : ℝ} (ha : 0 ≤ a) (z) {t : ℝ} (ht : 0 < t) :
    c.cost t (slide a z) ≤ t * ε * c.A.W.rank V
  snip {a d : ℝ} (ha : 0 ≤ a) (hd : a ≤ d) (z) :
    slide d z ≫ₐ r.snip V (d+b) (a+b) z = r.snip V d a z ≫ₐ slide a z
  needle {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (z) :
    slide a z ≫ₐ r.needle V (a+b) s z = r.needle V a s z ≫ₐ slide a z
  sends {a : ℝ} (ha : 0 ≤ a) (z) {t : ℝ} (ht : 0 < t) {X : c.B.R.N} (x : c.S.pred X) :
    c.sends (c.G X ◁ₐ slide a z) (r.side V a z ht x) (r.side V (a+b) z ht x)

variable {U V W : c.A.N} {r} {b ε : ℝ}

def Pivot.expand (p : r.Pivot V b ε) (j : IsoA U (V ⊗ₒ W)) : r.Pivot U b ε where
  slide a z := c.twist ((r.panel a).expand j) ((r.panel _).expand j) (p.slide a z ▷ₐ W)
  poly ha := (c.poly_const _).seq (((p.poly ha).wr _).seq (c.poly_const _))
  cheap ha z _ ht := by
    rw [c.cost_twist,c.cost_tensor,c.A.W.rank_iso j,c.A.R.rank_tensor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.cheap ha z ht) (c.A.W.rank_nonneg _)
  snip {a d} ha hd z := by
    unfold Ribbon.snip Plate.snip
    rw [← (r.panel (d+b)).twist_wr j (r.panel (a+b)), ← (r.panel d).twist_wr j (r.panel a),
      c.twist_seq,c.twist_seq,← wr_seq,← wr_seq]
    exact congrArg (fun f => c.twist _ _ (f ▷ₐ W)) (p.snip ha hd z)
  needle {a s} ha hs z := by
    unfold Ribbon.needle Plate.needle
    rw [← (r.panel (a+b)).twist_wr j _, ← (r.panel a).twist_wr j _,
      c.twist_seq,c.twist_seq,← wr_seq,← wr_seq]
    exact congrArg (fun f => c.twist _ _ (f ▷ₐ W)) (p.needle ha hs z)
  sends ha z _ ht _ x :=
    Plate.sends_expand _ j _ _ _ _ x (p.sends ha z ht x)

variable [HavePrior]

def Whole (r : c.Ribbon) := c.lvl.Whole c.χ c.d.p r.b.cell
abbrev Lift (r : c.Ribbon) (b ε : ℝ) :=
  c.tape.PriorLift c.q c.d.p c.χ r.b.cell b ε

namespace Lift

variable (l : r.Lift b ε)

abbrev arrow (a) := c.loop (l.shift a)

lemma rung {a} (ha : 0 ≤ a) : (c.rung 0).mem (l.shift a) :=
  c.T.mem_atLevel.mpr fun _ h =>
    l.invariance ha ((r.stable.right (c.d.rung_good _ h)))

lemma tracks {a} (ha : 0 ≤ a) : c.Tracks (l.shift a) (arrow l a) :=
  c.tracks_loop (c.cover (rung l ha)) (l.residue_arrow ha)

def pivot : r.Pivot (c.G l.E) b ε where
  slide a z := c.twist ((r.panel a).twin l.E) ((r.panel _).twin l.E) (arrow l a z)
  poly ha := (c.poly_const _).seq (((tracks l ha).poly (rung l ha)).seq (c.poly_const _))
  cheap ha z _ ht := by
    erw [c.cost_twist,c.rank_G,l.mass,mul_one]
    exact ((tracks l ha).cost z ht).trans (mul_le_mul_of_nonneg_left (l.ker_le ha) ht.le)
  snip {a d} ha hd z := by
    unfold snip Plate.snip
    erw [← (r.panel (d+b)).twist_twin (r.panel (a+b)), ← (r.panel d).twist_twin (r.panel a),
      c.twist_seq,c.twist_seq]
    exact congrArg _ (((tracks l (ha.trans hd)).seq (((r.panel (a+b)).tracks_proj
      (Plate.size_le (r.le (show a+b ≤ d+b by gcongr)))).right _)).eq
      ((((r.panel a).tracks_proj (Plate.size_le (r.le hd))).right _).seq (tracks l ha))
      (l.rest ha hd) z)
  needle {a s} ha hs z := by
    unfold needle Plate.needle
    erw [← (r.panel (a+b)).twist_twin _, ← (r.panel a).twist_twin _,c.twist_seq,c.twist_seq]
    exact congrArg _ (((tracks l ha).seq (((r.panel (a+b)).tracks_shift hs).right _)).eq
      ((((r.panel a).tracks_shift hs).right _).seq (tracks l ha)) (l.endom ha hs) z)
  sends {a} ha z _ ht _ x :=
    (r.panel a).sends_twin (r.panel (a+b)) l.E (tracks l ha) x (l.jet ha x) z ht

end Lift

lemma lift_exists (h : r.Whole) (hb : 0 < b) (he : 0 < ε) : Nonempty (r.Lift b ε) :=
  c.tape.prior (c.uses _) (c.uses _) c.travel c.label h
    (show r.b.δ - 0 < c.d.P by rw [sub_zero]; exact r.narrow)
    (fun z hz => Set.Ioc_subset_Icc_self (r.b.mem.mp hz).1) hb he

lemma troupe (h : r.Whole) (he : 0 < ε) (s : Finset ℝ) :
    ∃ V, c.A.W.rank V = r.b.mass⁻¹ ∧
      ∀ a ∈ s, 0 < a → Nonempty (r.Pivot V a ε) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp := r.b.mass_pos
    refine ⟨(r.panel (r.b.mass⁻¹/r.b.mass)).obj, ?_, by simp⟩
    rw [Plate.rank]
    change (r.b.layer _).mass = _
    rw [r.b.layer_mass, max_eq_right (by positivity), div_mul_cancel₀ _ hp.ne']
  | @insert a s _ ih =>
    obtain ⟨V,hV,sV⟩ := ih
    by_cases ha : 0 < a
    · obtain ⟨l⟩ := lift_exists h ha he
      refine ⟨V ⊗ₒ c.G l.E, ?_, ?_⟩
      · rw [c.A.R.rank_tensor,c.rank_G,l.mass,mul_one,hV]
      intro b hb hb'
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ⟨(Lift.pivot l).expand (tBraid ..)⟩
      · obtain ⟨p⟩ := sV b hb hb'
        exact ⟨p.expand (.refl _)⟩
    · exact ⟨V,hV,fun b hb hb' => sV b ((Finset.mem_insert.mp hb).resolve_left
        (fun e => ha (e ▸ hb'))) hb'⟩

end Ribbon

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
