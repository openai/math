module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Evergreen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.SapGoal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.BranchGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Ladder
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Rung
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Alley

/-!
# Interchange at a station

A common high-width crate for both operations and an evaluation system
giving tree basis and descent. Combine an interchange on that priced ray
with a power argument in the diagonal case.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open _root_.CategoryTheory

open LatticeModifications Supply PIT Emission Cuisine Stereo Cache Lab Shuttle DG UpperHalfPlane

set_option autoImplicit false

section

variable {F : Face} {H : F → ℚ}

lemma threshold (h : ∀ i, 0 < H i) (b : ℝ) :
    ∃ L : ℚ, 1 ≤ L ∧ ∀ i, b < ((L : ℝ) - 1) * H i := by
  obtain ⟨d, hd⟩ := (Set.finite_range (fun i => b / (H i : ℝ))).bddAbove
  obtain ⟨L, hL⟩ := exists_rat_gt (max (d + 1) 1)
  refine ⟨L, ?_, fun i => (div_lt_iff₀ (Rat.cast_pos.mpr (h i))).mp ?_⟩
  · have e := le_trans (le_max_right ..) hL.le
    exact_mod_cast e
  · exact lt_of_le_of_lt (hd (Set.mem_range_self i))
      (lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (le_max_left ..) hL))

lemma tube (h : ∀ i, 0 < H i) (z : ℍ) :
    (z : ℂ) • rc (qr H) ∈ F.cone.tube := by
  intro i
  simpa using mul_pos z.im_pos (Rat.cast_pos.mpr (h i))

def crate (H : F → ℚ) (L : ℚ) : Crate F where
  lower := F.extend (L • H)
  upper i := F.extend (L • H) i + 1
  lt _ _ := lt_add_one _

lemma in_crate {L} {q} (h : (crate H L).inside q) (i : F) :
    (L : ℝ) * H i < q i := by
  have e : (crate H L).lower i = L * H i :=
    congrFun (F.pack_extend (L • H)) i
  exact_mod_cast lt_of_eq_of_lt e.symm (h _ i.property).1

/-- Width threshold (for seed width w, test width q). -/
def high (F : Face) (b : ℝ) (w q : Qty) : Prop :=
  ∀ i : F, b < ((w + q) i : ℝ)

end

section

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {x : Years K S} {U : UFrame ι}

section Stage

variable {F : Face} {m : S.Records}

abbrev stage (H : F → ℚ) (L : ℚ) (D : Stand.Gleaner x U m)
    (packet : ℚ → (Stand.test x U F m).Packet)
    (b : ℝ) :
    Alley (x.raw U F m)
      ((crate H L).cells (x.garden U F m) (x.viewer m))
      (x.venue U .direct F m).C where
  D := D.metal
  P z := (x.venue U .direct F m).P.price ((z : ℂ) • rc (qr H))
  E r := Stand.see x U F m D (packet r)
  L := L
  J := cpx.ι _ ⋙ (x.matrix U F m).h
  width v := v.grain.width
  W := (crate H L).pour _ _ (fun _ => id)
  Hot r v := high F b v.grain.width (packet r).val.tag.width
  Seed := Foundation.Seed x U F m H

variable {p : x.Buttons} {s : ℕ → ℕ} {d : Deck U}
variable [CanvasLaw] [TicketLaw] [DayLaw] [CastLaw]

lemma promotes (age : x.Age U p s d F m)
    {z} (hz : z ∈ F.cone.tube) (B : Crate F) :
    Promotes (B.pour (x.garden U F m) (x.viewer m) (fun _ => id) ⋙
      cpx.ι _ ⋙ (x.matrix U F m).h) ((x.venue U .direct F m).P.price z) := by
  have e : (x.venue U .direct F m).P.Redeems (F.route F z) z := by
    rw [Face.route_self]
    exact .self hz
  exact promotes_of_face (age.gift.face (fun _ => id) rfl hz e)
    ((age.prod.valid.ready.complete .direct hz).direct trivial) B

lemma set_stage [FoundationLaw] (age : x.Age U p s d F m)
    {H : F → ℚ} (pos : ∀ i, 0 < H i) {D : Stand.Gleaner x U m} (hD : D.Good 1)
    (b : ℝ) :
    ∃ L packet, (stage H L D packet b).Good := by
  obtain ⟨L, hL, pay⟩ := threshold pos b
  let := hD.metal.integral.iMeasured
  obtain ⟨packet, g, label, _, basis, polar⟩ := FoundationLaw.start age pos hD L
  have ripe (v : x.raw U F m) (r : ℚ) (fee : ∀ i : F,
      (L - 1 : ℝ) * H i ≤ v.grain.width i + (r : ℝ) * H i) :
      high F b v.grain.width (packet r).val.tag.width := by
    refine fun i => (pay i).trans_le ?_
    have e : (packet r).val.tag.width i = r * H i := congrFun (label r) i
    rw [Pi.add_apply, e, Rat.cast_add, Rat.cast_mul]
    exact fee i
  refine ⟨L, packet, ⟨hD.metal, hL, ?_, ⟨g, basis⟩, polar,
    promotes age (tube pos I) _, ?_, ?_, ?_, ?_⟩⟩
  · intro r
    refine ⟨((Stand.test x U F m).atPacket _ (packet r)).enh.comp
      (Stand.look x U F m D).rep, ?_⟩
    erw [DGCat.Obj.comp_h, Strict.enh_h]
    rfl
  · rintro r a _ hr ⟨v, width, rfl⟩ ha
    have hr' : L - 1 ≤ r := hr
    refine ⟨v, ripe v r (fun i => ?_), rfl⟩
    have hi := (Rat.cast_pos.mpr (pos i) : (0 : ℝ) < _)
    exact le_add_of_nonneg_of_le ((mul_pos ha hi).le.trans (width i))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr') hi.le)
  · intro v
    exact ⟨_, (fun i => (mul_le_mul_of_nonneg_right (by exact_mod_cast hL)
      (Rat.cast_nonneg.mpr (pos i).le)).trans (in_crate v.grown.2 i).le), rfl⟩
  · intro r hr v
    refine ripe _ _ (fun i => ?_)
    rw [sub_eq_add_neg, add_mul]
    exact add_le_add (in_crate v.grown.2 i).le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (Rat.cast_nonneg.mpr (pos i).le))
  · intro i v e
    change v.grain.width = i.grain.width at e
    exact ⟨⟨_, v.grown, e.symm ▸ i.grown.2⟩, rfl⟩

end Stage

namespace Root.Lives

variable {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
  {o : Root K x U t M} {p : x.Buttons} {s : ℕ → ℕ}

lemma breezy (a : o.Lives p s) : Alley.Breezy o.ray o.op :=
  ⟨(a.real.boundedT (tube a.pos I) (tube a.pos I) o.q a.hot).1,
    fun z w => (a.real.boundedT (tube a.pos w) (tube a.pos z) o.q a.hot).2, a.wind⟩

lemma ripe (a : o.Lives p s) (v : o.h.seed) (q : o.h.tX.Packet)
    {b : ℝ} (hb : o.σ.bound ≤ b)
    (fee : high t.fx b v.grain.width q.val.tag.width) :
    o.cart.HotX v q := by
  let w := v.grain.width + q.val.tag.width
  have support : t.fx.supports w :=
    v.grown.width.supports.add
      (show o.h.billX.edict.loom.OK q.val from q.ok).toParcel.approaches.supports
  have s := a.listed.sound
  have pos (i) (hi : i ∈ t.fx) : 0 < w i :=
    Rat.cast_pos.mp (lt_of_le_of_lt (s.nonneg.trans hb) (fee ⟨i, hi⟩))
  refine ⟨⟨⟨support, ?_, ?_⟩, lt_of_le_of_lt hb (fee ⟨_, s.left⟩)⟩, pos⟩
  · exact fun i => if hi : i ∈ t.fx then (pos i hi).le else (support i hi).ge
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i.2, pos i hi⟩

lemma qualified (a : o.Lives p s) : Sap.Qualified o.cart o.op :=
  ⟨p, s, o.σ, o.r, o.Ω, o.l, o.q, o.cart.hull, rfl,
    a.listed, a.moon, a.hot, a.voucher, a.real.T o.q a.hot⟩

variable [CanvasLaw] [TicketLaw] [DayLaw] [CastLaw]
    [FoundationLaw] [SapLaw] [BranchLaw]

lemma crossing (a : o.Lives p s) {σ r Ω l q} (a' : (o.alter σ r Ω l q).Lives p s) :
    ∃ c : ∀ X, Adder o.path.A o.path.T o.path.β (o.alter σ r Ω l q).path.T X,
      ∀ (X Y) (f : X ⟶ Y), Adder.Motion f (c X) (c Y) := by
  let b := max σ.bound o.σ.bound
  obtain ⟨_, age⟩ := a.listed.valid.gx
  obtain ⟨D, hD⟩ := MintLaw.rich (Stand.coeff o.h.ex U o.m)
  obtain ⟨_, packet, stage⟩ := set_stage age a.pos hD.toGood b
  -- Name the common perch explicitly (elaboration performance).
  obtain ⟨lb, la, braid, y⟩ := SapLaw.yields (t := t) (h := o.h) a'.qualified a.qualified
  exact Alley.interchange (lb := lb) (la := la) stage a.breezy a'.breezy braid
    (fun z => y D hD.toGood (packet z) (fun w => high t.fx b w (packet z).val.tag.width)
      (fun v => a'.ripe v _ (le_max_left ..))
      (fun v => a.ripe v _ (le_max_right ..)))
    o.Ω

end Root.Lives

end

public theorem grows [CanvasLaw] [TicketLaw] [DayLaw] [CastLaw]
    [FoundationLaw] [SapLaw] [BranchLaw] : EvergreenLaw := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ o _ _ a
    obtain ⟨c, motion⟩ := a.crossing (σ := o.σ) (r := o.r) (Ω := o.Ω) (l := o.l) (q := o.q) a
    exact turns_of_cross c motion
  · intro _ _ _ _ _ _ _ _ _ _ o _ _ _ _ _ _ _ a b v
    obtain ⟨c, _⟩ := a.crossing b
    exact ⟨(c v).right.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
