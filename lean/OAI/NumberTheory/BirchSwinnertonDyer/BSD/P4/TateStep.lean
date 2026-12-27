module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High


@[expose] public section
noncomputable section

/-! ## Leg-pin reduction -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist QSlot

variable {C : Context} {W : WX C} {g : Glass C.R}

/-- Price condition on a single band and pin duration.
This packages the lower endpoint estimate; for sometimes-empty
bands the cutoff is re-chosen high enough to pay for the pin. -/
structure Fare {α : Type} (b : Budget α) where
  c : α → ℝ
  d : α → ℝ
  s : Cut (Ctrl b.u ℝ)
  ok : Affordable b c d s
  cd : c ≤ d

namespace Fare

variable {α : Type} {b : Budget α} (a : Fare b)

def leg : Cut (ClosedLeg b) := ⟨.band a.ok.light a.ok.lin_c a.ok.lin_d,
  fun i => Leg.band_nonneg.mpr (a.cd i)⟩

def reindex {β} {b' : Budget β} (r : β → α) (hr : (b.comp r).LinLe b') : Fare b' :=
  ⟨_, _, _, a.ok.reindex r hr, fun _ => a.cd _⟩

end Fare

namespace Unpinned

section

variable {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* D] [Abelian D] {R : ChDiagram T D}
variable {ps : List (Cut T)} {p q : Cut T}

lemma zero : SlotAcyclic R (0 :: ps) := by
  intro d
  rw [KSlot.acyclic_cons_iff]
  change QuasiIso ((KSlot R ps).map (eqToHom (sub_zero d)))
  infer_instance

lemma headAdd (h : SlotAcyclic R (p :: ps)) (k : SlotAcyclic R (q :: ps)) :
    SlotAcyclic R ((p + q) :: ps) := by
  intro d
  rw [KSlot.acyclic_cons_iff]
  have e : d - (p + q).val + p.val = d - q.val := by simp; abel
  let f := homOfLE (show d - (p + q).val ≤ d - q.val by
    rw [← e]; exact le_add_of_nonneg_right p.prop)
  let g := homOfLE (sub_le_self d q.prop)
  change QuasiIso ((KSlot R ps).map (f ≫ g))
  have := KSlot.cons_quasiIso h e f
  have := KSlot.cons_quasiIso k (sub_add_cancel ..) g
  rw [Functor.map_comp]
  infer_instance

lemma swap (h : SlotAcyclic R [p, q]) : SlotAcyclic R [q, p] :=
  h.subperm (List.Perm.swap _ _ _).subperm

end

def localPin (i : W.I) : Cut W.P →+o Cut W.T :=
  (TMap.ofHom (plain.comp (Twist.unaryHom i))).cut

variable {l m : Cut W.L} {p q : Cut W.P}

lemma shrink (h : W.Unpinned g l p) (e : q ≤ p) : W.Unpinned g l q := by
  intro w hw i
  refine (h hw i).of_refine ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl)
  · exact ⟨_, .inl rfl, le_rfl⟩
  · exact ⟨_, .inr rfl, (localPin i).monotone' e⟩

lemma add_pin (h : W.Unpinned g l p) (k : W.Unpinned g l q) :
    W.Unpinned g l (p + q) := by
  intro w hw i
  change SlotAcyclic _ [_, localPin i (p + q)]
  rw [map_add]
  exact swap (headAdd (swap (h hw i)) (swap (k hw i)))

lemma zero_leg : W.Unpinned g 0 p := by
  intro w _ i
  rw [show legCut i (P := W.P) (S := W.S) (0 : Cut W.L) = 0 from Subtype.ext (map_zero _)]
  exact zero

lemma add_leg (h : W.Unpinned g l p) (k : W.Unpinned g m p) :
    W.Unpinned g (l + m) p := by
  intro w hw i
  rw [show legCut i (l + m) = legCut i l + legCut i m (P := W.P) (S := W.S) from
    Subtype.ext (map_add _ _ _)]
  exact headAdd (h hw i) (k hw i)

lemma by_fare (h : Leg.Priced p.val l.val)
    (k : ∀ a : Fare W.b, (∀ i x, p.val i x ≤ a.s.val i) → W.Unpinned g a.leg p) :
    W.Unpinned g l p := by
  let motive := fun x => ∀ hx, W.Unpinned g ⟨x, hx⟩ p
  refine Leg.closed_induction_nonneg (motive := motive) l.prop (fun _ => zero_leg)
    (fun x y ex ey _ hx hy _ => add_leg (l := ⟨x, ex⟩) (m := ⟨y, ey⟩) (hx ex) (hy ey)) ?_ l.prop
  intro hb c d hc hd cd le
  obtain ⟨c', d', hc', hd', eq, cd', K, hK, hp⟩ :=
    Leg.priced_band hb cd (h.mono le_rfl le)
  rw [← eq]
  intro _
  let s : Cut (Ctrl W.b.u ℝ) :=
    ⟨⟨_, hK.abs.expLin.mul hc'.exp⟩, fun i => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le⟩
  have ok : Affordable W.b c' d' s :=
    ⟨hb, hc', hd', hK.abs.congr fun i => by
      rw [min_eq_left (cd' i), eq_div_iff (Real.exp_pos _).ne']⟩
  exact k ⟨_, _, _, ok, cd'⟩ fun i x => (hp i x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

lemma iff_leg :
    W.Unpinned g l p ↔ ∀ ⦃w⦄, W.Valid w → ∀ i,
      IsIso (increase (QSlot (W.XG g w) [pinCut i p]) (legCut i l)) :=
  ⟨fun h _ => h.leg, fun h _ hw i => ((W.isPMatG g hw).toIsSheaf.slot_increase_iff
    (regular_singleton.mpr (W.reg_pin g hw i p))).mp (h hw i)⟩
end Unpinned
end BSD.P4.WX

/-! ## Invertibility on a slot -/

namespace BSD.P4.Leg.Crossing

open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot

section

variable {D T : Type*} [Category* D]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F G : T ⥤ D} {p : Cut T} {f : Sat F G 0}

lemma iso_inc (h : IsIso (increase F p)) (x) :
    IsIso (inc F p x) :=
  inferInstanceAs (IsIso ((increase F p).app x))

lemma of_inc (h : ∀ x, IsIso (inc F p x)) :
    IsIso (increase F p) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h

lemma via (i : F ≅ G) (h : IsIso (increase G p)) :
    IsIso (increase F p) := by
  apply of_inc
  intro x
  have := iso_inc h x
  have h' : IsIso (inc F p x ≫ i.hom.app x) := by
    rw [i.hom.naturality]; change IsIso (_ ≫ inc G p x); infer_instance
  exact IsIso.of_isIso_comp_right _ (i.hom.app x)

lemma up {g : Sat G F p.val} (k : f.InvertedBy g)
    (h : IsIso (increase F p)) (h' : IsIso (increase G p)) :
    IsIso f.nat := by
  have e : k.cost = p := Subtype.ext (zero_add _)
  refine (Sat.IsInvertible.of_app₀ (f := f) fun x => k.iso_app _ le_rfl ?_ ?_).nat
  · rw [e]; intro y; have := iso_inc h y; infer_instance
  · rw [e]; exact iso_inc h' _

end

variable {C : Context} (W : WX C) (k : Glass C.R)
variable {x y : W.α → Wrd W.I} {ps : List (Cut W.T)}

lemma slot_iso (x) (ps) :
    Nonempty ((Sh.push (k.change W)).obj (QSlot (W.station.X x) ps) ≅ QSlot (W.XG k x) ps) := by
  have e : W.XG k x = (Sh.push (k.change W)).obj (W.station.X x) :=
    W.XG_trans (.clear _) k x
  rw [e]
  exact ⟨Sh.pushSlot ..⟩

variable {W k} {p : Cut W.T}
variable {f : Sat (W.station.X x) (W.station.X y) 0}
variable {g : Sat (W.station.X y) (W.station.X x) p.val}

abbrev Goes (k : Glass C.R) ps (f : W.station.X x ⟶ W.station.X y) :=
  IsIso ((Sh.push (k.change W)).map (QSlot.map ps f))

lemma goes_nat :
    Goes k ps f.nat ↔ IsIso (((f.qslot ps).push (k.change W)).nat) := by
  unfold Goes
  rw [← Sat.nat_qslot]
  rfl

lemma inverted (h : f.InvertedBy g) :
    ((f.qslot ps).push (k.change W)).InvertedBy ((g.qslot ps).push (k.change W)) :=
  (h.qslot ps).map _

lemma higher (h : f.InvertedBy g)
    (hx : IsIso (increase (QSlot (W.XG k x) ps) p))
    (hy : IsIso (increase (QSlot (W.XG k y) ps) p)) :
    Goes k ps f.nat :=
  goes_nat.mpr <| up (inverted (p := p) h)
    (via (slot_iso W k x ps).some hx) (via (slot_iso W k y ps).some hy)

end BSD.P4.Leg.Crossing

/-! ## Criterion via Tate step -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Leg LegTwist Crossing

variable {C : Context} {W : WX C}

/-- A cutoff step. -/
structure StepPrice (W : WX C) where
  hb : W.b.Light
  a : Letter
  c : W.α → ℝ
  d : W.α → ℝ
  hc : Lin W.b.u c
  hd : Lin W.b.u d
  cd (i : W.α) : a.Before (c i) (d i)

namespace StepPrice

variable (t : StepPrice W) (j : W.I)

def band : Cut W.L :=
  ⟨ClosedLeg.run t.hb t.a t.hc t.hd, fun i => by simpa using t.cd i⟩

/-- Rollback price leg. -/
def charge : Cut W.L := t.a.height • t.band

def cut : Cut W.T := legCut j t.charge

lemma fee :
    (t.cut j).val = t.a.height • oneLeg j (ClosedLeg.run t.hb t.a t.hc t.hd) :=
  map_nsmul _ _ _

abbrev src (i : W.α) := Wrd.ins t.a j (t.c i)
abbrev tgt (i : W.α) := Wrd.ins t.a j (t.d i)
abbrev asc (i : W.α) := WOp.cutoff t.a j (t.c i) (t.d i)
abbrev roll (i : W.α) := WOp.rollFee t.a j (t.c i) (t.d i) t.a.height
abbrev toll (i : W.α) := WOp.rollFee t.a j (t.d i) (t.c i) t.a.height

lemma src_ok : W.Valid (t.src j) :=
  .ins t.hb W.allows (C.model.mem_alphabet _) _ t.hc

lemma tgt_ok : W.Valid (t.tgt j) :=
  .ins t.hb W.allows (C.model.mem_alphabet _) _ t.hd

lemma works_asc : W.station.Works .glob 0 (t.asc j) :=
  Station.Ports.cutoff _ _ _ _ t.cd (t.src_ok j) (t.tgt_ok j)

lemma works_roll : W.station.Works .glob (t.cut j).val (t.roll j) := by
  rw [fee]
  exact W.works_height t.hb t.a j t.hc t.hd (.inl t.cd)

lemma works_toll (h : t.a.prim = Primary.tate) :
    W.station.Works .glob (-(t.cut j).val) (t.toll j) := by
  have e : -(ClosedLeg.run t.hb t.a t.hc t.hd) = ClosedLeg.run t.hb t.a t.hd t.hc :=
    ClosedLeg.val_injective (funext fun i => by simp)
  rw [fee, ← smul_neg, ← map_neg, e]
  exact W.works_height t.hb t.a j t.hd t.hc (.inr h)

variable (w : W.α → Wrd W.I)

abbrev rise : Sat (W.station.X (fun i => t.src j i * w i))
    (W.station.X (fun i => t.tgt j i * w i)) 0 :=
  W.station.evalX 0 (fun i => (t.asc j i).right (w i))
abbrev fall : Sat (W.station.X (fun i => t.tgt j i * w i))
    (W.station.X (fun i => t.src j i * w i)) (t.cut j).val :=
  W.station.evalX _ (fun i => (t.roll j i).right (w i))

variable {w}

lemma inverted (hw : W.Valid w) :
    (t.rise j w).InvertedBy (t.fall j w) := by
  apply ((t.works_asc j).right hw).invertedBy ((t.works_roll j).right hw)
  · simpa using (t.cut j).prop
  all_goals intros; simp [asc, roll]

lemma invertible (hw : W.Valid w) (h : t.a.prim = Primary.tate) :
    (t.fall j w).IsInvertible :=
  (((t.works_roll j).right hw).invertedBy ((t.works_toll j h).right hw)
    (by simp) (by intros; simp [toll, roll]) (by intros; simp [toll, roll])).isInvertible

/-- Step invertible on the pin, all right contexts. -/
def Open (k : Glass C.R) (p : Cut W.P) :=
  ∀ j ⦃w⦄, W.Valid w → Goes k [pinCut j p] (t.rise j w).nat

lemma open_of_unpinned {k : Glass C.R} {p : Cut W.P}
    (h : W.Unpinned k t.band p) :
    t.Open k p := by
  have r : W.Unpinned k t.charge p := by
    unfold charge
    generalize t.a.height = n
    induction n with
    | zero => rw [zero_nsmul]; exact .zero_leg
    | succ n ih => rw [succ_nsmul]; exact ih.add_leg h
  intro j w hw
  exact higher (p := t.cut j) (t.inverted j hw)
    (r.leg ((t.src_ok j).mul hw) j)
    (r.leg ((t.tgt_ok j).mul hw) j)

lemma open_of_price {k : Glass C.R} {p : Cut W.P}
    (h : Leg.Priced p.val t.band.val → W.Unpinned k t.band p)
    (dur : ∃ w, Poly W.b.u w ∧
        ∀ i g, p.val i g ≤ w i * Real.exp (min (t.c i) (t.d i))) :
    t.Open k p := by
  obtain ⟨w, hw, b⟩ := dur
  refine t.open_of_unpinned (h ⟨_, hw.abs, fun i q hq g => ?_⟩)
  refine (b i g).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (abs_nonneg _))
  by_contra! le
  have l : ¬ t.c i ≤ q := (lt_min_iff.mp le).1.not_ge
  have r : ¬ t.d i ≤ q := (lt_min_iff.mp le).2.not_ge
  simp only [band, ClosedLeg.run_apply, Letter.run] at hq
  split at hq <;> simp [Leg.band_apply, l, r] at hq

lemma cancel (r : Leg.Coat W.b W.I) (hw : W.Valid w) (z : r.fee = 0) :
    Nonempty (W.station.X (r.onWord w) ≅ W.station.X w) := by
  have a := W.works_peel r hw
  have b := W.works_wrap r hw
  rw [z] at a
  rw [z, neg_zero] at b
  exact ⟨⟨_, _, a.eval0_inv b (by
    intros; rw [Coat.mat_peel, Coat.mat_wrap, Satin.perm_mul_perm]; simp),
    b.eval0_inv a (by intros; rw [Coat.mat_peel, Coat.mat_wrap, Satin.perm_mul_perm]; simp)⟩⟩

end StepPrice

namespace Fare

variable (a : Fare W.b) (j : W.I) {w : W.α → Wrd W.I}

def step : StepPrice W :=
  ⟨a.ok.light, .plus Primary.tate, _, _, a.ok.lin_c, a.ok.lin_d, a.cd⟩

lemma rate : a.step.a.height = 1 := Primary.height_tate

lemma cut : a.step.cut j = legCut j a.leg := by
  unfold StepPrice.cut StepPrice.charge
  rw [rate, one_smul]
  rfl

lemma pad (hw : W.Valid w) :
    ∃ y, W.Valid y ∧ Nonempty (W.station.X w ≅ W.station.X (fun i => a.step.src j i * y i)) := by
  let r := Coat.pair a.ok.light j a.ok.lin_c a.ok.lin_c
  have z : r.fee = 0 := by
    have eq : ClosedLeg.band a.ok.light a.ok.lin_c a.ok.lin_c = 0 := by ext; simp
    simp [r, Coat.fee, Coat.pair, eq]
  let x (i) := Wrd.ins (.minus Primary.tate) j (a.c i)
  have hx : W.Valid x := .ins a.ok.light W.allows (C.model.mem_alphabet _) _ a.ok.lin_c
  refine ⟨fun i => w i * x i, hw.mul hx, ⟨(StepPrice.cancel r hw z).some.symm ≪≫
    W.station.weaveIso (r.valid hw) ((a.step.src_ok j).mul (hw.mul hx)) fun i =>
      ((WW.Weave.assoc (w i) (x i) (a.step.src j i)).symm).trans (.swap ..)⟩⟩

end Fare
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
