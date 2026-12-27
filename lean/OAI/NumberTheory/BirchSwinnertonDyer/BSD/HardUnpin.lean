module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Retreat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpotCheck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchZoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank

/-!
# Finite pins invert on legs rationally

Combines:
* on bounded plots all pins are priced;
* real inversion by zooming. Retreat factors an archimedean pin
  increase (itself iso at the finite pin) through the leg increase.

We test the unit property on represented sections of the
finite pin: this allows us to use VP zooming for sheaves.

No duration hypotheses beyond those making the pin a valid twist
and specifying its support.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

public section

namespace BSD.P2.RepBy.Rel
open SharedCat

universe h
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q] [Preadditive P] [Preadditive Q]

lemma iso_of_iso {x y : P} {X Y : Obj P} {r : RepBy X x} {s : RepBy Y y}
    {f : X ⟶ Y} {a : x ⟶ y} (e : r.Rel s f a) (h : IsIso f) : IsIso a :=
  e.send ▸ (r.sendIso s (asIso f)).isIso_hom

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {X Y : Sh I T (Obj P)} {t t' : T} {x y : P}
  {r : RepAt X t x} (F : P ⥤ Q) [F.Additive]

lemma push_app {s : RepAt Y t' y} {d : T} {f : Sat X Y d} {le} {a : x ⟶ y}
    (h : r.Rel s (f.Γ.app t t' le) a) :
    (r.viaPush F).Rel (s.viaPush F) ((f.push (Obj.change F)).Γ.app t t' le) (F.map a) :=
  (send_eq ..).mp ((viaPush_sat ..).trans (congrArg F.map h.send))

lemma push_inc {s : RepAt X t' y} {le : t ≤ t'} {a : x ⟶ y}
    (h : r.Rel s ((Γ X).map (homOfLE le)) a) :
    (r.viaPush F).Rel (s.viaPush F)
      ((Γ ((Sh.push (Obj.change F)).obj X)).map (homOfLE le)) (F.map a) :=
  h.push_app F (f := Sat.id X) (le := (add_zero t).le.trans le)

end BSD.P2.RepBy.Rel
end

namespace BSD.P4.WX

open P2 Log P3.Vol Arch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist SharedCat QSlot

variable {C : Context} {W V : WX C}

/-! ## AQ reflection by bounded slices and zoom -/

section
variable {D : Type*} [Category* D] [Preadditive D] [CostCat D]
  {d : D} {I : Type} {A : Arch d I} {x y : A.Virtual}

private lemma reflect_v (ha : A.Recoverable)
    (f : x ⟶ y) (h : IsIso (A.zoom.build.map (A.expand.v.map f))) :
    IsIso f := by
  have u : IsIso (A.exact.trivialization.equiv.functor.map f) :=
    ha.reflect ((NatIso.isIso_map_iff A.expand.buildIso f).mpr h)
  exact isIso_of_reflects_iso f A.exact.trivialization.equiv.functor
end

private lemma zoom_reflect (hl : W.b.Light) {x y : W.vpG (.rat _)} (f : x ⟶ y)
    (hard : ∀ {V : WX C} (s : W.Step V) {N}, 0 ≤ N → ExpLin V.b.u N →
      IsIso ((V.toPrec N).map ((s.pullG (.rat _)).map f)))
    (small : ∀ {V : WX C} (s : W.Step V), V.b.Bounded →
      IsIso ((s.pullG (.rat _)).map f)) : IsIso f := by
  apply locally_reflect
  · have : IsIso (W.toReal.map f) :=
      reflect_v (A := W.arch) ⟨hl,fun _ => C.R.realSupport_closed _⟩ _
        (hard (W.pullStep Prod.fst W.b.zoom W.b.zoom_lin)
          (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) W.b.zoom_N)
    let F : W.arch.Virtual ⥤ VP _ W.b (fun _ => ⊤) := VP.enlarge (fun _ => le_top)
    exact F.map_isIso (W.toReal.map f)
  · exact fun r => small (W.pullStep r _ .rfl)

private lemma hard_ticket {T : W.Tray} {p : Cut W.T} {d : W.T} {x y : W.vpG (.rat _)} {f : x ⟶ y}
    (t : Ticket (T.slotG (.rat _)) p d f)
    {N} (unit : UnitCut (T.slotPrec N) p) :
    IsIso ((W.toPrec N).map f) :=
  ((t.rel.push_inc W.toArch).push_inc (W.mist N)).iso_of_iso ((unit.map _).inc_iso d)

/-! ## Applying both tests to the leg increase on the pin slot -/

private abbrev pinTray (w : W.α → Wrd W.I) (i : W.I) (p : Cut W.P) : W.Tray :=
  ⟨w, [pinCut i p]⟩

private abbrev runPin (s : W.Step V) (p : Cut W.P) : Cut V.P :=
  ⟨s.ctrl p.val, fun _ => p.property _⟩

variable {w : W.α → Wrd W.I} (hw : W.Valid w)
include hw

private lemma blankPin (i : W.I) (p : Cut W.P) :
    (pinTray w i p).BlankG (.rat _) :=
  ⟨hw, regular_singleton.mpr (W.reg_pin _ hw i p)⟩

private lemma hard_unit (i : W.I) (A : Band W.b)
    (p : Cut W.P) (ha : ∀ j, apart (p.val j) Pole.H)
    {N} (h : 0 ≤ N) (hN : ExpLin W.b.u N) :
    UnitCut ((pinTray w i p).slotPrec N) (legCut i A.cut) := by
  let s : W.Stair := ⟨i, A.lo, A.hi, A.light, A.lin_lo, A.lin_hi, A.le⟩
  have t := s.retreat h hN 1
  rw [one_nsmul] at t
  refine UnitCut.iff_inc.mpr (t.unitSlot _ hw ?_)
  refine ((W.isPMatG _ hw).toIsSheaf.iso_qslot_iff (blankPin hw i p).regular).mpr ?_
  refine (W.frameG _ hw).sliced.cr i ?_
  intro j z
  rcases ha j z with hp|hH
  · exact .inr hp
  · left
    change _ * Pole.H z = 0
    rw [hH,mul_zero]

private lemma unit_band (i : W.I) (A : Band W.b)
    (p : Cut W.P) (hp : ∀ j, (p.val j).IsPin)
    (ha : ∀ j, apart (p.val j) Pole.H) :
    UnitCut ((pinTray w i p).slotG (.rat _)) (legCut i A.cut) := by
  apply unit_high (blankPin hw i p).pm
  apply Filter.Eventually.of_forall
  intro d x y f k
  have still {V : WX C} (s : W.Step V) :
      Ticket ((pinTray (s.word w) (s.e i) (runPin s p)).slotG (.rat _))
        (legCut (s.e i) (s.band A).cut) (s.tm d) ((s.pullG (.rat _)).map f) :=
    k.trans (s.slotTxnG (blankPin hw i p)
      (blankPin (s.valid hw) (s.e i) (runPin s p))
      ⟨rfl, .of_eq (congrArg (fun r => [r]) (s.tm_pinCut ..))⟩)
      (s.tm_band i A) rfl
  apply zoom_reflect A.light
  · intro V s N h hN
    exact hard_ticket (still s) (hard_unit (s.valid hw) _ _ _ (fun _ => ha _) h hN)
  · intro V s h
    exact (still s).iso ((V.unpinned_rat _ _ (fun _ => hp _) (Leg.priced_bounded h ..)).leg
      (s.valid hw) (s.e i))

omit hw

public theorem unpinned_finite (W : WX C) (l : Cut W.L) (p : Cut W.P)
    (hp : ∀ j, (p.val j).IsPin)
    (ha : ∀ j, apart (p.val j) Pole.H) :
    W.Unpinned (.rat _) l p := by
  intro w hw i
  apply ((W.isPMatG _ hw).toIsSheaf.slot_increase_iff (blankPin hw i p).regular).mp
  let X := (pinTray w i p).slotG (.rat _)
  change UnitCut X (legCut i l)
  have zero : UnitCut X (legCut i 0) := by
    rw [show legCut i 0 = (0 : Cut W.T) from Subtype.ext (map_zero (oneLeg i))]
    exact .zero X
  by_cases h : W.b.Light
  · apply Band.sum_induction h l
    · exact zero
    · intro a b xa xb
      rw [show legCut i (a+b) = (legCut i a + legCut i b : Cut W.T)
        from Subtype.ext (map_add (oneLeg i) _ _)]
      exact xa.add xb
    · exact fun A _ => unit_band hw i A p hp ha
  · rwa [show l = 0 from Subtype.ext (ClosedLeg.heavy h _)]

end BSD.P4.WX

namespace BSD.P2.Pole

public lemma apart_uniform_H {f : Place ℚ →₀ ℝ} (h : f (.infinite ratInf) = 0) :
    apart (uniform f) H := by
  classical
  rintro (x|z)
  · rw [uniform_inl, H, atBase_inl]
    split
    · left; rename_i e; exact e ▸ h
    · right; rfl
  · exact .inl (uniform_inr ..)

end BSD.P2.Pole

end OAI.NumberTheory.BirchSwinnertonDyer
