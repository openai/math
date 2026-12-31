module

public import OAI.NumberTheory.Langlands.Arrows.Bridge
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
import OAI.NumberTheory.Langlands.Arrows.Scene.RangeLens
import OAI.NumberTheory.Langlands.ArrowSceneBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Displays: realizing all bounded spans in one category

See also `Fractions`, `Windows`. First part of the proof
of `WindowTheorem`.
-/

public section
namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C : Ac.{0}} (S : Scene C)
variable {X Y : S.spans}

private abbrev Pspan (X : S.spans) := RankIcc (S.lo_le_hi X)

private theorem trLo (e : IsoA X Y) : S.arrow.tr (S.base.iso e) (S.lo X) = S.lo Y :=
  (S.arrow.tr_eq ..).mpr ⟨S.arr_lo _, S.arr_lo _⟩

private def spanArrow : ArrowSys S.Pspan where
  arr x f y := S.arrow.arr x.val (S.base.map f) y.val
  arr_zero _ _ := S.arrow.arr_zero ..
  arr_add := S.arrow.arr_add
  arr_neg := S.arrow.arr_neg
  arr_id := S.arrow.arr_id
  arr_seq := S.arrow.arr_seq
  pair x y := ⟨_, S.arrow.pair_mono x.lower y.lower, S.arrow.pair_mono x.upper y.upper⟩
  pair_fst _ _ := S.arrow.pair_fst ..
  pair_snd _ _ := S.arrow.pair_snd ..
  pair_inl _ _ := S.arrow.pair_inl ..
  pair_inr _ _ := S.arrow.pair_inr ..
  tr e x := ⟨S.arrow.tr (S.base.iso e) x.val,
    (S.arrow.le_tr ..).mpr (S.arrow.mono_right (S.arr_lo _) x.lower),
    (S.arrow.tr_le ..).mpr (S.arrow.anti_left (S.arr_hi _) x.upper)⟩
  tr_hom e x := S.arrow.tr_hom (S.base.iso e) x.val
  tr_inv e x := S.arrow.tr_inv (S.base.iso e) x.val
  fst {X Y} x := ⟨S.arrow.fst x.val,
    (S.arrow.fst_pair (S.lo X) (S.lo Y)).ge.trans (S.arrow.fst_mono x.lower),
    (S.arrow.fst_mono x.upper).trans (S.arrow.fst_pair (S.hi X) (S.hi Y)).le⟩
  ker {X Y} x := ⟨S.arrow.ker x.val,
    (S.arrow.ker_pair (S.lo X) (S.lo Y)).ge.trans (S.arrow.ker_mono x.lower),
    (S.arrow.ker_mono x.upper).trans (S.arrow.ker_pair (S.hi X) (S.hi Y)).le⟩
  arr_fst := S.arrow.arr_fst
  arr_ker := S.arrow.arr_ker

private theorem spanBound : S.spanArrow.Bounds where
  arr_top x f := S.arrow.anti_left (S.arr_hi f) x.upper
  arr_bot y f := S.arrow.mono_right (S.arr_lo f) y.lower

private theorem rkTr (e : IsoA X Y) (x : S.Pspan X) : rk (S.spanArrow.tr e x) = rk x := by
  change rk (S.arrow.tr (S.base.iso e) x.val) - rk (S.lo Y) = _
  rw [← S.trLo e, rk_tr, rk_tr]
  rfl

private theorem spanGrade : S.spanArrow.Grading (fun _ => rk) where
  split {X Y} x := by
    change rk x.val - rk (S.arrow.pair (S.lo X) (S.lo Y)) =
      rk (S.arrow.fst x.val) - rk (S.lo X) + (rk (S.arrow.ker x.val) - rk (S.lo Y))
    rw [S.grading.split x.val, S.rk_pair, add_sub_add_comm]
  swap _ := S.rkTr ..
  assoc _ := S.rkTr ..

theorem hasDisplay [Bridge] : Nonempty S.Display := by
  obtain ⟨D, _, _, _, F, e, dense, test, len⟩ :=
    Bridge.realize S.spanArrow S.spanBound S.spanGrade
  refine ⟨⟨D, F, dense, fun {X} u => (e X u).val, ?_, test, fun {_} => len _⟩⟩
  intro X
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(e X u).lower, (e X u).upper⟩
  · exact fun h => ⟨(e X).symm ⟨x,h.1,h.2⟩, by dsimp only; rw [OrderIso.apply_symm_apply]⟩


namespace Display

variable {S} (P : S.Display)

theorem read_mem (u : Sb (P.F X)) : P.read u ∈ Set.Icc (S.lo X) (S.hi X) := by
  rw [← P.range_read]
  exact ⟨u, rfl⟩

theorem read_le {u v : Sb (P.F X)} : P.read u ≤ P.read v ↔ u ≤ v := by
  have h := P.test (aid X) u v
  rw [P.F.map_aid, Mor.aid_push, S.base.map_aid, S.arrow.arr_id] at h
  exact h.symm

theorem read_injective : Function.Injective (P.read (X := X)) :=
  fun _ _ e => le_antisymm (P.read_le.mp e.le) (P.read_le.mp e.ge)

private noncomputable def order (X : S.spans) : Sb (P.F X) ≃o S.Pspan X where
  toEquiv :=
    Equiv.ofBijective
      (fun u => ⟨P.read u, (P.read_mem u).1, (P.read_mem u).2⟩)
      ⟨fun _ _ e => P.read_injective (congrArg RankIcc.val e), fun x => by
        obtain ⟨u, hu⟩ : x.val ∈ Set.range P.read := by
          rw [P.range_read]; exact ⟨x.lower, x.upper⟩
        exact ⟨u, RankIcc.ext hu⟩⟩
  map_rel_iff' := P.read_le

theorem read_bot (X : S.spans) : P.read (X := X) ⊥ = S.lo X :=
  congrArg RankIcc.val (P.order X).map_bot

theorem read_inf (u v : Sb (P.F X)) : P.read (u ⊓ v) = P.read u ⊓ P.read v :=
  congrArg RankIcc.val ((P.order X).map_inf u v)

theorem read_top (X : S.spans) : P.read (X := X) ⊤ = S.hi X :=
  congrArg RankIcc.val (P.order X).map_top

theorem read_sup (u v : Sb (P.F X)) : P.read (u ⊔ v) = P.read u ⊔ P.read v :=
  congrArg RankIcc.val ((P.order X).map_sup u v)

theorem length (X : S.spans) : len P.D (P.F X) = rk (S.hi X) - rk (S.lo X) := by
  rw [← (len P.D).sb_top, P.len_sb, P.read_top]

/-- Display read at a window, as a lens. -/
theorem hasLens (a b : ℝ) :
    ∃ L : S.Lens (P.win.seq (Win.eval P.D a b)) a (max a b),
      ∀ X u, L.read (X := X) u = P.read (X := S.winSpan X a b) u := by
  refine exists_lens (S := S) (le_max_left a b)
    (P.win.seq (Win.eval P.D a b)) (fun X => P.read (X := S.winSpan X a b))
    (fun f => P.test (S.winSpanMor f a b))
    (fun X u => (P.len_sb (X := S.winSpan X a b) u).trans (by rw [← mul_comm, ← S.rk_anchor]; rfl))
    (fun _ => P.read_bot _) (fun _ => P.read_top _)
    (fun _ => P.read_inf) (fun _ => P.read_sup) ?_ ?_
  · intro X Y u
    rw [P.range_read]
    exact ⟨(S.fst_anchor X Y a).ge.trans (S.arrow.fst_mono
        (P.read_mem (X := S.winSpan _ a b) u).1),
      (S.arrow.fst_mono (P.read_mem (X := S.winSpan _ a b) u).2).trans
        (S.fst_anchor X Y _).le⟩
  · intro X Y u
    rw [P.range_read]
    exact ⟨(S.ker_anchor X Y a).ge.trans (S.arrow.ker_mono
        (P.read_mem (X := S.winSpan _ a b) u).1),
      (S.arrow.ker_mono (P.read_mem (X := S.winSpan _ a b) u).2).trans
        (S.ker_anchor X Y _).le⟩

end Display

/-- Unbundled span at a fixed row. -/
structure Band (S : Scene C) (X : C) where
  lo : S.P X
  hi : S.P X
  le : lo ≤ hi
  bound : ∃ a b, S.anchor X a ≤ lo ∧ hi ≤ S.anchor X b

section Band
variable {S} {R : C} (P : S.Display)
variable (x y : S.Band R)

abbrev Band.span : S.spans := S.span x.lo x.hi x.le x.bound

theorem Display.read_push (f : Mor x.span y.span) (h : S.base.map f = aid R)
    (u : Sb (P.F x.span)) :
    P.read ((P.F.map f).push u) = P.read u ⊔ y.lo := by
  have e (v) : P.read ((P.F.map f).push u) ≤ P.read v ↔ P.read u ≤ P.read v := by
    rw [P.read_le, P.test, h]
    exact S.arrow.arr_id
  have k : x.hi ≤ y.hi := by
    rw [← S.arrow.arr_id]
    have p := S.arr_hi f
    rw [h] at p
    exact p
  obtain ⟨v, hv⟩ : P.read u ⊔ y.lo ∈ Set.range (P.read (X := y.span)) := by
    rw [P.range_read]
    exact ⟨le_sup_right, sup_le ((P.read_mem u).2.trans k) y.le⟩
  exact le_antisymm
    (by rw [← hv, e, hv]; exact le_sup_left)
    (sup_le ((e _).mp le_rfl) (P.read_mem _).1)

theorem Display.read_pull (f : Mor x.span y.span) (h : S.base.map f = aid R)
    (v : Sb (P.F y.span)) :
    P.read ((P.F.map f).pull v) = P.read v ⊓ x.hi := by
  have e (u) : P.read u ≤ P.read ((P.F.map f).pull v) ↔ P.read u ≤ P.read v := by
    rw [P.read_le, ← Mor.push_le_iff, P.test, h]
    exact S.arrow.arr_id
  have k : x.lo ≤ y.lo := by
    rw [← S.arrow.arr_id]
    have p := S.arr_lo f
    rw [h] at p
    exact p
  obtain ⟨u, hu⟩ : P.read v ⊓ x.hi ∈ Set.range (P.read (X := x.span)) := by
    rw [P.range_read]
    exact ⟨le_inf (k.trans (P.read_mem v).1) x.le, inf_le_right⟩
  exact le_antisymm
    (le_inf ((e _).mp le_rfl) (P.read_mem _).2)
    (by rw [← hu, e, hu]; exact inf_le_left)

theorem Display.map_monic (f : Mor x.span y.span) (h : S.base.map f = aid R)
    (k : x.lo = y.lo) : (P.F.map f).Monic := by
  rw [Mor.monic_iff_ker, ← Mor.pull_bot]
  apply P.read_injective
  rw [P.read_pull x y f h, P.read_bot, P.read_bot]
  change y.lo ⊓ x.hi = x.lo
  rw [← k, inf_eq_left.mpr x.le]

theorem Display.map_epic (f : Mor x.span y.span) (h : S.base.map f = aid R)
    (k : x.hi = y.hi) : (P.F.map f).Epic := by
  rw [Mor.epic_iff_range, ← Mor.push_top]
  apply P.read_injective
  rw [P.read_push x y f h, P.read_top, P.read_top]
  change x.hi ⊔ y.lo = y.hi
  rw [k, sup_eq_left.mpr y.le]

end Band

end OAI.NumberTheory.Langlands.Arrows.Scene
