module

public import OAI.NumberTheory.Langlands.AR.Boxes
public import OAI.NumberTheory.Langlands.AR.Warehouse
public import OAI.NumberTheory.Langlands.Serre.AbelDefs

import OAI.NumberTheory.Langlands.AR.Tariff.Depot.TariffBoxes
import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UFrame.ScaleMap
import OAI.CategoryTheory.Langlands.SeqRep.Thread.SeqAction
import OAI.NumberTheory.Langlands.Panel.PanelRuleBasic

/-!
# Box realization

Take the ultralimit as window size goes to infinity.
Boxes have finite (in fact eventually constant) length and prices in this limit.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac
open Filter Topology

namespace BoxesLimit

abbrev U := UFrame.omega

variable {I V Ω : Type} {n : I → ℝ} {e : V → I}

@[instance_reducible]
def window (n : I → ℝ) (he : Function.Injective e) (j : ℕ) : Tariff n V :=
  ⟨e, he, j, Nat.cast_nonneg _⟩

theorem wide (t : ℝ) : ∀ᶠ j in U.f, t ≤ ((j : ℕ) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact UFrame.omega_le_atTop ((eventually_ge_atTop k).mono fun _ h => hk.trans (Nat.cast_le.mpr h))

variable [Fintype V] {he : Function.Injective e} {Z : Ladder n Ω} {L : Panel.Law Ω}

theorem inside (n : I → ℝ) (he : Function.Injective e) (a : V → ℝ) :
    ∀ᶠ j in U.f, (window n he j).Inside a :=
  (eventually_all.mpr (fun v => wide (|a v|))).mono fun _ h =>
    ⟨fun v => (abs_le.mp (h v)).1, fun v => (abs_le.mp (h v)).2⟩

structure Stock (he : Function.Injective e) (Z : Ladder n Ω) (L : Panel.Law Ω) where
  good : Z.Good L
  M (i j : ℕ) : (window n he j).Depot (Z.R i)
  realizes i j : (window n he j).Realizes Z i (M i j)
  B j : Tariff.Bridge (Z.step 0) (M 0 j) (M 1 j)
  links j : (B j).Links L

namespace Stock

variable (s : Stock he Z L) (i : ℕ)

abbrev plan := U.rankScale (fun _ => 1) (fun _ => zero_lt_one) (fun j => (s.M i j).C)

abbrev small (j : ℕ) : Boxes e (Z.R i) := (s.M i j).boxes

variable [Serre.Available.{0}]

theorem len_limit (X : (s.plan i).cat) :
    Tendsto (fun j => len _ (X.rep j)) U.f (𝓝 (len _ X)) := by
  simpa only [one_mul] using U.rankScale_len _ _ _ X

theorem len_of {r : ℝ} (X : (s.plan i).cat)
    (h : ∀ᶠ j in U.f, len _ (X.rep j) = r) : len _ X = r :=
  tendsto_nhds_unique ((s.len_limit i X).congr' h) tendsto_const_nhds

omit [Serre.Available.{0}] in
theorem ok_of {r : ℝ} {X : ∀ j, (s.M i j).C} (h : ∀ᶠ j in U.f, len _ (X j) = r) : (s.plan i).ok X :=
  (U.rankScale_ok _ _ _ X).mpr ⟨r, h.mono fun _ h' => by rw [one_mul, h']⟩

omit [Serre.Available.{0}] in
theorem base_len v (X : (Z.R i).L (e v)) :
    ∀ᶠ j in U.f, len _ ((s.M i j).base v X) = n (e v) * len _ X :=
  Eventually.of_forall fun j => ((s.realizes i j).scales v).len_mul X

omit [Serre.Available.{0}] in
theorem box_len X a :
    ∀ᶠ j in U.f, len _ ((s.small i j).box X a) =
      max (Boxes.degree n e a) 0 * len _ ((Z.R i).gen X) :=
  (inside n he a).mono fun j => Tariff.Depot.boxes_len s.good (s.realizes i j) X

@[instance_reducible]
def boxes : Boxes e (Z.R i) where
  C := (s.plan i).cat
  base v := (s.plan i).into (fun j => (s.M i j).base v)
    (fun X => s.ok_of i (s.base_len i v X))
  box X a := (s.plan i).obj _ (s.ok_of i (s.box_len i X a))
  read v X a l t := (s.plan i).map _ _ (fun j => (s.small i j).read v X a l t)
  shrink f a b := (s.plan i).map _ _ (fun j => (s.small i j).shrink f a b)

theorem span {a t X} (D : Boxes.Stack e (Z.R i) X a t) :
    (s.boxes i).span D =
      (s.plan i).sub ((s.boxes i).box X a) (fun j => (s.small i j).span D) := by
  suffices h : ∀ f : Finset V,
      (f.sup fun v => ((s.boxes i).read v X a (a v) (t v)).push (((s.boxes i).base v).sub (D v))) =
      (s.plan i).sub ((s.boxes i).box X a) (fun j =>
        f.sup fun v => ((s.small i j).read v X a (a v) (t v)).push
          (((s.small i j).base v).sub (D v))) from h _
  classical
  intro f
  induction f using Finset.induction with
  | empty => simp
  | insert v f _ ih =>
    simp only [Finset.sup_insert, ih, ULPlan.sub_sup]
    congr 1
    simp only [boxes]
    rw [ULPlan.into_sub, ← ULPlan.sub_push]
    rfl

theorem proper : (s.boxes i).Proper Z i where
  scales v := ⟨(s.plan i).into_exact _ _ (Eventually.of_forall fun j =>
      ((s.realizes i j).scales v).exact),
    fun X => s.len_of i ((s.boxes i).base v X) (s.base_len i v X), ((Z.R i).n_pos _).le⟩
  len X a := s.len_of i ((s.boxes i).box X a) (s.box_len i X a)
  ch v X _ _ _ _ _ hl ht hla := by
    simp only [boxes]
    rw [ULPlan.into_map, ← ULPlan.map_seq]
    apply ULPlan.map_congr_ae
    exact (wide _).mono fun j hj => (s.M i j).boxes_ch v X hl ht hla hj
  natural v _ _ f a _ hab _ hla t := by
    simp only [boxes]
    rw [ULPlan.into_map, ← ULPlan.map_seq, ← ULPlan.map_seq]
    apply ULPlan.map_congr_ae
    filter_upwards [inside n he a, wide t] with j ha ht
    exact Tariff.Depot.boxes_natural (fun v => ((s.realizes i j).scales v).exact)
      v f ha.1 hab hla ht
  span {X a t} D hd hat := by
    have st : Tendsto (fun j => rk ((s.small i j).span D)) U.f
        (𝓝 (rk ((s.boxes i).span D))) := by
      rw [s.span i]
      simpa only [one_mul] using! U.rankScale_sb _ _ _
        (show (s.plan i).cat from (s.boxes i).box X a)
        (fun j => (s.small i j).span D)
    apply tendsto_nhds_unique (EReal.tendsto_coe.mpr st)
    apply tendsto_const_nhds.congr'
    filter_upwards [inside n he a, inside n he t] with j ha ht
    exact (Tariff.Depot.boxes_span s.good (s.realizes i j) D hd ha hat ht.2).symm

theorem base_obj v X :
    (s.plan i).seqRep.Obj ((s.boxes i).base v X) (fun j => (s.small i j).base v X) :=
  .rep

theorem base_arrow v {X Y} (f : Mor X Y) :
    (s.plan i).seqRep.Arrow (((s.boxes i).base v).map f) (fun j => ((s.small i j).base v).map f) :=
  .image _

def bridge := U.scaleMap (fun _ => 1) (fun _ => zero_lt_one) (fun j => (s.B j).J)
  (fun j => (s.links j).scales)

def action := s.bridge.thread.action (fun j => (s.B j).action)

theorem algebraic : s.action.Algebraic :=
  s.bridge.thread.algebraic (fun j => (s.links j).algebraic)

theorem prices : s.action.Prices L := by
  intro w r hp X
  have he : (s.plan 1).seqRep.Arrow ((s.action.eval w).app X)
      (fun j => ((s.B j).action.eval w).app (X.rep j)) :=
    s.bridge.thread.eval_arrow .rep w
  apply tendsto_nhds_unique (U.rankScale_arrow _ _ he)
  apply ((s.len_limit 0 X).mul_const r).congr
  intro j
  rw [one_mul]
  exact ((s.links j).prices hp _).symm

@[instance_reducible]
def panel : Panel Ω (s.boxes 0).C (s.boxes 1).C :=
  s.action.panel s.bridge.scales s.algebraic s.prices

theorem action_panel : s.panel.action = s.action :=
  Panel.Action.action_ops s.algebraic

theorem links_panel v :
    ∃ b : AI (((Z.step 0).loc (e v)).seq ((s.boxes 1).base v))
        (((s.boxes 0).base v).seq s.panel.J),
      ∀ g X,
        ((s.boxes 1).base v).map (((Z.step 0).locOp (e v) g).app X) ≫ₐ (b.app X).hom =
        (b.app X).hom ≫ₐ (s.panel.action g).app ((s.boxes 0).base v X) := by
  let k := (Z.step 0).loc (e v)
  have sq X := (s.base_obj 1 v (k X)).send_arrow
    (s.bridge.thread.obj (s.base_obj 0 v X)) (fun j => (((s.B j).iso v).app X).hom)
  let b : AI (k.seq ((s.boxes 1).base v)) (((s.boxes 0).base v).seq s.panel.J) :=
    { app := fun X => ((sq X).isIso (fun _ => IsoA.hom_isIso _)).iso
      natural := fun {X Y} f =>
        ((s.base_arrow 1 v (k.map f)).seq (sq Y)).congr
          ((sq X).seq (s.bridge.thread.map (s.base_arrow 0 v f)))
          (fun j => ((s.B j).iso v).natural f) }
  refine ⟨b, fun g X => ?_⟩
  rw [s.action_panel]
  have ac : (s.plan 1).seqRep.Arrow ((s.action g).app ((s.boxes 0).base v X))
      (fun j => ((s.B j).action g).app ((s.small 0 j).base v X)) :=
    s.bridge.thread.action_arrow (s.base_obj 0 v X) g
  exact ((s.base_arrow 1 v _).seq (sq X)).congr ((sq X).seq ac) fun j =>
    (s.links j).intertwine v g X

theorem complete : LengthComplete (s.boxes i).C :=
  inferInstanceAs (LengthComplete (s.plan i).cat)

end Stock

end BoxesLimit

open BoxesLimit

public theorem boxesThm [Serre.Available.{0}] (w : WarehouseThm) : BoxesThm := by
  intro I V Ω n _ e he Z L h
  choose M hm hB using fun j => w (window n he j) Z L h
  choose B hB using fun j => hB j 0
  let s : Stock he Z L := ⟨h, fun i j => M j i, fun i j => hm j i, B, hB⟩
  choose b hb using s.links_panel
  exact ⟨s.boxes 0, s.complete 0, (s.boxes 1).C, _, _, s.complete 1, s.panel, (s.boxes 1).base,
    b, s.proper 0, rfl, (s.proper 1).scales, hb⟩

end OAI.NumberTheory.Langlands.AR
