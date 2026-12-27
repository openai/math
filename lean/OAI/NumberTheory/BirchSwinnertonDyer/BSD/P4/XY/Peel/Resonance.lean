module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.EvaluationImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Laws


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel
open _root_.CategoryTheory CategoryTheory P2 Log Bead Scroll WX

variable {C : Context} {S : Scroll C}
variable {t : Spec} {V : Primary} {q h : ℝ} {P : Width}
variable {a : S.W.T} {X Y : S.W.vp} {N : S.W.α → ℝ}

abbrev theta (S : Scroll C) (t : Spec) (V : Primary) (i : V.obj.ι) :
    S.W.RayHom (FinVP S t V) (S.slate t 1 1) :=
  S.W.toReal.map ((S.via (gq C)).map ((family C t).incF V)) ≫
    S.stem.pullReal (sluice C t 1 V i).sound

lemma ascend_theta (S : Scroll C) (t : Spec) (V : Primary) (i) :
    S.W.toReal.map (ascend S t V) ≫ theta S t V i = S.drain t 1 V i := by
  rw [theta, ← Category.assoc, ← Functor.map_comp, ascend, ← Functor.map_comp,
    (family C t).lower_inc]
  rfl

lemma theta_raw (S : Scroll C) (t : Spec) (V : Primary) (i) (j) :
    (theta S t V i).raw j =
      ((S.bead t j).incF V).real ≫ (S.bead t j).psi V i := by
  rw [psi_access]; rfl

namespace Dock
variable (k : Dock P a)

lemma bridge (t : Spec) (w) :
    Holds k.higher (S.plinth t 1 w k.base) (k.bank t w) :=
  (S.plinth_base t 1 w k.base).tail (k.holds t w)

lemma overhead (b : q ≤ t.lo) (u : S.W.Radiant N) (r : Frame V q a X) (i) :
    Shine N (Reach.mast r) (k.bank t 1)
      (S.W.plaque N [S.band t 1] (fun _ => plus V q) ≫ S.W.bar N [S.band t 1] () V (fun _ => q) i)
      (S.W.toReal.map (k.response b r) ≫ theta S t V i) := by
  have c : Shine N (Reach.mast r) (k.bank t (plus V q))
      (S.W.plaque N _ _) (S.W.toReal.map (k.cut t r)) :=
    Gleam.pushed _ (S.W.propπ _ _) (RepBy.rel_send ..)
  let j := (stairs S b).beadRise t 1 V
  have jmp : Shine N (k.bank t (plus V q)) (k.bank t (plus V t.lo))
      ((S.W.shPrec N).map j) (S.W.toReal.map (jump S V b)) :=
    Shine.rise (Gleam.pushed _ j (RepBy.rel_send ..)) (k.holds t _) (k.holds t _)
  have d := (S.shine_drain t 1 u k.base V i).rise (k.bridge t _) (k.bridge t _)
  rw [Reach.response, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ascend_theta]
  refine c.follows ?_
  have e : (S.W.shPrec N).map j ≫ S.W.bar N _ () V (fun _ => t.lo) i =
      S.W.bar N _ () V (fun _ => q) i :=
    (u.mast () t 1).bar_inc S.light V (.const ..) (.const ..)
      ((stairs S b).exchange V).works (fun _ _ _ => WOp.mat_cutoff ..) i
  rw [← e]
  exact jmp.follows d

variable (b : q ≤ t.lo) (e : P infinity = h) (r : Frame V q a X) {n : S.Run}

abbrev eye (n : S.Run) : S.W.Gem [n.z] 1 a (n.sliver h) :=
  mount (k.view e n)

lemma observe (u : S.W.Radiant N)
    {f : S.W.RayHom (n.sliver h) (S.slate t 1 1)}
    (w : n.Focus t 1 N k.base e f) (i) :
    S.W.portray N (mill (k.read e r n i) ≫ f) =
      S.W.portray N (S.W.toReal.map (k.response b r) ≫ theta S t V i) := by
  have lens : Holds k.higher (n.lens e) (k.eye e n) :=
    holds_mount (k.up_rel (n.paneRep e))
  have iris : Shine N (Reach.mast r) (k.eye e n)
      (S.W.plaque N _ _ ≫
        (S.W.shPrec N).map (S.W.evalG0 (.rat _) [n.z] (n.rowOp V q i)))
      (mill (k.read e r n i)) := by
    rw [← tool0, ← toolπ, ← tool_comp]
    exact shine_mount N _ (RepBy.rel_send ..)
  refine (iris.follows (w.shine.rise lens (k.bridge t 1))).equation (k.overhead b u r i) ?_
  have g := S.W.good_bar S.light () V (.const _ q) i
  rw [← w.chisel.plaque_edge (S.valid (plus V q)), Category.assoc, Category.assoc]
  exact congrArg (S.W.plaque N _ _ ≫ ·) (g.edge_from w.vane).symm

lemma observe_after (u : S.W.Radiant N)
    {f : S.W.RayHom (n.sliver h) (S.slate t 1 1)}
    (w : n.Focus t 1 N k.base e f) (p : Y ⟶ X) (i) :
    S.W.portray N (mill (p ≫ k.read e r n i) ≫ f) =
      S.W.portray N (S.W.toReal.map ((aq S).map p ≫ k.response b r) ≫ theta S t V i) := by
  rw [mill, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact (S.W.portray_comp ..).trans ((congrArg (_ ≫ ·) (k.observe b e r u w i)).trans
    (S.W.portray_comp ..).symm)

end Dock

/-! ## At entropy scale -/

open P5.Lie EvaluationImpl Y

variable {B : Bead C} {Y : (season B).W.vp}

abbrev spread (B : Bead C) : (paper B).Batch where
  β := ℕ
  r := g
  c := (season B).b
  light := (season B).light
  linLe := .refl _

abbrev gain (B : Bead C) := (B.toSpec.beamCost C)⁻¹
abbrev hard (B : Bead C) (n : ℕ) := gain B * g n

lemma gain_pos : 0 < gain B := inv_pos.mpr (B.toSpec.beamCost_pos C)

lemma sunny (B : Bead C) : (season B).W.Radiant (hard B) :=
  ⟨(season B).light,fun _ => mul_nonneg gain_pos.le (Nat.cast_nonneg _),
    (Bound.ExpLin.const ..).mul (long B).ctrl⟩

def Beacon (f : Speck B 1 h) : Prop :=
  ∀ (P : Width) (hp : nominal C ≤ P) (e : P infinity = h), Clear (gain B) hp e f

lemma Beacon.focus {f : Speck B 1 h} (k : Beacon f) (hp : nominal C ≤ P) (e : P infinity = h) :
    (long B).Focus B.toSpec 1 (hard B) hp e ((spread B).step.pullReal f) :=
  (k P hp e).batch (spread B) (fun _ => le_rfl)
    (show (season B).W.Chisel (hard B) [(long B).z] _ from
      Run.chisel_of (sunny B) (fun _ =>
        (mul_inv_cancel_left₀ (B.toSpec.beamCost_pos C).ne' _).le))

lemma decays {X Y : (season B).W.vpG (Glass.rat C.R)}
    (xc : X.IsConcrete) (yc : Y.IsConcrete)
    {l r : (season B).W.RayHom X Y}
    (h : (season B).W.portray (hard B) l = (season B).W.portray (hard B) r) :
    (C.R.lie dyad).Decay pc g (fun n => (l.raw n - r.raw n).matrix) := by
  have := C.R.lie_laws dyad
  obtain ⟨row,col,_⟩ := (C.R.lie_good_iff dyad).mp
    ((VP.good_iff_concrete ((season B).W.toReal_concrete xc)
      ((season B).W.toReal_concrete yc) _).mp l.good)
  exact Ops.Decay.mono ⟨gain B,gain_pos,(C.R.lie_weight_entries dyad row col).mpr
    (((season B).W.portray_eq_iff (hard B) l r xc yc).mp h)⟩ scale_poly

theorem Beacon.eval {f : Speck B 1 h} (k : Beacon f)
    {a : (season B).W.T} (d : Dock P a) (e : P infinity = h) (b : q ≤ B.lo)
    {X : (season B).W.vp} (r : Frame V q a X) (p : Y ⟶ X) (yc : Y.IsConcrete)
    (z : ∀ n, (Y.raw n).rational ⟶ (B.F V).rational)
    (auth : ∀ n, ((aq (season B)).map p ≫ d.response b r).raw n = z n) (i) :
    (C.R.lie dyad).Decay pc g (fun n =>
      (((p ≫ d.read e r (long B) i).raw n).real ≫ (evaluation f).E (g n) -
        (z n).toReal ≫ (B.incF V).real ≫ B.psi V i).matrix) := by
  have t (n : ℕ) : (theta (season B) B.toSpec V i).raw n = (B.incF V).real ≫ B.psi V i :=
    theta_raw ..
  -- theta independent of n in raw, so need congr.
  have cmp := d.observe_after b e r (sunny B) (k.focus d.base e) p i
  refine (decays ((gq C).map.isConcrete _ yc) ((season B).slate_concrete ..) cmp).congr ?_
  intro n
  rw [← auth n, ← t n]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel
