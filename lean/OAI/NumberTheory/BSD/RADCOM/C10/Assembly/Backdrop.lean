module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Arena
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Wire
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Tile
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Stamp
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Of
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Pair
import OAI.NumberTheory.BSD.RADCOM.MRP.PackAPI

/-!
# Backdrop

We get record tests from the pair templates, including rectangle
approximation transported through evaluation. Moreover, we
recognize the record layers as tiles.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)
open Ob Arr Weave MRP
attribute [local instance_reducible] Map.Splits.one

@[expose] public noncomputable section

def backdrop : Backdrop G :=
  ⟨g.S.M, (Wire.pair g.S.M).map g.pair.lo, (Wire.pair g.S.M).map g.pair.hi⟩

abbrev test (J : Type) := g.backdrop.test J

end

local notation "X" => g.S.M
local notation "p" => Wire.pair g.S.M

public theorem slots_base (J : Type) [Fintype J] : g.backdrop.slots J = g.base (J × Bool) := by
  rw [backdrop, Backdrop.slots_def, base, letter_one]

private theorem pack (J : Type) :
    (g.test J).pack = ⟨fun _ => X, fun _ => X⟩ :=
  g.backdrop.pack J

private theorem pack_full {J : Type} (i j : J) :
    (g.test J).pack.full i j = (X * X).full := by rw [pack]; rfl

private theorem test_valid (J : Type) : (g.test J).Valid where
  good := of_good _
  K_le _ _ := map_mono _ g.valid_pair.le
  T_le i j := by
    rw [pack_full, ← (Wire.pair_on X).tgt]
    exact map_le_full ..

private theorem map_full_pair :
    (p).map (g.base Bool).full = (X * X).full := by
  rw [map_full (Wire.pair_on _).src, (Wire.pair_iso _).epi.im, (Wire.pair_on _).tgt]

section Approx

private noncomputable def panel (U : g.Tpl Bool 1) : G.Cut := (p).map (g.eval 1 U)

private theorem len_panel (U) : len (g.panel U) = len (g.eval 1 U) :=
  (Wire.pair_iso _).mono.len_map (by rw [(Wire.pair_on _).src]; exact g.eval_le ..)

private theorem panel_cross (U V : g.Tpl Unit 1) :
    g.panel (g.d.r.cross U V) = (X).cross X (g.eval 1 U) (g.eval 1 V) := by
  rw [panel, Root.cross, g.eval_sup, g.eval_cyl, g.eval_cyl, map_sup, Ob.cross]
  have hu := map_peel_bloat Wire.sides (g.eval_le 1 U)
  have hv := map_peel_right_one Wire.sides (g.eval_le 1 V)
  rw [Wire.unit] at hu hv
  exact congrArg₂ (· ⊔ ·) hu hv

private theorem panel_inf (U V) : g.panel (U ⊓ V) = g.panel U ⊓ g.panel V := by
  rw [panel, g.eval_inf]; exact (Wire.pair_iso _).mono.map_inf ..

private theorem simple (J : Type) {I : Type} (t : Finset I) (U V : I → g.Tpl Unit 1) :
    (g.test J).pack.Simple t.card
      (fun _ _ => g.panel (t.inf fun i => g.d.r.cross (U i) (V i))) := by
  classical
  rw [pack]
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, panel, eval_top]
    rw [show g.host Bool 1 = g.base Bool from rfl, map_full_pair]
    exact .full _
  | @insert i t h ih =>
    rw [Finset.card_insert_of_notMem h, Finset.inf_insert, inf_comm, g.panel_inf,
      g.panel_cross]
    have he (u : g.Tpl Unit 1) : g.eval 1 u ≤ (X).full :=
      (Wire.unit X) ▸ (show _ ≤ ((X).letter Unit 1).full from g.eval_le 1 u)
    exact ih.step (fun _ => he (U i)) (fun _ => he (V i))

variable [s.Law] [G.Ranked] [G.ProductLength]

private theorem approx {U : g.Tpl Bool 1} (hu : g.d.r.Rect U) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ J : Type, (g.test J).pack.Approx m ε (fun _ _ => g.panel U) := by
  obtain ⟨ι,_,V,W,hd,h⟩ := hu ε hε
  let A := Finset.univ.inf fun i => g.d.r.cross (V i) (W i)
  have le : g.eval 1 U ≤ g.eval 1 A :=
    inf_eq_left.mp (by rw [← g.eval_inf]; exact d1_eq_zero.mp ((g.d1_eval (.refl _) ..).trans hd))
  refine ⟨Fintype.card ι, fun J => ⟨fun _ _ => g.panel A, g.simple J .univ V W,
    fun _ _ => map_mono _ le, fun i j => ?_⟩⟩
  rw [len_panel, len_panel, pack, show (MRP.Pack.mk _ _).obj i j = X * X from rfl,
    rk_mul, g.slots.rk, mul_one, mul_one, ← sub_le_iff_le_add', ← d1_of_ge le,
    g.d1_eval (.refl _)]
  exact h.le

public theorem good : g.backdrop.Good where
  rk := g.slots.rk
  lt := by
    change len (g.panel g.d.pair.K) < len (g.panel g.d.pair.T)
    rw [len_panel, len_panel, ← sub_pos]
    exact (show 0 < g.pair.mass by rw [mass_pair]; exact g.laws.m_pos)
  valid := g.test_valid
  approx ε hε := by
    obtain ⟨m,h⟩ := g.approx g.laws.rectK hε
    obtain ⟨n,k⟩ := g.approx g.laws.rectT hε
    exact ⟨max m n, fun J =>
      ⟨(h J).mono (le_max_left ..) le_rfl, (k J).mono (le_max_right ..) le_rfl⟩⟩

end Approx

open Ends
open scoped Classical
variable {J : Type} [Fintype J]

@[expose] public noncomputable section

def wingToken (π : Equiv.Perm J) (l : J → Fin 3) (i : J) : Token (J × Bool) :=
  .layer (Wire.duo i (π i)) (l i)

def wingBag (π : Equiv.Perm J) (l : J → Fin 3) : Bag (J × Bool) :=
  Finset.univ.image (wingToken π l)

def record (π : Equiv.Perm J) (r : MRP.Record J) : Ends G.Cut :=
  ⟨(g.test J).siteLo π r, (g.test J).siteHi π r⟩

end

local notation "t" => g.test J

private theorem wing_cyl (i j : J) (k : Fin 3) :
    (t).V.pairCyl i j ((t).lo i j k) =
      (g.token (.layer (Wire.duo i j) k)).lo ∧
    (t).V.pairCyl i j ((t).hi i j k) =
      (g.token (.layer (Wire.duo i j) k)).hi := by
  have h : (t).lo i j k = (p).map (g.step k).lo ∧
      (t).hi i j k = (p).map (g.step k).hi := by
    unfold Test.lo Test.hi step layer
    split
    · exact ⟨(map_bot _).symm, rfl⟩
    split
    · exact ⟨rfl,rfl⟩
    · rw [pack_full]; exact ⟨rfl,g.map_full_pair.symm⟩
  rw [h.1, h.2]
  exact ⟨Wire.cyl i j (g.valid_step k).lo, Wire.cyl i j (g.valid_step k).hi⟩

variable [G.PureRects]

public theorem record_eq_tile {π} {r : MRP.Record J} (hr : r.Fits π) :
    g.record π r = g.tile (wingBag π r.l) := by
  let v := fun i => g.token (wingToken π r.l i)
  have gd := (g.test_valid J).good
  have eq : (t).V.obj Finset.univ = g.base (J × Bool) := g.slots_base J
  rw [record, Test.siteLo, Test.siteHi, ite_eq_left hr, ite_eq_left hr, tile, wingBag, fold_image]
  apply Ends.ext
  · dsimp only
    rw [fold_lo, Test.wingLo]
    congr 1
    ext1 j
    apply eq_of_forall_le_iff
    intro x
    rw [gd.le_pairRect, eq, le_inf_iff, le_fold_hi]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hj : x ≤ (v j).lo := by
        simpa only [ite_eq_left, (g.wing_cyl j (π j) (r.l j)).1] using! h₂ j
      refine ⟨⟨h₁, fun i _ => ?_⟩, hj⟩
      by_cases hij : i = j
      · subst i; exact hj.trans (g.valid_token _).le
      · simpa only [ite_eq_right hij, (g.wing_cyl i (π i) (r.l i)).2] using! h₂ i
    · rintro ⟨⟨h₁,h₂⟩,hj⟩
      refine ⟨h₁,fun i => ?_⟩
      split
      · subst i; rw [(g.wing_cyl ..).1]; exact hj
      · rw [(g.wing_cyl ..).2]; exact h₂ i (Finset.mem_univ _)
  · apply eq_of_forall_le_iff
    simp only [Test.wingHi, gd.le_pairRect, eq, (g.wing_cyl ..).2,
      le_fold_hi, wingToken]
    simp

omit [G.PureRects] in
public theorem record_miss {π} {r : MRP.Record J} (hr : ¬ r.Fits π) :
    g.record π r = ⟨⊥,⊥⟩ := by
  rw [record, Test.siteLo, Test.siteHi, ite_eq_right hr, ite_eq_right hr]

private theorem record_tile (π) (r : MRP.Record J) :
    ∃ b : Bag (J × Bool), g.record π r = g.tile b := by
  by_cases h : r.Fits π
  · exact ⟨_, g.record_eq_tile h⟩
  · exact ⟨{Token.empty}, (g.record_miss h).trans
      (g.tile_of_empty (Finset.mem_singleton_self _)).symm⟩

public theorem valid_record (π) (r : MRP.Record J) :
    (g.record π r).Valid (g.base (J × Bool)).full := by
  obtain ⟨b,e⟩ := g.record_tile π r
  rw [e]
  exact g.valid_tile b

public theorem shows_local [Nonempty J] {y : Φ.Link} {U} (h : g.backdrop.Local J y U) :
    g.Shows (J × Bool) y U := by
  have amp (V : g.Tpl (J × Bool) 1) :
      g.Shows (J × Bool) y (g.eval 1 V * y.tgt.full) :=
    ⟨_, g.natural.eval_coeff y V⟩
  induction h with
  | bot => exact g.shows_bot _
  | full =>
    rw [g.slots_base J, base_mul]
    exact g.shows_full _
  | hi π r =>
    obtain ⟨b,e⟩ := g.record_tile π r
    change g.Shows _ y ((g.record π r).hi * _)
    rw [e, ← g.ends_stamp]
    exact amp _
  | lo π r =>
    obtain ⟨b,e⟩ := g.record_tile π r
    change g.Shows _ y ((g.record π r).lo * _)
    rw [e, ← g.ends_stamp]
    exact amp _
  | external V =>
    rw [g.slots_base, base, letter_one, ← y.cut_inf_src]
    exact ⟨_, g.natural.eval_ext _ y inf_le_right⟩
  | inf _ _ ih ik => exact ih.inf ik
  | sup _ _ ih ik => exact ih.sup ik

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
