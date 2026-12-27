module

import OAI.NumberTheory.BirchSwinnertonDyer.DetMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductVol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Loggia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraphReturns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

/-!
# A period readout

At infinity we raise the local change of coordinates to Dots
(propagation maps between singletons), using the tameness of
its real matrix entries. The readout then gives the log determinant
of the degree-zero residue pivot. This concludes the archimedean
step of the arithmetic torsion proof.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph

open P3 Vol Depth Paired Fold Dyad


/-! ## Scalar matrices -/

section

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

lemma unit_of_matrix (r : A →+* B) (ρ : C →+* B)
    (i : Function.Injective r) (h : ∀ y, ∃ x, r x = ρ y)
    (f : A) {m} (hm : IsUnit m)
    (e : r f = ρ m) : IsUnit f := by
  obtain ⟨y,hy⟩ := h (↑hm.unit⁻¹ : C)
  refine ⟨⟨f,y,i ?_,i ?_⟩,rfl⟩
  · rw [map_mul,e,hy,← map_mul,hm.mul_val_inv,map_one,map_one]
  · rw [map_mul,hy,e,← map_mul,hm.val_inv_mul,map_one,map_one]

end

open SharedCat

variable {P : Probe.{0}} [P.Saturated] {ι : Type} [Fintype ι] {X Y : Ban ℝ P}

namespace Dot

def peek (f : dot X ⟶ dot Y) : X.obj ⟶ Y.obj := (val f).hom

lemma peek_comp {Z : Ban ℝ P} (f : dot X ⟶ dot Y) (g : dot Y ⟶ dot Z) :
    peek (f ≫ g) = peek f ≫ peek g := by rw [peek, comp]; rfl

def peekAdd : (dot X ⟶ dot Y) →+ (X.obj ⟶ Y.obj) := ⟨⟨peek,rfl⟩,fun _ _ => rfl⟩

lemma peek_sum (f : ι → (dot X ⟶ dot Y)) :
    peek (∑ i, f i) = ∑ i, peek (f i) := map_sum peekAdd ..

def scan : End (dot X) →+* End X.obj where
  __ := peekAdd
  map_one' := by change peek (𝟙 (dot X)) = 𝟙 _; rw [peek,id]; rfl
  map_mul' _ _ := peek_comp ..

lemma scan_injective : Function.Injective (scan (X := X)) :=
  fun _ _ h => ext (Ban.hom_ext h)


section

variable [DecidableEq ι] (b : Parts (fun _ : ι => X.obj) Y.obj)
    (c : ι → (dot X ⟶ dot Y)) (r : ι → (dot Y ⟶ dot X))
    (hc : ∀ i, peek (c i) = b.ι i)
    (hr : ∀ i, peek (r i) = b.π i)

lemma peek_smul (a : ℝ) (f : dot Y ⟶ dot X) :
    peek (a • f) = peek f ≫ X.scalar a := rfl

include hc hr

lemma flat (m : Matrix ι ι ℝ) :
    ∃ f : dot Y ⟶ dot Y, peek f = b.scalarMatrix X.scalar m := by
  refine ⟨∑ i, ∑ j, (m j i • r i) ≫ c j, ?_⟩
  simp_rw [peek_sum, peek_comp, peek_smul, hc, hr, ← b.ι_scalarMatrix_π]
  simp_rw [Category.assoc,← Preadditive.comp_sum,b.total (s := Finset.univ) (by simp),
    Category.comp_id]
  simp_rw [← Category.assoc]
  rw [← Preadditive.sum_comp, b.total (by simp),Category.id_comp]


lemma glow
    (hx : X.Finite) (dx : X.dim = 1) (hy : Y.Finite)
    (f : dot Y ⟶ dot Y)
    (m : Matrix ι ι ℝ) (hm : m.det ≠ 0)
    (e : ∀ i j, peek (c i ≫ f) ≫ b.π j = X.scalar (m j i)) :
    Glow f (Real.log |m.det|) := by
  have a : peek f = b.scalarMatrix X.scalar m :=
    b.ι_ext fun i => b.π_ext fun j => by
      rw [Category.assoc,Category.assoc,b.ι_scalarMatrix_π, ← hc,
          ← Category.assoc, ← peek_comp,e]
  have : IsIso f := (End.isUnit_iff _).mp (unit_of_matrix scan (b.scalarMatrixRing X.scalar)
    scan_injective (flat b c r hc hr) f ((Matrix.isUnit_iff_isUnit_det m).mpr
      (isUnit_iff_ne_zero.mpr hm)) a)
  refine ⟨this,?_⟩
  have : IsIso (val f) := ⟨val (inv f),by rw [← comp, IsIso.hom_inv_id,id],
    by rw [← comp,IsIso.inv_hom_id,id]⟩
  rw [L_eq_logDet _ hy.complex,cx,Ban.logDet_complex_endo hy]
  congr 1
  show (haarDet P).iso (peek f) = _
  rw [a,(haarDet P).iso_scalarMatrix _ _ hx.lc hy.lc _ hm]
  show logDet _ = _
  rw [hx.logDet_scalar hm, dx, one_mul, Real.norm_eq_abs]

end
end Dot


/-! ## Tame change of coordinates -/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma growth_cover {α : Type*} (p : α → Growth) (s : Finset α) :
    ∃ q : Growth, ∀ i ∈ s, ∀ t, p i t ≤ q t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨p i + q, fun j hj t => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_add_of_nonneg_right (q.nonneg _)
    · exact (h j hj t).trans (le_add_of_nonneg_left ((p i).nonneg _))

lemma weight_finite {α : Type*} [Finite α] (f : α → (X ⟶ Y)) (h : ∀ i, Tame (f i)) :
    Weight (fun _ => 0) (fun _ => 0) f := by
  let := Fintype.ofFinite α
  choose p hp using fun i => weight_iff.mp (h i)
  obtain ⟨q,hq⟩ := growth_cover p Finset.univ
  exact weight_iff.mpr ⟨q, fun i t ht =>
    (ocost_mono _ (add_le_add le_rfl (hq i (Finset.mem_univ _) _))).trans (hp i () t ht)⟩

def Dot.raise {f : X ⟶ Y} (h : Tame f) : dot X ⟶ dot Y where
  mat := ⟨fun _ _ => f⟩
  good := by
    refine ⟨.basic, (), .const .., .const .., .const .., of_weight ?_⟩
    refine (h.weight _).of_le (fun _ => ?_)
    change 0 ≤ 0 + Label.basic.phi (0:ℤ) (0:ℤ)
    simp

local instance : (Pinpoint.read P).Faithful where
  map_injective h := Dot.ext h

def Fixture.raise (f : Fixture ι X Y) (hc : ∀ i, Tame (f.col i)) (hr : ∀ i, Tame (f.row i)) :
    Fixture ι (dot X) (dot Y) :=
  (Fixture.up (X := ⟨X⟩) (Y := ⟨Y⟩) (Pinpoint.read P) f
    (fun i => Dot.raise (hc i)) (fun i => Dot.raise (hr i))
    (fun _ => rfl) (fun _ => rfl)).image (Pinpoint.forget P)

/-! ## Reading arithmetic coordinates -/

open P3.Raw Log Shore P2 Compare Rec



def Fixture.parts {C : Type*} [Category* C] [Preadditive C] {x y : C}
    (u : Fixture ι x y) : Parts (fun _ : ι => x) y :=
  ⟨u.col,u.row,u.col_row_self,u.col_row_ne,_,u.total⟩

namespace Prism

variable (B : Basin)

abbrev shard (x : Raw B.R.A) := B.vStar.obj x.real

lemma finite (x : Raw B.R.A) : (shard B x).Finite :=
  (B.R.W.eval.obj (B.R.W.extend.obj x)).finite

lemma action_rule {x y : Raw (End B.R.W.arch)} (f : x ⟶ y) (a : ℝ) :
    B.vStar.map (a • f) = a • B.vStar.map f := by
  let s := Ban.rawFrame (RingHom.id (End B.R.W.arch))
  change (s x).map (s y) _ = a • (s x).map (s y) f
  refine (s x).incl_ext fun i => (s y).proj_ext fun j => ?_
  rw [Category.assoc,Category.assoc,Linear.smul_comp,Linear.comp_smul,
    Raw.Frame.incl_map_proj,Raw.Frame.incl_map_proj]
  rfl

abbrev wick := (Sheet.base B.toContext).lamp

lemma wick_dim : (shard B (wick B)).dim = 1 := by
  let F := Ban.evalRaw (B.R.W.archAQ.comp B.R.W.aAQ)
  exact (Ban.dim_iso (F.mapIso (Sheet.flame B.toContext) ≪≫
    (Ban.rawFrame (B.R.W.archAQ.comp B.R.W.aAQ) _).unitIso)).trans B.R.W_dim


lemma tame {x y : Raw (End B.R.W.arch)} (f : x ⟶ y)
    (hf : ∀ i j, Tame (f.matrix i j)) : Tame (B.vStar.map f) :=
  Ban.scaledWeight_evalRaw (.const ..) (.const ..) (weight_finite _ (fun _ => hf _ _))

lemma flame_hom : Tame (B.vStar.map (Sheet.flame B.toContext).hom.real) := by
  refine tame B _ (fun i j => ?_)
  change Tame (B.R.W.archAQ (B.R.W.aAQ ((Sheet.flame B.toContext).hom.matrix i j)))
  rw [Sheet.flame_hom, map_one, map_one]
  exact .one

lemma flame_inv : Tame (B.vStar.map (Sheet.flame B.toContext).inv.real) := by
  refine tame B _ (fun i j => ?_)
  change Tame (B.R.W.archAQ (B.R.W.aAQ ((Sheet.flame B.toContext).inv.matrix i j)))
  rw [Sheet.flame_inv, map_one, map_one]
  exact .one

public lemma map_smul_api (B : Basin) {x y : Raw (End B.R.W.arch)} (f : x ⟶ y) (a : ℝ) :
    (Nest.arch B).map (a • f) = a • (Nest.arch B).map f := action_rule B f a

public lemma dim_api (B : Basin) :
    (B.R.W.evalA.obj (Nest.wick B)).arch.dim = 1 := wick_dim B

end Prism

namespace Quorum

variable {B : Basin} {Y : Primary} (Q : Quorum B Y ι)

abbrev stage := Q.atReal.image B.vStar

lemma stage_col (i) : Tame (Q.stage.col i) := by
  change Tame (B.vStar.map ((Sheet.flame B.toContext).hom.real ≫ Q.basis.arch.col i))
  rw [Functor.map_comp]
  exact (Prism.flame_hom B).comp (Prism.tame B _ (Q.mild.col i))

lemma stage_row (i) : Tame (Q.stage.row i) := by
  change Tame (B.vStar.map (Q.basis.arch.row i ≫ (Sheet.flame B.toContext).inv.real))
  rw [Functor.map_comp]
  exact (Prism.tame B _ (Q.mild.row i)).comp (Prism.flame_inv B)

abbrev stageDot := Q.stage.raise Q.stage_col Q.stage_row

end Quorum


/-! ## Comparing the augmentation with the realized verse -/

lemma Move.hits {C : Type*} [Category* C] [Preadditive C]
    {A : C} {X Y : ℤ → C} {d : Up X} {e : Up Y}
    (m : Move d e) (p : d 0 = 0)
    (z : A ⟶ X 1) (h : z ≫ d 1 = 0) :
    (z ≫ m.hom 1) ≫ m.inv 1 = z := by
  erw [Category.assoc, m.hom_inv 0, p, comp_zero, sub_zero, Preadditive.comp_sub,
    ← Category.assoc, h, zero_comp, sub_zero, Category.comp_id]

namespace Roc.Pack

open P2 Compare Rec

variable {R : Realization} {S : Stack (Raw R.W.Λ)}
  {q : Reactor (S.image (RCat.core R.W.tameΛ .H))} {L : Loft q}
  {ι : Type} [Fintype ι] {W : SCat R.W.tameΛ .H} {a : Roc ι W L}
  {sl : Sleeve (a.seeds (index R.W_isControlled))}
  (k : a.Pack (index R.W_isControlled) sl)

local notation "ball" => index R.W_isControlled
local notation "G" => IEmbed.strong ball Regime.H

lemma throne_balcony :
    (Seed.plant R.sat).map k.throne.hom = (G).map a.balcony.hom ≫ k.move.hom 0 := by
  rw [k.throne_map]
  have i : (G).map (a.base.seat 0).inr = (a.launch.base.seat 0).inr :=
    congrArg SumFrame.inr (a.base.image_seat 0 G)
  have j : (a.launch.base.seat 0).inr ≫ k.move.hom 0 = (k.core.seat 0).inl :=
    k.hangar.inr_hom_zero k.start _ _ k.fit
  change _ = (G).map ((a.stack.foot L.start).hom ≫ (a.base.seat 0).inr) ≫ _
  rw [Functor.map_comp, Category.assoc, i, j]

variable (t : Tune (index R.W_isControlled) ι W)

lemma key_access (i) :
    (Seed.plant R.sat).map (t.rack.col i ≫ k.key t) =
      (t.lamp.hom ≫ (G).map (a.raised i)) ≫ k.move.hom 1 := by
  rw [Category.assoc]
  exact k.col_key t i

lemma meridian (l : a.launch.Dawn)
    (clef : t.chest.out.arch ≅ (a.hold ball).out.arch)
    (col : ι → (sun t.oil.under ⟶ sun (a.hold ball).under))
    (played : ∀ i, (Reduction.leaf R.sat).map (t.rack.col i) ≫ clef.hom = Dot.val (col i))
    (aug : ∀ i, col i ≫ shine (Seed.day (a.hold ball)) ((G).map a.balcony.hom) ≫ l.d 0 =
      shine (Seed.day t.oil) (t.lamp.hom ≫ (G).map (a.raised i))) :
    k.Meridian l ((k.lyric t).send (Lat.archFunctor R.sat) clef) := by
  refine ⟨rfl, heq_of_eq ?_⟩
  apply Blocks.ext_d (s := k.sand.sum)
  intro i
  by_cases e : i = 0
  · subst i
    exact (((k.lyric t).sent_zero (Lat.archFunctor R.sat) clef).trans
      (k.line_zero l t.rack k.throne (k.key t) clef ((G).map a.balcony.hom)
        (fun i => t.lamp.hom ≫ (G).map (a.raised i))
        k.throne_balcony (k.key_access t) col played aug).symm :)
  · exact (((k.lyric t).sent_ne (Lat.archFunctor R.sat) clef i e).trans
      (k.line_ne l i e).symm :)

variable {V : Pair (ArchSea R) ℤ} (K : ArchKit a.cost V)

abbrev lastLeg (_ : a.Pack (index R.W_isControlled) sl) :
    sun (a.launch.X.term 1) ⟶ granule S.J :=
  (K.frame 1).snd ≫
    rayMap ((a.cost.reactor.sunny _).term 1) ((S.image _).lieπ L.start)

/-- Read archimedean residue on the reduced degree-one term by
lifting to before reduction. -/
abbrev relay :
    dot (k.N.term 1).out.arch ⟶ granule S.J :=
  shine (Seed.day (k.N.term 1)) (k.move.inv 1) ≫ k.lastLeg K

local notation "F" => SCat.forget R.W.tameΛ Regime.H

lemma ghost {U V : SCat R.W.tameΛ .H} (z : U ⟶ V)
    (s : Sunny ((F).obj U)) :
    shine (X := (G).obj U) s ((G).map z) =
      rayMap s ((F).map z) := rfl

lemma relay_letter
    (z : (F).obj W ⟶ L.slot.term 1) (hz : z.Potent)
    (hc : z ≫ L.vert.d 1 = 0) (s : Sunny ((F).obj W))
    (x : (G).obj W ⟶ (k.N.term 1).under)
    (hx : x = (G).map (z.raiseStrong hz) ≫ k.move.hom 1) :
    shine s x ≫ k.relay K = K.letter s z := by
  let zu : W ⟶ a.X.term 1 := z.raiseStrong hz
  have h : (G).map zu ≫ a.launch.d 1 = 0 := by
    have e : zu ≫ a.d 1 = 0 := viaForget hc
    change _ ≫ (G).map (a.d 1) = 0
    rw [← Functor.map_comp, e, Functor.map_zero]
  have p : a.launch.d 0 = 0 := by
    change (G).map (a.d 0) = 0
    rw [a.d_zero, Functor.map_zero]
  rw [a.launch.d_eq] at p h
  erw [relay, ← Category.assoc, ← shine_comp, hx, k.move.hits p _ h, ghost zu s]
  rfl

end Roc.Pack

namespace Quorum.Call

open Prism OpenPort


variable {B : Basin} {Y : Primary} {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S)

public abbrev Kit := ArchKit ((B.song Y).motif.outlay h.stable) (belt B S h.guard ⟨Y,h.entry⟩)

abbrev horizon : h.roc.Horizon where
  sj _ := le_refl _
  sw _ := le_refl _
  pillar := Q.stageDot

abbrev twinkle (k : h.Kit) :
    dot (shard B (B.pool.J Y)) ⟶ dot (shard B (B.pool.J Y)) :=
  h.roc.spark k h.horizon

abbrev thread (_ : Q.Call s S) (i : ι) :
    dot (shard B (wick B)) ⟶ dot (shard B (B.pool.J Y)) :=
  Q.stageDot.col i

lemma reflect (k : h.Kit) (i) :
    h.thread i ≫ h.twinkle k =
      k.letter (fun _ => le_refl _) (h.paint (Q.ms i)) :=
  h.roc.period k h.horizon i

/-- The reading law asked of an archimedean comparison kit: after the
shear, residue Lie coordinate of each mark column equals its period. -/
@[expose] public def Lit (K : h.Kit) :=
  ∀ m : Marking Y,
    (K.letter (fun _ => le_refl _) (h.paint m)) () () = B.vStar.map (B.pool.wickCol m)

public lemma lamp : ∃ K, h.Lit K := h.arch

lemma letters {K : h.Kit} (hK : h.Lit K) (i) :
    Dot.val (h.thread i ≫ h.twinkle K) = B.vStar.map (B.pool.wickCol (Q.ms i)) := by
  rw [reflect]; exact hK (Q.ms i)

lemma stage_plays (i) :
    (Reduction.leaf B.R.sat).map ((Nest.tune B ι).rack.col i) ≫ Q.clef.hom =
      Dot.val (h.thread i) :=
  Q.clef_col i

local notation "G" => IEmbed.strong (Roc.index B.R.W_isControlled) Regime.H

lemma stage_aug (i) :
    h.thread i ≫ shine (Seed.day (h.roc.hold (Roc.index B.R.W_isControlled))) ((G).map h.roc.balcony.hom) ≫
      (h.roc.dawn h.horizon).d 0 =
      shine (Seed.day (Nest.tune B ι).oil) ((Nest.tune B ι).lamp.hom ≫ (G).map (h.roc.raised i)) := by
  change _ = shine (Seed.day (Nest.tune B ι).oil) (𝟙 _ ≫ (G).map (h.roc.raised i))
  rw [Category.id_comp]
  exact h.roc.col_risen h.horizon i

lemma meridian (k : h.Load) :
    Reduction.Meridian k (h.roc.dawn h.horizon) k.sing :=
  k.meridian (Nest.tune B ι) (h.roc.dawn h.horizon) Q.clef
    h.thread h.stage_plays h.stage_aug

section

open Landing Nest

variable (k : h.Load)

abbrev horizonRelay (K : h.Kit) :
    dot (k.N.term 1).out.arch ⟶ dot (shard B (B.pool.J Y)) :=
  k.relay K

abbrev reflected
    (x : (tune B ι).oil ⟶ k.N.term 1) :
    dot (shard B (Nest.wick B)) ⟶ dot (k.N.term 1).out.arch :=
  shine (Seed.day (tune B ι).oil) ((Seed.plant B.R.sat).map x)

lemma relay_letter (K : h.Kit)
    (m : Marking Y) (e : Entry S m.E)
    (x : (tune B ι).oil ⟶ k.N.term 1)
    (hx : (Seed.plant B.R.sat).map x =
      (ballastR B.R).map ((h.paint m).raiseStrong (h.potent_paint m)) ≫ k.move.hom 1) :
    h.reflected k x ≫ h.horizonRelay k K =
      K.letter (fun _ => le_refl _) (h.paint m) :=
  (k.relay_letter K _ (h.potent_paint m) (h.paint_d e (Entry.unit _)) (fun _ => le_refl _) _ hx :)

lemma recall (f : dot (k.N.term 1).out.arch ⟶ dot (shard B (B.pool.J Y)))
    (x : (tune B ι).oil ⟶ k.N.term 1) :
    ((Seed.forget B.R.sat).map x).arch ≫ Dot.val f =
      Dot.val (h.reflected k x ≫ f) :=
  ((Dot.comp (h.reflected k x) f).symm :)

lemma epistle (B : Basin) (Y : Primary)
    (g : rayObj B.taper ⟶ rayObj (B.refrain Y).stack.J)
    (f : dot (shard B (Nest.wick B)) ⟶ dot (shard B (B.pool.J Y)))
    (j : shard B (Nest.wick B) ⟶ shard B (B.pool.J Y))
    (eg : g () () = j)
    (eq : f = g) :
    Dot.val f = j := by
  exact (congrArg Dot.val eq).trans eg

lemma readings {K : h.Kit} (hK : h.Lit K)
    (m : Marking Y) (e : Entry S m.E) (x : (tune B ι).oil ⟶ k.N.term 1)
    (hx : (Seed.plant B.R.sat).map x =
      (ballastR B.R).map ((h.paint m).raiseStrong (h.potent_paint m)) ≫ k.move.hom 1) :
    Dot.val (h.reflected k x ≫ h.horizonRelay k K) = B.vStar.map (B.pool.wickCol m) :=
  epistle B Y (K.letter (fun _ => le_refl _) (h.paint m)) _ _ (hK m) (h.relay_letter k K m e x hx)

end

open Landing Nest in
public lemma flash_api (k : h.Load) :
    ∃ f : (k.N.term 1).out.arch ⟶ (target B Y).arch,
      ∀ (m : Marking Y) (_ : Entry S m.E) (x : (tune B ι).oil ⟶ k.N.term 1),
      (Seed.plant B.R.sat).map x =
        (ballastR B.R).map ((h.paint m).raiseStrong (h.potent_paint m)) ≫ k.move.hom 1 →
      ((Seed.forget B.R.sat).map x).arch ≫ f =
        (Nest.arch B).map (B.pool.wickCol m) := by
  exact h.lamp.elim fun K hK => ⟨Dot.val (h.horizonRelay k K), fun m e x hx =>
    ((h.recall k (h.horizonRelay k K) x).trans (h.readings k hK m e x hx) :)⟩

local notation "cxFun" => PropCat.complexify B.R.sat

public theorem compare_folds
    (K : h.Kit) {w t : Speed} (hwt : w < t)
    (d : Winding (K.kernel.map cxFun) t) :
    ∃ a : Winding ((belt B S h.guard ⟨Y,h.entry⟩).map cxFun) w,
      a.pair = Fold.terminal ((analytic B S h.guard).obj ⟨Y,h.entry⟩) w 0 ∧
      ∃ ψ : a.pair ⟶ d.pair, Folds _ _ w t .id (Pair.mapHom cxFun K.f).f ψ.f ∧
        FiberStats ψ 0 := by
  obtain ⟨a, ha⟩ := ((analytic_ready B S h.guard).strict _).toSwift.winding_pair
    (analytic_head B S h.guard ⟨Y,h.entry⟩) w
  exact ⟨a, ha, K.ticket.comparison K.f hwt a d⟩

variable [DecidableEq ι] {M : Matrix ι ι ℝ}
  (hm : M.det ≠ 0) (hr : Q.Readout M)

include hm hr


lemma daybreak {k : h.Kit} (hk : h.Lit k) : Dot.Glow (h.twinkle k) (Real.log |M.det|) := by
  refine Dot.glow (Q.stage.image (Ban.forget ..)).parts h.thread Q.stageDot.row
    (fun _ => rfl) (fun _ => rfl)
    (Prism.finite B _) (Prism.wick_dim B) (Prism.finite B _)
    (h.twinkle k) M hm ?_
  intro i j
  rw [Dot.peek,h.letters hk]
  suffices a : B.vStar.map (B.pool.wickCol (Q.ms i)) ≫ B.vStar.map (Q.atReal.row j) =
      (shard B (wick B)).action (M j i) from congrArg Ban.Hom.hom a
  rw [← B.vStar.map_comp, hr, Prism.action_rule, B.vStar.map_id, Ban.action_eq_smul]


public theorem kernel_volume
    (k : h.Load) (ha : k.listen.Returned)
    {K : h.Kit} (hK : h.Lit K) (t : Speed) :
    ∃ d : Winding (K.kernel.map cxFun) t, Dyad.Acyclic d.pair ∧
      Dyad.τ d.pair = 2 * (k.listen.shift + Real.log |M.det|) :=
  h.roc.overhead K h.horizon (h.daybreak hm hr hK) (h.meridian k) ha t

public theorem voyage (k : h.Load) :
    k.listen.Returned → ∀ w : Speed,
      let y := Fold.terminal ((analytic B S h.guard).obj ⟨Y,h.entry⟩) w 0
      Dyad.Acyclic y ∧ Dyad.τ y =
        2 * (k.listen.shift + Real.log |M.det|) := by
  intro ha w
  obtain ⟨t, hwt⟩ := exists_gt w.val
  obtain ⟨K, hK⟩ := h.lamp
  obtain ⟨d, ac, vol⟩ := h.kernel_volume hm hr k ha hK ⟨t, w.property.trans hwt⟩
  obtain ⟨a, e, ψ, _, u⟩ := h.compare_folds K (w := w) hwt d
  rw [← e]
  exact ⟨u.acyclic_iff.mpr ac, (sub_eq_zero.mp (u.torsion ac)).trans vol⟩

end Quorum.Call
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
