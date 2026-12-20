module
public import OAI.NumberTheory.BSD.C11.C.Axis.Coords

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Axis
open AG AuxGeom
open scoped AuxFast

def slot {X : Shape} (r : Tors) : Val (X ×ₛ M).sp →+* Val X.sp :=
  (Map.id.pair (.const r.pt)).hom.val

def addZ {X : Shape} (q : Map X M) (r : Tors) : Val X.sp :=
  zetaVal (Map.const r.pt + q)

lemma addZ_sec [Curve.ThetaAPI] {X : Shape} (q : Map X M) (r : Tors) :
    (θ (Map.const r.pt + q)).Section (addZ q r) :=
  section_zetaVal _

lemma addZ_zero {X : Shape} (q : Map X M) :
    addZ q 0 = zetaVal q := by
  rw [addZ, map_zero, Map.const_zero, zero_add]

variable {ι : Type} [Fintype ι]
variable (t : ι → Tors) (w : ι → ℤ) (q : Map (pow ι) M)

/-- Source of the section maps in degree n. -/
def pre (t : ι → Tors) (q : Map (pow ι) M) (n : ℕ) :=
  taut t - n • θ q

def dst (n : ℕ) : Line (pow ι ×ₛ M).sp :=
  testLine t w (n • θ .id) - (pre t q n).pull Map.fst.hom

lemma pre_rigid (n : ℕ) : Rigid (pre t q n) :=
  (rigid_pair _ _).sub ((rigid_θ _).nsmul n)

lemma atPt_dst (n : ℕ) (r : Tors) :
    atPt (dst t w q n) r = taut (walk t w r) - pre t q n := by
  rw [atPt, atPt', dst, Line.sub_pull]
  exact congrArg (· - _) (atPt_testLine _ _ _ ((rigid_θ _).nsmul n) r)

def mismatch : Line (pow ι ×ₛ M).sp :=
  pair ((track t w).comp .snd) .fst - (taut t).pull Map.fst.hom -
    P .snd (q.comp .fst)

lemma dst_formula (n : ℕ) :
    dst t w q n = mismatch t w q +
      (P .snd (q.comp .fst) + n • (θ Map.snd + θ (q.comp .fst))) := by
  rw [dst, testLine_def, pre, Line.sub_pull, Line.nsmul_pull, Line.nsmul_pull, θ_pull, θ_pull,
    Map.id_comp, mismatch, smul_add]
  abel

lemma dst_one :
    dst t w q 1 = mismatch t w q + θ (Map.snd + q.comp .fst) := by
  rw [dst_formula, one_smul, P]
  abel

lemma dst_two :
    dst t w q 2 = mismatch t w q +
      (θ (Map.snd + q.comp .fst) + θ Map.snd + θ (q.comp .fst)) := by
  rw [dst_formula, P]
  abel

lemma mismatch_zero : atPt (mismatch t w q) 0 = 0 := by
  rw [show mismatch t w q = dst t w q 1 - θ (Map.snd + q.comp .fst) by rw [dst_one, add_sub_cancel_right],
    atPt, atPt', Line.sub_pull, θ_pull, Map.add_comp, Map.snd_pair, Map.comp_assoc, Map.fst_pair, Map.comp_id]
  change atPt _ 0 - θ (Map.const (0 : Tors).pt + q) = 0
  rw [atPt_dst, walk_zero, map_zero, Map.const_zero, zero_add, pre, one_smul]
  abel

structure Shear where
  unit : (Val (pow ι ×ₛ M).sp)ˣ
  isSection : (mismatch t w q).Section unit.val
  slot_zero : slot 0 unit.val = 1

theorem exists_shear (h : Pic.cl (mismatch t w q) = 0) :
    Nonempty (Shear t w q) := by
  obtain ⟨e⟩ := Pic.cl_zero.mp h
  let u := e.symm.unit
  have hu : (mismatch t w q).Section u.val := by
    rw [← sub_zero (mismatch t w q)]
    exact e.symm.isSection'
  let v := Units.map (slot 0).toMonoidHom u
  have hv : (0 : Line (pow ι).sp).Section v.val := by
    rw [← mismatch_zero t w q]
    exact hu.pull _
  have hv' : (0 : Line (pow ι).sp).Section (v⁻¹).val := by simpa using hv.inv_unit
  let f : Map (pow ι ×ₛ M) (pow ι) := .fst
  refine ⟨⟨u * Units.map f.hom.val.toMonoidHom v⁻¹, ?_, ?_⟩⟩
  · have h := hu.mul (hv'.pull f.hom)
    rw [Line.zero_pull, add_zero] at h
    exact h
  · rw [Units.val_mul, map_mul]
    exact v.mul_inv

def shearOne (h : mismatch t w q = 0) : Shear t w q where
  unit := 1
  isSection := by rw [h]; exact .one
  slot_zero := map_one _

def Family (n : ℕ) (a : Tors → Val (pow ι).sp) : Prop :=
  ∃ s, (dst t w q n).Section s ∧ ∀ r, slot r s = a r

variable {t w q} {n : ℕ} {a : Tors → Val (pow ι).sp}

theorem Family.sec (h : Family t w q n a) (r : Tors) :
    (taut (walk t w r) - pre t q n).Section (a r) := by
  obtain ⟨s, hs, e⟩ := h
  rw [← atPt_dst, ← e]
  exact hs.pull _

theorem Family.fiber (h : Family t w q n a) (y : (pow ι).K) :
    (fun r => atK y (a r)) ∈ Γ (fiber (testLine t w (n • θ .id)) y) := by
  obtain ⟨s, hs, e⟩ := h
  let f : Map M (pow ι ×ₛ M) := (Map.const y).pair .id
  have hf := hs.pull f.hom
  rw [dst, Line.sub_pull, ← Line.pull_comp, ← Map.comp_hom, show Map.fst.comp f = Map.const y from rfl,
    (pre_rigid _ _ _).pull_const, sub_zero] at hf
  refine ⟨_, hf, funext fun r => ?_⟩
  rw [← e, values_apply, slot, atK_pull, atK_pull]
  simp [f]

namespace Shear

variable (s : Shear t w q)

/-- Raw numerator family giving b. -/
def b (r : Tors) : Val (pow ι).sp :=
  slot r s.unit.val * addZ q r

lemma b_zero : s.b 0 = zetaVal q := by
  rw [b, s.slot_zero, one_mul, addZ_zero]

lemma family_b [Curve.ThetaAPI] : Family t w q 1 s.b := by
  refine ⟨s.unit.val * zetaVal (Map.snd + q.comp .fst), ?_, fun r => rfl⟩
  rw [dst_one]
  exact s.isSection.mul (section_zetaVal _)

lemma atK_b [Curve.CoordAPI] (r : Tors) (y : (pow ι).K) :
    atK y (s.b r) = 0 ↔ r.pt + q y = 0 := by
  have nonzero : atK y (slot r s.unit.val) ≠ 0 := atK_unit (s.unit.isUnit.map _) _
  rw [b, map_mul, mul_eq_zero, or_iff_right nonzero, addZ, atK_zetaVal, zeta_eq_zero]
  rw [Map.add_apply, Map.const_apply]

lemma b_shearOne (h : mismatch t w q = 0) :
    (shearOne t w q h).b = addZ q := funext fun r => by
  change slot r 1 * _ = _
  rw [map_one, one_mul]

variable [_root_.OAI.NumberTheory.BSD.C11.AuxGeom.Basic]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CoordAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.ThetaAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI] [_root_.OAI.NumberTheory.BSD.C11.Tors.PtAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.DivisorAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.MonomialAPI]

lemma exists_c :
    ∃ c, Family t w q 2 c ∧
      ∀ r : Tors, c r * dx (.const r.pt) q = s.b r * dy (.const r.pt) q := by
  obtain ⟨d, hd, e⟩ := exists_chord (.snd (X := pow ι)) (q.comp .fst)
  refine ⟨fun r => slot r (s.unit.val * d),
    ⟨_, by rw [dst_two]; exact s.isSection.mul hd, fun r => rfl⟩, ?_⟩
  intro r
  dsimp only
  rw [map_mul, b, mul_assoc, mul_assoc, mul_comm _ (dx _ _), mul_comm _ (dy _ _)]
  exact congrArg (fun d => slot r s.unit.val * slot r d) e

end Shear

lemma mismatch_hor (r : Tors) :
    mismatch ![0, r] ![1, 0] (.proj 0) = 0 := by
  rw [mismatch, taut, pair_pull, Map.const_comp, Map.id_comp]
  simp [pair, Fin.sum_univ_two, ← Map.comp_assoc]

lemma mismatch_ver (r : Tors) :
    mismatch ![r, 0] ![0, 1] (.proj 1) = 0 := by
  rw [mismatch, taut, pair_pull, Map.const_comp, Map.id_comp]
  simp [pair, Fin.sum_univ_two, ← Map.comp_assoc]

end OAI.NumberTheory.BSD.C11.Axis

namespace OAI.NumberTheory.BSD.C11.Axis

open ShaFiniteness Stage AG AuxGeom Action
open scoped AuxFast

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι]
variable {t : ι → Tors} {w : ι → ℤ} {q : Map (pow ι) M}

def ReadsAll (G : Gauge W ι) (t : ι → Tors) (w : ι → ℤ)
    (a : Tors → Val (pow ι).sp) (d : Val (pow ι).sp) (b : Tors → W.End) : Prop :=
  ∀ r, Reads G.F (G.gauge t) (G.gauge (walk t w r)) (a r) d (b r)

variable {G : Gauge W ι}
variable (hz : G.F.RegularUnit (θ q) (zetaVal q))
include hz

lemma unit_pre (n : ℕ) :
    G.F.RegularUnit (taut t - pre t q n) (zetaVal q ^ n) := by
  rw [pre, sub_sub_cancel]
  exact hz.pow n

lemma unit_pre_one :
    G.F.RegularUnit (taut t - pre t q 1) (zetaVal q) := by
  simpa only [pow_one] using unit_pre (t := t) hz 1

lemma Family.exists_reading {n : ℕ} {a} (ha : Family t w q n a) :
    ∃ b, ReadsAll G t w a (zetaVal q ^ n) b := by
  choose b h using fun r =>
    Reads.exists_reads (G.gauge t) (G.gauge (walk t w r))
      (ha.sec r) (unit_pre hz n)
  exact ⟨b, h⟩

lemma read_b_zero {s : Shear t w q} {b}
    (h : ReadsAll G t w s.b (zetaVal q) b) :
    b 0 = 1 := by
  have h0 := h 0
  rw [walk_zero, s.b_zero] at h0
  exact h0.unique (Reads.self _ hz)

variable [Action C Kalg] (hl : G.Good scalars)
variable [Tors.PtAPI] [Curve.CoordAPI] [Curve.NegAPI]

structure Realizes (G : Gauge W ι) (s : Shear t w q) (v : Packet W.End) : Prop where
  X : v.X = evalX G.F (G.gauge t) q
  Y : v.Y = evalY G.F (G.gauge t) q
  read_b : ReadsAll G t w s.b (zetaVal q) v.b
  read_c : ∃ d, Family t w q 2 d ∧ ReadsAll G t w d (zetaVal q ^ 2) v.c
  chord : Chord p v

variable [Curve.ThetaAPI]
include hl

private lemma chord_aux {s : Shear t w q} {d b c}
    (hb : ReadsAll G t w s.b (zetaVal q) b)
    (hc : ReadsAll G t w d (zetaVal q ^ 2) c)
    (r : Tors) (h : d r * dx (.const r.pt) q = s.b r * dy (.const r.pt) q) :
    c r * (algebraMap Kalg _ (p.x r) -
      algebraMap Kalg _ (p.z r ^ 2) * evalX G.F (G.gauge t) q) =
    b r * (algebraMap Kalg _ (p.y r) -
      algebraMap Kalg _ (p.z r ^ 3) * evalY G.F (G.gauge t) q) := by
  rw [← eval_dx _ hz hl.linear, ← eval_dy _ hz hl.linear]
  have x := section_dx (.const r.pt) q
  have y := section_dy (.const r.pt) q
  rw [θ_const, smul_zero, zero_add] at x y
  apply ((hc r).mul (reads_eval _ hz x)).eq ((hb r).mul (reads_eval _ hz y))
  rw [h, ← pow_succ', ← pow_add]

variable [Basic] [Curve.CubeAPI] [Curve.DivisorAPI] [Curve.MonomialAPI]

lemma exists_realizes (s : Shear t w q) :
    ∃ v, Realizes G s v := by
  obtain ⟨b, hb⟩ := s.family_b.exists_reading hz
  rw [pow_one] at hb
  obtain ⟨d, hd, e⟩ := s.exists_c
  obtain ⟨c, hc⟩ := hd.exists_reading hz
  have hb0 := read_b_zero hz hb
  refine ⟨⟨_, _, b, c⟩, rfl, rfl, hb, ⟨d, hd, hc⟩, hb0, ?_, ?_⟩
  · simpa [hb0] using chord_aux hz hl hb hc 0 (e 0)
  · intro r hr
    simpa [p.z_eq_one hr] using! chord_aux hz hl hb hc r (e r)

/-- Compatibility criterion for matching an algebraic packet to the gauge.

Read the gauge at every step from a common base frame. The readings are the
desired b-maps composed with a fixed starting operator a. Numerators are the
expected ones from shear up to a fixed multiplier, with fixed denominator.
The packet coordinates must match those at base up to conjugation by a.
-/
lemma realizes_of_reads (s : Shear t w q) (v : Packet W.End)
    (hv : Chord p v) (av : Avoids p v)
    (g : G.F.base ≅ₒ W) (a : W.End) (ua : IsUnit a)
    (hx : v.X * a = a * evalX G.F g q) (hy : v.Y * a = a * evalY G.F g q)
    (m d : Val (pow ι).sp)
    (read : ∀ r, Reads G.F g (G.gauge (walk t w r)) (s.b r * m) d (v.b r * a)) :
    Realizes G s v := by
  obtain ⟨u, hu⟩ := exists_realizes hz hl s
  have h := read 0
  rw [walk_zero, s.b_zero, hv.b_zero, one_mul] at h
  have X : v.X = u.X := by
    apply ua.mul_right_cancel
    rw [hx, hu.X]
    exact (h.intertwine_ratio (hz.pow 2) (section_xVal q)).symm
  have Y : v.Y = u.Y := by
    apply ua.mul_right_cancel
    rw [hy, hu.Y]
    exact (h.intertwine_ratio (hz.pow 3) (section_yVal q)).symm
  have b : v.b = u.b := by
    funext r
    apply ua.mul_right_cancel
    exact (read r).eq ((hu.read_b r).mul h) (by ac_rfl)
  rwa [Packet.ext X Y b (av.unique_c hv hu.chord X Y b)]

end OAI.NumberTheory.BSD.C11.Axis

namespace OAI.NumberTheory.BSD.C11.Axis
open ShaFiniteness Stage AG AuxGeom Action
open scoped AuxFast

local notation "I" => Fin 2

variable {C : Stage} {W : C.Obj}

lemma bijective_of_unit {e : W.End} (h : IsUnit e) : Function.Bijective e := by
  obtain ⟨u, rfl⟩ := h
  have hl : Function.LeftInverse (↑(u⁻¹) : W.End) (u : W.End) :=
    fun x => DFunLike.congr_fun u.inv_mul x
  have hr : Function.RightInverse (↑(u⁻¹) : W.End) (u : W.End) :=
    fun x => DFunLike.congr_fun u.mul_inv x
  exact ⟨hl.injective, hr.surjective⟩

def HasZ (F : LexMod (powChart I) C) : Prop :=
  ∀ i : I, F.RegularUnit (θ (.proj i)) (zetaVal (.proj i))

def HasAddZ (F : LexMod (powChart I) C) : Prop :=
  ∀ (i : I) (r : Tors), F.RegularUnit (θ (Map.const r.pt + Map.proj i)) (addZ (.proj i) r)

def AtAxes (P : I → Packet W.End) (F : LexMod (powChart I) C) (g : F.base ≅ₒ W) : Prop :=
  ∀ i, (P i).X = evalX F g (.proj i) ∧ (P i).Y = evalY F g (.proj i)

/-- Endomorphisms commuting with coordinates lift. -/
def Lifts (P : I → Packet W.End) (F : LexMod (powChart I) C) (g : F.base ≅ₒ W) : Prop :=
  ∀ e, (∀ i, Commute e (P i).X ∧ Commute e (P i).Y) → ∃ f : F.Hom F, g.conj f.base = e

variable [Action C Kalg]

structure BasePoint (P : I → Packet W.End)
    (F : LexMod (powChart I) C) (g : F.base ≅ₒ W) : Prop where
  exact : F.Exact
  linear : F.IsLinear (scalars (K := Kalg))
  z : HasZ F
  axes : AtAxes P F g
  lifts : Lifts P F g

abbrev horShear (s : Tors) := shearOne _ _ _ (mismatch_hor s)
abbrev verShear (r : Tors) := shearOne _ _ _ (mismatch_ver r)

def eProd (H V : Tors → Packet W.End) (t : I → Tors) :=
  (H (t 1)).b (t 0) * (V 0).b (t 1)

def nProd (t : I → Tors) : Val surf.sp :=
  addZ (.proj 0) (t 0) * addZ (.proj 1) (t 1)

def dProd : Val surf.sp :=
  zetaVal (.proj 0) * zetaVal (.proj 1)

omit [Action C Kalg] in
private lemma choose_frame {F : LexMod (powChart I) C}
    (g : F.base ≅ₒ W) (hz : HasZ F) (ha : HasAddZ F) (t : I → Tors)
    {e : W.End} (he : IsUnit e) :
    ∃ f : F.sec (taut t) ≅ₒ W, Reads F g f (nProd t) dProd e := by
  apply Reads.choose_frame (K := -(θ (.proj 0) + θ (.proj 1))) _ _ _ (bijective_of_unit he)
  · convert (ha 0 (t 0)).mul (ha 1 (t 1)) using 1
    rw [taut_eq_sum, Fin.sum_univ_two, P, P, θ_const, θ_const]
    abel
    rfl
  · rw [zero_sub, neg_neg]
    exact (hz 0).mul (hz 1)

variable [Tors.PtAPI] [Curve.CoordAPI] [Curve.NegAPI]

structure PairOk (H V : Tors → Packet W.End) : Prop where
  chordH (s) : Chord p (H s)
  chordV (r) : Chord p (V r)
  avoidsH (s) : Avoids p (H s)
  avoidsV (r) : Avoids p (V r)
  crossHV : Cross H V
  crossVH : Cross V H

def ArrowAll (H : Tors → Packet W.End) (e : W.End) : Prop :=
  ∀ s, Arrow (H s) (H s) (fun _ => e)

structure RealizesBoth (G : Gauge W I) (H V : Tors → Packet W.End) : Prop where
  good : G.Good scalars
  z : HasZ G.F
  hor (s) : Realizes G (horShear s) (H s)
  ver (r) : Realizes G (verShear r) (V r)
  acts (e : W.End) : ArrowAll H e → ArrowAll V e → G.Acts e

variable {H V : Tors → Packet W.End} (h : PairOk H V)
include h

private lemma eProd_unit (t) : IsUnit (eProd H V t) :=
  ((h.avoidsH _).b_unit _).mul ((h.avoidsV _).b_unit _)

section
variable {G : Gauge W I} {g : G.F.base ≅ₒ W}
variable (base : BasePoint ![H 0, V 0] G.F g)
variable (read : ∀ t, Reads G.F g (G.gauge t) (nProd t) dProd (eProd H V t))
include base read

private lemma acts_aux (e : W.End) (hH : ArrowAll H e) (hV : ArrowAll V e) : G.Acts e := by
  have c : ∀ i, Commute e (![H 0, V 0] i).X ∧ Commute e (![H 0, V 0] i).Y := by
    intro i
    fin_cases i
    · exact ⟨(hH 0).X, (hH 0).Y⟩
    · exact ⟨(hV 0).X, (hV 0).Y⟩
  obtain ⟨f, hf⟩ := base.lifts e c
  refine ⟨f, fun t => Obj.Iso.conj_eq_iff.mp ?_⟩
  have et : Commute e (eProd H V t) := Commute.mul_right ((hH _).b _) ((hV _).b _)
  apply (eProd_unit h t).mul_right_cancel
  have e1 := (read t).naturality f
  exact e1.trans ((congrArg (eProd H V t * ·) hf).trans et.symm.eq)

variable [Curve.ThetaAPI] [Basic] [Curve.CubeAPI] [Curve.DivisorAPI] [Curve.MonomialAPI]

private lemma hor_aux (s) : Realizes G (horShear s) (H s) := by
  refine realizes_of_reads (base.z 0) ⟨base.exact, base.linear⟩ (horShear s) _
    (h.chordH s) (h.avoidsH s) g _ ((h.avoidsV 0).b_unit s)
    ?_ ?_ (addZ (.proj 1) s) dProd ?_
  · rw [← (base.axes 0).1]; exact h.crossHV.X.b s
  · rw [← (base.axes 0).2]; exact h.crossHV.Y.b s
  · intro r
    have eq : walk ![0, s] ![1, 0] r = ![r, s] := by
      funext i; fin_cases i <;> simp [walk]
    rw [eq, horShear, Shear.b_shearOne]
    exact read _

private lemma ver_aux (r) : Realizes G (verShear r) (V r) := by
  refine realizes_of_reads (base.z 1) ⟨base.exact, base.linear⟩ (verShear r) _
    (h.chordV r) (h.avoidsV r) g _ ((h.avoidsH 0).b_unit r)
    ?_ ?_ (addZ (.proj 0) r) dProd ?_
  · rw [← (base.axes 1).1]; exact h.crossVH.X.b r
  · rw [← (base.axes 1).2]; exact h.crossVH.Y.b r
  · intro s
    have eq : walk ![r, 0] ![0, 1] s = ![r, s] := by
      funext i; fin_cases i <;> simp [walk]
    rw [eq, verShear, Shear.b_shearOne, mul_comm, ← (h.crossHV.b r).b s]
    exact read _

end

variable [Curve.ThetaAPI] [Basic] [Curve.CubeAPI] [Curve.DivisorAPI] [Curve.MonomialAPI]

lemma exists_realizesBoth {F : LexMod (powChart I) C} {g : F.base ≅ₒ W}
    (base : BasePoint ![H 0, V 0] F g) (ha : HasAddZ F) :
    ∃ G, RealizesBoth G H V := by
  choose gauge read using fun t => choose_frame g base.z ha t (eProd_unit h t)
  refine ⟨⟨F, gauge⟩, ⟨base.exact, base.linear⟩, base.z, ?_, ?_, ?_⟩
  · exact hor_aux h base read
  · exact ver_aux h base read
  · exact acts_aux h base read

end OAI.NumberTheory.BSD.C11.Axis
