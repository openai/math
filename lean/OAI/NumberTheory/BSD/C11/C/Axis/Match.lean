module

public import OAI.NumberTheory.BSD.C11.C.Axis.Walk
public import OAI.NumberTheory.BSD.C11.C.Gauge.API
public import OAI.NumberTheory.BSD.C12.Action.HomRank
public import OAI.NumberTheory.BSD.AG.Rel.Relative
public import OAI.NumberTheory.BSD.C11.C.Axis.AffEval
import OAI.NumberTheory.BSD.C06.Lex.Pre
import OAI.NumberTheory.BSD.AG.Rel.Bilinear
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.Finiteness.Small

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open AG ShaFiniteness Stage Function

namespace LexMod

variable {C : Stage} [C.Strict] {S : LexChart} {F : LexMod S C}
  {L M : Line S.X} {d : Val S.X}

/-- Denominator criterion: test on one line. -/
lemma HomRank.regularUnit_of_act (hr : F.HomRank) (hs : L.Section d)
    (hi : Injective (F.hom (hs.act M.vb))) :
    F.RegularUnit L d := by
  let tau : (LexChart.Pre.id S).Hom (.twist S L) :=
    ⟨fun U => hs.act U.vb, fun _ _ f => (hs.act_naturality f).symm⟩
  let t : F.Hom (F.twist L) := F.preMap tau
  have vo (V : VB S.X) : (F.on V).vol = V.rank * F.base.vol := hr.vol (.ofVB V)
  have eq (V : VB S.X) : (F.hom (hs.act V)).rk = V.rank * t.base.rk := hr t (.ofVB V)
  have r : t.base.rk = F.base.vol := by
    have e := eq M.vb
    rw [Obj.Hom.rk_of_injective hi, vo, M.rank_vb, Nat.cast_one, one_mul, one_mul] at e
    exact e.symm
  refine ⟨hs, fun V => ⟨Obj.Hom.rk_eq_src.mp ?_, Obj.Hom.rk_eq_tgt.mp ?_⟩⟩
  · rw [eq, vo, r]
  · rw [eq, vo, r, VB.rank_twist]

lemma HomRank.regularUnit_of_line (hr : F.HomRank) (hs : (M - L).Section d)
    (hi : Injective (F.hom (Line.hom hs))) :
    F.RegularUnit (M - L) d := by
  rw [RegularUnit.line_hom_eq, hom_comp] at hi
  exact hr.regularUnit_of_act hs (Injective.of_comp hi)

end LexMod

namespace C11.Axis

open AuxGeom Action
open scoped AuxFast

variable {ι : Type} [Fintype ι] {C : Stage} {W : C.Obj}
variable {t : ι → Tors} {w : ι → ℤ} {q : Map (pow ι) M}
variable {G : Gauge W ι} {n B : ℕ}

/-- The codes on the given walk. -/
abbrev onWalk (G : Gauge W ι) (t : ι → Tors) (w : ι → ℤ) : Codes W :=
  fun n => G.pool t w (n • θ .id)

lemma deg_theta (n : ℕ) : Deg' (n • θ .id) n := by
  simpa using DegWith.standard (U := ⊤) n

lemma fib_line {X : Shape} {A B : Line X.sp} {s} (hs : (B - A).Section s)
    (y : X.K) (x) :
    fib (Line.hom hs) y x () = atK y s * x () := by
  rw [fib, VB.Hom.fiber_scalar, Line.hom_scalar]
  rfl

lemma Family.code {a} (ha : Family t w q n a) (y : (pow ι).K) (x) :
    (fun r => fib (Line.hom (ha.sec r)) y x ()) ∈ Γ (AuxGeom.fiber (testLine t w (n • θ .id)) y) := by
  rw [show (fun r => fib (Line.hom (ha.sec r)) y x ()) =
    x () • fun r => atK y (a r) from funext fun r => (fib_line ..).trans (mul_comm ..)]
  exact Submodule.smul_mem _ _ (ha.fiber y)

variable [GaugeAPI]

lemma ReadsAll.mem {a d b} (h : ReadsAll G t w a d b)
    (hn : 0 < n) (ha : Family t w q n a)
    (hd : G.F.RegularUnit (taut t - pre t q n) d) (x : W) :
    (fun r => b r x) ∈ onWalk G t w n := by
  obtain ⟨v, rfl⟩ := (G.gauge t).surjective x
  obtain ⟨u, rfl⟩ := hd.line_bijective.surjective v
  rw [funext fun r => (h r).eqn (ha.sec r) hd u]
  exact G.pool_of_sections (deg_theta _) (by exact_mod_cast hn) _ ha.code u

lemma eq_onWalk [C.Strict] {D : AddSubgroup (Tors → W)}
    (ex : G.F.Exact) (hn : 0 < n) (md : MDS D n) (le : D ≤ onWalk G t w n) :
    D = onWalk G t w n := by
  obtain ⟨I, card⟩ := Infinite.exists_subset_card_eq Tors n
  let f := G.ev t w (n • θ .id) I
  have sur : Surjective f := by
    intro x
    obtain ⟨z, hz, e⟩ := md.interpolate card.le x
    obtain ⟨u, hu⟩ := Gauge.mem_pool.mp (le hz)
    exact ⟨u, funext fun i => (hu _).trans (e i)⟩
  have inj : Injective f := by
    refine Obj.Hom.rk_eq_src.mp ?_
    rw [Obj.Hom.rk_of_surjective sur, Gauge.vol_testVB ex (deg_theta n) (by exact_mod_cast hn)]
    simp [copies, Obj.vol_pi, card, mul_comm]
  refine le_antisymm le ?_
  intro z hz
  obtain ⟨u, hu⟩ := Gauge.mem_pool.mp hz
  obtain ⟨a, ha, e⟩ := md.interpolate card.le (f u)
  obtain ⟨v, hv⟩ := Gauge.mem_pool.mp (le ha)
  obtain rfl : v = u := inj (funext fun i => (hv _).trans (e i))
  rwa [show z = a from funext fun r => (hu r).symm.trans (hv r)]

variable [Action C Kalg]
variable (hg : G.Good scalars)
include hg

lemma onWalk_mul (hn : 0 < n) {d : ℕ} {s} (hs : s ∈ Γ (d • θ .id))
    {f} (hf : f ∈ onWalk G t w n) : s • f ∈ onWalk G t w (n + d) :=
  Gauge.pool_mul hg.linear (deg_theta n) (by omega) (deg_theta (n+d)) (by omega)
    (s := s) (by rwa [add_smul, add_sub_cancel_left]) hf

lemma axisCodes_onWalk (pos : 0 < B) (md : ∀ n, B ≤ n → MDS (onWalk G t w n) n) :
    AxisCodes scalars B (onWalk G t w) where
  admissible _ I := ⟨G.code _ _ _ I, fun _ => Gauge.mem_code_pool⟩
  mds hn := md _ hn
  mul hn _ _ hs _ hf := onWalk_mul hg (pos.trans_le hn) hs hf

variable [Tors.PtAPI] [Curve.CoordAPI] [Curve.NegAPI] [Curve.ThetaAPI]
variable {s : Shear t w q} {v : Packet W.End}

lemma onWalk_le_prolong (hn : 0 < n) :
    onWalk G t w n ≤ prolong p B (onWalk G t w) n :=
  fun _ hf => mem_prolong (fun n f => 0 < n ∧ f ∈ onWalk G t w n)
    (fun _ _ h => ⟨by omega, onWalk_mul hg h.1 pz_mem h.2⟩)
    (fun _ _ h => ⟨by omega, onWalk_mul hg h.1 px_mem h.2⟩)
    (fun _ _ _ h => h.2) n _ ⟨hn, hf⟩

namespace Realizes

variable (hz : G.F.RegularUnit (θ q) (zetaVal q))
include hz

omit hg in
lemma mem_b (h : Realizes G s v) (x : W) :
    (fun r => v.b r x) ∈ onWalk G t w 1 :=
  h.read_b.mem (by decide) s.family_b (unit_pre_one hz) x

omit hg [Curve.ThetaAPI] in
lemma mem_c (h : Realizes G s v) (x : W) :
    (fun r => v.c r x) ∈ onWalk G t w 2 := by
  obtain ⟨_, ha, hc⟩ := h.read_c
  exact hc.mem (by decide) ha (unit_pre hz 2) x

lemma eq_pkt (h : Realizes G s v) (hw : Good p B (onWalk G t w)) :
    v = hw.pkt :=
  hw.eq_pkt h.chord
    (fun x => onWalk_le_prolong hg (by decide) (h.mem_b hz x))
    (fun x => onWalk_le_prolong hg (by decide) (h.mem_c hz x))

/-- If packet matches, the high codes match. -/
lemma matches_codes [C.Strict] {D : Codes W} {hw : Good p B D}
    (h : Realizes G s hw.pkt) (pos : 0 < B) (hn : B ≤ n) :
    onWalk G t w n = D n :=
  (eq_onWalk hg.exact (pos.trans_le hn) (hw.mds hn) (hw.span
    (fun _ hn _ hf => onWalk_mul hg hn pz_mem hf)
    (fun _ hn _ hf => onWalk_mul hg hn px_mem hf)
    (h.mem_b hz) (h.mem_c hz) hn)).symm

end Realizes

end C11.Axis

namespace C11.Axis
open AuxGeom
open scoped AuxFast

/-! ## Unit for recovery -/

variable {ι : Type} [Fintype ι] {C : Stage} {W : C.Obj}
variable {t : ι → Tors} {w : ι → ℤ} {q : Map (pow ι) M}
variable (s : Shear t w q)

variable [GaugeAPI] [FibAPI]
variable [Tors.PtAPI] [Curve.CoordAPI] [Curve.ThetaAPI]

private lemma b_lift :
    ∃ (f : (pre t q 1).vb ⟶ᵥ testVB t w ((1 : ℕ) • θ .id)),
      (∀ r, (readVB t w _ r).comp f = Line.hom (s.family_b.sec r)) ∧
      ∃ g, VB.Hom.comp g f = (pre t q 1).vb.id := by
  have pos : (0 : ℤ) < (1 : ℕ) := by decide
  obtain ⟨f, eq⟩ := GaugeAPI.lift_readVB (deg_theta 1) pos _ s.family_b.code
  refine ⟨f, eq, ?_⟩
  have inj (y) : Injective (fib f y) := by
    obtain ⟨r, hr⟩ : ∃ r, atK y (s.b r) ≠ 0 := by
      by_contra! h
      obtain ⟨r, ne⟩ := exists_ne (0 : Tors)
      simp_rw [s.atK_b] at h
      exact ne (Tors.pt_injective (add_right_cancel ((h r).trans (h 0).symm)))
    intro x x' h
    funext i
    cases i
    apply mul_left_cancel₀ hr
    rw [← fib_line (s.family_b.sec r), ← fib_line (s.family_b.sec r),
      ← eq, fib_comp_apply, fib_comp_apply, h]
  have surj : f.Surj := by
    apply FibAPI.surj
    intro y
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp (inj y)
    rw [← rank_eq_finrank, ← rank_eq_finrank, Line.rank_vb]
    exact_mod_cast (GaugeAPI.rank_testVB (deg_theta 1) pos t w).symm
  apply FibAPI.desc surj
  intro y
  rw [LinearMap.ker_eq_bot.mpr (inj y)]
  exact bot_le

open Action

variable [Action C Kalg] [Curve.NegAPI] {B : ℕ} {G : Gauge W ι}

omit [FibAPI] in
private lemma read_inj (hg : G.Good scalars) (hw : Good p B (onWalk G t w)) (r : Tors) :
    Injective (G.F.hom (readVB t w ((1 : ℕ) • θ .id) r)) := by
  classical
  intro x y h
  have mem (u) : (fun r => G.read t w ((1 : ℕ) • θ .id) r u) ∈
      prolong p B (onWalk G t w) 1 :=
    onWalk_le_prolong hg (by decide) (Gauge.mem_pool.mpr ⟨_, fun _ => rfl⟩)
  have eq := (hw.toLaw.prolonged.mds (Nat.zero_le 1)).unique
    (I := {r}) (by simp) (mem x) (mem y) (by
      intro i
      rw [Finset.mem_singleton.mp i.property]
      exact congrArg (G.gauge _) h)
  obtain ⟨I, card⟩ := Infinite.exists_subset_card_eq Tors 2
  exact GaugeAPI.ev_injective (A := I) G (deg_theta 1) (by decide) (by omega) t w
    (funext fun i => congrFun eq i)

include s in
lemma walk_unit [C.Strict] (hg : G.Good scalars) (hr : G.F.HomRank)
    (hw : Good p B (onWalk G t w)) : G.F.RegularUnit (θ q) (zetaVal q) := by
  have hi : Injective (G.F.hom (Line.hom (s.family_b.sec 0))) := by
    obtain ⟨f, eq, g, h⟩ := b_lift s
    have left : LeftInverse (G.F.hom g) (G.F.hom f) := fun x => by
      rw [← Obj.Hom.comp_apply, ← LexMod.hom_comp, h, LexMod.hom_id]; rfl
    rw [← eq, LexMod.hom_comp]
    exact (read_inj hg hw 0).comp left.injective
  have hu := hr.regularUnit_of_line _ hi
  rwa [walk_zero, pre, sub_sub_cancel, one_smul, s.b_zero] at hu

end C11.Axis

namespace C11.Axis
open AuxGeom Action Filter
open scoped AuxFast

/-! ## Recovery -/

variable {ι : Type} [Fintype ι] {C : Stage} {W : C.Obj}
variable {t : ι → Tors} {w : ι → ℤ}

lemma mismatch_pic [Curve.CubeAPI] : Pic.cl (mismatch t w (Map.row w)) = 0 := by
  rw [mismatch, taut, pair_pull, Map.const_comp, Map.id_comp,
    track, Map.col_eq,
    Map.add_comp, Map.const_comp, map_sub, map_sub, cl_pair_add_left, cl_pair_ray_left,
    add_sub_cancel_left, sub_self]

variable [Action C Kalg]
variable [_root_.OAI.NumberTheory.BSD.C11.AuxGeom.Basic]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CoordAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.ThetaAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI] [_root_.OAI.NumberTheory.BSD.C11.Tors.PtAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.NegAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.DivisorAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.MonomialAPI] [_root_.OAI.NumberTheory.BSD.C11.GaugeAPI]
  [_root_.OAI.NumberTheory.BSD.C11.AuxGeom.FibAPI]

lemma recover_walk [C.Strict] {G : Gauge W ι} {S : Subring W.End}
    (hg : G.Good scalars) (hr : G.F.HomRank)
    (scalar : ∀ a : Kalg, scalars.map W a ∈ S)
    (high : ∀ᶠ n : ℕ in atTop, MDS (onWalk G t w n) n ∧ CoeffsIn (onWalk G t w n) n S) :
    Recovered G t w S := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (high.and (eventually_gt_atTop 0))
  have hw : Good p B (onWalk G t w) := (axisCodes_onWalk hg (hB B le_rfl).2
    (fun n hn => (hB n hn).1.1)).good
  let q := Map.row w
  obtain ⟨s⟩ := exists_shear t w q mismatch_pic
  have hz := walk_unit s hg hr hw
  obtain ⟨v, hv⟩ := exists_realizes hz hg s
  obtain rfl := hv.eq_pkt hg hz hw
  obtain ⟨hx, hy, hb⟩ := hw.recover scalar (fun n hn => (hB n hn).1.2)
  refine ⟨hz, ?_, ?_⟩
  · intro prim m d hd
    rw [hv.X] at hx
    rw [hv.Y] at hy
    exact eval_mem _ hz hg.linear S scalar (SplitAdd.row prim) hx hy hd
  · intro r
    rw [show taut t - θ (Map.row w) = pre t q 1 by rw [pre, one_smul]]
    let hu := unit_pre_one (t := t) hz
    let e : W ≅ₒ W := ⟨_, bijective_of_unit (hw.avoids.b_unit r)⟩
    let f := Line.hom hu.isSection
    let g := Line.hom (s.family_b.sec r)
    have eq : e.hom ∘ₒ (G.gauge t).hom ∘ₒ G.F.hom f =
        (G.gauge (walk t w r)).hom ∘ₒ G.F.hom g :=
      Obj.Hom.ext ((hv.read_b r).eqn _ hu)
    refine ⟨f, g, e, hu.line_bijective, ?_, (hb r).1, ?_, eq⟩
    · suffices Bijective ((G.gauge (walk t w r)).hom ∘ₒ G.F.hom g) from
        ((G.gauge _).bijective.of_comp_iff' _).mp this
      rw [← eq]
      exact e.bijective.comp ((G.gauge t).bijective.comp hu.line_bijective)
    · obtain ⟨a, ha, eqa⟩ := (hb r).2
      have : e.symm.hom = a := Obj.Hom.ext fun x =>
        e.injective ((e.apply_symm_apply x).trans (DFunLike.congr_fun eqa x).symm)
      rwa [this]

end C11.Axis

namespace C11.Axis

/-! ## Reconstruction -/

open AuxGeom Action
open scoped AuxFast

local notation "I" => Fin 2

variable {C : Stage} {W : C.Obj}

/-- Coordinates defining a point over a commutative algebra. -/
structure PointData (X Y : I → W.End) : Prop where
  cubic (i) : Y i ^ 2 = X i ^ 3 - X i
  xx (i j) : Commute (X i) (X j)
  xy (i j) : Commute (X i) (Y j)
  yy (i j) : Commute (Y i) (Y j)

def PacketData (P : I → Packet W.End) : Prop :=
  PointData (fun i => (P i).X) (fun i => (P i).Y)

variable [Action C Kalg]
variable [Tors.PtAPI] [Curve.CoordAPI] [Curve.NegAPI]
variable {H V : Tors → Packet W.End}

lemma PairOk.avoids (h : PairOk H V) (i : I) : Avoids p (![H 0, V 0] i) := by
  fin_cases i
  · exact h.avoidsH 0
  · exact h.avoidsV 0

lemma PairOk.data_ok (h : PairOk H V) : PacketData ![H 0, V 0] where
  cubic i := (h.avoids i).cubic
  xx := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact h.crossHV.X.X
    · exact h.crossVH.X.X
    · exact Commute.refl _
  xy := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (h.avoids 0).comm
    · exact h.crossHV.X.Y
    · exact h.crossVH.X.Y
    · exact (h.avoids 1).comm
  yy := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact h.crossHV.Y.Y
    · exact h.crossVH.Y.Y
    · exact Commute.refl _

variable [C.Strict] [Curve.ThetaAPI] [Basic] [Curve.CubeAPI] [Curve.DivisorAPI] [Curve.MonomialAPI]

lemma BasePoint.hasAddZ {P : I → Packet W.End} (ha : ∀ i, Avoids p (P i))
    {F : LexMod (powChart I) C} {g : F.base ≅ₒ W}
    (h : BasePoint P F g) (hr : F.HomRank) :
    HasAddZ F := by
  intro i r
  by_cases ne : r = 0
  · rw [ne, addZ_zero, map_zero, Map.const_zero, zero_add]
    exact h.z i
  let q : Map surf M := .proj i
  let d := dx (.const r.pt) q
  have hd : (2 • θ q).Section d := by simpa using section_dx (.const r.pt) q
  have ev : IsUnit (eval F g q 2 d) := by
    dsimp only [d, q]
    rw [eval_dx _ (h.z i) h.linear, p.z_eq_one ne, one_pow, map_one, one_mul, ← (h.axes i).1]
    exact (ha i).unit ne
  have ru : F.RegularUnit (2 • θ q) d := by
    unfold eval at ev
    rw [isUnit_map_iff] at ev
    apply hr.regularUnit_of_act (M := 0) hd
    rw [← ((h.z i).pow 2).comp_ratio hd]
    exact (((h.z i).pow 2).bijective _).injective.comp (bijective_of_unit ev).injective
  obtain ⟨a, sec, eq⟩ := dx_factor (.const r.pt) q
  refine LexMod.RegularUnit.of_mul ?_ (addZ_sec q r) sec
  rw [addZ, ← eq, add_sub_cancel, θ_const, smul_zero, zero_add]
  exact ru

variable [GaugeAPI]

/-- Assemble the square, given a supply of base points. -/
lemma reconstruct_square
    (rank : ∀ F : LexMod (powChart I) C, F.Exact → F.HomRank)
    (point : ∀ P : I → Packet W.End, PacketData P → ∃ F g, BasePoint P F g)
    {B : ℕ} {c d : Tors → Codes W}
    (sq : Square scalars B c d) :
    ∃ G : Gauge W I, G.Good scalars ∧ Fits G B c d := by
  have hc := fun s => (sq.hor s).good
  have hd := fun r => (sq.ver r).good
  have fill : Fills B c d := sq.grid
  have ok : PairOk (fun s => (hc s).pkt) (fun r => (hd r).pkt) := {
    chordH s := (hc s).chord
    chordV r := (hd r).chord
    avoidsH s := (hc s).avoids
    avoidsV r := (hd r).avoids
    crossHV := fill.cross hc hd
    crossVH := fill.symm.cross hd hc }
  obtain ⟨F, g, base⟩ := point _ ok.data_ok
  obtain ⟨G, h⟩ := exists_realizesBoth ok base (base.hasAddZ ok.avoids (rank F base.exact))
  refine ⟨G, h.good, ?_, ?_, ?_⟩
  · exact fun s _ hn => (h.hor s).matches_codes h.good (h.z 0) sq.pos hn
  · exact fun r _ hn => (h.ver r).matches_codes h.good (h.z 1) sq.pos hn
  · exact fun e ec ed => h.acts e (fun s => (hc s).naturality _ _ (ec s))
      (fun r => (hd r).naturality _ _ (ed r))

end C11.Axis

end OAI.NumberTheory.BSD

end
end

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Axis
open AG ShaFiniteness Stage Function

/-! ## Small copy -/

section

open scoped IsMulCommutative
variable {K : Type} [CommRing K] {B : Type 1} [Ring B] [Algebra K B]

lemma small_copy {s : Set B} (hf : s.Finite) (comm : ∀ a ∈ s, ∀ b ∈ s, Commute a b) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (φ : A →ₐ[K] B),
      Injective φ ∧ φ.range = Algebra.adjoin K s := by
  let S := Algebra.adjoin K s
  have : Algebra.FiniteType K S := S.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨s, hf, rfl⟩)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (fun _ ha _ hb _ => comm _ ha _ hb)
  have : Small.{0} S := Algebra.FiniteType.small (R := K)
  let e := Shrink.algEquiv.{0} K S
  refine ⟨_, _, _, S.val.comp e.toAlgHom, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).property, fun hx =>
    ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

end

open AuxGeom Action
open scoped AuxFast

local notation "I" => Fin 2
variable {C : Stage} {W : C.Obj} [Action C Kalg]
variable {A : Type} [CommRing A] [Algebra Kalg A]

structure Coord (P : I → Packet W.End) (φ : A →ₐ[Kalg] W.End) (x y : I → A) : Prop where
  cubic (i) : y i ^ 2 = x i ^ 3 - x i
  X (i) : (P i).X = φ (x i)
  Y (i) : (P i).Y = φ (y i)
  comm {e : W.End} : (∀ i, Commute e (P i).X ∧ Commute e (P i).Y) → ∀ a, Commute e (φ a)

variable {P : I → Packet W.End}

lemma exists_coord (h : PacketData P) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra Kalg A) (φ : A →ₐ[Kalg] W.End),
      ∃ x y, Coord P φ x y := by
  let s := Set.range (fun i => (P i).X) ∪ Set.range (fun i => (P i).Y)
  have sf : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  have sc : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact h.xx i j
    · exact h.xy i j
    · exact (h.xy j i).symm
    · exact h.yy i j
  obtain ⟨A, _, _, φ, inj, rng⟩ := small_copy (K := Kalg) sf sc
  have rx (i) : ∃ a, φ a = (P i).X := show (P i).X ∈ φ.range from
    rng.symm ▸ Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have ry (i) : ∃ a, φ a = (P i).Y := show (P i).Y ∈ φ.range from
    rng.symm ▸ Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  choose x hx using rx
  choose y hy using ry
  refine ⟨_, _, _, φ, x, y, ?_, fun i => (hx i).symm, fun i => (hy i).symm, ?_⟩
  · intro i
    apply inj
    rw [map_pow, map_sub, map_pow, hx, hy]
    exact h.cubic i
  · intro e he a
    have ha : φ a ∈ Algebra.adjoin Kalg s := by rw [← rng]; exact ⟨a,rfl⟩
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (he i).1
    · exact (he i).2

structure PlotPoint (x y : I → A) (f : Hom (Spec A) surf.sp) : Prop where
  base (a : Kalg) : f.reg (algebraMap Kalg (O surf.sp) a) = Spec.scalar A (algebraMap Kalg A a)
  z (i : I) : f.val (zetaVal (.proj i)) = 1
  x_eq (i : I) : f.val (xVal (.proj i)) = (Spec.scalar A (x i)).val
  y_eq (i : I) : f.val (yVal (.proj i)) = (Spec.scalar A (y i)).val

variable {x y : I → A}

lemma exists_plot [Curve.CoordAPI] (cubic : ∀ i, y i ^ 2 = x i ^ 3 - x i) :
    ∃ f, PlotPoint x y f := by
  have coord (i : I) (R : LR) (j : A →+* R) :
      Curve.IsCoord auxCurve 1 (j (x i)) (j (y i)) := by
    have : Smooth auxCurve R := Smooth.map auxCurve (j.comp (algebraMap Kalg A))
    apply Curve.IsCoord.affine
    rw [← map_pow, cubic, map_sub, map_pow, auxCurve_a, auxCurve_b]
    simp [sub_eq_add_neg]
  let g (i : I) : AG.Family (Curve auxCurve) A :=
    fun _ j => Curve.mk auxCurve 1 (j (x i)) (j (y i))
  have hg (i : I) : (Curve auxCurve).plot (g i) :=
    Curve.plot_of_hasRep 1 (x i) (y i) (fun R j => by
      rw [map_one]
      exact Curve.hasRep_mk (coord i R j).raw)
  let f : Hom (Spec A) surf.sp :=
    (Spec.map (algebraMap Kalg A)).pair (.pi fun i => ofPlot (hg i))
  refine ⟨f, fun _ => rfl, ?_, ?_, ?_⟩
  · exact fun i => Val.ext _ _ (fun {_} j => (Curve.coords_mk (coord i _ j)).1)
  · exact fun i => Val.ext _ _ (fun {_} j => (Curve.coords_mk (coord i _ j)).2.1)
  · exact fun i => Val.ext _ _ (fun {_} j => (Curve.coords_mk (coord i _ j)).2.2)

/-! ## Evaluate via chart -/

variable (φ : A →ₐ[Kalg] W.End) (sp : AffEval.Split (Spec A))
variable {f : Hom (Spec A) surf.sp}

def rep : O (Spec A) →+* W.End :=
  φ.toRingHom.comp (Spec.equiv A).symm.toRingHom

lemma rep_scalar (a : A) : rep φ (Spec.scalar A a) = φ a :=
  congrArg φ ((Spec.equiv A).symm_apply_apply a)

@[implicit_reducible] def via (f : Hom (Spec A) surf.sp) : LexMod (powChart I) C :=
  (sp.eval (rep φ)).pull _ f

set_option backward.isDefEq.respectTransparency false in
lemma linear (h : PlotPoint x y f) :
    (via φ sp f).IsLinear (scalars (K := Kalg)) := by
  let : AG.Over Kalg (Spec A) := ⟨(Spec.scalar A).comp (algebraMap Kalg A)⟩
  exact (sp.linear (rep φ) (scalars (K := Kalg)) (fun a => (rep_scalar φ _).trans (φ.commutes a))).pre
    (LexChart.Pre.isLinear_pull (S := powChart I) (T := .empty (Spec A)) (m := f) h.base)

def frame (f : Hom (Spec A) surf.sp) : (via φ sp f).base ≅ₒ W :=
  sp.gauge (rep φ)

lemma lifts (hc : Coord P φ x y) : Lifts P (via φ sp f) (frame φ sp f) := by
  intro e he
  obtain ⟨t, ht⟩ := sp.lifts (rep φ) e (fun _ => hc.comm he _)
  exact ⟨t.pre _, ht⟩

lemma ru {L : Line surf.sp} {d} (hd : L.Section d) (eq : f.val d = 1) :
    (via φ sp f).RegularUnit L d where
  isSection := hd
  bijective V := by
    have h : (sp.eval (rep φ)).RegularUnit (L.pull f) (f.val d) :=
      .of_isUnit (hd.pull f) (by rw [eq]; exact isUnit_one)
    exact h.bijective (V.pull f)

lemma eval_via {L : Line surf.sp} {d s} (hd : L.Section d) (hs : L.Section s)
    (eq : f.val d = 1) {a : A} (num : f.val s = (Spec.scalar A a).val) :
    (frame φ sp f).conj ((via φ sp f).ratio s d (0 : Line surf.sp).vb) = φ a := by
  let U := (0 : Line (Spec A)).vb
  have comp : ((hd.pull f).act U).comp (Spec.scalar A a • U.id) = (hs.pull f).act U := by
    rw [VB.Hom.comp_osmul, VB.Hom.comp_id, ← Line.Section.osmul_act]
    have h : Spec.scalar A a • f.val d = f.val s := by rw [eq, num]; exact mul_one _
    simp only [h]
  let F := sp.eval (rep φ)
  have he : F.hom (Spec.scalar A a • U.id) = (via φ sp f).ratio s d (0 : Line surf.sp).vb := by
    apply ((ru φ sp hd eq).eq_ratio hs (0 : Line surf.sp).vb _).mpr
    change (F.hom ((hd.pull f).act U)).comp _ = F.hom ((hs.pull f).act U)
    rw [← LexMod.hom_comp, comp]
  rw [← he]
  exact (sp.gauge_scalar (rep φ) _).trans (rep_scalar φ a)

public lemma base_point [Curve.CoordAPI] [Curve.ThetaAPI]
    (split : ∀ A : Type, [CommRing A] → AffEval.Split (Spec A))
    (hp : PacketData P) : ∃ F g, BasePoint P F g := by
  obtain ⟨A, _, _, φ, x, y, hc⟩ := exists_coord hp
  obtain ⟨f, h⟩ := exists_plot hc.cubic
  have sp := split A
  refine ⟨via φ sp f, frame φ sp f, (sp.exact _).pre _, linear φ sp h,
    fun i => ru φ sp (section_zetaVal _) (h.z i), fun i => ⟨?_, ?_⟩, lifts φ sp hc⟩
  · exact (hc.X i).trans (eval_via φ sp ((section_zetaVal _).pow 2) (section_xVal _)
      (by rw [map_pow, h.z, one_pow]) (h.x_eq i)).symm
  · exact (hc.Y i).trans (eval_via φ sp ((section_zetaVal _).pow 3) (section_yVal _)
      (by rw [map_pow, h.z, one_pow]) (h.y_eq i)).symm

end OAI.NumberTheory.BSD.C11.Axis
