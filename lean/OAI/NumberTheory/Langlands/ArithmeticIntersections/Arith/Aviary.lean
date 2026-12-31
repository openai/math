module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI
public import OAI.NumberTheory.Langlands.Law.OneBench
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ThawAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
import Mathlib.Data.Nat.Factorial.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.BiATBasic

/-!
# Recut passage

A point in the closure of high-source, unit-slot call ports can be caught as
a specification-port in a zoom-limit tiled torsion. Thus one can reflect Ink
through thaw and zoom return. "High" here means nonnegative slopes;
"unit-slot" means the line used has width one.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law

variable {R : Arith} [Compatible R]

theorem callReading_pre_tors
    {D : Ac} [Abel D] [Measured D] (F : AF D R.C) (h : F.Exact)
    (ht : ∀ X, IsTorsion (F X)) (hd : ∀ X, R.deg (F X) = len D X) :
    R.callReading.pre F = reading D := by
  have v X : R.call 0 (F X) = len D X := (R.call_torsion ..).trans (hd X)
  refine Reading.ext v ?_
  intro X Y f
  obtain ⟨e,m⟩ := h.leftExact f.exact_ker f.ker.incl_monic
  refine (callReading_ker m e).trans ?_
  rw [v,v,(len D).add f.short_factor,add_sub_cancel_left]
  rfl

theorem callReading_tors : R.callReading.pre R.forgetTors = reading R.Tors :=
  callReading_pre_tors _ R.torsSub.incl_exact (fun X => X.2) R.deg_forgetTors

variable {ι : Type} [Fintype ι] {A : Ac} [Tensor A]

theorem focus_callPort (p : Fmt R.C (Option ι)) (j : TFun A R.N) :
    ((callPort p).restrict j.toAF).focus = R.callReading.rk (p.arr none) := by
  let S := R.nAction.restrict j
  change R.callReading.rk (Fmt.pair S.toBiAF p (.hub (aid (tUnit A)))) = _
  rw [Fmt.pair_hub]
  exact R.callReading.sq _ _ (S.unit_nat (p.arr none))

theorem focused_iso {p : Fmt R.C (Option ι)} (sx : IsTorsion p.src) (sy : IsTorsion p.tgt)
    (j : TFun A R.N) (hp : ((callPort p).restrict j.toAF).IsPoint) :
    (p.arr none).IsIso := by
  let q : Fmt R.Tors (Option ι) := ⟨⟨_,sx⟩,⟨_,sy⟩,p.arr⟩
  have hr := (focus_callPort p j).symm.trans hp.2.2
  let d := R.callReading.pre R.forgetTors
  have h : d.rk (q.arr none) = d.mass q.src ∧ d.rk (q.arr none) = d.mass q.tgt :=
    ⟨hr.trans hp.1.symm, hr.trans hp.2.1.symm⟩
  rw [show d = _ from callReading_tors] at h
  obtain ⟨f,e,e'⟩ := (len_faithful R.Tors).isIso_iff.mpr h
  exact ⟨f,e,e'⟩

namespace Recut

abbrev back (R : Arith) [NeutralTensor R] :=
  (Map.id R.based).disjIncl.seq R.unbase.c

theorem tors_back (X : (Map.id R.based).Disj) : IsTorsion (back R X) :=
  R.rk_eq_zero.mp
    (R.based.rk_eq_zero.mpr (inferInstanceAs (IsTorsion ((Map.id R.based).disjIncl X))))

theorem spec_port (s : (Map.id R.based).Spec) (p : Fmt (Map.id R.based).Disj ι) :
    callPort (p.map (back R)) =
      (p.portVal s.ratAct.toBiAF).restrict (R.baseNeutrals.seq R.based.nRat).toAF := by
  let F := back R
  let k := R.baseNeutrals.toAF.seq R.based.nIncl
  let i := k.seq R.based.obj
  let T := s.act.toBiAF
  let S := T.pre (AF.id _) (i.seq R.based.η)
  have e : BiAI (S.post F) ((tensorBi R.C).pre F R.nObj) :=
    ⟨fun X a => R.unbase.c.iso (s.tensor X (i a)),
      fun f g => s.tensor_nat f (i.map g)⟩
  have m : R.callReading.pre F = reading _ :=
    callReading_pre_tors F
      ((Map.id R.based).freshSub.incl_exact.seq R.unbase.exactC) tors_back (fun _ => rfl)
  refine (R.callReading.vals_map e.symm p).trans ?_
  rw [m]
  let j := AI.pre k R.based.genericIso
  exact PortVal.ext rfl rfl fun q =>
    (reading _).sq _ _ (Fmt.pair_iso T (.refl p) (.ofAI q j))

variable {v : PortVal A (Option ι)} {j : TFun A R.N}

def Caught (j : TFun A R.N) (v : PortVal A (Option ι)) : Prop :=
  ∃ (r : R.based.Radix) (p : Fmt (Map.id R.based).Disj (Option ι)),
    r.Tiled ((Map.id R.based).disjIncl p.tgt) ∧
    (callPort (p.map (back R))).restrict j.toAF = v

theorem catch_port
    {r : R.based.Radix} {T : (Map.id R.based).Disj}
    (ht : r.Tiled ((Map.id R.based).disjIncl T))
    {X : R.C} (hx : IsTorsion X) (f : Option ι → Mor X (back R T))
    (hv : (callPort ⟨_,_,f⟩).restrict j.toAF = v) (hp : v.IsPoint) :
    Caught j v := by
  let e : IsoA X (back R T) :=
    (focused_iso (p := ⟨_,_,f⟩) hx (tors_back _) j (hv.symm ▸ hp)).iso
  let q : Fmt (Map.id R.based).Disj (Option ι) :=
    ⟨T,T, fun l => (e.inv ≫ₐ f l : Mor (back R T) (back R T))⟩
  have i : Fmt.Iso ⟨_,_,f⟩ (q.map (back R)) :=
    ⟨e,.refl _, fun l => (Mor.seq_aid _).trans (e.hom_inv_seq _).symm⟩
  exact ⟨r,q,ht,by rw [← callPort_iso i,hv]⟩

variable [ExRegAPI]

theorem catch_quot
    {r : R.based.Radix} {T : (Map.id R.based).Disj}
    (ht : r.Tiled ((Map.id R.based).disjIncl T))
    {K W : R.N} {X Y : R.C}
    {x : Mor (R.nObj K) X} {y : Mor (R.nObj W) Y}
    {q : Mor Y (back R T)}
    (hx : x.Monic) (hl : R.rk X = len _ K)
    (hy : ShortExactA y q)
    (f : Option ι → Mor X Y)
    (hs : ∀ l, ∃ a, x ≫ₐ f l = a ≫ₐ y)
    (hv : (callPort ⟨_,_,f⟩).restrict j.toAF = v) (hp : v.IsPoint) :
    Caught j v := by
  have e : ShortExactA x x.range.proj := ⟨hx,x.exact_range,x.range.proj_epic⟩
  have hX : IsTorsion x.range.quot := by
    rw [R.rk_exact e,rk_nObj] at hl
    exact R.rk_eq_zero.mp (add_eq_left.mp hl)
  have h (l) : x.range ≤ (f l ≫ₐ q).ker := by
    obtain ⟨a,ha⟩ := hs l
    apply Mor.range_le_ker_iff.mpr
    rw [← Mor.seq_assoc,ha,Mor.seq_assoc,hy.exact.seq_eq_zero,Mor.seq_zero]
  let g l := x.range.desc _ (h l)
  have eq : callPort ⟨_,_,f⟩ = callPort ⟨_,_,g⟩ :=
    callPort_intertwine ((pitch_nObj _).callIso e)
      ((pitch_nObj _).callIso hy) (fun _ => (x.range.proj_desc ..).symm)
  apply catch_port ht hX g _ hp
  rwa [← eq]

variable (r : R.based.Radix)

abbrev ySlot (W : R.N) : R.C :=
  R.unbase.c (r.slot 1 (R.baseNeutrals W))

abbrev yArrow {W : R.N} (S : Mor W W) : Mor (R.nObj W) (ySlot r W) :=
  R.unbase.c.map (r.bin 1 (R.based.nObj.map (R.baseNeutrals.map S)))

theorem eject [TileAPI]
    {K W : R.N} {X : R.C}
    {x : Mor (R.nObj K) X} {S : Mor W W}
    (hx : x.Monic) (hl : R.rk X = len _ K)
    (hy : (yArrow r S).Monic) (ht : Tiling.Tiles₂ (R.baseNeutrals.map S))
    (f : Option ι → Mor X (ySlot r W))
    (hs : ∀ l, ∃ a, x ≫ₐ f l = a ≫ₐ yArrow r S)
    (hv : (callPort ⟨_,_,f⟩).restrict j.toAF = v) (hp : v.IsPoint) :
    Caught j v := by
  let b := r.bin 1 (R.based.nObj.map (R.baseNeutrals.map S))
  have e : ShortExactA b b.range.proj := ⟨hy,b.exact_range,b.range.proj_epic⟩
  have t : r.Tiled b.range.quot := ⟨_,_,ht,b.range.proj,e⟩
  let T : (Map.id R.based).Disj := ⟨_,TileAPI.fresh t⟩
  exact catch_quot (T := T) t hx hl (R.unbase.exactC e) f hs hv hp

end Recut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter _root_.Topology Law

namespace Recut

variable {I : Type} {U : UFrame I} {S : I → Arith}
    [∀ i, Compatible (S i)]
    {R : Arith} [Compatible R] {p : Passage U S R}
    {s : ∀ i, (S i).Radix}

/-- A based line at the limit matching width-one transitions. -/
structure Beacon (p : Passage U S R) (s : ∀ i, (S i).Radix) where
  r : R.based.Radix
  line : Bridge p (fun i => (s i).v.lineBundle 1) (R.unbase.bundle (r.v.lineBundle 1))
  a : p.unit.mor line (fun i => (s i).a 1) = R.unbase.c.map (r.a 1)
  b : p.unit.mor line (fun i => (s i).b 1) = R.unbase.c.map (r.b 1)

variable (p)

abbrev nb (W : NSeq U S) :
    Bridge p (NSeq.bd W) (R.ofN (p.neutralT W)) :=
  p.bridge (NSeq.ui W)

theorem nb_mor {X Y : NSeq U S} (f : Mor X Y) :
    (nb p X).mor (nb p Y) (fun i => (S i).nObj.map ((U.seqEval _ i).map f))
      = R.nObj.map (p.neutralT.map f) :=
  p.mor_neutral f

variable {p}

theorem Beacon.bin (b : Beacon p s) (W : NSeq U S) (t : Mor W W) :
    (nb p W).mor (b.line.tensor (nb p W))
      (fun i => (s i).bin 1 ((S i).nObj.map ((U.seqEval _ i).map t))) =
        yArrow b.r (p.neutralT.map t) := by
  let a := nb p W
  have e : a.mor (p.unit.tensor a)
      (fun i => (tLUnit (NSeq.bd W i).obj).inv) = (tLUnit _).inv := by
    have h : (p.unit.tensor a).morIso a (fun i => tLUnit (NSeq.bd W i).obj)
        = tLUnit _ := IsoA.ext (a.mor_tLUnit)
    exact congrArg IsoA.inv h
  simp only [Radix.bin,Radix.turn,Radix.rise, sub_eq_add_neg]
  rw [a.mor_add, a.mor_neg,
    a.mor_seq (p.unit.tensor a), a.mor_seq a,
    a.mor_seq (p.unit.tensor a), e,
    p.unit.mor_tMap a b.line a (fun i => (s i).b 1) (fun i => aid _),
    p.unit.mor_tMap a b.line a (fun i => (s i).a 1) (fun i => aid _),
    a.mor_aid, b.b,b.a,nb_mor p t,← sub_eq_add_neg]
  rfl

variable {A : Ac} [Tensor A] {ι : Type} [Fintype ι]

/-- A converging family of recut ports. -/
structure Flight (s : ∀ i, (S i).Radix) (n : I → ℕ)
    (j : TFun A (NSeq U S)) (v : PortVal A (Option ι)) where
  point : v.IsPoint
  w (i) : Swatch (s i) (n i) (Option ι)
  shortfall : Tendsto (fun i => (w i).shortX) U.f (𝓝 0)
  last_col : Tendsto (fun i => len _ (w i).v) U.f (𝓝 0)
  cost : Tendsto (fun i => (callPort (w i).format).restrict
    (j.seq (U.seqEvalT i)).toAF) U.f (𝓝 v)

namespace Flight

variable {n : I → ℕ} {j : TFun A (NSeq U S)} {v : PortVal A (Option ι)}
    (g : Flight s n j v)

theorem tendsto_W :
    Tendsto (fun i => len _ (g.w i).W) U.f (𝓝 1) := by
  rw [← g.point.2.1]
  refine ((PortVal.cont_tgt.tendsto _).comp g.cost).congr fun i => ?_
  exact ((s i).call_slot 1 _ zero_le_one).trans (mul_one _)

theorem tendsto_U :
    Tendsto (fun i => len _ (g.w i).U) U.f (𝓝 1) := by
  simpa only [Swatch.len_W,add_sub_cancel_right,sub_zero]
    using g.tendsto_W.sub g.last_col

theorem tendsto_K :
    Tendsto (fun i => len _ (g.w i).K) U.f (𝓝 (Fintype.card (Option ι))) := by
  simp only [Swatch.len_K]
  simpa using g.tendsto_U.const_mul (Fintype.card (Option ι) : ℝ)

theorem tendsto_X :
    Tendsto (fun i => (g.w i).X.rank) U.f (𝓝 (Fintype.card (Option ι))) := by
  simpa only [Swatch.shortX,sub_add_cancel,zero_add] using g.shortfall.add g.tendsto_K

theorem tendsto_call :
    Tendsto (fun i => (S i).call 0 (g.w i).X.obj) U.f (𝓝 1) := by
  rw [← g.point.1]
  exact (PortVal.cont_src.tendsto _).comp g.cost

theorem tendsto_first :
    Tendsto (fun i => (S i).callReading.rk ((g.w i).f none)) U.f (𝓝 1) := by
  rw [← congrArg nhds g.point.2.2]
  exact (((PortVal.cont_rk _).tendsto _).comp g.cost).congr fun i =>
    focus_callPort (g.w i).format _

theorem ui : UI U (fun i => (g.w i).X) := by
  have hx : Tendsto (fun i => (S i).call 0 ((g.w i).f none).ker.obj) U.f (𝓝 0) := by
    have h := g.tendsto_call.sub g.tendsto_first
    rw [sub_self] at h
    exact h.congr fun _ => sub_sub_cancel _ _
  refine ⟨⟨_,g.tendsto_X.eventually_le_const (lt_add_one _)⟩,
    fun ε hε => ⟨1,?_⟩,fun ε hε => ⟨0,?_⟩⟩
  · filter_upwards [hx.eventually_le_const hε] with i hi
    rw [Bundle.tiltSup_call,EReal.coe_le_coe_iff]
    refine ((S i).call_upper 1 ((g.w i).f none).short_factor).trans ?_
    have h := ((s i).pitch_slot 1 (g.w i).W).le.sub
      ((g.w i).f none).range.incl_monic
    rw [((S i).call_eq_zero_iff ..).mpr h,add_zero]
    exact ((S i).call_antitone _ zero_le_one).trans hi
  · refine Eventually.of_forall fun i => ?_
    rw [neg_zero,Bundle.tiltSup_call,EReal.coe_le_coe_iff,
      ((S i).call_eq_net_iff ..).mpr (g.w i).high,
      net,zero_mul,sub_zero,zero_mul,add_zero]
    exact le_add_of_nonneg_right hε.le

abbrev train : NSeq U S :=
  ⟨_, _, g.tendsto_W.eventually_le_const (lt_add_one _)⟩

abbrev first : NSeq U S :=
  ⟨_, _, g.tendsto_U.eventually_le_const (lt_add_one _)⟩

abbrev source : NSeq U S :=
  ⟨_, _, g.tendsto_K.eventually_le_const (lt_add_one _)⟩

omit [R.Compatible] in
private theorem mono_of_neutral_source {a b : R.N}
    (len_eq : len _ a = len _ b)
    {X : R.C} {f : Mor (R.nObj b) X} {i : Mor (R.nObj a) (R.nObj b)}
    (h : (i ≫ₐ f).Monic) :
    f.Monic := by
  let z : Mor a b := i
  have hm : z.Monic := by change i.Monic; exact Mor.Monic.of_seq h
  have l := (len _).rk_monic hm
  have hi : i.IsIso := R.nObj.map_isIso
    ((len_faithful _).isIso_iff.mpr ⟨l,l.trans len_eq⟩)
  have t : (hi.iso.inv ≫ₐ hi.iso.hom ≫ₐ f).Monic := hi.iso.inv_monic.seq h
  rwa [hi.iso.inv_hom_seq] at t

theorem caught [ExRegAPI] [TileAPI] (b : Beacon p s)
    (t : Mor g.train g.train)
    (advance : ∀ i, Advances (n i) (g.w i).v ((U.seqEval _ i).map t))
    (ht : Tiling.Tiles₂ (R.baseNeutrals.map (p.neutralT.map t))) :
    Caught (j.seq p.neutralT) v := by
  let u := nb p g.first
  let k := nb p g.source
  let w := nb p g.train
  let a := p.bridge g.ui
  let y := b.line.tensor w
  let clipper := u.mor w (fun i => (S i).nObj.map (clip _ _))
  have col : u.mor y (fun i => (g.w i).y) =
      clipper ≫ₐ yArrow b.r (p.neutralT.map t) := by
    simp_rw [fun i => (g.w i).y_col _ (advance i)]
    rw [u.mor_seq w, b.bin]
  have ym := u.mor_monic y (Eventually.of_forall fun i => (g.w i).y_monic)
  rw [col] at ym
  have leq : len _ (p.neutralT g.first) = len _ (p.neutralT g.train) :=
    (tendsto_nhds_unique (p.tendsto_len_neutral g.first) g.tendsto_U).trans
      (tendsto_nhds_unique (p.tendsto_len_neutral g.train) g.tendsto_W).symm
  refine eject b.r (K := p.neutralT g.source)
    (k.mor_monic a (Eventually.of_forall fun i => (g.w i).x_monic))
    ?_ (mono_of_neutral_source leq ym) ht
    (fun l => a.mor y (fun i => (g.w i).f l)) ?_ ?_ g.point
  · rw [← Bundle.rank_eq_rk]
    exact (tendsto_nhds_unique a.tendsto_rank g.tendsto_X).trans
      (tendsto_nhds_unique (p.tendsto_len_neutral g.source) g.tendsto_K).symm
  · intro l
    refine ⟨k.mor u (fun i => (S i).nObj.map (bipro.proj _ l)) ≫ₐ clipper, ?_⟩
    rw [Mor.seq_assoc, ← col, ← k.mor_seq a, ← k.mor_seq u]
    exact congrArg _ (funext fun i => (g.w i).square l)
  · exact tendsto_nhds_unique (a.tendsto_call_port y (fun l i => (g.w i).f l) j.toAF) g.cost

end Flight
end Recut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter _root_.Topology Law

namespace Recut

/-- Cofinal for rack sizes. -/
def Divisible {I : Type} (U : UFrame I) (n : I → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ i in U.f, d ∣ n i + 1

abbrev ManySeq {I : Type} (U : UFrame I) {S : I → Arith}
    (n : I → ℕ) (v : ∀ i, (S i).N)
    (h : ∃ c, ∀ᶠ i in U.f, len _ (many (n i + 1) (v i)) ≤ c) : NSeq U S :=
  ⟨_,h⟩

/-- Supply of coordinates for recut zooms. -/
class Engine : Prop where
  scale {R : Arith} [Full R] [Trimmed R] (r : R.Radix) (c : {x : ℝ // 0 < x}) :
    ∃ s : (R.scale c).Radix, Nonempty (IsoA (C := R.C) (r.l 1) (s.l c))
  beacon {I : Type} {U : UFrame I} [U.CI] {S : I → Arith}
    [∀ i, Full (S i)] [∀ i, Trimmed (S i)]
    {R L : Arith} [Full R] [Trimmed R] {m : Map R L}
    (l : ALim U S m) (s : ∀ i, (S i).Radix) :
    Nonempty (Beacon l.pass s)
  rotate {I : Type} {U : UFrame I} [U.CI] {S : I → Arith}
    [∀ i, Full (S i)] [∀ i, Trimmed (S i)]
    {R L : Arith} [Full R] [Trimmed R] {m : Map R L}
    (l : ALim U S m) {n} (hn : Divisible U n) (v : ∀ i, (S i).N) (h) :
    ∃ t : Mor (ManySeq U n v h) (ManySeq U n v h),
      (∀ i, Advances (n i) (v i) ((U.seqEval _ i).map t)) ∧
      Tiling.Tiles₂ (R.baseNeutrals.map (l.pass.neutralT.map t))

/-- The closed test set. -/
def air {R : Arith} [Compatible R] (r : R.Radix) (ι : Type) [Fintype ι] :
    Set (PortVal R.N ι) :=
  closure (Set.range (fun g : Pin r 1 ι => callPort g.format))

variable {R : Arith} [Rich R]
variable {ι : Type} [Fintype ι] {r : R.Radix} {v : PortVal R.N (Option ι)}

private theorem inflate {I : Type} {U : UFrame I} [U.CI] (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    ∃ n, Divisible U n ∧ ZoomBack.Unbounded U (factor ∘ n) ∧
      Tendsto (fun i => b i / (factor (n i) : ℝ)) U.f (𝓝 0) := by
  obtain ⟨m,hm⟩ := UFrame.CI.exists_tendsto (U := U)
  have step (i : I) :
      ∃ n : ℕ, (m i).factorial ∣ n+1 ∧ (m i:ℝ) ≤ factor n ∧
        b i / (factor n : ℝ) ≤ 1 / ((m i:ℝ)+1) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (max (m i:ℝ) (b i * ((m i:ℝ)+1)))
    have h : k+1 ≤ (m i).factorial * (k+1) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    let n := (m i).factorial * (k+1) - 1
    have hn : n+1 = (m i).factorial * (k+1) :=
      Nat.sub_add_cancel (le_trans (by omega) h)
    have hw : (k:ℝ) ≤ factor n := by
      change (k:ℝ) ≤ (n:ℝ) + 1
      exact_mod_cast (show k ≤ n+1 by omega)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hk.le.trans hw)
    refine ⟨n, ⟨_,hn⟩, h₁, ?_⟩
    rwa [div_le_div_iff₀ (factor n).2 (by positivity),one_mul]
  choose n h e d using step
  refine ⟨n, fun k hk => ?_, tendsto_atTop_mono e (tendsto_natCast_atTop_atTop.comp hm),
    squeeze_zero (fun i => div_nonneg (hb i) (factor _).2.le) d
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)⟩
  filter_upwards [hm.eventually (eventually_ge_atTop k)] with i hi
  exact (Nat.dvd_factorial hk hi).trans (h i)

abbrev zoomSys (R : Arith) {I : Type} (n : I → ℕ) (i : I) := R.scale (factor (n i))

theorem flight_exists [Engine] [ExRegAPI] (ha : v ∈ air r _) (hp : v.IsPoint) :
    ∃ (I : Type) (U : UFrame I) (_ : U.CI) (n : I → ℕ)
      (s : ∀ i, (zoomSys R n i).Radix),
      Divisible U n ∧ ZoomBack.Unbounded U (factor ∘ n) ∧
      Nonempty (Flight s n (ZoomBack.embed U R (factor ∘ n)) v) := by
  let I := Pin r 1 (Option ι) × ℕ
  let f : Pin r 1 (Option ι) → _ := fun g => callPort g.format
  have : (comap f (𝓝 v)).NeBot :=
    comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp ha)
  let m : Filter I := (comap f (𝓝 v)) ×ˢ atTop
  let U : UFrame I := ⟨Ultrafilter.of m⟩
  have : U.CI := ⟨_, tendsto_snd.mono_left (Ultrafilter.of_le m)⟩
  have hv : Tendsto (fun i : I => f i.1) U.f (𝓝 v) :=
    (tendsto_comap.comp tendsto_fst).mono_left (Ultrafilter.of_le m)
  have ht : Tendsto (fun i : I => len _ i.1.v) U.f (𝓝 v.tgt) :=
    ((PortVal.cont_tgt.tendsto _).comp hv).congr fun i =>
      (r.call_slot 1 _ zero_le_one).trans (mul_one _)
  obtain ⟨n,d,u,h⟩ := inflate (U := U) (fun i => i.1.X.rank) (fun i => R.rank_nonneg _)
  choose s e using fun i => Engine.scale r (factor (n i))
  choose w c a b using fun i => swatch_exists (n i) (e i).some i.1
  refine ⟨I,U, inferInstance,n,s,d,u, ⟨⟨hp,w,h.congr (fun i => (b i).symm),
    (ht.div_atTop u).congr (fun i => (a i).symm), hv.congr (fun i => (c i).symm)⟩⟩⟩

variable [ThawAPI] [PortCriterion] [Map.SpecAPI]
variable {κ : Type} [Fintype κ] {Y : κ → R.N} {k : ∀ t, Ink ι (Y t)}

theorem Caught.soluble (split : SplitsAfter R.N)
    {M : Arith} [Compatible M] [Ready M.based]
    {j : TFun R.N M.N} (hj : ((j.seq M.baseNeutrals).seq M.based.nRat).External)
    (hc : Caught j v)
    (hp : v.IsPoint) (hg : ∀ t, (k t).gauge v ≤ 0) :
    Ink.Soluble (tensorBi R.N) k := by
  obtain ⟨s⟩ := Map.SpecAPI.exists_spec (Map.id M.based)
  obtain ⟨r,p,ht,h⟩ := hc
  rw [spec_port s] at h
  exact Ink.soluble_of_port split hj s.ratAct p v h hp
    (ThawAPI.reflects s r _ ht ((congrArg PortVal.tgt h).trans hp.2.1)) hg

variable [Engine] [ExRegAPI] [RichAPI] [TileAPI] [LimitsAPI] [DiagonalAPI]

theorem soluble (split : SplitsAfter R.N) (ha : v ∈ air r _) (hp : v.IsPoint)
    (hg : ∀ t, (k t).gauge v ≤ 0) :
    Ink.Soluble (tensorBi R.N) k := by
  obtain ⟨I,U,ci,n,s,d,u,⟨g⟩⟩ := flight_exists ha hp
  obtain ⟨M,L,m,l,_,_,_⟩ := LimitsAPI.trim U (zoomSys R n)
  obtain ⟨D,h⟩ := Rich.supports (R := R)
  have : Rich M := (RichAPI.lim (fun i => h.scale _) l).2.2
  have : Ready M.based := RichAPI.ready _
  obtain ⟨b⟩ := Engine.beacon l s
  obtain ⟨t,advance,tiles⟩ := Engine.rotate l d (fun i => (g.w i).v) g.train.2
  exact (g.caught b t advance tiles).soluble split (ZoomBack.external_zr l u) hp hg

theorem reflects (split : SplitsAfter R.N) (P : Bench R.N)
    (r : R.Radix)
    (h : ∀ (ι : Type) [Fintype ι], Ink.points P.S ι ⊆ air r _) :
    Ink.ReflectsNear P.S.toBiAF := by
  intro ι κ _ _ Y k hk
  obtain ⟨v,hv,hg⟩ := hk.point P.meas
  exact soluble split (h ι hv) (Ink.isPoint hv) hg

end Recut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
