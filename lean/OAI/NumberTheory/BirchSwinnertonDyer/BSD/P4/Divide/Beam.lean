module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchZoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SepRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Broad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Heel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# The paid outgoing solution at exact arch level

Spot each plot position and zoom in to rising precision.
For each such step all moved requests are affordable,
hence we have local solutions. These coefficient functors
are jointly faithful on representatives; apply the probe argument.
-/

open scoped NNReal
open P3.Vol Arch

variable {C : Context} {W V : WX C}

section
universe h
variable {κ : Type*} {P : Type*} {Q R : κ → Type*} [Category.{h} P]
    [∀ i, Category.{h} (Q i)] [∀ i, Category.{h} (R i)]
    [Preadditive P] [∀ i, Preadditive (Q i)] [∀ i, Preadditive (R i)]

lemma checks_change (F : ∀ i, P ⥤ Q i) (G : ∀ i, Q i ⥤ R i)
    [∀ i, (F i).Additive] [∀ i, (G i).Additive]
    (h : ∀ {x y : P} (f g : x ⟶ y),
      (∀ i, (G i).map ((F i).map f) = (G i).map ((F i).map g)) → f = g) :
    Checks (fun i => Obj.change (F i) ⋙ Obj.change (G i)) := by
  rintro X Y ⟨x,⟨u⟩⟩ ⟨y,⟨v⟩⟩ f g e
  let r : RepBy X x := ⟨u.symm⟩
  let s : RepBy Y y := ⟨v.symm⟩
  refine (r.send_inj s).mp (h _ _ fun i => ?_)
  apply (((r.rel_send s f).change (F i)).change (G i)).unique
  exact (e i).symm ▸ (((r.rel_send s g).change (F i)).change (G i))

end

namespace Beam

open Voyage
variable (W)

abbrev enlarge := W.pull Prod.fst W.b.zoom
abbrev power : Amount (enlarge W).b.u :=
  ⟨⟨zoomN,W.b.zoom_N⟩,fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one⟩

abbrev climb : W.Step (enlarge W) :=
  W.pullStep _ _ W.b.zoom_lin

variable {W}

/-- A passage on exact arch representatives, followed by
precision in the enlarged window; still detects passage into W. -/
lemma catch_zoom (s : V.Step W) {x y : V.arch.Cat} (f g : x ⟶ y)
    (h : ((enlarge W).mist (power W).val).map ((s.trans (climb W)).archPass.p.map f)
       = ((enlarge W).mist (power W).val).map ((s.trans (climb W)).archPass.p.map g)) :
    s.archPass.p.map f = s.archPass.p.map g := by
  let k := W.arch.zoom.fromExact
  have via (f : x ⟶ y) :
      W.arch.expand.p.map (s.archPass.p.map f) =
        ((enlarge W).mist (power W).val).map ((s.trans (climb W)).archPass.p.map f) :=
    (s.archPass.p_map_map W.arch.expand f).trans
      ((s.trans (climb W)).archPass.reindex.map_map k f).symm
  exact W.arch.expand_injective ((via f).trans (h.trans (via g).symm))

open Log

lemma spot_detect {x y : W.arch.Cat} (f g : x ⟶ y)
    (h : ∀ i, (W.spotStep i).archPass.p.map f = (W.spotStep i).archPass.p.map g) :
    f = g := by
  refine Proj.Hom.ext (MF.ext fun i => ?_)
  have t := congrArg Proj.Hom.mat (h i)
  rw [(W.spotStep i).archPass.reindex.mat_map,
      (W.spotStep i).archPass.reindex.mat_map] at t
  exact congrFun t ()

abbrev step (i : W.α) := (W.spotStep i).trans (climb _)
abbrev powerAt (i : W.α) := power (W.spot i)

lemma checks (W : WX C) : Checks (fun i : W.α => mistMove (step i) (powerAt i).val) :=
  checks_change _ _ fun f g h => spot_detect f g (fun i => catch_zoom _ f g (h i))

variable (v : Voyage W) (s : W.Step V) (l : V.b.Light)

-- Same margins/width calculation as P4.WX.Clear.
lemma base (d) (j) :
    (v.shift s l).baseline (s.tm d) j = v.baseline d (s.r j) := by
  have e : (s.tm d).twist.width (s.e v.y) = s.ctrl (d.twist.width v.y) :=
    (Twist.width_inflate V.ref s.e (d.twist.reindex s.r s.linLe.lin) v.y).trans
      (Twist.width_reindex ..)
  have t : (s.tm d).leg = Function.extend s.e (d.reindex s.r s.linLe).leg 0 := rfl
  simp only [Voyage.baseline,Ctrl.add_apply,WX.margins,t,e,Leg.sliceMargin_apply,
    WX.Step.word,WW.margin_reaxis _ _ _ s.e.injective,s.e.injective.extend_apply]
  rfl

lemma affordable (i) (r : ∀ j, s.r j = i) (b t : Tide W.b.u) (d ε) :
    (v.shift s l).Affordable (b.shift s)
      (s.tm d + ((v.shift s l).yfee ε).val) (t.shift s) := by
  rw [← map_fee]
  let e := d + (v.yfee ε).val
  refine affordable_of ⟨v.need t e i / exp (b i),fun j => ?_⟩
  rw [need_eq,base]
  change _ + v.baseline e (s.r j) ≤ _ * exp (b (s.r j))
  rw [show t.shift s j = t (s.r j) from rfl, r,div_mul_cancel₀ _ (exp_ne_zero _), need_eq]

end Beam

open Beam

namespace Voyage

variable {v : Voyage W} {ε : ℝ≥0}

public lemma Out.paid (o : v.Out) (a b) (pos : 0 < ε) :
    ∃ f : Sat (v.source a) (v.target b) (v.yfee ε).val,
      ∀ r, f.append (v.probes a b r) = pay (v.yfee ε) (v.wants a b r) := by
  refine (o.net a b).paid (v.pm_source a) (v.pm_target b) (v.pm_probes a b)
    (Beam.checks W) (fun d i => ?_)
  exact o.local_step (step i) (W.spot i).b.light_zoom pos a b d (powerAt i)
    (fun t => Beam.affordable v _ _ i (fun _ => rfl) _ t _ _)

end Voyage
end BSD.P4.Divide

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut NNReal
open P3.Vol

/-!
# Removing the fee

Factor the obstruction to removing the unit amount fee through
*every* constant positive sub-amount pin up to that fee, at source. On high sections
the factors are represented; pointwise their ranks tend to zero
via the single-pin rank estimate. Hence the obstruction vanishes.
-/

namespace Dwindle
open Log

variable {C : Context} {W : WX C}
local notation "Q" => W.vpG (Glass.rat C.R)

abbrev rankR (R : Realization) : Rank (End R.W.arch) :=
  Ban.logRank _ R.W.finite R.W_dim

-- As in P2.Realization.infRank_id
lemma rankR_raw (R : Realization) {x y} (f : x ⟶ y) :
    (rankR R).raw ((Raw.baseChange R.W.archAQ).map f) = R.rankAQ.raw f :=
  (Ban.evalMatRank_map (RingHom.id _) R.W.finite R.W.archAQ f.matrix).trans
    ((Lat.evalMatRank R.W.actAQ f.matrix).trans (Lat.rankOf_mat ..).symm)

lemma rankR_id (x : Q) (i) :
    (rankR C.R).vp (𝟙 (W.toReal.obj x)) i = C.R.rankAQ.vp (𝟙 x) i :=
  rankR_raw C.R (𝟙 (x.raw i))

lemma factor_le {L : Type*} [Ring L] (r : Rank L) {x y z : Raw L}
    (f : x ⟶ y) (g : y ⟶ z) :
    r.raw (f ≫ g) ≤ r.raw (𝟙 y) :=
  (r.raw_comp_le_left f g).trans (by simpa using r.raw_comp_le_right f (𝟙 y))

abbrev rank {x y : W.arch.Cat} (f : x ⟶ y) :=
  (rankR C.R).vp (W.arch.forget.map f)

lemma rank_factor {x y : W.arch.Cat} {m : Q}
    (u : x ⟶ W.toArch.obj m) (v : W.toArch.obj m ⟶ y) (i) :
    rank (u ≫ v) i ≤ C.R.rankAQ.vp (𝟙 m) i := by
  let e : W.toReal.obj m ≅ W.arch.forget.obj (W.toArch.obj m) :=
    (W.arch.snap (W.toReal.obj m)).iso
  have eq : W.arch.forget.map (u ≫ v) =
      (W.arch.forget.map u ≫ e.inv) ≫ (e.hom ≫ W.arch.forget.map v) := by
    rw [Functor.map_comp,Category.assoc,e.inv_hom_id_assoc]
  rw [rank, eq, ← rankR_id]
  apply factor_le

lemma vanishes {r k : ℝ} (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → r ≤ k * ε) :
    r ≤ 0 := by
  open Topology in
  have t : Tendsto (fun ε : ℝ => k * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul k
  apply ge_of_tendsto t
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε s
  exact h ⟨ε,s.1.le⟩ s.1 s.2

lemma tiny {X Y : Obj W.arch.Cat} (f : X ⟶ Y)
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y)
    (k : W.α → ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      ∃ (Z : Obj W.arch.Cat) (m : Q)
        (_ : RepBy Z (W.toArch.obj m)) (u : X ⟶ Z) (v : Z ⟶ Y),
          f = u ≫ v ∧ ∀ i, C.R.rankAQ.vp (𝟙 m) i ≤ k i * ε) :
    f = 0 := by
  obtain ⟨x,⟨r⟩⟩ := RepBy.exists_repBy hx
  obtain ⟨y,⟨s⟩⟩ := RepBy.exists_repBy hy
  rw [← r.send_inj s,RepBy.send_zero]
  apply W.arch.forget.map_injective
  rw [W.arch.forget.map_zero]
  refine ((rankR C.R).vp_eq_zero_iff _).mp (fun i =>
    le_antisymm (vanishes (k:=k i) ?_) (Rank.raw_nonneg ..))
  intro ε a b
  obtain ⟨_,_,t,u,v,e,j⟩ := h ε a b
  rw [e,r.send_comp t s]
  exact (rank_factor _ _ i).trans (j i)

end Dwindle

section
variable {T A : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* A] [Abelian A]
    {X Y Z : T ⥤ A} {p q : Cut T}

/-- Descend along q: an obstruction on the p quotient
which came from the lower fee q already kills the q increment. -/
lemma down_fee (k : Killed Y p) (f : Sat X Y q.val) (l : q ≤ p)
    {r : X ⟶ Z} (e : IsQuotient X [q] r) :
    ∃ g : Sat Z Y p.val, f.relax l = g.prepend r := by
  have t : ∀ x y h, Kills X [q] ((f.relax l).app x y h) := by
    intro x y h q' m
    obtain rfl := List.mem_singleton.mp m
    have a : x-q' + q'.val ≤ y-p := (sub_add_cancel x _).le.trans (le_sub_iff_add_le.mpr h)
    rw [Sat.relax_app,f.pre,← f.post a (homOfLE (sub_le_self y p.property)),
      show Y.map _ = _ from k y, comp_zero]
  exact ⟨_,Sat.ext fun x y h => (e.fac_descSat _ t x y h).symm⟩

end

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

lemma broad (hw : W.Valid w) :
    ∀ᶠ d in W.rays.high, d.twist.WideWith (W.margins hw d.leg) :=
  (LegTwist.high_iff _).mpr (fun l => Atlas.wideWith_high _ (W.margins hw l))

lemma sub_pin (hw : W.Valid w) (i : W.I) (p : Cut W.P) :
    ∀ᶠ d in W.rays.high, ∀ q ≤ p,
      Concentrated (W.XQ w) (d - (pinCut i q).val) := by
  filter_upwards [(W.rays.high_shift (-(pinCut i p).val)).eventually (broad hw)]
    with d h q l
  apply W.broad_conc _ hw
  have t : (d - (pinCut i q).val).twist =
      (d + -(pinCut i p).val).twist + Twist.unary i (p.val - q.val) := by
    rw [Twist.unary_sub]
    exact (by abel :
      d.twist - Twist.unary i q.val =
        d.twist + -(Twist.unary i p.val) + (Twist.unary i p.val - Twist.unary i q.val))
  rw [t]
  have e : (d - (pinCut i q).val).leg = (d + -(pinCut i p).val).leg :=
    sub_eq_add_neg d.leg 0
  rw [e]
  exact h.add_unary _ (sub_nonneg.mpr l)

lemma repr_pin (hw : W.Valid w) (i : W.I) (p : Cut W.P) :
    ∀ᶠ d in W.rays.high, ∀ q ≤ p,
      ∃ m, Nonempty (RepAt ((earth W w).slot [pinCut i q]) d m) := by
  have h := W.isPMatG (.rat _) hw
  filter_upwards [h.conc_high,sub_pin hw i p] with d hd t q l
  have e : Clean W w [pinCut i q] := W.loose_rat.blankG hw (.mark (.pin _))
  exact RepBy.exists_repBy (e.earth_pm.repr (e.regular.head.concentrated hd (t q l)))

variable {ε ε' : ℝ≥0}

lemma sunpin_mono {α : Type} {u : α → ℝ} {p q : Amount u} (h : p ≤ q) :
    sunpin p ≤ sunpin q :=
  fun i _ => mul_le_mul_of_nonneg_right (h i) (Pole.H_nonneg _)

lemma tiny_pin {Y : Sh W.I W.T (Obj W.arch.Cat)} {t}
    (f : Sat ((sky W w).slot []) Y t) (y : IsPMat W.rays Y)
    (hw : W.Valid w) (i : W.I)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      ∃ g, f = Sat.prepend g ((sky W w).drop (Press.nil (ps:=[sunray i (flatCost _ ε)])))) :
    f = 0 := by
  have x := (Clean.bare hw).sky_pm
  refine Sat.ext_Γ_high x.toIsSheaf y.toIsSheaf ?_
  rw [Sat.Γ_zero]
  filter_upwards [x.repr_high, (W.rays.high_shift t).eventually y.repr_high,
    repr_pin hw i (sunpin (flatCost _ 1))] with d xd yd u
  obtain ⟨k,_,rank⟩ := WX.Catch.bound_pin hw d i
  refine Dwindle.tiny _ xd yd k (fun ε pos l => ?_)
  obtain ⟨m,⟨r⟩⟩ := u (sunpin (flatCost _ ε)) (sunpin_mono (fun _ => l))
  obtain ⟨g,e⟩ := h ε pos l
  refine ⟨(Γ ((sky W w).slot [sunray i (flatCost _ ε)])).obj d,m,r.viaPush W.toArch,
    _,_, (congrArg (fun j => j.Γ.app d _ le_rfl) e).trans (send_prepend ..),?_⟩
  have := rank _ r
  rw [sunpin_mass] at this
  exact this

namespace Voyage

variable {v : Voyage W} {a b : Tide W.b.u}

lemma yfee_mono (l : ε ≤ ε') :
    v.yfee ε ≤ v.yfee ε' :=
  sunray_mono _ (fun _ => l)

abbrev answering (v : Voyage W) (a b ε) (f : Sat (v.source a) (v.target b) (v.yfee ε).val) :=
  ∀ r, f.append (v.probes a b r) = pay (v.yfee ε) (v.wants a b r)

abbrev cap (v : Voyage W) (b) := QSlot.π (v.target b) [v.yfee 1]

namespace Out

variable (o : v.Out) {f : Sat (v.source a) (v.target b) (v.yfee 1).val}
    (hf : v.answering a b 1 f)
include o

lemma yreg (b ε) : Reg (v.target b) (v.yfee ε) :=
  v.simply (.pin _) o.y_ne (v.okY b)

lemma pm_cap (b) : IsPMat W.rays (QSlot (v.target b) [v.yfee 1]) :=
  (v.pm_target b).qslot (regular_singleton.mpr (o.yreg b 1))

include hf

lemma factor (pos : 0 < ε) (l : ε ≤ 1) :
    ∃ g, f.append (v.cap b) =
      Sat.prepend g ((sky W (v.X a)).drop (Press.nil (ps:=[v.yfee ε]))) := by
  obtain ⟨f',h⟩ := o.paid a b pos
  have e : f = f'.relax (yfee_mono l) :=
    (o.net a b).ext (v.pm_source a).toIsSheaf (v.pm_target b).toIsSheaf
      (fun r => by rw [hf,Sat.relax_append,h]; rfl)
  rw [e,Sat.relax_append]
  exact down_fee (killed _ (List.mem_singleton_self _)) _ _ ((sky W _).quot _)

lemma exact_fee :
    ∃ g, pay (v.yfee 1) g = f :=
  pay_of_zero f (o.yreg b 1)
    (tiny_pin _ (o.pm_cap b) (v.okX a) v.y (fun _ => o.factor hf))

omit hf
lemma solution (a b) : ∃ f, ∀ r,
    f ≫ v.probes a b r = v.wants a b r := by
  obtain ⟨f,h⟩ := o.paid a b zero_lt_one
  obtain ⟨g,e⟩ := o.exact_fee h
  refine ⟨g,fun r => pay_inj
    (r.F.unit (v.okY r.top) (white_sunpin (flatCost _ 1))).reg ?_⟩
  rw [← pay_append,e,h]

public lemma transfer (a b) :
    ∃ f : (sky W (v.X a)).slot v.rim ⟶ v.target b, ∀ r,
      f ≫ v.probes a b r = (sky W _).drop .more ≫ r.good.signal := by
  obtain ⟨g,h⟩ := o.solution a b
  have k : ∀ d, Kills _ v.rim (g.app d) := by
    intro d p m
    have z : inc (v.target b) p d = 0 := (sky W _).killed m d
    dsimp only [inc] at z ⊢
    rw [g.naturality,z,comp_zero]
  have q := (sky W (v.X a)).quot (Press.nil (ps:=v.rim))
  refine ⟨q.descNat g k,fun r => (cancel_epi ((sky W _).drop .nil)).mp ?_⟩
  rw [← Category.assoc,q.fac_descNat,h,← Category.assoc,Deck.chain]

end Out
end Voyage
end BSD.P4.Divide

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Cancelling a cutoff rise on joints

Integer slot; sensor and raw arch matrix. Not claiming to invert
the rise at precision here.
-/

namespace Scope
open WX P3
variable {C : Context} {W : WX C} (s : W.Probe)

section Axis

variable {v : Voyage W} {z} (F : v.Focus z)

include F in
/-- Sensor marker, also at the other endpoint. -/
private lemma record :
    ∃ a : Marker W.b.u, s.sense.Killed (s.cuts W.dial (v.joint z))
      ((s.tw W.dial).cut (a.atCut v.x)) := by
  refine v.endpt.elim (fun h => ?_) (fun h => ?_)
  · refine ⟨v.mark,?_⟩
    rw [← h]
    exact fun _ => killed _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine (v.mark.transfer F.p.val.controlled F.short).elim (fun a e => ?_)
  refine ⟨a,?_⟩
  rw [← F.cut]
  unfold Sonde.cuts Voyage.joint Voyage.rim Voyage.I Lane.e Marker.atCut
  rw [h,List.map_cons,List.map_cons,List.map_nil,W.tw_edgeCut,W.tw_pinCut,W.tw_pinCut]
  rw [Sense.ordPin_base,Sense.ordPin_base]
  exact s.sense.killed_rule (.side v.ne (F.short.compact s.i)
    ⟨v.mark s.i,a s.i,rfl,rfl,v.mark.nonneg _,a.nonneg _,e s.i⟩)

open _root_.MeasureTheory MeasureTheory RefinedPole in
private lemma here (p : Nat.Primes) {a : Pole} (h : a.IsAnchor) :
    (ordinary (RefinedPole p) a).here = 0 := by
  rw [here_ordinary]
  apply Lp.ext
  filter_upwards [duration_ae p a] with _ e
  rw [e,h _,Duration.zero_apply]

include F in
private lemma eye (w : Wrd W.I) (l : Cut W.L) :
    UnitCut (s.sense.slot w (s.cuts W.dial (v.joint z)))
      ((s.tw W.dial).cut (legCut v.x l)) := by
  obtain ⟨a,h⟩ := record s F
  rw [Marker.atCut,W.tw_pinCut,STw.ordPin_apply] at h
  rw [W.tw_legCut]
  apply UnitCut.iff_inc.mpr
  refine s.sense.iso_inc_of_acyclic w ?_ h
  exact (s.sense.acyclic_leg_away w v.x _ (here _ (a.anchor _))).subperm
    (List.Perm.swap ..).subperm

end Axis

open Log Dwindle Vol

lemma full (R : Realization) (p : Nat.Primes) {x y} (f : x ⟶ y)
    (h : IsIso ((R.eye p 1).map f)) :
    R.rankA.raw f = R.rankA.raw (𝟙 x) := by
  refine le_antisymm (by simpa using R.rankA.raw_comp_le_left (𝟙 x) f) ?_
  have k := R.erk_eye_le p 1 f
  rw [erk_of_mono,R.elen_eye] at k
  have d : 0 < ((1:ℕ):ℝ) * Real.log p.val :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast p.prop.one_lt))
  exact le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Rank.raw_nonneg ..) d.le)).mp k) d

private lemma mono_full (R : Realization) {x y} (f : x ⟶ y)
    (e : (rankR R).raw f = (rankR R).raw (𝟙 x)) :
    Mono f := by
  let F := Ban.evalEnd R.W.arch
  have hx : (F.obj x).Finite := Ban.finite_evalRaw _ R.W.finite _
  have m : Mono (F.map f) := by
    apply (Ban.rk_eq_iff_mono hx _).mp
    apply (ENNReal.toReal_eq_toReal_iff' (Ban.rk_ne_top hx _) hx.rank_ne_top).mp
    rw [Ban.rk_toReal_eq_dim_image hx,Ban.toReal_rank]
    exact ((Ban.evalMatRank_matrix (RingHom.id _) R.W.finite f).symm.trans e).trans
      (Ban.evalMatRank_proj (RingHom.id _) R.W.finite x)
  exact F.mono_of_mono_map m

abbrev q (W : WX C) := (Glass.rat C.R).pushVP W

-- Integral raw map becoming invertible on sensors gives monic exact arch map.
private lemma readout {x y} (f : x ⟶ y)
    (h : ∀ s : W.Probe, IsIso (s.change.map f)) :
    Mono (W.toArch.map ((q W).map f)) := by
  let F := W.toReal.map ((q W).map f)
  have point (i : W.α) : Mono (F.raw i) := by
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    let s : W.Probe := Sonde.mk i p 1
    have := h s
    have m : IsIso ((C.R.eye p 1).map (f.raw i)) :=
      (C.R.read _ s.sense.support).map_isIso (s.change.map f)
    apply mono_full C.R
    exact (rankR_raw C.R _).trans ((C.R.rankAQ_raw _).trans
      ((full _ _ _ m).trans ((rankR_raw C.R _).trans (C.R.rankAQ_raw (𝟙 _))).symm))
  have : Mono F := by
    constructor
    intro z a b e
    ext1 i
    exact (cancel_mono (F.raw i)).mp (congrArg (VP.Hom.raw · i) e)
  exact W.arch.trivialization.equiv.functor.map_mono F

/-! ## Read a leg increase in representatives -/

universe u
section
variable {P Q : Type*} [Category.{u} P] [Preadditive P] [Category.{u} Q] [Preadditive Q]
  {F : P ⥤ Q} [F.Additive]

/-- Postcomposition cancels against any represented source. -/
structure Clear {Y Z : Obj P} (f : Y ⟶ Z) : Prop where
  see : ∀ (X), (reps _).essImage X → ∀ (a b : X ⟶ Y), a ≫ f = b ≫ f → a = b

lemma Clear.iso {X Y Z : Obj P} {f : Y ⟶ Z} (c : Clear f) (i : X ≅ Y) :
    Clear (i.hom ≫ f) := by
  constructor
  intro _ hx a b e
  rw [← Category.assoc,← Category.assoc] at e
  exact (cancel_mono i.hom).mp (c.see _ hx _ _ e)

lemma clear {Y Z : Obj P} {f : Y ⟶ Z} {y z} (r : RepBy Y y) (t : RepBy Z z)
    (m : Mono (r.send t f)) : Clear f := by
  constructor
  intro _ hx a b e
  obtain ⟨_,⟨x⟩⟩ := RepBy.exists_repBy hx
  rw [← x.send_inj r,← cancel_mono (r.send t f),← x.send_comp,← x.send_comp,e]

variable {I : Type*} [Finite I] [LinearOrder I]
  {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {X : Sh I T (Obj P)} {d} {p : Cut T} {x y : P}
  (r : RepAt X (d-p) x) (t : RepAt X d y)

lemma clear_txn {Y : Sh I T (Obj Q)}
    (u : Txn (Obj.change F) (.id _) X Y)
    (h : Mono (F.map (r.send t (inc (Γ X) p d)))) :
    Clear (inc (Γ Y) p d) := by
  apply clear (r.viaTxn u) (t.viaTxn u)
  exact (u.viaTxn_send u r t (u.naturality (sub_le_self d p.2))).symm ▸ h

lemma eye_txn {Y : Sh I U (Obj Q)} {τ : TMap T U}
    (u : Txn (Obj.change F) τ X Y) (h : UnitCut Y (τ.cut p)) :
    IsIso (F.map (r.send t (inc (Γ X) p d))) := by
  rw [inc, ← u.viaTxn_send u r t (u.naturality _)]
  have z : UnitCut (Γ Y) (τ.cut p) := h.map _
  have := z.map_iso (homOfLE (τ.monotone (sub_le_self d p.2)))
    (by rw [τ.sub]; exact sub_add_cancel ..)
  infer_instance

end

lemma chan {X : W.Tray} (solid : X.Solid) (Y : Daylit W)
    (u : Txn (Obj.change (q W ⋙ W.toArch)) (.id _) X.slot Y)
    (p : Cut W.T)
    (h : ∀ s : W.Probe, UnitCut (s.sense.slot (X.w s.i) (s.cuts W.dial X.ps)) ((s.tw W.dial).cut p))
    {X' : Daylit W} (f : X' ⟶ Y)
    (g : ∀ d, ∃ i, Iso.hom i ≫ inc (Γ Y) p d = send f d) :
    ∀ᶠ d in W.rays.high, Clear (send f d) := by
  have k := solid.blank.pm.repr_high
  filter_upwards [k, (W.rays.high_shift (-p.val)).eventually k] with d hd hd'
  rw [← sub_eq_add_neg] at hd'
  refine (RepBy.exists_repBy hd').elim (fun x r => r.elim (fun r => ?_))
  refine (RepBy.exists_repBy hd).elim (fun y t => t.elim (fun t => ?_))
  have m := clear_txn r t u (readout _ (fun s => eye_txn r t (solid.scan.test s) (h s)))
  obtain ⟨i,e⟩ := g d
  rw [← e]
  exact m.iso i

variable {v : Voyage W} {z} (G : v.Focus z) {a b : Tide W.b.u}
include G

lemma rise_clear (l : a ≤ b) :
    ∀ᶠ d in W.rays.high, Clear (send (v.rise v.x a b (v.joint z)) d) := by
  let X : W.Tray := ⟨v.word v.x b,v.joint z⟩
  have solid : X.Solid := (W.loose_ord _).solid (v.ok ..) G.forest
  exact chan solid ((sky W (v.word v.x b)).slot (v.joint z))
    ((X.pushSlot (.rat _)).chain (.push _ _)) (v.leg v.x l)
    (fun s => eye s G _ _) _ (v.rise_send _ l _)

end Scope

open Scope
variable {C : Context} {W : WX C}
    {v : Voyage W} {z} {a b : Tide W.b.u}

/-- Cancel a rise after two exact endomorphisms on a joint slot. -/
public lemma Voyage.Focus.cancel (G : v.Focus z) (l : a ≤ b)
    {f g : (sky W (v.X a)).slot (v.joint z) ⟶ (sky W (v.X a)).slot (v.joint z)}
    (e : f ≫ v.rise v.x a b (v.joint z) = g ≫ v.rise v.x a b (v.joint z)) :
    f = g := by
  have h := (G.lit (v.okX a)).pm
  apply h.toIsSheaf.ext_high h.toIsSheaf
  filter_upwards [h.repr_high,rise_clear G l] with d r c
  apply c.see _ r (send f d) (send g d)
  rw [send_comp,send_comp,e]

end BSD.P4.Divide

end OAI.NumberTheory.BirchSwinnertonDyer
