module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Steps
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Iso
import OAI.NumberTheory.BSD.RADCOM.C10.PP.JointCuts
import OAI.NumberTheory.BSD.RADCOM.C10.PP.MakePair
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Naked
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.InstallLink
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.OfRaw
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Presentation
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Profile
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Transport
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Within
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Desc
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

/-!
## Fresh presentations, in-context

Organize the data that a *particular* context sees the legal covariance X
and *itself* hosts a fresh presentation showing link z. The extra anchors
are already picked from this desk and can be displayed at will.
This condition transports through all the recovery steps
(free lifting and installation, on the same desk or paired desk).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J : Type} [Fintype I] [Fintype J]
    {P Q R : Pins I} {X : HMat I}

def Ctx.link (c : Ctx P) (x : QCol c.I) : QCol I :=
  QMat.select c.incl.anc * (c.P.floor.mat * x)

/-- This context shows covariance X and link z at probe x.
Fresh presentation with extra anchors K. -/
structure Ctx.Shows (c : Ctx P) (X : HMat I) (z : QCol I) (x : QCol c.I) : Prop where
  legal : P.Legal X
  weighs : c.Weighs X
  link : c.link x = z
  complete : ∃ (K : Type) (_ : Fintype K)
      (f : PinEmb (P.map (.inl : I ↪ I ⊕ K)) c.P) (Y : HMat (I ⊕ K)) (v : QCol K),
    (P.mapEmb .inl).trans f = c.incl ∧
    (P.map .inl).Legal Y ∧ (Ctx.mk c.toDesk f).Weighs Y ∧
    x = (QMat.select f.anc).adj * ((QMat.select (Sum.inr : K → I ⊕ K)).adj * v)


lemma sel_adj_mul {e : I ↪ J} (he : Function.Surjective e) :
    (QMat.select e).adj * QMat.select e = 1 := by
  rw [QMat.adj_mul_select (t := Finset.univ) e.injective
    (by rw [he.range_eq, Finset.coe_univ]), QMat.diagId_univ]

lemma sel_mul_trans {K : Type} [Fintype K] (e : I ↪ J) (f : J ↪ K) :
    QMat.select (e.trans f) = QMat.select e * QMat.select f := by
  rw [QMat.select_mul]; rfl

namespace Ctx

lemma link_of_weighs {c : Ctx P} (hc : c.Weighs X) (u : QCol I) :
    c.link ((QMat.select c.incl.anc).adj * u) = X.mat * u := by
  rw [link, ← hc.seen, Desk.seen]
  hmat

lemma link_restrict {T : Pins J} (c : Ctx P) (e : PinEmb T P) (x) :
    (c.restrict e).link x = QMat.select e.anc * c.link x := by
  rw [link, link, ← QMat.mul_assoc (QMat.select e.anc), ← sel_mul_trans]
  rfl


/-- Given fresh presentation on a larger display. -/
lemma shows_of {T : Pins J} {c : Ctx T} {Y} (hy : T.Legal Y) (hc : c.Weighs Y)
    {e : PinEmb P T} (he : Function.Surjective e.pin)
    {u : QCol J} (hu : QMat.select e.anc * u = 0) :
    (c.restrict e).Shows (Y.select e.anc) (QMat.select e.anc * (Y.mat * u))
      ((QMat.select c.incl.anc).adj * u) where
  legal := hy.select _
  weighs := hc.restrict (e.free_of_surjective he)
  link := by rw [link_restrict, link_of_weighs hc]
  complete := by
    obtain ⟨K,_,f,hf⟩ := exists_split e.anc
    let g := e.extendFrom .inl hf.equiv.toEmbedding rfl
    refine ⟨K, inferInstance, g.trans c.incl, _, QMat.select f * u,
      rfl, hy.select g, hc.restrict (g.free_of_surjective he), ?_⟩
    have hl : (QMat.select (Sum.inl : I → I ⊕ K)) * (QMat.select g.anc * u) = 0 := by
      rw [← QMat.mul_assoc, QMat.select_mul]; exact hu
    have hr : QMat.select (Sum.inr : K → I ⊕ K) * (QMat.select g.anc * u) =
        QMat.select f * u := by rw [← QMat.mul_assoc, QMat.select_mul]; rfl
    rw [← hr, show (g.trans c.incl).anc = g.anc.trans c.incl.anc from rfl, sel_mul_trans]
    have h := sel_adj_mul (e := g.anc) hf.equiv.surjective
    hmat [h, hl]

namespace Shows
variable {c : Ctx P} {z : QCol I} {x : QCol c.I} (h : c.Shows X z x)
include h

lemma restrict {T : Pins J} {e : PinEmb T P} (he : e.Free) :
    (c.restrict e).Shows (X.select e.anc) (QMat.select e.anc * z) x where
  legal := h.legal.select e
  weighs := h.weighs.restrict he
  link := by rw [link_restrict, h.link]
  complete := by
    obtain ⟨K,_,f,Y,v,hf,hy,hw,hx⟩ := h.complete
    refine ⟨K,inferInstance,(e.pad K).trans f,_,v,?_,hy.select (e.pad K),
      hw.restrict (he.pad K),?_⟩
    · exact congrArg (fun u => e.trans u) hf
    · rw [hx]
      change _ = (QMat.select ((e.pad K).anc.trans f.anc)).adj * (_ : QCol (J ⊕ K))
      rw [sel_mul_trans, e.select_pad K]
      hmat

lemma iso {d : Ctx P} (k : c.Iso d) :
    d.Shows X z ((QMat.select k.anc).adj * x) where
  legal := h.legal
  weighs := h.weighs.iso k
  link := by
    have hd : d.P.floor.select k.anc = c.P.floor :=
      (k.seen_eq h.weighs.pos (.refl _)).trans (HMat.select_id _)
    have ha : c.incl.anc.trans k.anc = d.incl.anc := congrArg PinEmb.anc k.comm
    rw [← h.link, Ctx.link, Ctx.link, ← ha, sel_mul_trans, ← hd]
    hmat
  complete := by
    obtain ⟨K,_,f,Y,v,hf,hy,hw,hx⟩ := h.complete
    refine ⟨K,inferInstance,f.trans k.toPinEmb,Y,v,
      (congrArg (fun u => u.trans k.toPinEmb) hf).trans k.comm,
      hy,hw.iso ⟨k.toIso,rfl⟩,?_⟩
    rw [hx]
    change _ = (QMat.select (f.anc.trans k.anc)).adj * (_ : QCol (I ⊕ K))
    rw [sel_mul_trans, QMat.adj_mul, QMat.mul_assoc]

end Shows
end Ctx

lemma zero_of_afterLink (hx : X.PosDef) (hr : (R.res X).PosDef) {z}
    (h : R.afterLink X z = 0) : z = 0 := by
  let u := X⁻¹.mat * z
  have hu : X.mat * u = z := by unfold u; rw [ ← QMat.mul_assoc, hx.mul_inv, QMat.one_mul]
  rw [← hu, R.afterLink_mat_mul hx hr] at h
  have hv := congrArg (fun w : QCol I => (R.after X)⁻¹.mat * w) h
  rw [← QMat.mul_assoc, (R.after_pos hx hr).inv_mul, QMat.one_mul, QMat.mul_zero] at hv
  rw [← hu, hv, QMat.mul_zero]

namespace PinSplit

def padMore (t : PinSplit P R Q) (K : Type) [Fintype K] :
    PinSplit (P.map (.inl : I ↪ I ⊕ K)) (R.map .inl) (Q.map .inl) where
  left := t.left.pad K
  right := t.right.pad K
  left_anc := by
    change t.left.anc.sumMap _ = _
    rw [t.left_anc]
    ext (i | k) <;> rfl
  right_anc := by
    change t.right.anc.sumMap _ = _
    rw [t.right_anc]
    ext (i | k) <;> rfl
  pin := t.pin

namespace Pair
variable {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}
    (b : t.Pair α c d)
include b

omit b in
lemma res_pad (hc : c.Weighs X) :
    (R.map c.incl.anc).res c.P.floor = R.res X := by
  rw [R.res_map, ← hc.seen]
  rfl


lemma link_after (hc : c.Weighs X) (hr : (R.res X).PosDef) (x) :
    d.link ((QMat.select b.anc).adj * x) = R.afterLink X (c.link x) := by
  have he : d.P.floor.select b.anc = (R.map c.incl.anc).after c.P.floor :=
    b.adds.seen_full ((b.pos_iff hc).mpr hr)
  have hp : ((R.map c.incl.anc).res c.P.floor).PosDef := by rw [res_pad hc]; exact hr
  rw [Ctx.link, ← b.incl_anc, sel_mul_trans, Ctx.link]
  have ha : X = c.P.floor.select c.incl.anc := hc.seen.symm
  rw [ha, ← R.afterLink_map, Pins.afterLink_mat_mul _ (show c.P.floor.PosDef from hc.pos.inv) hp, ← he]
  hmat

lemma quad_after (hc : c.Weighs X) (hr : (R.res X).PosDef) (x) :
    d.P.floor.quad ((QMat.select b.anc).adj * x) =
      c.P.floor.quad x + (R.res X)⁻¹.quad (R.mat.adj * c.link x) := by
  have he : d.P.floor.select b.anc = (R.map c.incl.anc).after c.P.floor :=
    b.adds.seen_full ((b.pos_iff hc).mpr hr)
  have hp : ((R.map c.incl.anc).res c.P.floor).PosDef := by rw [res_pad hc]; exact hr
  have e : (R.map c.incl.anc).mat = (QMat.select c.incl.anc).adj * R.mat := rfl
  calc
    _ = (d.P.floor.select b.anc).quad x := by hmat
    _ = _ := by
      rw [he, Pins.quad_after _ (show c.P.floor.PosDef from hc.pos.inv) hp, res_pad hc, Ctx.link, e]
      hmat

lemma shows_after {z x} (h : c.Shows X z x) (hr : (R.res X).PosDef) :
    d.Shows (R.after X) (R.afterLink X z) ((QMat.select b.anc).adj * x) where
  legal := t.legal_after h.legal hr
  weighs := b.weighs_after h.weighs hr
  link := by rw [b.link_after h.weighs hr, h.link]
  complete := by
    obtain ⟨K,_,f,Y,v,hf,hy,hw,hx⟩ := h.complete
    let l : I ↪ I ⊕ K := .inl
    let g := d.incl.extendFrom l (f.anc.trans b.anc)
      (show ((P.mapEmb l).trans f).anc.trans b.anc = _ by rw [hf, b.incl_anc])
    have pair : (t.padMore K).Pair α ⟨c.toDesk,f⟩ ⟨d.toDesk,g⟩ := by
      refine ⟨b.toEmb, b.anc_surj, PinEmb.ext ?_ ?_, b.split, b.colors⟩
      · change _ = (t.padMore K).left.anc.trans _
        rw [(t.padMore K).left_anc]
        rfl
      · change (((P.mapEmb l).trans f).trans b.toPinEmb).pin =
          (t.left.trans d.incl).pin
        rw [hf, b.comm]
    have he : Y.select l = X := by
      rw [← hw.seen, ← Desk.seen_trans]
      change c.seen ((P.mapEmb l).trans f).anc = X
      rw [hf, h.weighs.seen]
    have hp : ((R.map l).res Y).PosDef := by rw [R.res_map, he]; exact hr
    refine ⟨K,inferInstance,g,_,v,PinEmb.ext ?_ rfl, (t.padMore K).legal_after hy hp,
      pair.weighs_after hw hp, ?_⟩
    · change ((P.mapEmb l).trans f).anc.trans b.anc = _
      rw [hf, b.incl_anc]
    · rw [hx, show g.anc = f.anc.trans b.anc from rfl, sel_mul_trans, QMat.adj_mul, QMat.mul_assoc]

end Pair
end PinSplit
end OAI.NumberTheory.BSD.RADCOM.C10

end

/-!
## Achieving pure-query rates
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh}
local notation "Idx" => NW × ℕ
local notation "u₀" => (NW.ul : Filter NW)
local notation "flt " μ:arg => (NW.total μ : Filter (NW × ℕ))

variable [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

section
variable {I : Type} [Finite I]

def wave (x : QCol I) (j : ℕ) : I → Pulse :=
  fun k => Pulse.make (x k ()) j

def hz (G : QGroup) (x : QCol I) : I → Cfg G NW :=
  fun k => .H (x k ())

lemma probe_hz (x : QCol I) : Cfg.probe NW.ul (hz G x) = x := QMat.ext fun _ _ => rfl

lemma pulseCol_wave (x : QCol I) (j) : pulseCol (wave x j) = x := QMat.ext fun _ _ => rfl

lemma wave_comp {J : Type} [Fintype J] (x : QCol J) (j) (f : I → J) :
    wave x j ∘ f = wave (QMat.select f * x) j := by
  funext k
  rw [wave, Function.comp_apply, wave, QMat.select_mul_apply]

end

def pool (d : Desk) (x : QCol d.I) : Pool W where
  x i := d.board (r.kit i)
  k i := r.zone d i.1 (wave x i.2)
  shift i := r.shift d i.1 (wave x i.2)

variable [UPTheory] (μ : Ultrafilter ℕ)


/-- Rate achieved with recovery witnesses. -/
def Ach (d : Desk) (x : QCol d.I) (Y : r.limit.N.Ob) (V : r.limit.N.Cut) (g : ℝ) : Prop :=
  ∀ ⦃y⦄, UP.RepOb y Y → ((r.pool d x).times y).Has μ V g

section
variable [FreeUl μ] [r.Good]

lemma tendsto_query_wave {I : Type} [Fintype I] (x : QCol I) (i) (t) (A : Atom I) :
    Tendsto (fun j => r.query i t A (wave x j)) μ
      (𝓝 (W.νη.cut ((r.kit i).atom t A))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := r.tendsto_query_H μ (q := hz G x) (fun _ => trivial) i t A
  refine ((tendsto_const_nhds (x := len ((r.kit i).atom t A))).sub h).congr ?_ |>.mono_right ?_
  · intro j
    rw [Cut.dist_eq, d1_of_le (r.query_le ..), W.νη.len_cut (W.νη.dom_all _) ((r.kit i).atom_le t A)]
    rfl
  · rw [sub_self]

lemma pool_stable [r.Moments] {d : Desk} (hd : d.P.base.PosDef) (x : QCol d.I) :
    (r.pool d x).Stable μ (d.board r.limit) (d.core r.limit) where
  rep := r.rep_desk d
  shadow := by
    refine ⟨_, r.rep_core d, .of_forall fun _ => d.core_le _, .of_forall fun i => ?_⟩
    rw [d.core_eq]
    exact r.tendsto_query_wave μ x ..
  le i := (r.zone_code d _ _).reg.le
  sound {y} hy := by
    let p := (r.pool d x).times y
    have hf (i) : (p.D i).FullOn (p.k i) := r.testD_full ..
    have h := r.toDev μ d hd (hz G x) hy
    exact ⟨hf, fun hv => ⟨_, h, hv.mono fun i hi => deg_le_dev (hf i) hi⟩,
      .of_tendsto (tendsto_deg_zero hf h)⟩

end

variable {r μ} {d d' : Desk} {x : QCol d.I}
    {Y Z : r.limit.N.Ob} {V A : r.limit.N.Cut} {g h : ℝ}

lemma ach_of {y} (hy : UP.RepOb y Y) (hv : ((r.pool d x).times y).Has μ V g) :
    r.Ach μ d x Y V g :=
  fun _ hy' => (Pool.sub_times hy hy').move hv

omit [UPTheory] in
lemma times_assoc (p : Pool W) (y z : NW → W.N.Ob) :
    (p.times y).times z = p.times (fun i => y i * z i) := by
  simp [Pool.times, mul_assoc, W.νη.ob_mul, Ob.full_mul]


namespace Ach

lemma weaken (hv : r.Ach μ d x Y V g) (le : h ≤ g) : r.Ach μ d x Y V h :=
  fun _ hy => (hv hy).weaken le

lemma amp (hv : r.Ach μ d x Y V g) (Z : r.limit.N.Ob) :
    r.Ach μ d x (Y * Z) (V * Z.full) (g * Z.rk) := by
  obtain ⟨_,hy⟩ := UP.RepOb.exists_rep Y
  obtain ⟨_,hz⟩ := UP.RepOb.exists_rep Z
  apply ach_of (hy.mul hz)
  rw [← times_assoc]
  exact (hv hy).times hz

variable [FreeUl μ] [r.Good] [r.Moments] (hd : d.P.base.PosDef)
include hd

lemma top : r.Ach μ d x Y (d.core r.limit * Y.full) 0 :=
  fun _ hy => ((r.pool_stable μ hd x).sound hy.fits).top
    ((r.pool_stable μ hd x).shadow.times hy)

lemma bot : r.Ach μ d x Y ⊥ 0 :=
  fun _ hy => ((r.pool_stable μ hd x).sound hy.fits).bot

lemma inf (hv : r.Ach μ d x Y V g) (ha : r.Ach μ d x Y A h) :
    r.Ach μ d x Y (V ⊓ A) (g+h) :=
  fun _ hy => (((r.pool_stable μ hd x).sound hy.fits).inf_sup (hv hy) (ha hy)).1

lemma sup (hv : r.Ach μ d x Y V g) (ha : r.Ach μ d x Y A h) :
    r.Ach μ d x Y (V ⊔ A) (g+h) :=
  fun _ hy => (((r.pool_stable μ hd x).sound hy.fits).inf_sup (hv hy) (ha hy)).2

lemma map (hv : r.Ach μ d x Y V g) {f} (hf : f :ₒ Y ⟶ Z) :
    r.Ach μ d x Z (((d.board r.limit).id * f).map V) g := by
  obtain ⟨_,hy⟩ := UP.RepOb.exists_rep Y
  exact fun _ hz => (r.pool_stable μ hd x).image hy hz hf (hv hy)

lemma retag (e : d.Iso d') {x' : QCol d'.I}
    (hv : r.Ach μ d (QMat.select e.anc * x') Y V g) :
    r.Ach μ d' x' Y ((e.retag r.limit * Y.id).map V) g := by
  intro y hy
  exact Pool.Carrier.has_image
    ⟨_,(r.rep_desk_retag e).mul hy.id,
      .of_forall fun _ => (e.retag_on _).mul ⟨rfl,rfl⟩, by
        refine .of_forall fun i => ?_
        simp only [Pool.times, pool]
        rw [W.νη.arr_mulT, W.νη.arr_idT, r.zone_iso e _ (wave x' _), wave_comp,
          Arr.map_mul_id _ le_rfl]
        rw [W.νη.src_arr, (e.retag_on _).src]
        exact (r.zone_code ..).reg.le, by
        funext i
        simp only [Pool.times, pool]
        rw [r.shift_iso e hd _ (wave x' _), wave_comp]⟩
    ((r.pool_stable μ hd _).sound hy.fits)
    ((r.pool_stable μ (e.pos_iff.mp hd) _).sound hy.fits) (hv hy)

end Ach

end OAI.NumberTheory.BSD.RADCOM.C10.Room

end

/-!
## Tracking degree losses

* Change of pool through installation.
* High bound by negative finite pressure cost, within fresh presentations.
-/

section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh}
local notation "Idx" => NW × ℕ
local notation "u₀" => (NW.ul : Filter NW)
local notation "flt " μ:arg => (NW.total μ : Filter (NW × ℕ))

variable [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    [UPTheory] [r.Good]
    {I : Type} [Fintype I] {P Q R : Pins I} {X : HMat I} {z : QCol I}
    {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}

lemma zone_adds_le {d d' : Desk} {f : I ↪ d.I} (k : d.Adds d' f R α) (i p) :
    r.zone d' i p ≤
      r.zone d i (p ∘ k.anc) * (W.νη.ob ((r.kit i).plate R (pinTint α))).full := by
  let e := k.new.atom (pinTint α) (pinTint d'.paint)
  have he : e.Preserving := k.new.preserving_atom fun n => congrArg Sum.inl (k.paint_new n)
  have s : AuxSplit k.toEmb.atom e :=
    ⟨k.split, ⟨fun n => Empty.elim n, fun n => Empty.elim n⟩⟩
  have h := r.query_emb i d'.shade p k.toEmb.preserving_atom
  rw [Kit.boardRest_panel _ _ k.anc_surj s he, Kit.panel_pins, k.trans_shade] at h
  exact h


variable (μ : Ultrafilter ℕ)

lemma sub_pair (b : t.Pair α c d) (hc : c.Weighs X) (hr : (R.res X).PosDef)
    (x : QCol c.I) (y) :
    ((r.pool d.toDesk ((QMat.select b.anc).adj * x)).times y).Sub
      ((r.pool c.toDesk x).times (fun i => (r.kit i).plate R (pinTint α) * y i))
      μ (r.limit.M (R.res X)⁻¹ (R.mat.adj * c.link x)) := by
  have hw (j) : wave ((QMat.select b.anc).adj * x) j ∘ b.anc = wave x j := by
    rw [wave_comp, ← QMat.mul_assoc, QMat.select_mul_adj b.anc.injective, QMat.one_mul]
  constructor
  · refine .of_forall fun i => ?_
    simp only [Pool.times, pool, b.board (r.kit i), mul_assoc]
  · refine .of_forall fun i => ?_
    simp only [Pool.times, pool]
    rw [W.νη.ob_mul (W.νη.dom_all _) (W.νη.dom_all _), Ob.full_mul, ← mul_assoc, ← hw i.2]
    exact mul_le_mul' (r.zone_adds_le b.adds ..) le_rfl
  · refine tendsto_const_nhds.congr fun i => ?_
    simp only [Pool.times, pool, shift, Kit.M, pulseCol_wave]
    rw [r.due_comp (f := b.anc) _ _ ⟨b.anc.injective,b.anc_surj⟩, hw,
      b.quad_after hc hr, mul_add, ← add_assoc, add_sub_cancel_left]
    rfl

variable {Y : r.limit.N.Ob} {x : QCol c.I} (h : c.Shows X z x)
    [r.Moments] [r.limit.PPLaw] [r.limit.PPRank] [r.limit.PPLL] [r.limit.RawPress]
include h

lemma pressure_shown {y} (hy : UP.RepOb y Y)
    {ι : Type} [Fintype ι] {p : Pens ι (Term r.limit P Y)}
    (hp : p.Nonneg) (t : ℝ) {us : ι → NW → W.N.Cut}
    (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c)) :
    Tendsto (fun i => (((r.pool c.toDesk x).times y).D i).P (realPens p.w us i.1) t)
      (NW.total μ) (𝓝 (len (c.core r.limit) * r.limit.W X z p t)) := by
  obtain ⟨K,_,f,S,v,hf,hs,hw,hx⟩ := h.complete
  let c' := Ctx.mk c.toDesk f
  let e := P.mapEmb (.inl : I ↪ I ⊕ K)
  let u := (QMat.select (Sum.inr : K → I ⊕ K)).adj * v
  have ec : c'.restrict e = c := congrArg (Ctx.mk c.toDesk) hf
  have eqX : S.select e.anc = X := by
    rw [← hw.seen, ← Desk.seen_trans]
    change c.seen (e.trans f).anc = _
    rw [hf, h.weighs.seen]
  have eqz : QMat.select e.anc * (S.mat * u) = z := by
    rw [← Ctx.link_of_weighs hw, ← Ctx.link_restrict]
    change QMat.select (e.trans f).anc * (c.P.floor.mat * ((QMat.select f.anc).adj * u)) = z
    rw [hf, show (QMat.select f.anc).adj * u = x from hx.symm]
    exact h.link
  rw [← eqX, ← eqz]
  apply r.toPressure μ (c := c') hs hw (q := hz G x) ((probe_hz x).trans hx)
    (e := e) Function.surjective_id _ hy.fits hy.eq hp
  · intro k
    rw [ec]
    exact hu k
  · change QMat.select Sum.inl * ((QMat.select Sum.inr).adj * v) = (0 : QCol I)
    hmat

lemma cost_high {y} (hy : UP.RepOb y Y) {U : Term r.limit P Y} {v}
    (hv : ((r.pool c.toDesk x).times y).Rep μ v (U.eval c))
    {t w : ℝ} (ht : 0 ≤ t + w) :
    High (flt μ) (((r.pool c.toDesk x).times y).degree v)
      (-(len (c.core r.limit) * U.F X z t w)) := by
  obtain ⟨u,hu,hl,hvu⟩ := hv.shadow
  let p := (r.pool c.toDesk x).times y
  let pen i := Pens.single (t+w) (W.νη.cut (u i))
  let m := len (c.core r.limit)
  let F := r.limit.W X z (.single (t+w) U) t
  have ht' : Tendsto (fun i => (p.D i).P (pen i.1) t) (flt μ) (𝓝 (m * F)) :=
    r.pressure_shown μ h hy ((Pens.single_nonneg _ U).mpr ht) t
      (us := fun _ => u) (fun _ => ⟨hl,hu.eq⟩)
  have ht₁ : Tendsto (fun i : Idx => (pen i.1).loss (v i)) (flt μ) (𝓝 0) := by
    refine fubiniOn.tendsto ?_ tendsto_const_nhds
    filter_upwards [hvu] with i hi
    simp only [pen, Pens.loss_single]
    simpa using (hi.gap (tendsto_const_nhds (x := W.νη.cut (u i)))).const_mul (t+w)
  have e : -(m * U.F X z t w) = m * F + 0 - t * len (U.eval c) := by
    rw [Term.F, h.weighs.len_eval h.legal]
    unfold m F; ring
  rw [e]
  refine ⟨_,(ht'.add ht₁).sub (hv.shadow.len.const_mul t),?_⟩
  filter_upwards [hv.regular] with i hi
  have hf : (p.D i).FullOn (p.k i) := r.testD_full ..
  exact le_sub_iff_add_le.mpr (sub_le_iff_le_add.mp (hf.pObj_le_P _ _ hi))

end OAI.NumberTheory.BSD.RADCOM.C10.Room

end

/-!
## Degree recovery

Interpret `BReached` in any fresh weighing presentation.
-/

section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh}
local notation "Idx" => NW × ℕ
local notation "u₀" => (NW.ul : Filter NW)
local notation "flt " μ:arg => (NW.total μ : Filter (NW × ℕ))

variable [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    [UPTheory] [r.Good]
    {I : Type} [Fintype I] {P Q R : Pins I} {X : HMat I} {z : QCol I}
    {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}
    (μ : Ultrafilter ℕ) [FreeUl μ] [r.Moments]
    {Y Z : r.limit.N.Ob}

private lemma ach_atom {B : Atom I} (hb : B.Clean)
    (hc : c.P.base.PosDef) {x} (hx : c.link x = 0) :
    r.Ach μ c.toDesk x (r.limit.panel B) (c.sectionCut r.limit c.incl.anc B) 0 := by
  let y i := (r.kit i).panel B
  let A := c.combine c.incl.anc B
  let j : c.toDesk.Joint c.incl.anc B A := c.joint _ _ (hb.sep _)
  let p := (r.pool c.toDesk x).times y
  have bd (i) : (r.kit i).board c.shade A = p.x i := j.board _
  let u i := (r.kit i).atom c.shade A
  let v (i : Idx) := r.query i.1 c.shade A (wave x i.2)
  apply ach_of (r.rep_panel B)
  change p.Has ..
  refine ⟨v, ⟨⟨u, r.rep_atom .., .of_forall fun i => ?_,
    .of_forall fun i => r.tendsto_query_wave μ x ..⟩, .of_forall fun i => ?_⟩, ?_⟩
  · rw [← bd]
    exact (r.kit i).atom_le ..
  · rw [Pool.reg_iff, ← bd]
    refine ⟨(r.query_code ..).reg, ?_⟩
    have h := r.query_emb i.1 c.shade (wave x i.2) j.desk_colors
    rw [Kit.boardRest_panel _ _ Function.surjective_id j.auxSplit j.atom_colors] at h
    exact h
  · rw [low_iff]
    intro g hg
    refine NW.total_of_all μ fun k => ?_
    have ho := Moments.orth (r := r) hc B (f := c.incl.anc)
      (σ := fun m => pulseSeq (hz G x m) k) (by rw [sigCol_pulseSeq, probe_hz]; exact hx)
      g hg
    filter_upwards [ho] with i hi
    let l := (i,k i)
    change g < W.deg (p.x i).widen (v l) + p.shift l * len (v l)
    rw [← bd]
    exact hi

private lemma ach_form {c : Ctx (Pins.empty I)} (hc : c.P.base.PosDef) {x}
    (hx : c.link x = 0) {u} (hu : PP.Form r.limit Y u) :
    r.Ach μ c.toDesk x Y (u c) 0 := by
  induction hu using PP.Form.induction with
  | sectionCut B hb => exact r.ach_atom μ hb hc hx
  | inf _ _ ih ih' => intro _ hy; simpa only [Pi.inf_apply, add_zero] using ih.inf hc ih' hy
  | sup _ _ ih ih' => intro _ hy; simpa only [Pi.sup_apply, add_zero] using ih.sup hc ih' hy
  | amp Z _ ih => intro _ hy; simpa only [zero_mul] using ih.amp Z hy
  | map hf _ ih => exact ih.map hc hf


variable [r.limit.PPLaw]

lemma ach_zero {x} (hc : c.Weighs X) (hx : c.link x = 0) (U : Term r.limit P Y) :
    r.Ach μ c.toDesk x Y (U.eval c) 0 := by
  obtain ⟨v,hv,eq⟩ := U.represented.formula c.colors
  obtain ⟨c',⟨b⟩⟩ := (PinSplit.all P).exists_pair_left (d := c) (α := c.colors) rfl
  have hc' := b.weighs_before hc
  have hr := (b.pos_iff hc').mp hc.pos
  let x' := QMat.select b.anc * x
  have ex : (QMat.select b.anc).adj * x' = x := by
    rw [show x' = QMat.select b.anc * x from rfl, ← QMat.mul_assoc, sel_adj_mul b.anc_surj,
      QMat.one_mul]
  have hx' : c'.link x' = 0 := zero_of_afterLink hc'.posDef hr
    (by rw [← b.link_after hc' hr, ex, hx])
  have h := r.ach_form μ hc'.pos hx' hv
  rw [eq _ _ b] at h
  intro y hy
  have hsub := r.sub_pair μ b hc' hr x' y
  rw [ex, hx', QMat.mul_zero, Kit.M, HMat.quad_zero, mul_zero] at hsub
  have hy' := (r.rep_plate P (pinTint c.colors)).mul hy
  exact hsub.clamp ((r.pool_stable μ hc.pos x).sound hy.fits)
    ((r.pool_stable μ hc'.pos x').sound hy'.fits)
    ((r.pool_stable μ hc.pos x).shadow.times hy) (h hy') (U.represented.bound c)

private lemma ach_of_iso {c' : Ctx P} (e : c.Iso c') (hc : c.P.base.PosDef)
    {U : Term r.limit P Y} {g : ℝ} {x : QCol c.I}
    (h : r.Ach μ c'.toDesk ((QMat.select e.anc).adj * x) Y (U.eval c')
      (len (c'.core r.limit) * g)) :
    r.Ach μ c.toDesk x Y (U.eval c) (len (c.core r.limit) * g) := by
  have he : QMat.select e.symm.anc = (QMat.select e.anc).adj := by
    have ha : e.symm.anc.trans e.anc = .refl _ :=
      congrArg PinEmb.anc e.symm_trans_toPinEmb
    calc
      _ = QMat.select e.symm.anc * (QMat.select e.anc * (QMat.select e.anc).adj) := by
        rw [QMat.select_mul_adj e.anc.injective, QMat.mul_one]
      _ = _ := by rw [← QMat.mul_assoc, ← sel_mul_trans, ha, select_emb_refl, QMat.one_mul]
  rw [← he] at h
  rw [U.represented.equivariant e.symm, ← e.symm.map_core r.limit,
    (e.symm.retag_iso r.limit).mono.len_map (by rw [Desk.Iso.src_retag]; exact Desk.core_le ..)]
  exact h.retag (e.pos_iff.mp hc) e.symm.toIso

variable
    [r.limit.RankLaw] [r.limit.PPRank] [r.limit.PPLL] [r.limit.RawPress]

/-- The exit step. -/
private lemma ach_exit (b : t.Pair α c d)
    {x} (hc : c.Shows X z x) (hr : (R.res X).PosDef)
    {U : Term r.limit Q Y} {g}
    (hu : r.Ach μ d.toDesk ((QMat.select b.anc).adj * x) Y
      (U.eval d) (len (d.core r.limit) * g))
    {f : r.limit.N.Arr} (hf : f :ₒ r.limit.plate R (pinTint α) * Y ⟶ Z)
    (K : Term r.limit Q Y) {V : Term r.limit P Z}
    (kernel : K.demote t α = U.demote t α ⊓
      (⊥ : Term r.limit P Z).comap _ f)
    (image : V = (U.demote t α).map _ f)
    {w : ℝ} (hw : 0 ≤ w) :
    r.Ach μ c.toDesk x Z (V.eval c)
      (len (c.core r.limit) *
        ((R.res X).det ^ r.limit.a * (g + K.F (R.after X) (R.afterLink X z) w w) -
          r.limit.M (R.res X)⁻¹ (R.mat.adj * z) * V.rk X)) := by
  have hd := b.shows_after hc hr
  let F := (c.board r.limit).id * f
  have hv : V.eval c = F.map (U.eval d) := by
    rw [image, Term.eval_map _ _ hf, b.eval_demote]
  have hk : K.eval d = U.eval d ⊓ F.ker := by
    rw [← b.eval_demote, kernel, Term.eval_inf, Term.eval_comap _ _ hf, Term.eval_bot,
      Arr.comap_bot, ← inf_assoc, inf_eq_left.mpr (Term.eval_le ..), b.eval_demote]
  have balance : len (U.eval d) = len (c.core r.limit) * V.rk X + len (K.eval d) := by
    rw [← hc.weighs.len_eval hc.legal, hv, hk, F.len_map_add]
    rw [← b.eval_demote U]
    unfold F
    rw [Arr.src_mul, hf.src, Ob.full_mul]
    exact (Term.eval_le ..).trans (mul_le_mul' (Desk.core_le ..) le_rfl)
  obtain ⟨y,hy⟩ := UP.RepOb.exists_rep Y
  have hs := r.sub_pair μ b hc.weighs hr x y
  rw [hc.link] at hs
  obtain ⟨u,hu,huLow⟩ := hu hy
  intro y' hy'
  obtain ⟨k,hkRep,hku,hout⟩ := (r.pool_stable μ hc.weighs.pos x).image_kernel
    ((r.rep_plate _ _).mul hy) hy' hf (hs.up hu) (hs.low hu huLow)
  rw [← hk] at hkRep
  have hkPost := hs.restrict hkRep ((hku.and hu.regular).mono fun _ h => h.1.trans h.2.2)
  have hhi := r.cost_high μ hd hy hkPost (add_nonneg hw hw)
  have out := hout _ (hs.high hkPost hhi)
  rw [balance, b.len_core r.limit hc.weighs hr] at out
  rw [hv]
  refine out.weaken (le_of_eq ?_)
  ring

theorem ach_reached {U : Term r.limit P Y} {g}
    (h : U.BReached X z g) {x} (hc : c.Shows X z x) :
    r.Ach μ c.toDesk x Y (U.eval c) (len (c.core r.limit) * g) := by
  induction h with
  | zero =>
    rw [mul_zero]
    exact r.ach_zero μ hc.weighs hc.link _
  | weaken _ le ih =>
    exact (ih hc).weaken (mul_le_mul_of_nonneg_left le (Cut.len_nonneg _))
  | congr _ eq ih =>
    rw [← (hc.weighs.eval_eq hc.legal _ _).mpr (sub_eq_zero.mpr eq)]
    exact ih hc
  | amp _ Z ih =>
    rw [Term.eval_amp, ← mul_assoc]
    exact (ih hc).amp Z
  | map _ hf ih =>
    rw [Term.eval_map _ _ hf]
    exact (ih hc).map hc.weighs.pos hf
  | lift _ free cov link ih =>
    rw [Term.eval_lift]
    have hs := hc.restrict free
    rw [cov, link] at hs
    exact ih hs
  | exit t α _ pos hf K kernel image hw ih =>
    obtain ⟨_,_,⟨b⟩,⟨e⟩⟩ := t.exists_pair_iso_left α c
    apply r.ach_of_iso μ e hc.weighs.pos
    exact r.ach_exit μ b (hc.iso e) pos (ih (b.shows_after (hc.iso e) pos)) hf K kernel image hw

private lemma cost_reached (hx : P.Legal X) {U : Term r.limit P Y} {g}
    (h : U.BReached X z g) {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    U.F X z t w ≤ -g := by
  have hex : ∃ (c : Ctx P) (x : QCol c.I), c.Shows X z x := by
    obtain ⟨d,hd⟩ := (hx.eventually_aug z).exists
    obtain ⟨c,hc⟩ := hd.exists_ctx r.limit
    have hz : QMat.select (Sum.inl : I → I ⊕ Unit) * sigCol (Kit.unitSig I) = 0 := by
      rw [Kit.sigCol_unitSig]
      classical
      exact QMat.ext fun _ () => by simp [QMat.unitCol_apply]
    have he := Ctx.shows_of hd hc (e := P.mapEmb .inl) Function.surjective_id hz
    have he' : ((P.mapEmb (.inl : I ↪ I ⊕ Unit)).anc : I → I ⊕ Unit) = Sum.inl := rfl
    rw [he', (Kit.unitSig_aug ..).1, (Kit.unitSig_aug ..).2] at he
    exact ⟨_, _, he⟩
  obtain ⟨c,x,hc⟩ := hex
  obtain ⟨_,hy⟩ := UP.RepOb.exists_rep Y
  obtain ⟨v,hv,lo⟩ := r.ach_reached NW.f h hc hy
  have hi := r.cost_high NW.f hc hy hv (add_nonneg ht hw)
  apply le_of_mul_le_mul_left _ (hc.weighs.pos_core r.limit)
  linarith only [lo.le hi]

private lemma seq : r.Seq where
  zLen μ _ := r.toLen μ
  zDev μ _ := r.toDev μ
  zLen_H μ _ := r.toLen_H μ
  zPressure μ _ := r.toPressure μ
  zStar := r.toStar
  zWitness μ _ := by
    intro I₀ I _ _ P₀ P c X hx hc q x hq e he hz Y y hy hY hh U g h
    have hs := Ctx.shows_of hx hc he hz
    rw [← hq] at hs
    let p := (r.pool c.toDesk (Cfg.probe NW.ul q)).times y
    have hd (i : Idx) : r.zDeg c.toDesk q i (y i.1) = p.D i := by
      rw [zDeg, zCut, zShift, show (fun k => (q k).pulse i.1 i.2) = wave (Cfg.probe NW.ul q) i.2
        from funext fun k => Cfg.pulse_eq_of_isH _ NW.ul (hh k) ..]
      rfl
    simp_rw [hd]
    obtain ⟨v, ⟨⟨u,hu,hl,hvu⟩,hv⟩,lo⟩ := r.ach_reached μ h hs ⟨hy,hY⟩
    refine ⟨u,v,⟨hl,hu.eq⟩,?_,hv,hvu.mono (fun _ hi => tendsto_iff_dist_tendsto_zero.mp hi),
      low_iff.mp lo⟩
    filter_upwards [hl,hvu,fubiniOn.eventually.mp hv] with i hi hj hk
    exact reflect_cut hi (by simp only [Pool.times, Ob.full_mul]; exact mul_le_mul' (Desk.core_le ..) le_rfl)
      (le_of_tendsto hj (hk.mono fun _ hk => hk.2.trans (r.domain_le ..)))

end OAI.NumberTheory.BSD.RADCOM.C10.Room

namespace OAI.NumberTheory.BSD.RADCOM.C10.Room

public theorem recoveryStep : RecoveryStep where
  recovery _ _ r := ⟨r.seq, Kit.starLaw_of_raw (fun hx _ _ _ h => r.cost_reached hx h)⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Room

end
