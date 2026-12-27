module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Joint

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Sample

/-!
# Convergence of quadrature images
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

open Topology Cyc Layer
open scoped RankMetric

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {V : C}

namespace Basin
variable (B : Basin p V) {E : Cut Seam} {U : Subobject V}
variable {h k : EdgeProfile p}


local notation "Teems" => Cyc.Teems atTop

variable {P Q : ℕ → Flotilla p}

private lemma lace (hp : Teems P h) (hq : Teems Q k) (e : Strict h k)
    (onQ : ∀ᶠ j in atTop, (P j).In k.support) :
    ∀ᶠ j in atTop, ran (B.φ (opus (Q j))) ≤ ran (B.φ (opus (P j))) := by
  obtain ⟨n,a,-,cuts,-⟩ := B.prism
  let q := Ideal.Quotient.mk (RingHom.ker B.φ)
  filter_upwards [hp.interlace hq e onQ n a] with j hj
  have d := hj _ ((amb p).map q) cuts.zeroP cuts.zeroX
  rw [←Flotilla.map_product, ←Flotilla.map_product] at d
  have d' : B.φ (opus (P j)) ∣ B.φ (opus (Q j)) :=
    map_dvd (Ideal.Quotient.lift _ B.φ (fun _ e => e)) d
  obtain ⟨_,r⟩ := d'
  rw [r]
  exact ran_mul ..

variable {B} (F : B.Frame E U)

include F in
private lemma swell {s} (m : MeasurableSet s)
    (cov : h.Covers E.val s) (st : Strict h k) (hp : Teems P k) :
    ∀ᶠ j in atTop, net (B.ev s) (ran (B.φ (opus (P j)))) ≤ U := by
  obtain ⟨l,a,b⟩ := st.between
  obtain ⟨A,ha⟩ := (Cyc.Chart.stable_profile l).exists
  obtain ⟨u,hu⟩ := exists_seq_sample ha
  refine ((B.lace ((Cyc.Chart.teems ha false).comp hu) hp b ?_).and
    (hu.eventually (F.over m cov a ha))).mono ?_
  · filter_upwards [hu.eventually (A.eventually_on l)] with j hs
    exact Flotilla.in_mono _ (Cyc.Chart.fleet_in ha hs false) (EdgeProfile.support_mono b.le)
  · rintro j ⟨le,hi⟩
    refine (net_mono _ le).trans ?_
    rw [net_ran,(B.comm _ s).eq,opus,Cyc.Chart.product_fleet]
    exact hi

private def shiftUp (h k : EdgeProfile p) : EdgeProfile p where
  toFun x := h x + k x
  nonneg' x := add_nonneg (h.nonneg x) (k.nonneg x)
  loc' := h.loc.add k.loc
  compact' := (h.compact.union k.compact).of_isClosed_subset
    (((h.loc.add k.loc) {0}).isClosed_compl)
    (Function.support_add ..)

private def shave (h k : EdgeProfile p) : EdgeProfile p where
  toFun x := max (h x - k x) 0
  nonneg' _ := le_max_right ..
  loc' := (h.loc.sub k.loc).comp (max · 0)
  compact' := h.compact.of_isClosed_subset
    ((((h.loc.sub k.loc).comp (max · 0)) {0}).isClosed_compl)
    (fun _ hx e => hx (max_eq_right (sub_nonpos.mpr (e.le.trans (k.nonneg _)))))

include F in
private lemma ebb {s} (m : MeasurableSet s) (lo : Below h E s)
    (st : Strict k h) {g t} (hp : Teems P g) (hq : Teems Q t)
    (ord : Strict g (shiftUp t k))
    (sup : ∀ᶠ j in atTop, (P j).In (shiftUp t k).support) :
    ∀ᶠ j in atTop, net (B.φ (opus (Q j)) * B.ev s) U ≤ ran (B.φ (opus (P j))) := by
  obtain ⟨A,ha⟩ := (Cyc.Chart.stable_profile k).exists
  obtain ⟨u,hu⟩ := exists_seq_sample ha
  have q := hq.add ((Cyc.Chart.teems ha false).comp hu) (u := shiftUp t k) (fun _ => rfl)
  filter_upwards [B.lace hp q ord sup, hu.eventually (F.under m lo st ha)] with j le lower
  rw [net_mul]
  refine (net_mono _ lower).trans (le_trans ?_ le)
  unfold opus
  rw [net_ran,Flotilla.add_product,Cyc.Chart.product_fleet,map_mul]

private lemma shave_eq (h k : EdgeProfile p) (g) : shave h k g = max (h g - k g) 0 := rfl

private def Passes (U : Subobject V) (a b : End V) :=
  net b (ran a) ≤ U ∧ net b U ≤ ran a

variable {c : ℝ} {d : Finset ℤ} {hE : E.val.Compact}

include F in
private lemma pointwise (hc : 0 < c) (z : Pair p)
    (hd : (target hE z).support ⊆ shelf p d)
    (hp : Teems P (target hE z)) (bd : ∀ᶠ j in atTop, (P j).In (shelf p d))
    (hq : Teems Q ((plate p d).scale (3*c))) :
    ∀ᶠ j in atTop,
      Passes U (B.φ (opus (P j))) (B.φ (opus (Q j)) * B.ev (cell (mapTile hE hc) z)) := by
  let t := mapTile (p := p) hE hc
  let s := cell t z
  let h r := (plate p d).scale r
  let k r := shave (t z) (h r)
  have m : MeasurableSet s := t.measurableSet_fiber _
  have sheet g (hg : 0 < t z g) : g.deg ∈ d := hd (tile_support hc z hg.ne')
  have val {g : WeilGroup p} (hg : g.deg ∈ d) {r} (hr : 0 ≤ r) : h r g = r := by
    rw [EdgeProfile.scale_apply _ hr,plate_apply,_root_.ite_eq_left hg,mul_one]
  unfold Passes
  rw [eventually_and]
  constructor
  · have cov : (t z).Covers E.val s :=
      .of_forall fun x (e : t x = t z) => by rw [←e]; exact tile_lo hc x
    have st : Strict (t z) (shiftUp (h (3*c)) (target hE z)) := by
      intro g hg
      change _ < h (3*c) g + _
      rw [val (sheet _ ((t z).mem_support.mp hg)) (by positivity)]
      linarith [show t z g ≤ _ from tile_hi (hE := hE) hc z g]
    filter_upwards [swell F m cov st (hq.add hp fun _ => rfl)] with j hj
    rw [←(B.comm ..).eq,net_mul,net_ran]
    rw [opus, Flotilla.add_product,map_mul] at hj
    exact hj
  · refine ebb F m (h := k c) (k := k (2*c)) ?_ ?_ hp hq ?_ ?_
    · refine .of_forall fun x (e : t x = t z) g => ?_
      rw [shave_eq]
      refine max_le (sub_le_iff_le_add.mpr ?_) ((target hE x).nonneg _)
      rcases le_or_gt (t z g) 0 with a|a
      · exact a.trans (add_nonneg ((target hE x).nonneg _) ((h c).nonneg _))
      rw [val (sheet _ a) hc.le,←e]
      exact tile_hi hc x _
    · intro g hg
      rw [EdgeProfile.mem_support,shave_eq,lt_max_iff] at hg
      have b := hg.resolve_right (lt_irrefl _)
      have hg := sheet g (by linarith [(h (2*c)).nonneg g])
      rw [shave_eq,max_eq_left b.le,shave_eq,val hg (by positivity),val hg hc.le]
      exact (show t z g - 2*c < t z g - c by linarith).trans_le (le_max_left ..)
    · intro g hg
      change _ < h (3*c) g + k (2*c) g
      rw [shave_eq,val (hd hg) (by positivity),val (hd hg) (by positivity)]
      linarith [show target hE z g ≤ t z g from tile_lo hc z g,le_max_left (t z g - 2*c) 0]
    · filter_upwards [bd] with j hj
      refine Flotilla.in_mono _ hj (fun g hg => ?_)
      rw [EdgeProfile.mem_support]
      change 0 < h (3*c) g + _
      rw [val hg (by positivity)]
      exact add_pos_of_pos_of_nonneg (by positivity) (EdgeProfile.nonneg ..)

end Basin

lemma local_cell (B : Basin p V) {W : Type*} (t : SimpleFunc (Pair p) W) :
    ∀ᶠ e in B.ev.localFilter, e.s ⊆ cell t e.x := by
  let : Countable (Set.range t) := t.finite_range.countable
  refine B.ev.eventually_local (fun i : Set.range t => t.measurableSet_fiber i.val) ?_ ?_
  · exact mem_of_superset univ_mem fun z _ => Set.mem_iUnion.mpr ⟨⟨_,z,rfl⟩,rfl⟩
  · exact fun _ e h _ m => Eq.trans (h m) (Eq.symm (h e.mem))

namespace Basin
variable (B : Basin p V) {E : Cut Seam} {U : Subobject V}
variable {B} (F : B.Frame E U)

private lemma restrict_pass {a b a' : End V} {s t} (ms : MeasurableSet s)
    (sub : t ⊆ s)
    (h : Passes U a (b * B.ev s))
    (e : a' * B.ev t = a * B.ev t)
    (ca : Commute (B.ev t) a) (ca' : Commute (B.ev t) a')
    (cb : Commute (B.ev t) b) :
    Passes U a' (b * B.ev t) := by
  have w : b * B.ev t = b * B.ev s * B.ev t := by rw [mul_assoc,B.ev.mul_of_subset' sub ms]
  have align : net (B.ev t) (ran a') = net (B.ev t) (ran a) := by
    rw [net_ran,net_ran,ca'.eq,e,ca.eq]
  constructor
  · rw [w,net_mul,align]
    exact (net_mono _ (net_commute ca)).trans h.1
  · rw [w,←(cb.mul_right (B.ev.commute ..)).eq,net_mul]
    refine (net_mono _ h.2).trans ?_
    rw [←align]
    exact net_commute ca'

variable [Length.Complete C]
include F

private lemma price {f} (hf : Low (p := p) f) (b : Bi p) {W : Type*}
    (t : SimpleFunc (Pair p) W) {s} (m : MeasurableSet s)
    (ok : ∀ z ∈ s, Passes U (B.φ (f z)) (B.φ b * B.ev (cell t z))) :
    dist (ran (B.play f)) U ≤ 2*(len (kernel (B.φ b).coeHom) + ‖1 - B.ev s‖) := by
  have ep := B.play_has hf
  have ev := ep.commutesWith B.ica (.of_forall fun _ => B.comm _)
  have bi := ep.commute B.ica (B.comm b) (.of_forall fun _ => (Commute.all _ _).map B.φ)
  have pass : ∀ᶠ e in B.ev.localFilter, e.s ⊆ s →
      Passes U (B.play f) (B.φ b * B.ev e.s) := by
    filter_upwards [ep,local_cell B t] with e eq sub es
    exact restrict_pass (t.measurableSet_fiber _) sub (ok _ (es e.mem)) eq
      (B.comm _ _) (ev _) (B.comm _ _)
  rw [dist_eq_dirDist_add, two_mul]
  apply add_le_add
  · exact (pay_gap (net_commute (bi.symm.mul_left (ev s)))
      (net_local B (B.φ b) m (pass.mono fun _ h es => (h es).1))).trans (pay_fee ..)
  · exact (pay_gap ((net_mul ..).le.trans ((net_mono _ (F.ev s)).trans (F.bi b)))
      (net_local B (B.φ b) m (pass.mono fun _ h es => (h es).2))).trans (pay_fee ..)

/-- Image convergence in any measured basin. -/
theorem Frame.convergence {hE : E.val.Compact} {P : ℕ → Pair p → Flotilla p}
    (hp : Quadrature hE P) :
    Tendsto (fun j => ran (B.play (opus ∘ P j))) atTop (𝓝 U) := by
  obtain ⟨d₁,h₁⟩ := E.val.density_degrees p hE
  obtain ⟨d₂,h₂⟩ := hp.degrees
  let d := d₁ ∪ d₂
  obtain ⟨R,-,fare⟩ := B.fare
  refine Metric.tendsto_nhds.mpr (fun ε pos => ?_)
  obtain ⟨c,hc,lt⟩ : ∃ c : ℝ, 0 < c ∧ 2*(R*((3*c)*moment (plate p d) (fun _ => 1))) < ε := by
    obtain ⟨r,-,po,z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have h := (((z.const_mul 3).mul_const (moment (plate p d) (fun _ => 1))).const_mul R).const_mul 2
    obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (a := ε) (by simpa))).exists
    exact ⟨_, po i, hi⟩
  rw [←moment_scale _ _ (by positivity)] at lt
  let k := (plate p d).scale (3*c)
  obtain ⟨A,ha⟩ := (Cyc.Chart.stable_profile k).exists
  obtain ⟨u,hu⟩ := exists_seq_sample ha
  let Q j := A.fleet false (u j)
  let f j := opus ∘ P j
  let t := mapTile (p := p) hE hc
  let ok j := {z | Passes U (B.φ (f j z)) (B.φ (opus (Q j)) * B.ev (cell t z))}
  have mo j : MeasurableSet (ok j) :=
    (((hp.measurable j).fleck B.φ B.prism).pair (fleck_simple t)).test
      (fun i => Passes U i.1 (B.φ (opus (Q j)) * B.ev {z | t z = i.2}))
  let s j := ⋂ i ≥ j, ok i
  have ms j : MeasurableSet (s j) :=
    MeasurableSet.iInter fun _ => .iInter fun _ => mo _
  have un : B.ev (⋃ j, s j) = 1 := by
    apply (B.ev.mem_ae_iff (.iUnion ms)).mp
    apply B.ae
    filter_upwards [hp.limit,h₂] with z hz hd
    simp only [Set.mem_iUnion,s,Set.mem_iInter,←eventually_atTop]
    exact pointwise F hc z (fun g hg => Finset.mem_union_left _ (h₁ z g hg)) hz
      (hd.mono fun j bj => Flotilla.in_mono _ bj (fun _ => Finset.mem_union_right _))
      ((Cyc.Chart.teems ha false).comp hu)
  have defect : Tendsto (fun j => ‖1-B.ev (s j)‖) atTop (𝓝 0) := by
    have h := B.ica ms (fun _ _ le => Set.subset_iInter₂ fun i h => Set.iInter₂_subset i (le.trans h))
    rw [un] at h
    simpa using (h.const_sub 1).norm
  have htest := (A.test k (f := fun _ => 1) ⟨.const _,fun _ _ _ => rfl⟩).comp hu
  have h := ((htest.const_mul R).add defect).const_mul 2
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds lt)] with j hj
  refine (price F (hp.measurable j) (opus (Q j)) t (ms j)
    (fun _ h => Set.iInter₂_subset j le_rfl h)).trans_lt ?_
  rw [opus,Cyc.Chart.product_fleet]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (fare A (u j)) _) (by norm_num)).trans_lt hj

/-- Annihilation consequence, applying convergence to
simple finite-cell quadratures prepared to pass a test. -/
theorem Frame.extinguish (hE : E.val.Compact) (w : End V)
    (test : ∀ (s) (_ : MeasurableSet s) (h k : EdgeProfile p),
      h.Covers E.val s → Strict h k →
        ∀ (A : Cyc.Chart p), A.Stable k →
          ∀ᶠ u in A.sampling k, w * (B.φ (A.P false u) * B.ev s) = 0) :
    net w U ≤ ⊥ := by
  obtain ⟨G, good⟩ := exists_fine hE (fun s a => w * (B.φ a * B.ev s) = 0)
    (by intros s m h k; exact test s m h k)
  have Q := G.quadrature
  refine le_of_tendsto' ((RankMetric.continuous_push_pair.tendsto (w.coeHom,U)).comp
    (tendsto_const_nhds.prodMk_nhds (F.convergence Q))) ?_
  intro j
  obtain ⟨t,pass⟩ := good j
  have null : w * B.play (opus ∘ G.salvo j) = 0 := by
    apply B.ica.eq_of_local
    filter_upwards [B.play_has (Q.measurable j), local_cell B t] with e eq sub
    rw [mul_assoc,eq,Function.comp_apply,Function.comp_apply,← B.ev.mul_of_subset' sub
      (t.measurableSet_fiber _), ←mul_assoc (B.φ _),←mul_assoc, pass,zero_mul,zero_mul]
  change net w (ran _) ≤ ⊥
  rw [net_ran,null]
  exact imageSubobject_zero.le

end Basin
end BSD.P3.Current

/-!
# Applying image convergence

Measured sections of any live regular slot in a Buoyant layer give
a Basin. This gives the quadrature convergence theorem on such slots.
-/

namespace BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open scoped RankMetric
open QSlot (Regular Live)

variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}
variable (l : Live X (pins p x y) qs) (r : Regular X qs)

open Cyc

lemma receipt_prism (t : T) : Prism (RingHom.ker (L.receipt l r t)) := by
  obtain ⟨a,ka⟩ := killed_exponent l .fst
  obtain ⟨b,kb⟩ := killed_exponent l .snd
  have le : L.relations l Set.univ ≤ RingHom.ker (L.receipt l r t) := by
    intro z hz
    rw [mem_relations,crop_eq,Events.univ,mul_one] at hz
    exact (L.hear l r _).mp hz t
  exact ⟨n,a,b,⟨le (L.p_mem ..),le (L.z_mem _ .fst _ ka _)⟩,le (L.z_mem _ .snd _ kb _)⟩

/-- Joint event operators on measured sections. -/
abbrev heard (t : T) := L.proj.map (L.S.listen _ r t _ l)

/-- Action of a phase-dependent two-axis scalar by countable pasting
(when measurable through finite precision). -/
def radio (t : T) (f : Pair p → Bi p) :=
  (L.heard l r t).integral (L.receipt l r t ∘ f)

def basin (b : L.Buoyant) (t : T) : Basin p (L.S.read _ r t) where
  ev := L.heard l r t
  φ := L.receipt l r t
  ica := by
    let := TowerEnd.rank Q X (pins p x y)
    exact L.proj_ica.map _ (L.measured.continuous_listen ..)
  ae := (L.proj.ae_map_le _).trans L.ae_volume
  comm _ _ := (L.proj_bi ..).map (L.S.listen ..)
  prism := L.receipt_prism l r t
  fare := b.fare l r t

/-- Image of the incidence source u at section t. -/
def inlet {u t : T} (h : u ≤ t) : Subobject (L.S.read _ r t) :=
  imageSubobject (L.S.send r r (.inc h))

private abbrev bell (t : T) := L.S.listen _ r t _ l

private abbrev wound {u t : T} (h : u ≤ t) (a : Ops X x y) :=
  net (L.bell l r t a) (L.inlet r h)

private lemma wound_le {u t : T} (h : u ≤ t) (a : Ops X x y) :
    L.wound l r h a ≤ L.inlet r h := by
  unfold wound net inlet bell
  rw [← Subobject.push_top, ←Subobject.push_comp, L.S.send_listen _ _ _ _ l l, Subobject.push_comp]
  exact Subobject.push_mono _ le_top

private lemma measured_beam {d : Cut T} (a) {u t : T} (eq : u + d ≤ t) :
    L.S.send r r (.inc ((le_add_of_nonneg_right d.2).trans eq)) ≫ (L.bell l r t a).coeHom =
      (L.S.gauge _ r u).map _ ((beam l d a).Γ.app u t eq) := by
  rw [bell, L.S.send_listen _ _ _ _ l l, Sounder.send, QSlot.Step.sections_map,
    Sounder.listen_coeHom, Gauge.map_comp_map, TowerEnd.gamma_coeHom,
    beam, Sat.Γ_relax,Sat.Γ_ofNat]
  rfl

private lemma flow {d e : Cut T} {a b}
    (en : Enters (beam l d a) (beam l e b))
    {u v t : T} (h : u + d ≤ t) (k : v + e = t) :
    L.wound l r ((le_add_of_nonneg_right d.2).trans h) a ≤
      L.wound l r ((le_add_of_nonneg_right e.2).trans k.le) b := by
  obtain ⟨w,hw⟩ := en
  have hit : u + (d.val - e.val) ≤ v := by rw [←add_sub_assoc,sub_le_iff_le_add,k]; exact h
  unfold wound net inlet
  rw [←Subobject.push_top,←Subobject.push_comp,L.measured_beam l r a h]
  conv_rhs => rw [←Subobject.push_top,←Subobject.push_comp,L.measured_beam l r b k.le]
  rw [←hw, Sat.Γ_relax,Sat.Γ_comp,Sat.relax_app,Sat.comp_app _ _ hit k.le,
    ←Gauge.map_comp_map _ (L.S.gauge _ r v),Subobject.push_comp]
  exact Subobject.push_mono _ le_top

private lemma wound_self (a : Ops X x y) (t : T) :
    L.wound l r (le_refl t) a = ran (L.bell l r t a) := by
  rw [wound,inlet,←Subobject.push_top,Sounder.send_id,Subobject.push_id,net_top]

private lemma wound_one {u t : T} (h : u ≤ t) : L.wound l r h 1 = L.inlet r h := by
  rw [wound, map_one, net, End.coeHom_one, Subobject.push_id]

variable {L} {E : Cut Seam}

lemma Buoyant.frame (b : L.Buoyant) (hE : E.val.Compact)
    {u t : T} (hit : u + (seamCut x y E : Cut T) = t) :
    (L.basin l r b t).Frame E
      (L.inlet r ((le_add_of_nonneg_right (seamCut x y E : Cut T).2).trans hit.le)) where
  ev s := L.wound_le l r _ (L.proj s)
  bi w := L.wound_le l r _ (L.bi w)
  over := by
    intro s m h k cov st A hk
    filter_upwards [b.swell l hE m cov st hk] with z hz
    have f := L.flow l r (hz false) (add_zero t).le hit
    rw [wound_self,wound_one,crop_eq,map_mul] at f
    exact f
  under := by
    intro s m h k lo st A hk
    filter_upwards [b.ebb l hE m lo st hk] with z hz
    have f := L.flow l r (hz false) hit.le (add_zero t)
    rw [wound_self] at f
    exact f

variable [Length.Complete (LengthInf.Fin D)]
open Topology

theorem Buoyant.convergence (b : L.Buoyant) {hE : E.val.Compact}
    {P : ℕ → Pair p → Flotilla p} (hp : Quadrature hE P) (t : T) :
    Tendsto (fun j => imageSubobject (L.radio l r t (opus ∘ P j)).coeHom)
      atTop (𝓝 (L.inlet r
        (show t - (seamCut x y E : Cut T) ≤ t from sub_le_self _ (seamCut x y E : Cut T).2))) :=
  (b.frame l r hE (sub_add_cancel ..)).convergence hp

include r in
lemma Buoyant.dark (b : L.Buoyant) (hE : E.val.Compact) (w : Ops X x y)
    (test : L.Test E (fun g => TowerEnd.slot _ l (w*g) = 0)) :
    Dark l (seamCut x y E) w := by
  refine L.dark_high l r _ w (.of_forall fun t => ?_)
  let v := (seamCut x y E : Cut T)
  have nil := (b.frame l r hE (rfl : t+v=t+v)).extinguish hE (L.bell l r (t+v) w)
    (fun s ms h k cov st A hk => by
      filter_upwards [test s ms h k cov st A hk] with z hz
      have h := (L.hear l r _).mp hz (t+v)
      rw [map_mul,crop_eq,map_mul] at h
      exact h)
  rw [net,inlet,←Subobject.push_top,←Subobject.push_comp,Subobject.push_top,le_bot_iff] at nil
  have hr := (rk_eq_zero _).mp ((congrArg size nil).trans size_bot)
  have e := congrArg (·.hom) hr
  rw [ObjectProperty.FullSubcategory.comp_hom, Sounder.hom_send, QSlot.Step.sections_map] at e
  exact e

end Layer
end BSD.P3.Current

end OAI.NumberTheory.BirchSwinnertonDyer
