module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Cast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reconstruction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Res

/-!
# Reprising ray phases

An operator on a roster reprises a physical Flavor when its soft cuts
are stably prescribed by that phase as often as the phase is ready and
the depth gap pays (in particular, across changes of budget).
We prove here that to construct such an operator it suffices to
guarantee readiness on the reconstruction queries.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y : e.Roster hs b k} {p : Spend b}
variable {d t d' t' : Rise b.u}

open Time Phase
variable {x : ℝ}

variable {F : Flavor I} {hx : x ∈ X.leaves} {w : (hs.wx b.u).Depth}

abbrev Tuned (X : e.Roster hs b k) (hx : x ∈ X.leaves) (p : Spend b)
    (w : (hs.wx b.u).Depth) (F : Flavor I) :=
  Phase.Ready p.rail (X.ray hx) w F

/-- The soft phase, on the roster slot. -/
abbrev note (h : X.Tuned hx p w F) :
    X.Op X p (X.arch w) :=
  h.on X.blank.valid (X.ray_forced hx)

lemma relax_note (h : X.Tuned hx p w F) {w'} (h' : X.Tuned hx p w' F)
    (l : X.arch w ≤ X.arch w') :
    (note h).relax l = note h' :=
  h.relax h' l X.blank.valid (X.ray_forced hx)


lemma rel_note {q : Spend c} (h : X.Tuned hx p w F) (g : p.Change q r)
    (h' : (X.pull g.budget).Tuned hx q
      (feeStep (hs.step r g.budget.param) w) (F.reindex r)) :
    (X.softTxn g.budget g.pass).Rel (X.softTxn g.budget g.pass) (note h) (note h') := by
  have b₁ := (X.ray hx).blank X.blank.valid
  have b₂ := ((X.pull g.budget).ray hx).blank (X.pull g.budget).blank.valid
  have t := h.along g.pass h' rfl rfl rfl b₁ b₂ (X.ray_match hx g.budget) rfl rfl
  rw [Phase.Ready.on_self, Phase.Ready.on_self] at t
  exact (g.pass.along hs).rel_descend b₁ b₂ _ t X.blank (X.pull g.budget).blank
    (X.matchTray g.budget) _ _


/-- Paid full-gap phase. -/
structure Ticket (X : e.Roster hs b k) (hx : x ∈ X.leaves) (p : Spend b)
    (F : Flavor I) (d d' : Rise b.u) : Prop where
  tuned : X.Tuned hx p (X.room d d') F
  high : X.head ≤ d'

namespace Ticket
variable (T : X.Ticket hx p F d d')
include T

lemma le : d' ≤ d := room_nonneg.mp T.tuned.nonneg

lemma exists_charm :
    ∃ a : X.hem p d ⟶ X.hem p d', Charm p (note T.tuned) a :=
  Charm.exists_room _ (T.high.trans T.le) T.high rfl T.le le_rfl


def play : X.hem p d ⟶ X.hem p d' := T.exists_charm.choose

lemma charm : Charm p (note T.tuned) T.play := T.exists_charm.choose_spec

lemma smaller (h : X.Tuned hx p w F) (l : w ≤ X.room d d') :
    Charm p (note h) T.play :=
  Charm.of_relax (l := arch_mono l) ((relax_note h T.tuned _).symm ▸ T.charm)


variable {u v : Rise b.u}

lemma step (S : X.Ticket hx p F u v) (l : d ≤ u) (m : d' ≤ v) :
    S.play ≫ (p.atZone e s).π X.y v d' = (p.atZone e s).π X.y u d ≫ T.play := by
  have h : X.Ticket hx p F u d' := ⟨S.tuned.more (room_mono le_rfl m),T.high⟩
  exact ((S.charm.post m T.high).uniq (h.smaller _ (room_mono le_rfl m))).trans
    ((h.smaller _ (room_mono l le_rfl)).uniq (T.charm.pre rfl T.le le_rfl l))


lemma pull {q : Spend c} (g : p.Change q r) :
    (X.pull g.budget).Ticket hx q (F.reindex r)
      (d.pull r g.budget.param) (d'.pull r g.budget.param) :=
  ⟨T.tuned.pass g.pass,fun _ => T.high _⟩

lemma play_pull {q : Spend c} (g : p.Change q r) :
    (T.pull g).play = (g.prec e s).functor.map T.play :=
  (T.pull g).charm.uniq (T.charm.pull g (rel_note _ g (T.pull g).tuned))



lemma move {q : Spend c} (g : p.Change q r) {m n : Rise c.u} {F' : Flavor J}
    (S : (X.pull g.budget).Ticket hx q F' m n)
    (eq : F.reindex r = F')
    (hd : d.pull r g.budget.param ≤ m) (he : d'.pull r g.budget.param ≤ n) :
    S.play ≫ (q.atZone e s).π (X.pull g.budget).y n (d'.pull r g.budget.param) =
      (q.atZone e s).π (X.pull g.budget).y m (d.pull r g.budget.param) ≫
        (g.prec e s).functor.map T.play := by
  subst F'
  rw [← T.play_pull g]
  exact (T.pull g).step S hd he

end Ticket


/-- Local prescription in one spending regime. -/
def Echo (X : e.Roster hs b k) (hx : x ∈ X.leaves) (p : Spend b) (F : Flavor I)
    (f : X.y ⟶ X.y) : Prop :=
  ∀ ⦃w⦄ (h : X.Tuned hx p w F) ⦃d t d' t'⦄ (g : X.Gate d t) (g' : X.Gate d' t'),
    t ≤ t' → w ≤ X.room d d' →
    Stencil p g g' (note h) f


open Recon

/-- Universal prescription. -/
def Reprise (X : e.Roster hs b k) (hx : x ∈ X.leaves) (F : Flavor I)
    (f : X.y ⟶ X.y) : Prop :=
  ∀ ⦃J : Type⦄ ⦃c : Bgt J⦄ ⦃r : J → I⦄ (h : b.Change c r) (q : Spend c),
    (X.pull h).Echo hx q (F.reindex r) ((along e s h).map f)



lemma Reprise.echo {f} (hf : X.Reprise hx F f) (p : Spend b) : X.Echo hx p F f := by
  have h := hf b.change_id p
  rw [F.reindex_id] at h
  exact h


lemma Reprise.pull {f} (hf : X.Reprise hx F f) (h : b.Change c r) :
    (X.pull h).Reprise hx (F.reindex r) ((along e s h).map f) := by
  intro _ _ _ g p
  rw [← F.reindex_comp]
  exact hf (h.trans g) p


def Provision (X : e.Roster hs b k) (hx : x ∈ X.leaves) (F : Flavor I) (L : ℝ) : Prop :=
  ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r} {p : Spend c} {d k : Rise c.u},
    Paid L h p d k →
      (X.pull h).Ticket hx p (F.reindex r) d k

namespace Provision
variable {L : ℝ} (H : X.Provision hx F L)


def oracle : Oracle X.y X.y L where
  answer h := (H h).play
  step h := fun g => fun h' hd he => (H h).move g (H h') (F.reindex_comp _ _).symm hd he



include H in
lemma construct (hL : 1 ≤ L) : ∃ f, Del 0 f ∧ X.Reprise hx F f := by
  obtain ⟨f,hf⟩ := H.oracle.reconstruct hL
  refine ⟨f,hf.del,?_⟩
  intro J c r h p w h₁ d t d' t' g g' ht hr
  have S : (X.pull h).Ticket hx p (F.reindex r) d d' := ⟨h₁.more hr,g'.deep⟩
  obtain ⟨st,eq⟩ := hf.recover (h := h) (p := p) (d := d) (k := d') S.play
    (fun h' => S.step (H h'))
  refine ⟨st,?_⟩
  erw [eq]
  exact (S.smaller h₁ hr).spell g g' (room_paid rfl S.le (arch_mono hr) ht)

end Provision


structure Affordable (X : e.Roster hs b k) (hx : x ∈ X.leaves)
    (F : Flavor I) (bi : Bool := false) : Prop where
  bulk : ∃ c, 0 < c ∧ ∀ i, X.height x i * F.extra i ≤ c * b.rate i
  suitable {J : Type} {c : Bgt J} {r : J → I}
    (h : b.Change c r) (p : Spend c) (hb : bi = true → p.bi = true) :
    Suitable p.rail ((X.pull h).ray hx) (F.reindex r)

namespace Affordable

variable {bi : Bool} (H : X.Affordable hx F bi)
include H

lemma pull (h : b.Change c r) :
    (X.pull h).Affordable hx (F.reindex r) bi where
  bulk := by
    obtain ⟨m,hm,g⟩ := H.bulk
    obtain ⟨n,hn,u⟩ := h.rate
    rw [Flavor.extra_reindex]
    exact ⟨_,mul_pos hm hn,fun j => (g (r j)).trans
      ((mul_le_mul_of_nonneg_left (u j) hm.le).trans (mul_assoc ..).ge)⟩
  suitable h' p hb := by
    rw [← Flavor.reindex_comp]
    exact H.suitable (h.trans h') p hb


lemma provide : ∃ L : ℝ, 1 ≤ L ∧
    ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r} {p : Spend c} {d k : Rise c.u},
      Paid L h p d k → (bi = true → p.bi = true) →
      (X.pull h).Ticket hx p (F.reindex r) d k := by
  obtain ⟨m,hm,high⟩ := X.height_bound hx
  obtain ⟨n,hn,extra⟩ := H.bulk
  obtain ⟨a,ha,big⟩ := X.head_bound

  let L := max (max 1 a) (1000001*m+n)
  refine ⟨L, (le_max_left ..).trans (le_max_left ..),?_⟩
  intro J c r h p d k pay hb
  refine ⟨⟨H.suitable h p hb, _,(X.pull h).ray_thin hx,?_⟩,?_⟩
  · rw [Flavor.extra_reindex, fund_iff]
    refine ⟨1, zero_lt_one,fun j => ?_⟩
    rw [thick_eq, room_val,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ((X.pull h).scale_pos j).le
    rw [one_mul,mul_add]
    have n1 : 1 ≤ p.N j + 1 := le_add_of_nonneg_left (p.nonneg j)
    have b1 := b.rate_pos (r j)
    refine (add_le_add
      (mul_le_mul (high _) (show 1000000+(p.N j+1) ≤ 1000001*(p.N j+1) by linarith only [n1])
        (by positivity) (by positivity))
      ((extra _).trans (le_mul_of_one_le_right (by positivity) n1))).trans ?_
    calc
      _ = (1000001*m+n) * b.rate (r j) * (p.N j+1) := by ring
      _ ≤ L * b.rate (r j) * (p.N j+1) := by gcongr; exact le_max_right ..
      _ ≤ _ := le_sub_iff_add_le'.mpr (pay.wide j)
  · exact fun j => Nat.cast_le.mp ((big _).trans
      ((mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..))
        (b.rate_pos _).le).trans (pay.high j)))


lemma ticket (p : Spend b) (hp : bi = true → p.bi = true) (m : Rise b.u) :
    ∃ d k : Rise b.u, m ≤ d ∧ m ≤ k ∧ X.Ticket hx p F d k := by
  obtain ⟨L,_,e⟩ := H.provide
  obtain ⟨d,k,hd,hk,h⟩ := pay_more L b.change_id p m m
  have t := e h hp
  rw [F.reindex_id] at t
  exact ⟨d,k,hd,hk,t⟩

lemma tune (p : Spend b) (hp : bi = true → p.bi = true) :
    ∃ w, X.Tuned hx p w F :=
  let ⟨_,_,_,_,t⟩ := H.ticket p hp X.head
  ⟨_,t.tuned⟩

end Affordable


lemma Affordable.reprise_exists (H : X.Affordable hx F) :
    ∃ f, Del 0 f ∧ X.Reprise hx F f :=
  let ⟨_,hL,e⟩ := H.provide
  Provision.construct (fun h => e h (by simp)) hL


lemma Reprise.unique {bi} (H : X.Affordable hx F bi)
    {f g} (hf : X.Reprise hx F f) (hg : X.Reprise hx F g) : f = g := by
  apply PCat.point_ext
  intro i
  change (along e s (b.change_point i)).map f = (along e s (b.change_point i)).map g
  have h := Trial.const b i
  let P := X.pull h
  obtain ⟨d,k,hd,hk,T⟩ := (H.pull h).ticket Trial.p (fun _ => rfl) Trial.low
  let t := P.override d ⊔ P.override k
  have G : P.Gate d t := P.gate (T.high.trans T.le) le_sup_left
  have K : P.Gate k t := P.gate T.high le_sup_right

  exact Trial.detect hd hk
    ((hf h _ T.tuned G K le_rfl le_rfl).spell.unique (hg h _ T.tuned G K le_rfl le_rfl).spell)


/-!
## Exponential phase

Construct PCat exponential of nominal time on a leaf, universally
reprising in PM. With a lower bound (barrier) a, construct first at
exponent from a; then unnormalize by scalar time a.
Positive soft formulas are included, even on a changed family
where positivity may be different from the source.
-/

variable {a a' : ℝ}


lemma Stencil.time {g : X.Gate d t} {g' : Y.Gate d' t'}
    {z} {o : X.Op Y p z} {f} (h : Stencil p g g' o f)
    (ha : (p.atZone e s).Allows a) :
    Stencil p g g' (o.append ((p.atZone e s).base.timeSh _ ha.base)) (f ≫ Y.y.time a) := by
  refine ⟨⟨h.stable.ok.comp ((p.atZone e s).ok_time _ ha),?_⟩, ⟨h.spell.paid,?_⟩⟩
  · intro d''
    rw [Precision.cut_comp_time _ _ _ h.stable.ok ha, ← Category.assoc,
      h.stable.stable, Precision.cut_comp_time _ _ _ h.stable.ok ha]
  · have v := ((p.atZone e s).base.timeSh_rel ha.base
      (Y.softBadge p.rail g' Finset.univ_nonempty)).send
    rw [Precision.cut_comp_time _ _ _ h.stable.ok ha,← Category.assoc,h.spell.square,
      Sat.Γ_append,Sat.append_app,RepBy.send_comp _ (Y.softBadge p.rail g' Finset.univ_nonempty),
      v, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (PMBase.time_natural _ ha.base (Y.softPin p g')).symm


abbrev expFrom (X : e.Roster hs b k) (x a : ℝ) : Flavor I :=
  .exp (X.offsetTime x a)

lemma expFrom_zero : X.expFrom x 0 = .exp (X.lag x) := by
  rw [expFrom,offsetTime_zero]


lemma affordable_from (hx : x ∈ X.leaves) (bi)
    (ha : bi = false → X.Barrier x a) :
    X.Affordable hx (X.expFrom x a) bi where
  bulk := ⟨1,one_pos,fun i => by simpa [expFrom,Flavor.extra] using (b.rate_pos i).le⟩
  suitable h q hb := (X.pull h).suitable_exp q hx (fun k =>
    (ha (Bool.eq_false_iff.mpr fun w => Bool.false_ne_true (k.symm.trans (hb w)))).pull h)


lemma Barrier.affordable (ha : X.Barrier x a) (hx : x ∈ X.leaves) :
    X.Affordable hx (X.expFrom x a) :=
  affordable_from hx _ (fun _ => ha)


/-- Shift the origin, locally. -/
lemma Echo.time {f} (hf : X.Echo hx p (X.expFrom x a) f)
    (ha : p.bi = false → X.Barrier x a ∧ a' ≤ a) :
    X.Echo hx p (X.expFrom x a') (f ≫ X.y.time (a-a')) := by
  intro w h
  have k : X.Tuned hx p w (X.expFrom x a) :=
    ⟨X.suitable_exp p hx (fun v => (ha v).1), h.paid⟩
  have m : (p.atZone e s).Allows (a-a') := fun v => sub_nonneg.mpr (ha v).2
  have u : ∀ i, X.offsetTime x a i + (a-a') = X.offsetTime x a' i := by
    intro i
    simp only [offsetTime,Pi.neg_apply,origin]; ring

  have eq : (note k).append ((p.atZone e s).base.timeSh _ m.base) = note h :=
    k.exp_time h m.base u _ _
  intro d t d' t' g g' ht hw
  rw [← eq]
  exact (hf k g g' ht hw).time m


lemma Reprise.time_le {f} (hf : X.Reprise hx (X.expFrom x a) f)
    (ha : X.Barrier x a) (le : a' ≤ a) :
    X.Reprise hx (X.expFrom x a') (f ≫ X.y.time (a-a')) := by
  intro J c r h p
  rw [Functor.map_comp]
  exact Echo.time (X := X.pull h) (hf h p) (fun _ => ⟨ha.pull h,le⟩)


/-- Shift the origin, including forward (if spending positively,
the claim is only when the new origin is a barrier on that family).
-/
lemma Reprise.time {f} (hf : X.Reprise hx (X.expFrom x a) f)
    (ha : X.Barrier x a) (a' : ℝ) :
    X.Reprise hx (X.expFrom x a') (f ≫ X.y.time (a-a')) := by
  rcases le_total a' a with le|le
  · exact hf.time_le ha le
  intro J c r h p
  let P := X.pull h
  let u : P.y ⟶ P.y := (along e s h).map f
  rw [Functor.map_comp]
  change P.Echo hx p (P.expFrom x a') (u ≫ P.y.time (a-a'))
  have hu : P.Reprise hx (P.expFrom x a) u := hf.pull h
  by_cases v : p.bi = false
  · intro w k
    have hv := P.barrier_of p hx k.suitable v
    obtain ⟨g,_,hg⟩ := (hv.affordable hx).reprise_exists
    rw [hu.unique ((ha.pull h).affordable hx) (hg.time_le hv le),
      Category.assoc,PCat.time_comp_time,sub_add_sub_cancel,sub_self,
      PCat.time_zero,Category.comp_id]
    exact hg.echo p k
  · exact (hu.echo p).time (fun h => (v h).elim)


abbrev solar (X : e.Roster hs b k) (x : ℝ) : Flavor I :=
  .exp (X.lag x)

lemma solar_cost (hx : x ∈ X.leaves) :
    X.Affordable hx (X.solar x) true := by
  rw [solar, ← expFrom_zero]
  exact affordable_from hx true (by simp)

lemma Reprise.solar {f} (hf : X.Reprise hx (X.expFrom x a) f)
    (ha : X.Barrier x a) :
    X.Reprise hx (X.solar x) (f ≫ X.y.time a) := by
  simpa only [sub_zero,expFrom_zero] using hf.time ha 0

lemma Barrier.solar_exists (ha : X.Barrier x a) (hx : x ∈ X.leaves) :
    ∃ f, X.Reprise hx (X.solar x) f :=
  let ⟨_,_,hf⟩ := (ha.affordable hx).reprise_exists
  ⟨_, hf.solar ha⟩


lemma Reprise.unsolar {f} (hf : X.Reprise hx (X.solar x) f) (ha : X.Barrier x a) :
    Del 0 (f ≫ X.y.time (-a)) ∧
      X.Reprise hx (X.expFrom x a) (f ≫ X.y.time (-a)) := by
  obtain ⟨g,hd,hg⟩ := (ha.affordable hx).reprise_exists
  rw [hf.unique (solar_cost hx) (hg.solar ha),Category.assoc,
    PCat.time_comp_time,add_neg_cancel,PCat.time_zero,Category.comp_id]
  exact ⟨hd,hg⟩


/-- A fixed star carries its phase. -/
lemma fixed_solar (e : Epoch) {s} (hs : e.Zone s)
    (hk : b.Orb k) (q : ℝ) (A : Short s)
    (hx : x ∈ (fixed e hs hk q A).leaves) :
    ∃ f, (fixed e hs hk q A).Reprise hx ((fixed e hs hk q A).solar x) f := by
  have hx' : A.val.Leaf x := (Finset.mem_erase.mp hx).symm
  obtain ⟨a,_,_,m⟩ := A.property.2 x hx'
  exact Barrier.solar_exists (a := a) (fun _ _ u => (m _ _ u).1) hx


/-- Fixed point roster. -/
abbrev single (e : Epoch) {s} (hs : e.Zone s)
    (k : Docking) (q : ℝ) (A : Short s) :=
  fixed e hs (Bgt.orb_const Bgt.spark k) q A

lemma single_leaf (k : Docking) (q : ℝ) (A : Short s) :
    x ∈ (single e hs k q A).leaves ↔ A.val.Leaf x :=
  Finset.mem_erase.trans and_comm


end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
