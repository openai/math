module
public import OAI.NumberTheory.EllipticRank.Low.Offer
public import OAI.NumberTheory.EllipticRank.Low.Clip
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Arithmetic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

def τ := factor b.bar * b.L.res b.L.v

theorem v_pos : 0 < b.L.res b.L.v := by rtrop
theorem τ_nonneg : 0 ≤ b.τ := mul_nonneg (factor_nonneg _) b.v_pos.le

def limit (a : b.W) := b.τ * (b.s.spool.roof b.t a).dim + 1
@[legal] theorem legal_limit : Legal b.limit := by unfold limit; legal

def cost (V : Film b.cold a) := b.t.clip (b.limit a) (b.total V)

def ask (u : b.C.Zone a) (V : Film b.cold a) (v : b.C.Zone a) :=
  b.cost V + b.τ * rink u v

def token {P : Probe} {A : P → b.W} (m : b.s.spool.Shelf A) (p)
    (u : b.C.Zone (A p)) (k : m.T) :=
  b.ask u (m.give p k) (b.s.spool.project b.t _ (m.cheap p k).dubs)

theorem token_beats {P : Probe} {A : P → b.W} (m : b.s.spool.Shelf A) (p)
    (u : b.C.Zone (A p)) {V : Film b.cold (A p)} {v} (hV : b.s.spool.Cheap V)
    (e : Screens V (s := b.s.spool) (t := b.t) v) :
    ∃ k, b.token m p u k ≤ b.ask u V v := by
  obtain ⟨k,w⟩ := m.get_lag p hV
  have s := b.s.spool.screens b.t _ (m.cheap p k).dubs
  refine ⟨k,?_⟩
  rw [token,s.unique (w.symm ▸ e.lag hV.script),w]
  exact add_le_add (Tune.clip_mono (b.total_nonneg _) (b.total_lag V)) le_rfl

theorem penalty_ask {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → b.W)
    {u v : ∀ i, b.C.Zone (A (g i))} {V : ∀ i, Film b.cold (A (g i))}
    (hu : b.C.rplot u) (hV : b.s.spool.Stock V) (e : ∀ i, Screens (V i) (v i))
    (hg : IsInternal g) (hA : Legal A) :
    Penalty (fun i => b.ask (u i) (V i) (v i)) := by
  have f := hV.fed g A hg hA
  refine Penalty.add ?_ (Penalty.mul_left ?_ (.const b.τ) (fun _ => b.τ_nonneg))
  · obtain ⟨_,fast⟩ := f
    exact Tune.penalty_clip b.s.low b.s.thin
      (b.pair.price (a := fun p => (b.cold.box (A p)).wire) g hg (by legal) fast)
      (fun _ => b.total_nonneg _)
      ((show Legal (fun p => b.limit (A p)) from by legal).global.pull g hg)
  obtain ⟨U,hU,w⟩ := Screens.rplot.mp hu
  refine (Fed.penalty (t := b.t) g A (hU.fed g A hg hA) f b.s.low hg hA).congr fun i => ?_
  rw [rink,Zone.leak,Zone.leak,(w i).size,(e i).size,((w i).inf (e i)).size,((e i).inf (w i)).size]
  rfl

theorem penalty_token {I : NSA.Obj.{3}} {P : Probe} (g : I → P) {A : P → b.W}
    (m : b.s.spool.Shelf A) {u : ∀ i, b.C.Zone (A (g i))} (k : I → m.T)
    (hu : b.C.rplot u) (hg : IsInternal g) (hA : Legal A) (hk : IsInternal k) :
    Penalty (fun i => b.token m (g i) (u i) (k i)) :=
  b.penalty_ask g A hu (m.stock g k hg hk) (fun _ => b.s.spool.screens ..) hg hA

theorem auction (u : b.C.Zone a) :
    ∃ x, (∀ {V v}, b.s.spool.Cheap V → Screens V v → x ≤ b.ask u V v) ∧
         (∃ V v, b.s.spool.Cheap V ∧ Screens V v ∧ x = b.ask u V v) := by
  obtain ⟨m⟩ := b.s.shelf (A := fun _ : Probe.solo => a) (by legal)
  let p : Probe.solo := std PUnit.unit
  have := m.ne
  obtain ⟨_,cheap,w⟩ := Screens.cheap u
  obtain ⟨k,hk⟩ := Reward.exists_max (b.penalty_token (fun _ => p) m (fun k => k)
    (Screens.rplot.mpr ⟨_,cheap.stock,fun _ => w⟩) (by is_internal) (by legal) (by is_internal))
  refine ⟨b.token m p u k, fun {_ _} h e => ?_,_,_,m.cheap p k,b.s.spool.screens ..,rfl⟩
  obtain ⟨_,w⟩ := b.token_beats m p u h e
  exact (neg_le_neg_iff.mp (hk _)).trans w

def ht (u : b.C.Zone a) := (b.auction u).choose

theorem ht_le (u : b.C.Zone a) {V v} (hV : b.s.spool.Cheap V) (e : Screens V v) :
    b.ht u ≤ b.ask u V v := (b.auction u).choose_spec.1 hV e

theorem sold (u : b.C.Zone a) :
    ∃ V v, b.s.spool.Cheap V ∧ Screens V v ∧ b.ht u = b.ask u V v :=
  (b.auction u).choose_spec.2

theorem penalty_ht {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → b.W)
    {u : ∀ i, b.C.Zone (A (g i))}
    (hu : b.C.rplot u) (hg : IsInternal g) (hA : Legal A) :
    Penalty (fun i => b.ht (u i)) := by
  obtain ⟨m⟩ := b.s.shelf hA
  have le (i k) : b.ht (u i) ≤ b.token m (g i) (u i) k :=
    b.ht_le _ (m.cheap ..) (b.s.spool.screens ..)
  obtain ⟨g,rfl⟩ := hg
  refine Reward.is_max (fun i k => neg_le_neg (le i k)) (fun i => ?_)
    (b.penalty_token (fun z => g (ifst z)) m isnd
      (Wealth.pull ifst (hA.petit.pull g (by is_internal)) hu (by is_internal))
      (by is_internal) hA (by is_internal))
  obtain ⟨_,_,cheap,e,w⟩ := b.sold (u i)
  obtain ⟨k,v⟩ := b.token_beats m (g i) (u i) cheap e
  exact ⟨k,neg_inj.mpr (le_antisymm (v.trans_eq w.symm) (le i k))⟩

@[legal] theorem legal_ht : Legal (@ht b) := by
  legal_intro P A hA u hu
  exact plot_iff_legal.mpr (b.penalty_ht (fun i => i) A
    ((Wealth.probe (plot_iff_legal.mp hA)).mpr (plot_iff_legal.mp hu))
    (by is_internal) (plot_iff_legal.mp hA)).legal

end Booth
