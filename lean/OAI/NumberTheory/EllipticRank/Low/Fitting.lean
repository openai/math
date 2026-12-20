module
public import OAI.NumberTheory.EllipticRank.Low.Read
public import OAI.NumberTheory.EllipticRank.Oracle.Ops
public import OAI.NumberTheory.RankCircuits.Rich.Optimization

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h}

def Fed (s : Spool h) {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    (U : ∀ i, Film h (A i)) :=
  ∃ d, s.compiler.Fast d (fun i => (U i).montage.zone)

theorem Fed.pull {I : NSA.Obj.{3}} {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}
    (hU : Fed s U) {K : NSA.Obj.{3}} (g : K → I) (hg : IsInternal g) :
    Fed s (fun k => U (g k)) :=
  let ⟨_,w⟩ := hU
  ⟨_,w.pull g hg⟩

namespace Film

def gap (U V : Film h a) (t : Tune r.G r.L) :=
  (U.len t - (U ⊓ V).len t) + (V.len t - (V ⊓ U).len t)

variable [Sized h t]

theorem le_gap (U V : Film h a) : U.Same t V ↔ U.gap V t ≤ 0 := by
  have m (U V : Film h a) : (U ⊓ V).len t ≤ U.len t :=
    Film.len_mono (.of_le (by rw [montage_inf]; exact inf_le_left))
  rw [Same, EqAt, incl_top, incl_top]
  unfold gap
  constructor
  · rintro ⟨_,_⟩; linarith
  · intro _; constructor <;> linarith [m U V,m V U]

end Film

section
variable {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
  {U V : ∀ i, Film h (A (g i))}

theorem Spool.Stock.fed (hU : s.Stock U) (hg : IsInternal g) (hA : Legal A) : Fed s U :=
  ⟨_,hU.rush.montage g A hg _ s.cap_nonneg s.capped⟩

theorem Fed.inf (hU : Fed s U) (hV : Fed s V) (hg : IsInternal g) (hA : Legal A) :
    Fed s (fun i => U i ⊓ V i) := by
  obtain ⟨d,u⟩ := hU; obtain ⟨e,v⟩ := hV
  simp only [Fed, Film.montage_inf, Sub.zone_inf]
  exact ⟨_,(u.relax (fun i => le_max_left _ (e i))).inf g (fun p => (h.box (A p)).wire)
    (v.relax (fun i => le_max_right _ _)) hg⟩

variable [Sized h t]

theorem Fed.length (hU : Fed s U) (low : Oracle.Low r.L) (hg : IsInternal g)
    (hA : Legal A) :
    TwoWay (fun i => (U i).len t) :=
  let ⟨_,u⟩ := hU
  s.compiler.twoWay g A u low hg

theorem Fed.penalty (hU : Fed s U) (hV : Fed s V)
    (low : Oracle.Low r.L) (hg : IsInternal g) (hA : Legal A) :
    Penalty (fun i => (U i).gap (V i) t) := by
  simp only [Penalty, Film.gap, neg_add, sub_eq_add_neg, neg_neg]
  exact Reward.add (Reward.add (hU.length g A low hg hA).2
      ((hU.inf g A hV hg hA).length g A low hg hA).1)
    (Reward.add (hV.length g A low hg hA).2
      ((hV.inf g A hU hg hA).length g A low hg hA).1)
end

namespace Spool

/-- Film tokens covering the lag operator. -/
structure Shelf (s : Spool h) {P : Probe} (A : P → r.sig.Wire) where
  T : NSA.Obj.{3}
  ne : Nonempty T
  give : ∀ p, T → Film h (A p)
  stock {I : NSA.Obj.{3}} (g : I → P) (k : I → T) :
    IsInternal g → IsInternal k → s.Stock (fun i => give (g i) (k i))
  cover {I : NSA.Obj.{3}} (g : I → P) {U : ∀ i, Film h (A (g i))} :
    IsInternal g → s.Stock U →
    ∃ k : I → T, IsInternal k ∧ ∀ i, give (g i) (k i) = s.lag (U i)

namespace Shelf
variable {P : Probe} {A : P → r.sig.Wire} (m : Shelf s A)

theorem cheap (p k) : s.Cheap (m.give p k) :=
  m.stock (fun _ => p) (fun _ => k) (by is_internal) (by is_internal)

theorem get_lag (p) {V : Film h (A p)} (hV : s.Cheap V) :
    ∃ k, m.give p k = s.lag V :=
  let ⟨_,_,e⟩ := m.cover (fun _ : Probe.solo => p) (by is_internal) hV
  ⟨_, e (std PUnit.unit)⟩

variable [Sized h t]

include m in
theorem fit (low : Oracle.Low r.L)
    (delay : ∀ {x} {V : Film h x}, s.Script V → (s.lag V).Same t V)
    (hA : Legal A) {U : ∀ p, Film h (A p)}
    (fed : Fed s U)
    (ok : ∀ p, s.Dubs t (U p)) :
    ∃ V : ∀ p, Film h (A p), s.Stock V ∧ ∀ p, (V p).Same t (U p) := by
  have st := m.stock ifst isnd (by is_internal) (by is_internal)
  obtain ⟨key,w⟩ := Reward.which_max (f := fun p k => -(m.give p k).gap (U p) t)
    m.ne ((st.fed ifst A (by is_internal) hA).penalty ifst A
      (fed.pull ifst (by is_internal)) low (by is_internal) hA)
  refine ⟨_,m.stock (fun i => i) key (by is_internal) (by is_internal),fun p => ?_⟩
  obtain ⟨V,hV,e⟩ := ok p
  obtain ⟨k,hk⟩ := m.get_lag p hV
  rw [Film.le_gap]
  refine (neg_le_neg_iff.mp (w p k)).trans ?_
  rw [← Film.le_gap,hk]
  exact (delay hV.script).trans e

end Shelf
end Spool
