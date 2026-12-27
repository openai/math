module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.UL

/-!
# Ultralimits of metric systems with varying arrays

We use families of constant count (`piRig`), not germ objects, avoiding
equalities of dependent types. The generic space is restricted to its tight
component. There is no such restriction locally. We realize both as region
subtypes for uniform access via `Sits`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology
namespace BSD.H2
open CAT

namespace Raw

variable {H : Rig} (Y : Raw H)

def univRegion : Y.Region where
  set _ := Set.univ
  zero_mem _ := trivial
  sup_mem _ _ := trivial
  inf_mem _ _ := trivial
  shift_mem _ _ _ := trivial
  act_mem _ _ _ := trivial
  ten_mem _ _ := trivial
  blk_mem _ _ _ _ _ := trivial
  proj_mem _ _ _ := trivial
  restr_mem _ _ _ := trivial

instance [Y.Geo] : Y.univRegion.raw.Geo :=
  Y.univRegion.geo (fun _ => isClosed_univ) (fun _ => MixClosed.univ)

end Raw

variable {I : Type} [Nonempty I] {G : I → Rig}
  {A B C : piRig G}

namespace Raw

variable (l : Ultrafilter I) (X : ∀ i, Raw (G i))

abbrev piPull (i : I) := (X i).pull (piEval G i)

abbrev piAmbient := ul l (piPull X)

def piMk (x : ∀ i, (X i).pt (A i)) : (piAmbient l X).pt A :=
  mkUL l (piPull X) x

variable {l X} {p : (piAmbient l X).Region}

def Sits (a : p.raw.pt A) (x : ∀ i, (X i).pt (A i)) : Prop := Seat a.1 x

def piRow (a : p.raw.pt A) : ∀ i, (X i).pt (A i) := row a.1

theorem sits (a : p.raw.pt A) : Sits a (piRow a) := seat a.1

variable {x x' : ∀ i, (X i).pt (A i)}

theorem seat_piMk (hx : UL.Bd l 0 x) : Seat (piMk l X x) x := seat_mk hx

theorem sits_mk (hx : UL.Bd l 0 x) (hm : piMk l X x ∈ p.set A) :
    Sits (p:=p) ⟨_, hm⟩ x := seat_piMk hx

open Classical in
/-- The limit of a row of states, zero if unbounded or outside the region. -/
def pack (p : (piAmbient l X).Region) (x : ∀ i, (X i).pt (A i)) : p.raw.pt A :=
  if hm : piMk l X x ∈ p.set A then ⟨_, hm⟩ else 0

theorem sits_pack (hx : UL.Bd l 0 x) (hm : piMk l X x ∈ p.set A) :
    Sits (pack p x) x := by
  rw [pack, _root_.dite_eq_left hm]
  exact sits_mk hx hm

theorem sits_zero : Sits (0 : p.raw.pt A) (fun _ => 0) := seat_zero

namespace Sits

variable {a a' : p.raw.pt A} {b : p.raw.pt B} {c : p.raw.pt C}
  {y : ∀ i, (X i).pt (B i)} {z : ∀ i, (X i).pt (C i)}
  (h : Sits a x)

include h

theorem seat : Seat a.1 x := h

theorem rep : UL.Rep a.1 x := h

theorem bd : UL.Bd l 0 x := h.seat.bd

theorem mk_eq : piMk l X x = a.1 := h.seat.mk_eq

theorem mem : piMk l X x ∈ p.set A := h.mk_eq.symm ▸ a.2

theorem pack_eq : pack p x = a :=
  Subtype.ext ((sits_pack h.bd h.mem).seat.unique h)

theorem unique (k : Sits a' x) : a = a' := Subtype.ext (h.seat.unique k)

theorem congr (e : ∀ᶠ i in (l : Filter I), x i = x' i) : Sits a x' :=
  h.seat.congr e

theorem eq (k : Sits a' x') (e : ∀ᶠ i in (l : Filter I), x i = x' i) : a = a' :=
  (h.congr e).unique k

theorem le (k : Sits a' x') (e : ∀ᶠ i in (l : Filter I), x i ≤ x' i) : a ≤ a' :=
  h.seat.le k e

theorem eq_iff (k : Sits a' x') :
    a = a' ↔ Tendsto (fun i => dist (x i) (x' i)) l (𝓝 0) :=
  Subtype.coe_inj.symm.trans (UL.eq_iff h.seat.rep k)

theorem iff :
    Sits a x' ↔ Tendsto (fun i => dist (x' i) (x i)) l (𝓝 0) :=
  UL.rep_iff h.seat.rep

theorem act (e : A ≅ B) :
    Sits (e ◃ a) (fun i => (piEval G i).mapIso e ◃ x i) :=
  h.seat.act e

theorem blk (k : Sits b y) (s : SumFrame A B C) :
    Sits s⟬a, b⟭ (fun i => (s.image (piEval G i))⟬x i, y i⟭) :=
  h.seat.blk k s

theorem ten (k : Sits b y) :
    Sits (a ⊗ₛ b) (fun i => x i ⊗ₛ y i) :=
  (h.seat.ten k).congr (.of_forall fun i => (X i).act_refl (x i ⊗ₛ y i))

theorem sup (k : Sits a' x') : Sits (a ⊔ a') (fun i => x i ⊔ x' i) := h.seat.sup k
theorem inf (k : Sits a' x') : Sits (a ⊓ a') (fun i => x i ⊓ x' i) := h.seat.inf k

theorem shift_lim {r : I → ℝ} {t} (e : Tendsto r l (𝓝 t)) :
    Sits (shift t a) (fun i => shift (r i) (x i)) := h.seat.shift_lim e

theorem shift (t) : Sits (shift t a) (fun i => shift t (x i)) := h.seat.shift t

theorem crop (k : Sits a' x') (t) :
    Sits (crop a t a') (fun i => crop (x i) t (x' i)) := h.seat.crop k t

theorem dist_lim (k : Sits a' x') :
    Tendsto (fun i => dist (x i) (x' i)) l (𝓝 (dist a a')) :=
  h.seat.dist_lim k

theorem vol_lim :
    Tendsto (fun i => vol (x i)) l (𝓝 (vol a)) := h.seat.vol_lim

theorem gap_lim (k : Sits a' x') :
    Tendsto (fun i => gap (x i) (x' i)) l (𝓝 (gap a a')) := h.seat.gap_lim k

theorem pair_lim (k : Sits a' x') :
    Tendsto (fun i => pair (x i) (x' i)) l (𝓝 (pair a a')) := h.seat.pair_lim k

theorem cross_lim {b' : p.raw.pt B} {y'}
    (h' : Sits a' x') (k : Sits b y) (k' : Sits b' y') :
    Tendsto (fun i => cross (x i) (x' i) (y i) (y' i)) l (𝓝 (cross a a' b b')) :=
  (((((h.ten k).dist_lim (h'.ten k')).pow 2).sub ((h.dist_lim h').pow 2)).sub
    ((k.dist_lim k').pow 2)).div_const 2

theorem centered (hc : ∀ᶠ i in (l : Filter I), Centered (x i)) :
    Centered a :=
  tendsto_nhds_unique_of_eventuallyEq (sits_zero.cross_lim h sits_zero h) tendsto_const_nhds hc

omit h in
theorem proj (k : Sits c z) (s : SumFrame A B C) :
    Sits (prj s c) (fun i => prj (s.image (piEval G i)) (z i)) :=
  k.seat.proj s

omit h in
theorem restr (k : Sits c z) (s : SumFrame A B C) :
    Sits (rst s c) (fun i => rst (s.image (piEval G i)) (z i)) :=
  k.seat.restr s

variable [∀ i, (X i).Geo] [p.raw.Geo]

theorem mix_lim (k : Sits a' x') {r : I → ℝ} {t} (e : Tendsto r l (𝓝 t)) :
    Sits (mix t a a') (fun i => mix (r i) (x i) (x' i)) := by
  rw [Sits, Region.val_mix]
  exact h.seat.mix_lim k e

theorem mix (k : Sits a' x') (t) :
    Sits (mix t a a') (fun i => mix t (x i) (x' i)) :=
  h.mix_lim k tendsto_const_nhds

theorem mid (k : Sits a' x') :
    Sits (mid a a') (fun i => mid (x i) (x' i)) := h.mix k _

variable [∀ i, (X i).Conical] [p.raw.Conical]

theorem scale_lim {r : I → ℝ} {t} (e : Tendsto r l (𝓝 t)) :
    Sits (scale t a) (fun i => scale (r i) (x i)) := by
  rw [Sits, Region.val_scale]
  exact h.seat.scale_lim e

theorem scale (t) : Sits (scale t a) (fun i => scale t (x i)) :=
  h.scale_lim tendsto_const_nhds

theorem plus (k : Sits a' x') : Sits (plus a a') (fun i => plus (x i) (x' i)) :=
  (h.mid k).scale _

end Sits

theorem obeys_piAmbient {L : Law} (h : ∀ᶠ i in (l : Filter I), (X i).Obeys L) :
    (piAmbient l X).Obeys L :=
  obeys_ul (h.mono fun i => ((X i).pullEmb (piEval G i)).obeys)

end Raw

variable {P : Places}
open Raw

namespace System.ul

variable (l : Ultrafilter I) (S : ∀ i, System P (G i))

abbrev gen := (piAmbient l (fun i => (S i).gen)).tightPart
abbrev loc (v) := (piAmbient l (fun i => (S i).loc v)).univRegion.raw

def R (v) (a : (gen l S).pt A) : (loc l S v).pt A :=
  ⟨piMk l _ (fun i => (S i).R v (piRow a i)), trivial⟩

variable {l S} {a : (gen l S).pt A} {x}

theorem R_sits (h : Sits a x) (v) :
    Sits (R l S v a) (fun i => (S i).R v (x i)) := by
  have hr := sits a
  have hb := hr.bd
  have hb' : UL.Bd l 0 (fun i => (S i).R v (piRow a i)) := hb.imp fun _ hb =>
    hb.mono fun i hi => by
      change dist ((S i).R v _) 0 ≤ _
      rw [dist_comm, norm_R, dist_comm]
      exact hi
  refine ((sits_mk hb' _ : Sits (R l S v a) _).iff).2 ?_
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (S i).dist_R ..) (hr.iff.mp h)

end System.ul

open System.ul in
abbrev System.ul (l : Ultrafilter I) (S : ∀ i, System P (G i)) :
    System P (piRig G) where
  gen := System.ul.gen l S
  loc := System.ul.loc l S
  R v _ := System.ul.R l S v
  dist_R v _ a b := le_of_tendsto_of_tendsto'
    ((R_sits (sits a) v).dist_lim (R_sits (sits b) v)) ((sits a).dist_lim (sits b))
    (fun i => (S i).dist_R ..)
  norm_R v _ a := tendsto_nhds_unique_of_eventuallyEq
    (sits_zero.dist_lim (R_sits (sits a) v)) (sits_zero.dist_lim (sits a))
    (.of_forall fun i => (S i).norm_R ..)
  R_shift v _ t a := (R_sits ((sits a).shift t) v).eq ((R_sits (sits a) v).shift t)
    (.of_forall fun i => (S i).R_shift ..)
  R_act v _ _ e a := (R_sits ((sits a).act e) v).eq ((R_sits (sits a) v).act e)
    (.of_forall fun i => (S i).R_act ..)
  R_ten v _ _ a b := (R_sits ((sits a).ten (sits b)) v).eq
    ((R_sits (sits a) v).ten (R_sits (sits b) v)) (.of_forall fun i => (S i).R_ten ..)
  R_blk v _ _ _ s a b := (R_sits ((sits a).blk (sits b) s) v).eq
    ((R_sits (sits a) v).blk (R_sits (sits b) v) s) (.of_forall fun i => (S i).R_blk ..)

variable {l : Ultrafilter I} {S : ∀ i, System P (G i)}

theorem Raw.Sits.R {a : (System.ul l S).gen.pt A} {x}
    (h : Sits a x) (v) :
    Sits ((System.ul l S).R v a) (fun i => (S i).R v (x i)) :=
  System.ul.R_sits h v

theorem System.obeys_ul {L : Law} (h : ∀ᶠ i in (l : Filter I), (S i).gen.Obeys L) :
    (System.ul l S).gen.Obeys L :=
  (tightRegion _).emb.obeys (obeys_piAmbient h)

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
