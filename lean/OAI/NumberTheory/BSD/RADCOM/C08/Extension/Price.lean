module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Arena
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit

/-!
# Pure arena pricing

In a pure arena, a scan with vertical recovery at identity gives
a precise lower bound for slot degree.

Using the boost condition, we also show equality in a meet case,
starting from equality on two cuts and vertical modular equality.
This will ensure span by saturated subbundles lifts correctly.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
noncomputable section
universe u

/-! Restricting an interval to a cut. -/
section
variable {W : Coh} {s : W.C.Slice} {x : W.G.Cut}

def shorten (s : W.C.Slice) (x : W.G.Cut) : W.C.Slice :=
  s.thenDo (W.preSlice s.obj x)

lemma shorten_sat (h : W.Sat s) (hx : W.Reg s.obj x) :
    W.Sat (shorten s x) :=
  h.thenDo hx.preSlice rfl

variable [W.Strict]

lemma shorten_flat (h : W.Sat s) (hx : W.Reg s.obj x) :
    (W.η.slice s).Flatten ((W.η.ob s.obj).subSlice x) (W.η.slice (shorten s x)) := by
  rw [← hx.eta_preSlice]
  exact (h.valid.flatten hx.preSlice.valid rfl).map (F := W.η)

lemma shorten_lo (h : W.Sat s) (hx : W.Reg s.obj x) :
    (W.η.slice (shorten s x)).lo = (W.η.slice s).lo := by
  rw [(shorten_flat h hx).lo, Ob.lo_subSlice, Slice.pull_bot]

lemma shorten_hi (h : W.Sat s) (hx : W.Reg s.obj x) :
    (W.η.slice (shorten s x)).hi = (W.η.slice s).pull x := by
  rw [(shorten_flat h hx).hi, Ob.hi_subSlice hx.le]

end

lemma shorter_bound {W : Coh} [W.Here] {A : W.C.Ob} {x y : W.G.Cut}
    (hx : W.Reg A x) (hy : W.Reg A y) (h : x ≤ y) (t : ℝ) :
    W.deg A x ≤ W.deg A y + t * (len x - len y) + (W.slope (W.pre A y)).put t := by
  have seg := hy.leftSeg
  rw [hy.slope_pre, seg.put]
  have l : W.deg A x - t * len x ≤ _ := seg.score_le ⟨hx,bot_le,h⟩ t
  change _ ≤ _ + (_ - (W.deg A y - t * len y))
  linarith only [l]

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
local notation "ℓ" => p.loom Φ c S ρ P

/-- Representatives with a price and negative UI. -/
public structure Estimate (j : L.BLink) (w : ι → W.G.Cut) (y : D.G.Cut) (price : ℝ) :
    Prop where
  cut : j.g.Cut w y
  ev : ∀ᶠ i in U, W.Reg (j.src i) (w i)
  lim : Tendsto (fun i => W.deg (j.src i) (w i)) U (𝓝 price)
  negative (ε : ℝ) (hε : 0 < ε) :
    ∃ t, ∀ᶠ i in U, (W.slope (W.pre (j.src i) (w i))).put t ≤ ε

namespace Estimate
variable {j : L.BLink} {w : ι → W.G.Cut} {y : D.G.Cut} {price : ℝ}
variable (h : Estimate j w y price)
include h

omit [W.Here] in
public lemma lower : D.Reg j.tgt y ∧ price ≤ D.deg j.tgt y :=
  j.relax.lower h.cut h.ev h.lim

omit [W.Here] in
public lemma recover (e : D.deg j.tgt y = price) : j.Recover w y :=
  ⟨h.cut,h.lower.1,h.ev,e.symm ▸ h.lim⟩

lemma exact_of_le {v : ι → W.G.Cut} (r : j.Recover v y) (le : v ≤ w) :
    D.deg j.tgt y = price := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) h.lower.2
  obtain ⟨t,ut⟩ := h.negative ε hε
  have conv := (h.lim.add ((r.cut.len.sub h.cut.len).const_mul t)).add_const ε
  rw [sub_self, mul_zero, add_zero] at conv
  apply le_of_tendsto_of_tendsto r.lim conv
  filter_upwards [r.ev, h.ev, ut] with i r' h' u
  exact (shorter_bound r' h' (le i) t).trans (by gcongr)

lemma exact_inf {w₁ w₂ : ι → W.G.Cut} {y₁ y₂ : D.G.Cut}
    (r₁ : j.Recover w₁ y₁) (r₂ : j.Recover w₂ y₂)
    (hw : w₁ ⊓ w₂ ≤ w) (hy : y ≤ y₁ ⊓ y₂) :
    D.deg j.tgt y = price := by
  obtain ⟨v,hv⟩ := j.exists_recover h.lower.1
  have hv' := (hv.inf_sup r₁ (le_inf_iff.mp hy).1).1
  apply h.exact_of_le (hv'.inf_sup r₂ (le_inf_iff.mp hy).2).1
  rw [inf_assoc]
  exact inf_le_right.trans hw

end Estimate

namespace Arena
variable {a : Arena L G}
variable {Y : ι → W.G.Cut} {v : ZSeq G ι → ι → W.G.Cut} {w : ι → W.G.Cut} {x y : D.G.Cut}
variable (hp : p.Valid Φ c S ρ P)
include hp

lemma interval {s t : W.C.Slice} {i : ι}
    (hs : Coded Φ s) (ht : Hatted (p.src i) (p.hat i) s t) {B : W.C.Ob}
    (e : B = (W.place none).shift (c i) s.obj) :
    W.d t.obj = W.r B * D.d S + W.d B * (ρ * P.comass) := by
  rw [e, Place.r_shift, Place.d_shift, W.place_weight, ht.sat.d_obj,
    hs.sat.d_obj, hs.sat.r_obj, ht.lo, ht.hi, ht.host,
    (hp.indu i).deg hs.hi, (hp.indu i).deg hs.lo, hp.d]
  ring

public theorem Pure.degree (ha : a.Pure p Φ c) :
    D.d a.slot = (ℓ).bill (D.r (a.vertical 1)) (D.d (a.vertical 1)) := by
  rw [← ha.tgt_t, ← ha.tgt]
  apply tendsto_nhds_unique a.k.d
  have conv := ((a.j 1).r.mul_const (D.d S)).add ((a.j 1).d.mul_const (ρ * P.comass))
  refine conv.congr' ?_
  filter_upwards [ha.coded 1, ha.hat, ha.src_one, ha.src_t] with i g t e f
  rw [f]
  exact (interval hp g t e).symm

public theorem Scan.estimate (ha : a.Hot p Φ c)
    (h : a.Scan p Φ Y v w) (rv : (a.j 1).Recover (v 1) x) (rw' : a.k.g.Cut w y) :
    Estimate a.k w y ((ℓ).bill (len x) (D.deg (a.vertical 1) x)) := by
  have hx : ∀ᶠ i in U, W.Reg (a.s 1 i).obj (v 1 i) := by
    filter_upwards [rv.ev, ha.src_one] with i reg e
    rwa [e, Place.reg_shift] at reg
  have origin :
      ∀ᶠ i in U,
        Φ.Code (a.s 1 i).host ((a.g 1 i).pull (v 1 i)) ∧
        p.hat i (a.s 1 i).host ((a.g 1 i).pull (v 1 i)) = (a.h i).pull (w i) := by
    filter_upwards [h.code, h.origin, h.hat, ha.host 1] with i ci e hi f
    rw [f, ← ha.same, ← e]
    exact ⟨ci,hi⟩
  have hy : ∀ᶠ i in U, W.Reg (a.t i).obj (w i) := by
    filter_upwards [ha.hat, origin, a.k.host_src rw', ha.src_t] with i ht o hi e
    rw [e] at hi
    apply (ht.sat.reg_pull_iff hi.le).mp
    change W.Reg _ ((a.h i).pull _)
    rw [ht.host, ← o.2]
    exact (hp.indu i).reg o.1
  have ev : ∀ᶠ i in U, W.Reg (a.k.src i) (w i) := by
    filter_upwards [hy, ha.src_t] with i yi e
    rwa [e]
  let s i := shorten (a.s 1 i) (v 1 i)
  let t i := shorten (a.t i) (w i)
  have hs : ∀ᶠ i in U, Coded Φ (s i) := by
    filter_upwards [ha.coded 1, hx, origin] with i g x o
    unfold s
    refine ⟨shorten_sat g.sat x, ?_, ?_⟩
    · rw [shorten_lo g.sat x]
      exact g.lo
    · rw [shorten_hi g.sat x]
      exact o.1
  have ht : ∀ᶠ i in U, Hatted (p.src i) (p.hat i) (s i) (t i) := by
    filter_upwards [ha.sat 1, ha.hat, hx, hy, origin] with i g k x y o
    unfold s t
    refine ⟨shorten_sat k.sat y, k.host, ?_, ?_⟩
    · rw [shorten_lo k.sat y, shorten_lo g x]
      exact k.lo
    · rw [shorten_hi k.sat y, shorten_hi g x]
      exact o.2.symm
  have twist : ∀ᶠ i in U, W.pre ((a.j 1).src i) (v 1 i) =
      (W.place none).shift (c i) (s i).obj := by
    filter_upwards [hx, ha.src_one] with i x e
    rw [e]
    exact Place.pre_shift _ _ x
  have tgt : ∀ᶠ i in U, W.pre (a.k.src i) (w i) = (t i).obj := by
    filter_upwards [ha.src_t] with i e
    rw [e]
    rfl
  refine ⟨rw', ev, ?_, ?_⟩
  · rw [← ha.tgt]
    have conv := (rv.cut.len.mul_const (D.d S)).add (rv.lim.mul_const (ρ * P.comass))
    refine conv.congr' ?_
    filter_upwards [rv.ev, ev, hs, ht, twist, tgt] with i r k s' t' e f
    rw [← k.d_pre, ← r.d_pre, ← r.r_pre, f, interval hp s' t' e]
  · have boost : Boosted U c s := by
      intro r
      refine (ha.boosted r).congr' ?_
      filter_upwards [ha.sat 1, hx] with i g x
      unfold s
      rw [shorten_lo g x]
      rfl
    intro ε he
    obtain ⟨r, hr⟩ := hp.negative boost hs (rv.adm_pre.congr twist) ht ε he
    refine ⟨r,?_⟩
    filter_upwards [hr, tgt] with i ri f
    rwa [f]

public theorem Sync.price_inf [Φ.Basic] (ha : a.Hot p Φ c) {x' y'}
    (h : a.Sync p Φ x y) (k : a.Sync p Φ x' y')
    (e : Loom.Equality (a.vertical 1) x x') :
    D.deg a.slot (y ⊓ y') = (ℓ).bill (len (x ⊓ x')) (D.deg (a.vertical 1) (x ⊓ x')) := by
  obtain ⟨_,_,_,s,u,v⟩ := h
  obtain ⟨_,_,_,s',u',v'⟩ := k
  rw [← ha.tgt] at e
  rw [← ha.tgt_t]
  exact ((s.inf hp ha.toValid s').estimate hp ha
    ((u 1).lattice (u' 1) e.le).1 (v.cut.inf v'.cut)).exact_inf v v' le_rfl le_rfl

end Arena
end
end OAI.NumberTheory.BSD.RADCOM.Renew
