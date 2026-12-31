module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pressure.Deposit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Weight
import Mathlib.Tactic.Positivity

/-!
# Nonnegativity after pressure adjustment

Limiting fee on a domain closed under sublattice operations. Assume
nonnegativity, vanishing on fixed coordinate cells, and submodularity
of the net fee (subtract the pressure). Then net fee is nonnegative.

Proof: net fee already vanishes on fixed cells by pressure on
weight-homogeneous cuts. Split recursively along fixed cells,
using submodularity to assemble the assertion. On a narrow cell,
localized pressure is small.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
variable {σ : Type*} {b : BaseGeo X}
namespace Reel

variable (r : Reel b σ)

def range := b.L * r.v.span.hi + r.h.span.hi

lemma range_nn : 0 ≤ r.range :=
  add_nonneg
    (mul_nonneg b.pos.le (r.v.lo.ge.trans r.v.span.ok))
    (r.h.lo.ge.trans r.h.span.ok)

/-- Coordinate pixel. -/
def pixel (p : σ) (i j k : Strip) :=
  ((r.v.line p).bin i).lit ⊓ ((r.h.line p).bin j).lit ⊓ (b.band.bin k).lit

@[simp] lemma pixel_top (p) :
    r.pixel p r.v.span r.h.span b.freq = ⊤ := by simp [pixel]

lemma pixel_keeps {p a} (h : (r.wall p).allows a) (i j k) :
    a.Keeps (r.pixel p i j k) :=
  ((((r.v.line p).bin_compat (fun _ => (wall_vert h _).symm) i).symm.1).inf
    (((r.h.line p).bin_compat (fun _ => (wall_hor h _).symm) j).symm.1)).inf
    ((b.band.bin_compat (fun _ => (wall_band h _).symm) k).symm.1)

private def Branch (p : σ) (u l d : Sb X) :=
  ∃ a, (r.wall p).allows a ∧ l = a.lit ⊓ u ∧ d = a.dim ⊓ u

private lemma vert_branch (p i j k) :
    r.Branch p (r.pixel p i j k) (r.pixel p i.left j k) (r.pixel p i.right j k) := by
  refine ⟨(r.v.line p).pre i.mid,fun _ h => h.1 _,?_⟩
  rw [pixel,pixel,pixel,Line.bin_left,Line.bin_right]
  constructor <;> ac_rfl

private lemma hor_branch (p i j k) :
    r.Branch p (r.pixel p i j k) (r.pixel p i j.left k) (r.pixel p i j.right k) := by
  refine ⟨(r.h.line p).pre j.mid,fun _ h => h.2.1 _,?_⟩
  rw [pixel,pixel,pixel,Line.bin_left,Line.bin_right]
  constructor <;> ac_rfl

private lemma band_branch (p i j k) :
    r.Branch p (r.pixel p i j k) (r.pixel p i j k.left) (r.pixel p i j k.right) := by
  refine ⟨b.band.pre k.mid,fun _ h => h.2.2 _,?_⟩
  rw [pixel,pixel,pixel,Line.bin_left,Line.bin_right]
  constructor <;> ac_rfl

variable [Measured C] [LengthComplete C]

lemma weight_bot {p} {t} (ht : t ≤ 0) :
    (r.weight p t).lit = ⊥ :=
  le_bot_iff.mp ((r.weight_h _ _).trans (r.h.pkt_bot p ht).le)

lemma weight_top {p} {t} (ht : r.range < t) :
    (r.weight p t).lit = ⊤ := by
  have h := r.head_weight p (r.v.lo.ge.trans r.v.span.ok) ht
  simpa [head_lit,r.h.pkt_top _ le_rfl,r.v.pkt_top _ le_rfl,BaseGeo.L] using h

structure Ledger (P : σ) extends Taper r.range (r.weight P) where
  Fin : (ℕ → Sb X) → Prop
  fee : (ℕ → Sb X) → ℝ
  inf {U V} : Fin U → Fin V → Fin (U ⊓ V)
  sup {U V} : Fin U → Fin V → Fin (U ⊔ V)
  fee_nn {U} : Fin U → 0 ≤ fee U
  cell (i j k) : Fin (steady (r.pixel P i j k)) ∧ fee (steady (r.pixel P i j k)) = 0
  submod {U V} : Fin U → Fin V →
    (fee (U ⊓ V) - toTaper.gain (U ⊓ V)) + (fee (U ⊔ V) - toTaper.gain (U ⊔ V)) ≤
      (fee U - toTaper.gain U) + (fee V - toTaper.gain V)


namespace Ledger
variable {r} {P : σ} (l : Ledger r P)

def net (U) := l.fee U - l.gain U

def Free (U) := l.Fin U ∧ l.net U = 0

lemma net_submod {U V} (hu : l.Fin U) (hv : l.Fin V) :
    l.net (U ⊓ V) + l.net (U ⊔ V) ≤ l.net U + l.net V :=
  l.submod hu hv

lemma pixel_free (i j k) : l.Free (steady (r.pixel P i j k)) :=
  ⟨(l.cell ..).1,by
    rw [net,(l.cell ..).2,l.toTaper.fixed_zero _ (fun _ =>
      r.pixel_keeps (r.weight_wall _ _) ..),sub_self]⟩

lemma bot_free : l.Free (steady ⊥) := by
  let i : Strip := ⟨0,0,le_rfl⟩
  have e : r.pixel P i i i = ⊥ := by
    simp [pixel,Line.bin_lit,i]
  rw [← e]
  exact l.pixel_free ..

private def Supports (ε : ℝ) (u : Sb X) :=
  l.Free (steady u) ∧ ∀ U, U ≤ steady u → l.Fin U → -(ε*bulk U) ≤ l.net U


private lemma branch {i j k x y ε} (b : r.Branch P (r.pixel P i j k) x y)
    (left : l.Supports ε x) (right : l.Supports ε y) :
    l.Supports ε (r.pixel P i j k) := by
  have z := l.pixel_free i j k
  obtain ⟨a,h,lx,ly⟩ := b
  have total : x ⊔ y = r.pixel P i j k := by
    rw [lx,ly,(r.pixel_keeps h ..).split]
  have disj : x ⊓ y = ⊥ := by rw [lx,ly,inf_inf_inf_comm,lit_inf_dim,bot_inf_eq]
  refine ⟨z,fun U hu fin => ?_⟩
  let X' := steady x
  let Y := steady y
  have w : X' ⊔ Y = steady (r.pixel P i j k) := funext fun _ => total
  have wx : U ⊔ X' ⊔ Y = steady (r.pixel P i j k) := by
    rw [sup_assoc,w,sup_eq_right.mpr hu]
  have f : l.net X' = 0 := left.1.2
  have g : l.net Y = 0 := right.1.2
  have p1 := l.net_submod (V:=X') fin left.1.1
  have k' : l.Fin (U ⊔ X') := l.sup fin left.1.1
  have p2 := l.net_submod (V:=Y) k' right.1.1
  have p3 := left.2 (U ⊓ X') inf_le_right (l.inf fin left.1.1)
  have p4 := right.2 ((U ⊔ X') ⊓ Y) inf_le_right (l.inf k' right.1.1)
  have rank : bulk (U ⊓ X') + bulk ((U ⊔ X') ⊓ Y) = bulk U := by
    have a := bulk_split X' Y
    have c := bulk_split (U ⊔ X') Y
    rw [wx] at c
    rw [w,show X' ⊓ Y = steady ⊥ from funext fun _ => disj] at a
    rw [show bulk (X:=X) (steady ⊥) = 0 by simp] at a
    linarith only [a,c,bulk_split U X']
  rw [wx,z.2] at p2
  rw [← rank]
  linarith only [p1,p2,p3,p4,f,g]

private lemma top_supports {ε} (he : 0 < ε) : l.Supports ε ⊤ := by
  have a0 : 0 ≤ r.v.span.hi := r.v.lo.ge.trans r.v.span.ok
  let d := ε / (b.L + r.v.span.hi + 1)
  have L := b.pos
  have d0 : 0 < d := div_pos he (by positivity)
  rw [← r.pixel_top P]
  refine r.v.span.bisect d0 (fun i _ => l.Supports ε (r.pixel P i r.h.span b.freq))
    (fun i hi wi => ?_) (fun _ _ => l.branch (r.vert_branch ..))
  refine r.h.span.bisect d0 (fun j _ => l.Supports ε (r.pixel P i j b.freq))
    (fun j hj wj => ?_) (fun _ _ => l.branch (r.hor_branch ..))
  refine b.freq.bisect d0 (fun k _ => l.Supports ε (r.pixel P i j k))
    (fun k hk wk => ?_) (fun _ _ => l.branch (r.band_branch ..))
  have i0 := r.v.lo.ge.trans hi.1
  have j0 := r.h.lo.ge.trans hj.1
  have k0 := b.positive.le.trans hk.1
  let s := k.lo*i.lo + j.lo
  let t := k.hi*i.hi + j.hi
  have e : t - s ≤ ε := by
    have v1 := mul_le_mul (show k.hi ≤ b.L from hk.2) wi.le i.width_nn L.le
    have v2 := mul_le_mul wk.le (i.ok.trans hi.2) i0 d0.le
    have de : d * (b.L + r.v.span.hi + 1) = ε := div_mul_cancel₀ _ (by positivity)
    unfold Strip.width at v1 v2 wj
    unfold s t
    linarith only [v1,v2,de,wj]
  refine ⟨l.pixel_free ..,fun U hu fin => ?_⟩
  have bot : steady ⊥ ≤ U := fun _ => bot_le
  have lo := r.tail_dim (t:=s) P k0 (y:=i.lo) (z:=j.lo) le_rfl
  have gain : l.gain U - l.gain (steady ⊥) ≤
      (t-s)*(bulk U - bulk (X:=X) (steady ⊥)) := by
    refine l.localized bot (by unfold s; positivity) ?_ ?_ ?_ ?_
    · exact add_le_add (mul_le_mul (k.ok.trans hk.2) (i.ok.trans hi.2) i0 L.le)
        (j.ok.trans hj.2)
    · exact add_nonneg (mul_nonneg (k0.trans k.ok) (i0.trans i.ok)) (j0.trans j.ok)
    · exact fun n => (hu n).trans ((inf_le_inf (inf_le_inf inf_le_right inf_le_right)
        inf_le_right).trans lo)
    · exact fun w h n => (hu n).trans ((inf_le_inf (inf_le_inf inf_le_left inf_le_left)
        inf_le_left).trans (r.head_weight P (i0.trans i.ok) h))
  have bu := bulk_mono bot
  rw [l.toTaper.fixed_zero _ (fun _ => keeps_bot _)] at gain
  rw [bulk_steady,rk_bot] at bu gain
  rw [net]
  linarith only [l.fee_nn fin,gain,mul_le_mul_of_nonneg_right e bu]

open Filter _root_.Topology

lemma net_nonneg {U} (hu : l.Fin U) : 0 ≤ l.net U := by
  have g : -(0 * bulk U) ≤ l.net U := by
    refine le_of_tendsto
      (((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) tendsto_id).mul_const _).neg) ?_
    exact eventually_mem_nhdsWithin.mono fun _ h =>
      (l.top_supports h).2 U (fun _ => le_top) hu
  simpa using g

lemma free_sup {U V} (hu : l.Free U) (hv : l.Free V) : l.Free (U ⊔ V) := by
  have k := l.sup hu.1 hv.1
  exact ⟨k,le_antisymm (by
    linarith only [l.net_submod hu.1 hv.1,l.net_nonneg (l.inf hu.1 hv.1),hu.2,hv.2])
    (l.net_nonneg k)⟩

lemma keeps_of_gain {u} (h : 0 ≤ l.gain (steady u)) (t) : (r.weight P t).Keeps u := by
  rcases le_or_gt t 0 with a|a
  · exact keeps_lit_le (by rw [r.weight_bot a]; exact bot_le)
  rcases le_or_gt t r.range with c|c
  · exact l.toTaper.keeps_of_gain u h a c (r.weight_left ..)
  · exact keeps_le_lit (by rw [r.weight_top c]; exact le_top)

end Ledger

/-! ## Rising stamps -/

def patch (Q : ℕ → σ) (u) (i : Strip) (y z : ℝ) (n) :=
  (b.band.bin i).lit ⊓ r.rect u ⟨Q n,y,z⟩

omit [Measured C] [LengthComplete C] in
lemma patch_meet (Q u i) {y y' z z'} (hy : y ≤ y') (hz : z ≤ z') :
    r.patch Q u i y z' ⊓ r.patch Q u i y' z = r.patch Q u i y z :=
  funext fun _ =>
    le_antisymm
      (fun _ h => ⟨h.1.1,⟨h.1.2.1.1,h.2.2.1.2⟩,h.1.2.2⟩)
      (le_inf (inf_le_inf le_rfl (r.rect_mono le_rfl le_rfl hz))
        (inf_le_inf le_rfl (r.rect_mono le_rfl hy le_rfl)))

def vdom := Set.Icc 0 r.v.span.hi
def hdom := Set.Icc 0 r.h.span.hi

namespace Ledger
variable {r} {P : σ} (l : Ledger r P)

structure See {E : ℝ → Sb X} (pr : Pressure r.range E) (R : ℝ → ℝ → ℕ → Sb X)
    (i : Strip) (c : ℝ) : Prop where
  full {y z} : y ∈ r.vdom → z ∈ r.hdom → pr.Full (R y z) (c-i.lo*y-z)
  add : ∀ t, 0 ≤ t → t ≤ r.range → ∀ y z y' z',
    pr.f (R y z) t + pr.f (R y' z') t ≤
      pr.f (R y z ⊓ R y' z') t + pr.f (R y z ⊔ R y' z') t

structure Burns (Q : ℕ → σ) (u : ℝ) (i : Strip) : Prop where
  fin {y z} : y ∈ r.vdom → z ∈ r.hdom → l.Fin (r.patch Q u i y z)
  mass : ∃ d : ℝ, 0 ≤ d ∧ ∀ y ∈ r.vdom, ∀ z ∈ r.hdom,
    bulk (r.patch Q u i y z) = y*z*d
  height {y z} : y ∈ r.vdom → z ∈ r.hdom →
    l.fee (r.patch Q u i y z) ≤
      (i.hi*(r.v.span.hi-y)+(r.h.span.hi-z)) * bulk (r.patch Q u i y z)
  payP : See l.p (r.patch Q u i) i (r.range - i.width * r.v.span.hi)
  payQ : See l.q (r.patch Q u i) i (i.lo * r.v.span.hi + r.h.span.hi)

variable {Q : ℕ → σ} {u : ℝ}

/-- Estimate the cost for extending U to the stamp. A strip of depth m is
assumed already in U. The error is suitable to sum over narrow bands. -/
lemma burn_bound {i} (hi : i ≤ b.freq) (h : l.Burns Q u i)
    {y z} (hy : y ∈ r.vdom) (hz : z ∈ r.hdom) {m} (joint : m ∈ Set.Icc 0 z)
    {U} (lo : r.patch Q u i y m ≤ U) (hiV : U ≤ r.patch Q u i y z) :
    l.fee (r.patch Q u i y z) - l.gain U ≤
      (i.lo*r.v.span.hi + r.h.span.hi-2*m)*(bulk (r.patch Q u i y z)-bulk U) +
      2 * (i.width * r.v.span.hi) * bulk (r.patch Q u i y z) := by
  obtain ⟨d,hd,mass⟩ := h.mass
  let R := r.patch Q u i
  have bound {E} (pr : Pressure (X:=X) r.range E) (c) (s : See pr R i c)
      (hc : r.h.span.hi ≤ c) :
      (c-i.lo*(y/2)-z/2)*bulk (R y z) ≤ pr.f U r.range + (c-m)*(bulk (R y z)-bulk U) := by
    refine pr.average R l.nonneg hy.1 hz.1 c (b.positive.le.trans hi.1) hd ?_ (r.patch_meet Q u i)
      s.add ?_ joint (joint.2.trans (hz.2.trans hc)) lo hiV
    · exact fun _ a _ k => mass _ ⟨a.1,a.2.trans hy.2⟩ _ ⟨k.1,k.2.trans hz.2⟩
    · exact fun _ a _ k => s.full ⟨a.1,a.2.trans hy.2⟩ ⟨k.1,k.2.trans hz.2⟩
  have a := r.v.lo.ge.trans r.v.span.ok
  have wa := mul_nonneg i.width_nn a
  have q := le_add_of_nonneg_left (a:=r.h.span.hi)
    (mul_nonneg (b.positive.le.trans hi.1) a)
  have x := bound _ _ h.payP (q.trans (by
    unfold range Strip.width
    linarith only [mul_le_mul_of_nonneg_right (show i.hi ≤ b.L from hi.2) a]))
  have w := bound _ _ h.payQ q
  have nn : 0 ≤ bulk (R y z) := by
    simpa using bulk_mono (show steady ⊥ ≤ R y z from fun _ => bot_le)
  have yy := mul_nonneg (mul_nonneg i.width_nn hy.1) nn
  rw [Taper.gain]
  unfold Strip.width at *
  linarith only [x,w,h.height hy hz,yy,mul_nonneg wa (sub_nonneg.mpr (bulk_mono hiV))]

open Filter _root_.Topology

/-- Elimination of band width errors for a subadditive quantity,
by arbitrarily fine subdivision. -/
lemma no_escape (g : (ℕ → Sb X) → ℝ) (h : ∀ i, i ≤ b.freq → l.Burns Q u i)
    {y z} (hy : y ∈ r.vdom) (hz : z ∈ r.hdom)
    (small : ∀ i, i ≤ b.freq → let V := r.patch Q u i y z
      g V ≤ 2 * (i.width * r.v.span.hi) * bulk V)
    (add : ∀ x, l.Fin x → ∀ w, l.Fin w → x ⊓ w = steady ⊥ → g (x ⊔ w) ≤ g x + g w)
    {i} (hi : i ≤ b.freq) :
    g (r.patch Q u i y z) ≤ 0 := by
  let V j := r.patch Q u j y z
  have f j (hj : j ≤ b.freq) : l.Fin (V j) := (h j hj).fin hy hz
  have bound {d : ℝ} (hd : 0 < d) :
      g (V i) ≤ 2 * (d*r.v.span.hi)*bulk (V i) := by
    refine i.bisect hd (fun j _ => g (V j) ≤ 2 * (d*r.v.span.hi)*bulk (V j)) ?_ ?_
    · intro j hj w
      refine (small _ (hj.trans hi)).trans ?_
      have nn : 0 ≤ bulk (V j) := by
        simpa using bulk_mono (show steady ⊥ ≤ V j from fun _ => bot_le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right w.le (r.v.lo.ge.trans r.v.span.ok)) (by norm_num)) nn
    · intro j hj left right
      have k := hj.trans hi
      have sup : V j.left ⊔ V j.right = V j := funext fun n => by
        simp only [V,Pi.sup_apply,patch,Line.bin_left,Line.bin_right,inf_assoc]
        exact (((b.band.bin_compat_pre ..).symm.1.inf (r.band_rect ..))).split
      have disj : V j.left ⊓ V j.right = steady ⊥ := funext fun n => by
        simp only [V,Pi.inf_apply,patch,Line.bin_left,Line.bin_right,steady]
        rw [inf_inf_inf_comm,inf_inf_inf_comm (b.band.pre j.mid).lit,lit_inf_dim]
        simp
      have e := bulk_split (V j.left) (V j.right)
      have g := add _ (f _ (j.left_le.trans k)) _ (f _ (j.right_le.trans k)) disj
      rw [sup] at g
      rw [sup,disj,bulk_steady,rk_bot,add_zero] at e
      rw [e]
      linarith only [g,left,right]
  have z : g (V i) ≤ 2 * (0*r.v.span.hi)*bulk (V i) :=
    ge_of_tendsto ((tendsto_const_nhds.mul
      ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) tendsto_id).mul_const _))
        |>.mul_const _) (eventually_mem_nhdsWithin.mono fun _ hd => bound hd)
  simpa using z

lemma patch_free (h : ∀ i, i ≤ b.freq → l.Burns Q u i)
    {y z} (hy : y ∈ r.vdom) (hz : z ∈ r.hdom) {i} (hi : i ≤ b.freq) :
    l.Free (r.patch Q u i y z) := by
  have f := (h _ hi).fin hy hz
  refine ⟨f,le_antisymm (l.no_escape l.net h hy hz ?_ ?_ hi) (l.net_nonneg f)⟩
  · intro j hj
    simpa [net] using l.burn_bound hj (h _ hj) hy hz ⟨hz.1,le_rfl⟩ le_rfl le_rfl
  · intro x fx y fy disj
    simpa [disj,l.bot_free.2] using l.net_submod fx fy

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Ledger
