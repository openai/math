module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host

/-!
# Induced charts

A criterion via a relation (rather than function) on frames.
We think of `c.Induced e R` as: each `c` frame is realized by some
`e` frame, with matching degree on all cuts. Realization closed
under direct sums.

Then matching degrees applies on the sums so matches graphs of
arrows. All basic axioms descend, boxes if realization closed
under boxes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet} {S T : Shell G}

/-- `c` induced by `e` on realizing frames. -/
structure Induced {V : Type*} (c : Chart S V) (e : Chart T V)
    (R : S.F → T.F → Prop) : Prop where
  ok {A X} : c.Reg A X → S.Ok A
  total {A} : S.Ok A → ∃ A', R A A'
  src {A A'} : R A A' → S.Ok A
  tgt {A A'} : R A A' → T.Ok A'
  eta {A A'} : R A A' → S.η A = T.η A'
  same {A A'} : R A A' → (c.D A).Same (e.D A')
  plus {A A' B B'} : R A A' → R B B' → R (S.plus A B) (T.plus A' B')

namespace Induced

variable {R : S.F → T.F → Prop} {A B : S.F} {A' B' : T.F} {X : G.Cut}

section
variable {V : Type*} {c : Chart S V} {e : Chart T V} (h : c.Induced e R)
include h

theorem map {W : Type*} (f : V → W) : (c.map f).Induced (e.map f) R :=
  ⟨h.ok,h.total,h.src,h.tgt,h.eta,fun ha => (h.same ha).map f,h.plus⟩

theorem reg (ha : R A A') : c.Reg A X ↔ e.Reg A' X := (h.same ha).iff _

theorem deg (ha : R A A') (hx : c.Reg A X) : c.deg A X = e.deg A' X :=
  (h.same ha).eq hx

theorem deg' (ha : R A A') (hx : e.Reg A' X) : c.deg A X = e.deg A' X :=
  h.deg ha ((h.reg ha).mpr hx)

end

variable {c : Chart S ℝ} {e : Chart T ℝ} {f : G.Arr}

section
variable (h : c.Induced e R)
include h

theorem rational (ha : R A A') (hb : R B B') :
    c.Rational A B f ↔ e.Rational A' B' f :=
  ⟨fun hf => ⟨h.tgt ha, h.tgt hb, by rw [← h.eta ha, ← h.eta hb]; exact hf.on,
    (h.reg (h.plus ha hb)).mp hf.reg⟩,
    fun hf => ⟨h.src ha, h.src hb, by rw [h.eta ha, h.eta hb]; exact hf.on,
      (h.reg (h.plus ha hb)).mpr hf.reg⟩⟩

theorem closed [G.Length] (he : e.Closed) : c.Closed := by
  intro A oa
  obtain ⟨_,ha⟩ := h.total oa
  exact (h.same ha).symm.good (he (h.tgt ha))

theorem weak [G.Length] (he : e.Weak) : c.Weak := by
  intro A oa
  obtain ⟨_,ha⟩ := h.total oa
  exact (h.same ha).symm.weak (he (h.tgt ha))

variable (he : e.Law)
include he

theorem d (ha : R A A') : c.d A = e.d A' := by
  rw [Chart.d,Chart.d,h.eta ha,h.deg' ha (he.full (h.tgt ha))]

theorem pole (ha : R A A') (hb : R B B') (hf : c.Rational A B f) :
    c.pole A B f = e.pole A' B' f := by
  rw [Chart.pole,Chart.pole,h.d he ha,h.deg (h.plus ha hb) hf.reg]

theorem integral (ha : R A A') (hb : R B B') :
    c.Integral A B f ↔ e.Integral A' B' f :=
  ⟨fun hf => ⟨(h.rational ha hb).mp hf.toRational,
    (h.pole he ha hb hf.toRational).symm.trans hf.pole_eq⟩,
    fun hf => let r := (h.rational ha hb).mpr hf.toRational
      ⟨r,(h.pole he ha hb r).trans hf.pole_eq⟩⟩

theorem of_match (ha : R A A') (hb : R B B') (hf : e.Match A' B' f) :
    c.Match A B f where
  ok_src := h.src ha
  ok_tgt := h.src hb
  on := by rw [h.eta ha,h.eta hb]; exact hf.on
  iso := hf.iso
  iff hx := by rw [h.reg ha,h.reg hb]; exact hf.iff (h.eta ha ▸ hx)
  eq hx := by
    have hx' := (h.reg ha).mp hx
    rw [h.deg' hb (hf.map he hx'),hf.eq hx',h.deg ha hx]

theorem tight (ha : R A A') (hb : R B B') :
    c.Tight A B f ↔ e.Tight A' B' f := by
  constructor
  · intro hf
    have hi := (h.integral he ha hb).mp hf.toIntegral
    refine ⟨hi, ?_⟩
    rw [← h.deg' ha (hi.ker he),← h.deg' hb (hi.im he),hf.deg_ker_im,h.d he ha]
  · intro hf
    refine ⟨(h.integral he ha hb).mpr hf.toIntegral, ?_⟩
    rw [h.deg' ha (hf.ker he),h.deg' hb (hf.im he),hf.deg_ker_im,h.d he ha]

theorem isom (ha : R A A') (hb : R B B') :
    c.Isom A B f ↔ e.Isom A' B' f :=
  ⟨fun hf => ⟨(h.tight he ha hb).mp hf.toTight,hf.iso⟩,
    fun hf => ⟨(h.tight he ha hb).mpr hf.toTight,hf.iso⟩⟩

theorem law : c.Law where
  ok := h.ok
  le hx := by
    obtain ⟨_,ha⟩ := h.total (h.ok hx)
    rw [h.eta ha]
    exact he.le ((h.reg ha).mp hx)
  full oa := by
    obtain ⟨_,ha⟩ := h.total oa
    rw [h.reg ha,h.eta ha]
    exact he.full (h.tgt ha)
  law oa := by
    obtain ⟨_,ha⟩ := h.total oa
    exact (h.same ha).symm.law (he.law (h.tgt ha))
  reg_box_iff oa ob lx ly := by
    obtain ⟨_,ha⟩ := h.total oa
    obtain ⟨_,hb⟩ := h.total ob
    rw [h.reg (h.plus ha hb),h.reg ha,h.reg hb,h.eta ha,h.eta hb]
    exact he.reg_box_iff (h.tgt ha) (h.tgt hb) (h.eta ha ▸ lx) (h.eta hb ▸ ly)
  deg_box hx hy := by
    obtain ⟨_,ha⟩ := h.total (h.ok hx)
    obtain ⟨_,hb⟩ := h.total (h.ok hy)
    have lx := (h.reg ha).mp hx
    have ly := (h.reg hb).mp hy
    rw [h.eta ha,h.eta hb,h.deg' (h.plus ha hb) (he.box lx ly),h.deg ha hx,h.deg hb hy]
    exact he.deg_box lx ly
  integral_id oa := by
    obtain ⟨_,ha⟩ := h.total oa
    rw [h.integral he ha ha,h.eta ha]
    exact he.integral_id (h.tgt ha)
  match_swap oa ob := by
    obtain ⟨_,ha⟩ := h.total oa
    obtain ⟨_,hb⟩ := h.total ob
    rw [h.eta ha,h.eta hb]
    exact h.of_match he (h.plus ha hb) (h.plus hb ha) (he.match_swap (h.tgt ha) (h.tgt hb))
  match_assoc oa ob oc := by
    obtain ⟨_,ha⟩ := h.total oa
    obtain ⟨_,hb⟩ := h.total ob
    obtain ⟨_,hc⟩ := h.total oc
    rw [h.eta ha,h.eta hb,h.eta hc]
    exact h.of_match he (h.plus (h.plus ha hb) hc) (h.plus ha (h.plus hb hc))
      (he.match_assoc (h.tgt ha) (h.tgt hb) (h.tgt hc))
  match_swap23 oa ob oc := by
    obtain ⟨_,ha⟩ := h.total oa
    obtain ⟨_,hb⟩ := h.total ob
    obtain ⟨_,hc⟩ := h.total oc
    rw [h.eta ha,h.eta hb,h.eta hc]
    exact h.of_match he (h.plus ha (h.plus hb hc)) (h.plus ha (h.plus hc hb))
      (he.match_swap23 (h.tgt ha) (h.tgt hb) (h.tgt hc))

theorem stable {ι : Type*} [Finite ι] {s : G.Stack ι} {a : ι → S.F} {a' : ι → T.F}
    (ha : R A A') (hp : ∀ i, R (a i) (a' i)) :
    c.Stable s a A ↔ e.Stable s a' A' :=
  ⟨fun hs => { ok := h.tgt ha
               total := hs.total.trans (h.eta ha)
               inc i := (h.integral he (hp i) ha).mp (hs.inc i)
               pr i := (h.integral he ha (hp i)).mp (hs.pr i) },
    fun hs => { ok := h.src ha
                total := hs.total.trans (h.eta ha).symm
                inc i := (h.integral he (hp i) ha).mpr (hs.inc i)
                pr i := (h.integral he ha (hp i)).mpr (hs.pr i) }⟩

end

section
variable [G.Length] [G.Tensor] [G.Rectangle]
  {Sm Sn Tm Tn : Shell G} {cm : Chart Sm ℝ} {cn : Chart Sn ℝ}
  {em : Chart Tm ℝ} {en : Chart Tn ℝ}
  {Rm : Sm.F → Tm.F → Prop} {Rn : Sn.F → Tn.F → Prop}
  {P : Sm.Box Sn S} {Q : Tm.Box Tn T}
  (h : c.Induced e R) (he : e.Law)
  (hm : cm.Induced em Rm) (hn : cn.Induced en Rn)
  (box : ∀ {A A' B B'}, Rm A A' → Rn B B' → R (P.box A B) (Q.box A' B'))
  (hb : em.Boxed en e Q)
include h he hm hn box hb

theorem boxed : cm.Boxed cn c P where
  reg_mul hx hy := by
    obtain ⟨_,ha⟩ := hm.total (hm.ok hx)
    obtain ⟨_,hq⟩ := hn.total (hn.ok hy)
    rw [h.reg (box ha hq)]
    exact hb.reg_mul ((hm.reg ha).mp hx) ((hn.reg hq).mp hy)
  deg_mul hx hy := by
    obtain ⟨_,ha⟩ := hm.total (hm.ok hx)
    obtain ⟨_,hq⟩ := hn.total (hn.ok hy)
    have lx := (hm.reg ha).mp hx
    have ly := (hn.reg hq).mp hy
    rw [h.deg' (box ha hq) (hb.reg_mul lx ly),hm.deg ha hx,hn.deg hq hy]
    exact hb.deg_mul lx ly
  strips hx₁ hx₂ lx hy₁ hy₂ ly := by
    obtain ⟨_,ha⟩ := hm.total (hm.ok hx₁)
    obtain ⟨_,hq⟩ := hn.total (hn.ok hy₁)
    rw [hm.reg ha] at hx₁ hx₂
    rw [hn.reg hq] at hy₁ hy₂
    have k := box ha hq
    have x := hb.reg_mul hx₁ hy₂
    have y := hb.reg_mul hx₂ hy₁
    rw [h.deg' k (hb.reg_mul hx₁ hy₁),h.deg' k x,h.deg' k y,h.deg' k (he.sup x y)]
    exact hb.strips hx₁ hx₂ lx hy₁ hy₂ ly
  plusMul oa ob oc := by
    obtain ⟨_,ha⟩ := hm.total oa
    obtain ⟨_,hq⟩ := hm.total ob
    obtain ⟨_,hc⟩ := hn.total oc
    rw [hm.eta ha,hm.eta hq,hn.eta hc]
    exact h.of_match he (box (hm.plus ha hq) hc) (h.plus (box ha hc) (box hq hc))
      (hb.plusMul (hm.tgt ha) (hm.tgt hq) (hn.tgt hc))
  mulPlus oa ob oc := by
    obtain ⟨_,ha⟩ := hm.total oa
    obtain ⟨_,hq⟩ := hn.total ob
    obtain ⟨_,hc⟩ := hn.total oc
    rw [hm.eta ha,hn.eta hq,hn.eta hc]
    exact h.of_match he (box ha (hn.plus hq hc)) (h.plus (box ha hq) (box ha hc))
      (hb.mulPlus (hm.tgt ha) (hn.tgt hq) (hn.tgt hc))

theorem cyl (hc : em.Cyl en e Q) : cm.Cyl cn c P := by
  intro A B a a' b b' ha ha' la hb₁ hb' lb t
  obtain ⟨_,hmA⟩ := hm.total (hm.ok ha)
  obtain ⟨_,hnB⟩ := hn.total (hn.ok hb₁)
  rw [((hm.same hmA).interval ha a').H]
  rw [hm.reg hmA] at ha ha'
  rw [hn.reg hnB] at hb₁ hb'
  rw [← ((h.same (box hmA hnB)).symm.interval
    (he.sup (hb.reg_mul ha hb') (hb.reg_mul ha' hb₁)) (a'*b')).H]
  exact hc ha ha' la hb₁ hb' lb t

end
end Induced
end OAI.NumberTheory.BSD.RADCOM.Chart
