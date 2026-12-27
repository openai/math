module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Prune

/-!
# Band echoes

When jumping colors within the star, the low lists work by
Galois stability. Tests are constant in color, so we can even
jump from outside the star.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

open Showcase
variable [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}

variable {s : Stock A N} {D : Stage s}

namespace Equipped
variable (q : Equipped D) {a : Blob D.ink}

lemma band {X} (dy : D.Dyed a X) (page : ∀ i, X i ∈ s.page i)
    (hw : a.Wide p.W N) (hx : Launch N a)
    {P : Blob D.ink → Prop}
    (turn : ∀ g ∈ a.tint, ∀ B, ∃ b : Blob D.ink, b.B = B ∧ b.k = a.k ∧ P b ∧
      ∀ c, D.μ.loom.Match a b (c*g) c) :
    D.booth.BandEcho q.g q.e p.W N (save ι A.k) a P := by
  intro l r hl hr hab
  have ra := dy.resolved D.bf D.lb (fun i => D.base i _ (page i))
  obtain ⟨t,ht,tint⟩ := dy.tint
  have hf := Stage.good D.le ht
  have hb := Stage.good D.lb ht
  let C := (t.fiber D.B).image (fun c : D.B.G => c⁻¹)
  have frac : D.ink.frac a.tint = C.card / (Fintype.card D.B.G : ℝ) := by
    unfold C
    rw [tint,card_image_of_injective _ inv_injective,tint_frac hb]
    exact tint_frac hf

  let f := C.card / (Fintype.card D.B.G : ℝ)
  let aim := exp D.zone * (a.B.h * f * (exp r - exp l))
  let pay := f * (exp r - exp l) * exp (D.zone - a.B.x)
  have eq : exp a.B.x * a.B.h * pay = aim := by
    unfold pay aim
    rw [exp_sub]
    field_simp
  have n : 0 < notch N := s.unit_pos
  have big : exp D.zone * floorWind N D.B ≤ aim := by
    have cn : 1 ≤ (C.card : ℝ) := by exact_mod_cast ((t.fiber_nonempty D.B).image _).card_pos
    have gap : exp (-1) * notch N ≤ exp r - exp l := calc
      _ ≤ exp l * (exp (r-l) - 1) :=
        mul_le_mul (exp_le_exp.mpr hl)
          (hab.trans (le_sub_iff_add_le.mpr (add_one_le_exp _))) n.le (exp_pos l).le
      _ = _ := by rw [mul_sub,← exp_add,add_sub_cancel,mul_one]
    unfold aim f floorWind
    have hp := a.B.pos
    gcongr
    exact hw.height
  rw [show D.booth.bandM * (a.B.h / p.W * D.ink.frac a.tint * (exp r - exp l)) = aim by
    rw [frac,show D.booth.bandM = exp D.zone * p.W from rfl]
    unfold aim f
    have w := p.W_pos
    field_simp]

  obtain ⟨T,ok,sum⟩ := D.wind a.B.x l r hx hl hr hab C
  refine q.prune hw D.bf ra T (fun w => logPeriod w.p)
    (mul_pos (exp_pos a.B.x) a.B.pos) (amount := pay) sum ?_ ?_ ?_
  · rw [eq,sub_self,abs_zero]
    exact mul_nonneg s.εpos.le ((by unfold floorWind; positivity : 0 ≤ exp D.zone *
      floorWind N D.B).trans big)
  · rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hx).2)
      (A.risk_nn N)) <| D.band.trans (mul_le_mul_of_nonneg_left big s.fine_pos.le)
  intro w hw'
  obtain ⟨prime,_,un,c,jump⟩ := ok w hw'
  obtain ⟨h,hh,fr⟩ := mem_image.mp c
  obtain ⟨h,rfl⟩ := D.B.surjective_res h
  have mem : D.F.res h ∈ a.tint := by
    rwa [tint,Tint.res_mem_fiber hf, ← Tint.res_mem_fiber hb]
  obtain ⟨b,box,k,pb,m⟩ := turn _ mem (a.B.trans (logPeriod w.p))
  have hb : b.OK p.W :=
    ⟨by rw [box,FreqBox.trans_μ]; exact hw.usable,by rw [k]; exact hw.nn⟩
  refine ⟨logPeriod_pos _,un,prime,b,hb,k,?_,.translate box ?_,fun v pv =>
    ⟨by rw [q.disp.jump,pv,box], by rw [box]; exact jump, k,pb⟩⟩
  · intro g g' e
    obtain ⟨i,l⟩ := ra (g * D.F.res h) (g' * D.F.res h) (by rw [map_mul,map_mul,e])
    refine ⟨(m g).1.symm.trans (i.trans (m g').1),fun h' => ?_⟩
    have hm := (m g).1.mpr h'
    exact ((m g).2 hm).symm.trans ((l hm).trans ((m g').2 (i.mp hm)))
  · intro g g' e
    obtain ⟨i,l⟩ := ra g (g' * D.F.res h)
      (by rw [map_mul,Level.restr_res,e,←fr,inv_mul_cancel_right])
    exact ⟨i.trans (m g').1,fun h' => (l h').trans ((m g').2 (i.mp h'))⟩

lemma echo_low (hw : a.Wide p.W N) (hx : Launch N a) (lo : D.booth.Low a) :
    D.booth.BandEcho q.g q.e p.W N (save ι A.k) a D.booth.Low := by
  obtain ⟨X,dy,hX⟩ := D.low lo
  have star : a.tint = D.star := lo.tint
  refine q.band dy (fun i => s.low_page i (hX i)) hw hx (fun g hg B ↦ ?_)
  obtain ⟨f,rfl⟩ := D.F.surjective_res g
  rw [star] at hg
  have unity := (D.res_star f).mp hg
  let Y i := (p.P i).swing f (X i)
  have hY i : Y i ∈ s.low i := s.swing i _ (hX i) _ unity
  let b : Blob D.ink := ⟨B,D.star,fun i ↦ D.brush i (Y i),a.k⟩
  refine ⟨b,rfl,rfl,⟨rfl,fun i ↦ D.mem_low.mpr ⟨_,hY i,rfl⟩⟩,fun c ↦ ?_⟩
  obtain ⟨u,rfl⟩ := D.F.surjective_res c
  rw [← map_mul]
  constructor
  · rw [star,show b.tint = D.star from rfl,D.res_star,D.res_star,map_mul,unity,mul_one]
  intro hc
  rw [star,D.res_star] at hc
  funext i
  change a.paint i _ = D.brush i (Y i) _
  rw [dy.paint]
  apply Subtype.ext
  refine (D.moves_res (dy.based i) hc).unique (A.full i) ?_
  rw [map_mul,unity,mul_one] at hc
  exact ((A.full i).moves (A.table i) unity (X i)).trans
    (D.moves_res (D.low_based (hY i)) hc)

lemma echo_test (hw : a.Wide p.W N) (hx : Launch N a) (ht : D.booth.Test a) :
    D.booth.BandEcho q.g q.e p.W N (save ι A.k) a
      (fun b ↦ b.paint = a.paint ∧ D.booth.star ⊆ b.tint) := by
  obtain ⟨X,dy,hX⟩ := D.test ht
  obtain ⟨t,tmem,tint⟩ := dy.tint
  refine q.band dy (fun i => s.test_page i (hX i)) hw hx (fun h hh B => ?_)
  let b : Blob D.ink := ⟨B,univ.filter (fun c : D.F.G ↦ c*h ∈ a.tint),a.paint,a.k⟩
  have iff (c) : c ∈ b.tint ↔ c*h ∈ a.tint :=
    mem_filter.trans (and_iff_right (mem_univ c))
  refine ⟨b,rfl,rfl,⟨rfl,fun c hc ↦ ?_⟩,fun c ↦ ?_⟩
  · rw [iff,tint,D.tint_mem tmem,map_mul,(D.mem_star _).mp hc,one_mul]
    rwa [tint,D.tint_mem tmem] at hh
  · refine ⟨(iff c).symm,fun _ ↦ ?_⟩
    funext i
    change a.paint i _ = a.paint i _
    apply Subtype.ext
    rw [dy.paint, D.base_brush (A.based i _ (hX i)), D.base_brush (A.based i _ (hX i))]

end Equipped
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
