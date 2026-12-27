module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Wiring

/-! Thermal templates as warm atoms; metrics in Wide. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open Fan Mat H2 CAT
variable {a : Ambient} {e : Env}
variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

def play (a : Ambient) (A : Slot) (F : Fan) : Program a.env A :=
  a.env.gen (a.ghzGen A F)

theorem pp (a : Ambient) (A : Slot) [Live A] (F) : (play a A F).PP A.own :=
  .gen _ (a.fits_own _)

section

variable (a : Ambient) (A : Slot) (F G : Fan)

theorem row_wand (i) :
    (a.ghzGen A F).row i = F.wand (A i) (a.lam i) 0 := by
  simp only [Mat.smul_apply,one_apply,zero_add,Ambient.ghzGen,wand,Fan.scalar,center,Nat.card_eq_fintype_card,
    Shape.dim, Shape.card,coin]
  have h := a.pos i
  field_simp

theorem v_zero [Live A] : (play a A F).v A.own = 0 := by
  rw [play, Program.v_gen (a.ghzGen A F) (a.env.fits_own A), a.value_eq,
    show a.per (a.ghzGen A F) = 0 from funext fun i => by
      rw [Ambient.per, row_wand]
      exact F.wand_long (A i) (a.fits i).sharp 0,
    map_zero]

def toggler (t : ℝ) : Op A (A+A) := cols 1 (a.lift A t).mat

theorem toggle (t : ℝ) : (toggler a A t).Surj := ⟨_,cols_inl ..⟩

@[instance_reducible] def flip (t : ℝ) : a.env.Gen A :=
  ((a.ghzGen A F).plus (a.ghzGen A G)).push (toggle a A t)

theorem row_flip (t i) :
    (flip a A F G t).row i = F.both G (A i) (a.lam i) 0 t := by
  have e {x y : Op A A} : cols x y i = cat (x i) (y i) := by
    ext _ (_|_) <;> rfl
  simp only [flip,Layers.Gen.push,Layers.Gen.plus,toggler,cols_bidi,Place.lift_mat,
    smul_mm,one_mm,e,Mat.smul_apply,row_wand,both]
  rw [show a.coin t i = coin (a.lam i) t from rfl,← G.wand_add,zero_add]

theorem sup_flip (t : ℝ) :
    play a A F ⊔ (play a A G).shift t = a.env.gen (flip a A F G t) := by
  rw [flip,← Env.push_gen,← Env.sum_gen,toggler,Program.push_cols,Program.push_one]
  rfl

end

theorem fee_play (ha : a.Rated A) (F G) (s : ℝ) :
    Program.fee A.own (play a A G) ((play a A F).shift s) =
      a.cash (call a A F G (-s)) := by
  rw [← Program.fee_shift (pp a A G) ((pp a A F).shift s) (-s),
    Program.shift_add,neg_add_cancel,Program.shift_zero,Program.fee,v_zero,sub_zero,
    sup_comm,sup_flip,Program.v_gen (flip a A F G (-s)) (a.env.fits_own A),
    a.value_eq,a.ζ_cash]
  refine (call_limit a F G ha (-s)).congr (fun i => ?_)
  rw [Ambient.per,row_flip]
  rfl

open MeasureTheory ProbabilityTheory

theorem affordable (ha : a.Rated A) (F G) :
    Program.Affordable A.own (play a A G) (play a A F) := by
  obtain ⟨_,_,⟨c⟩⟩ := Snow.get a
  refine ⟨fun s => target (F.sep G (a.rate A)) (-s),?_,?_⟩
  · rw [← c.curve_target ha]
    exact curve.tail_neg (c.opp ha G).aligned.frayed.ready
      (c.opp ha F).aligned.frayed.ready (c.m.limited_one _) _
  · intro s hs; rw [fee_play ha]
    exact a.cash_le.mpr (call_upper ha F G _)

theorem play_wire (a : Ambient) (A : Slot) (x) :
    play a A (wire x) = a.env.gen (a.qGen A x) := by
  let R := (wire x).sheet a.toPlace A
  let S := a.qSheet A x
  have k : a.layers.Tie R S (.refl A) := by
    apply Place.Sheet.tie
    intro i p b c
    simp [R,S,Fan.sheet,Place.qSheet,Place.Sheet.leg,point,eq_comm]
  rw [Layers.Tie,show (Reindex.refl A).symm = .refl A from rfl,Reindex.mat_refl] at k
  have e : ((wire x).scalar A • (1 : Op A A)) = 1 := by
    rw [show (wire x).scalar A = 1 by funext i; simp [Fan.scalar],one_smul]
  rw [play,le_antisymm_iff,Env.gen_le,Env.gen_le,Layers.Gen.below_iff,Layers.Gen.below_iff]
  exact ⟨⟨1,k.2,e.trans (one_mm (1 : Op A A)).symm⟩,
    ⟨1,k.1,((mm_one _).trans e).symm⟩⟩

@[simp] theorem play_zero (a : Ambient) (A : Slot) : play a A (wire 0) = 0 := by
  rw [play_wire,Ambient.qGen_zero]; rfl

theorem warm (ha : a.Rated A) (F) : (play a A F).Warm :=
  ⟨pp ..,by simpa using affordable ha (wire 0) F,by simpa using affordable ha F (wire 0)⟩

section

variable (ha : a.Rated A)
include ha

theorem vol_play (F) : vol (play a A F).point = 0 := by
  rw [← a.env.cash_inj,Program.vol_point (warm ha F),v_zero,map_zero]

theorem gap_play (F G s) :
    gap (play a A G).point (shift s (play a A F).point) = call a A F G (-s) := by
  rw [← a.env.cash_inj,Program.call_point (warm ha G) (warm ha F)]
  exact fee_play ha _ _ _

omit ha in
theorem disp_eq_normal {X : Type*} [Lattice X] [Shifted X] [FiniteArea X] {x y : X} {r}
    (h : ∀ s, gap y (shift s x) = target r (-s)) :
    disp x y = normal r := by
  unfold normal
  refine disp_eq ((memLp_id_gaussianReal 1).integrable (by simp)) (fun s => ?_)
  rw [h,target,neg_neg]; rfl

theorem dist_wire (x G) :
    dist (play a A (wire x)).point (play a A G).point ^ 2 =
      (wire x).sep G (a.rate A) := by
  rw [← (near _ _).disp_sq, disp_eq_normal (r:=(wire x).sep G (a.rate A)) (fun s => by
    rw [gap_play ha,call_wire ha])]
  rw [normal,← variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal]
  exact variance_id_gaussianReal.trans
    (Real.coe_toNNReal _ ((wire x).sep_nonneg G (a.rate_nonneg A)))

end

section

variable {X : Type*} [Lattice X] [Shifted X]
variable {x y z w : X}

private theorem area_ble [FiniteArea X]
    (h : ∀ s, gap y (shift s x) ≤ gap w (shift s z)) :
    area y x ≤ area w z ∧
    (area y x = area w z → ∀ s ≥ 0, gap y (shift s x) = gap w (shift s z)) := by
  unfold area
  rw [mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
    mul_right_inj' (by norm_num : (2:ℝ)≠0),
    integral_eq_iff_of_ae_le (integrable_gap x y) (integrable_gap z w)
      (Eventually.of_forall h)]
  refine ⟨integral_mono (integrable_gap ..) (integrable_gap ..) h, fun e s hs => ?_⟩
  exact (Measure.eqOn_open_of_ae_eq e isOpen_Ioi
    (continuous_gap ..).continuousOn (continuous_gap ..).continuousOn).closure
    (continuous_gap ..) (continuous_gap ..) (by rwa [closure_Ioi,Set.mem_Ici])

private theorem compare_gap [MetricSpace X] [Loose X] [Tight X]
    (hv : vol x - vol y = vol z - vol w)
    (h : ∀ s, gap y (shift s x) ≤ gap w (shift s z)) :
    dist x y ^ 2 ≤ dist z w ^ 2 ∧
    (dist x y ^ 2 = dist z w ^ 2 → ∀ s, gap y (shift s x) = gap w (shift s z)) := by
  have rev (u v : X) (s) : gap u (shift s v) =
      gap v (shift (-s) u) + (vol u - vol v - mass X * s) := by
    rw [← gap_shift_left, ← sub_eq_iff_eq_add', gap_sub_gap,vol_shift]; ring
  obtain ⟨h₁,e₁⟩ := area_ble h
  obtain ⟨h₂,e₂⟩ := area_ble (show ∀ s, gap x (shift s y) ≤ gap z (shift s w) by
    intro s; rw [rev x y,rev z w,hv]; exact add_le_add (h _) le_rfl)
  rw [← (near x y).area_sum,← (near z w).area_sum]
  refine ⟨by linarith, fun e s => ?_⟩
  rcases le_total 0 s with p|p
  · exact e₁ (by linarith) s p
  · rw [rev y x,rev w z,e₂ (by linarith) _ (neg_nonneg.mpr p)]
    linarith
end

theorem compare_play (ha : a.Rated A) (F G : Fan) :
    let d := dist (play a A F).point (play a A G).point ^ 2
    let r := F.sep G (a.rate A)
    d ≤ r ∧ (d = r → call a A F G = target r) := by
  let H := wire (Real.sqrt (((F.lo-G.lo)^2+(F.hi-G.hi)^2)/2))
  have e : F.sep G (a.rate A) = (wire 0).sep H (a.rate A) := by
    simp only [H,sep,wire_lo,wire_hi,zero_sub,neg_sq,Real.sq_sqrt (by positivity : 0 ≤ ((F.lo-G.lo)^2+(F.hi-G.hi)^2)/2)]
    ring
  have h s : gap (play a A G).point (shift s (play a A F).point) ≤
      gap (play a A H).point (shift s (play a A (wire 0)).point) := by
    rw [gap_play ha,gap_play ha,call_wire ha,← e]
    exact call_upper ha F G _
  have b := compare_gap (by rw [vol_play ha,vol_play ha,vol_play ha,vol_play ha]) h
  rw [dist_wire ha,← e] at b
  refine ⟨b.1,fun k => funext fun s => ?_⟩
  have t := b.2 k (-s)
  rw [gap_play ha,gap_play ha,call_wire ha,← e,neg_neg] at t
  exact t

private theorem dist_flat (ha : a.Rated A) (F G : Fan)
    (e : G.hi-G.lo = F.hi-F.lo) :
    F.sep G (a.rate A) ≤ dist (play a A F).point (play a A G).point ^ 2 := by
  let X := wire F.lo
  let Y := wire G.lo
  have h := quad_strong (play a A F).point (play a A G).point
    (play a A Y).point (play a A X).point
  rw [dist_comm _ (play a A Y).point,dist_comm _ (play a A X).point,
    dist_comm (play a A G).point (play a A Y).point] at h
  simp only [X,Y,dist_wire ha,sep,wire_lo,wire_hi,
    show G.hi = F.hi-F.lo+G.lo by linarith] at h ⊢
  have e' := (show 0 ≤ (dist
    (mid (play a A F).point (play a A (wire G.lo)).point)
    (mid (play a A G).point (play a A (wire F.lo)).point))^2 from sq_nonneg _)
  linear_combination h + 4 * e'

private theorem dist_ray (ha : a.Rated A) (F G : Fan)
    (e : F.hi-F.lo < G.hi-G.lo) :
    F.sep G (a.rate A) ≤ dist (play a A F).point (play a A G).point ^ 2 := by
  let q (H : Fan) := H.hi-H.lo
  have p (H) : 0 ≤ q H := sub_nonneg.mpr H.le
  have hq : 0 < q G - q F := sub_pos.mpr e
  let u := (G.lo-F.lo)/(q G-q F)
  have uu : u*(q G-q F)=G.lo-F.lo := div_mul_cancel₀ _ hq.ne'
  let x := F.lo-u*q F
  let r := Real.sqrt (a.rate A / 2 * (u^2+(u+1)^2))
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have key (H J : Fan) (l : J.lo-H.lo = u*(q J-q H)) :
      H.sep J (a.rate A) = (r * (q J - q H))^2 := by
    have ht : H.hi-J.hi = -((u+1)*(q J-q H)) := by
      unfold q at *
      linarith
    rw [sep,ht,← neg_sub J.lo H.lo,l,mul_pow r]
    unfold r; rw [Real.sq_sqrt]
    · ring
    · have := a.rate_nonneg A; positivity
  have side (H : Fan) (l : H.lo-x = u*q H) :
      dist (play a A (wire x)).point (play a A H).point = r*q H := by
    have z : q (wire x) = 0 := by simp [q]
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg rp (p _)),dist_wire ha,key,z,sub_zero]
    rwa [wire_lo,z,sub_zero]
  rw [key F G uu.symm]
  apply pow_le_pow_left₀ (mul_nonneg rp hq.le)
  have h := dist_triangle (play a A (wire x)).point (play a A F).point (play a A G).point
  rw [side F (by unfold x; ring),side G (by unfold x; linarith)] at h
  linarith

theorem dist_play (ha : a.Rated A) (F G : Fan) :
    dist (play a A F).point (play a A G).point ^ 2 = F.sep G (a.rate A) := by
  refine (compare_play ha F G).1.antisymm ?_
  rcases lt_trichotomy (F.hi - F.lo) (G.hi - G.lo) with h|h|h
  · exact dist_ray ha F G h
  · exact dist_flat ha F G h.symm
  · rw [sep_comm,dist_comm]; exact dist_ray ha G F h

theorem call_play (ha : a.Rated A) (F G : Fan) :
    call a A F G = target (F.sep G (a.rate A)) :=
  (compare_play ha F G).2 (dist_play ha F G)

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
