module
public import OAI.NumberTheory.EllipticRank.SAM.Traverse
public import OAI.NumberTheory.EllipticRank.SAM.SeedRay
public import OAI.NumberTheory.EllipticRank.SAM.Lead

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask IPred Flag
open scoped Clock
variable {c : Clock G} {I D : NSA.Obj.{0}} {X Z : C.Obj}
variable {P p : ℝˢ} {h : G.R} {r : Rig I D c X Z} {F : X.Flag}

@[legal] theorem legal_bare : Legal r.bare := by unfold Rig.bare; legal

private theorem next_pay (v : OK c P) (L : r.Laser P p h)
    (f : F.Within 0 1) {A : NSA.Obj.{0}} [G.Small A]
    (y : r.A ⟶ᵢ A) (p : IPred r.A) (i : I)
    (hy : ∀ a, a ∈ p → ∀ b, b ∈ p → |r.x a i - r.x b i| ≤ P⁻¹ → y a = y b) :
    r.sx.toll F y p ≤ r.fee (seedRay c P i) F := by
  have room := v.initial_room
  have pose := v.pose i
  have b := r.sx.price_toll F y f p (r.read (seedRay c P i))
    (n:=c.M^2) (by xrtrop +cash) (k:=c.M) (by trop)
    (fun _ => room.cap (L.safe pose _))
    (fun a ha b hb hw hz => hy a ha b hb (by
      simp only [Rig.read_eq] at hw hz
      exact abs_sub_le_iff.mpr
        ⟨v.resolution i (L.page a) (L.page b) hw, v.resolution i (L.page b) (L.page a) hz⟩))
    (by rtrop) (by rtrop)
    (L.warm room pose) (L.cold room pose)
  rw [show G.res (unit c)*G.res c.M = 1 by
      rw [←Scale.res_mul (by rtrop) (by rtrop),unit,inv_mul_cancel₀ (by rtrop),Scale.res_one],
    one_mul] at b
  exact b

/-- Charge binary retention split on good domain to max coordinate
fee, times time and state costs. Telescope toll of reading current state. -/
private theorem reads_pay (v : OK c P) (L : r.Laser P p h)
    (f : F.Within 0 1) (d : D) (q : G.R) (qn : 0 ≤ q)
    (bound : ∀ i, r.fee (seedRay c P i) F ≤ q) :
    r.sx.mass F L.good ≤ r.sx.mass F (L.good ∩ₚ L.θ d) +
      r.sx.mass F (L.good ∩ₚ ¬ₚ(L.θ d)) + G.res P^2 * q := by
  obtain ⟨A,_,s,n,ac,nc,start,step,last⟩ := L.reads d
  have : G.Small A := ⟨inferInstance,by xrtrop +cash only [ac,v.modG]⟩
  have : G.Small (HFin n) := Scale.small_hFin (by xrtrop +cash only [nc,v.modG])
  apply (r.sx.terminal F (s n) f _ _ last).trans
  refine add_le_add le_rfl ?_
  rw [pow_two,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show G.res (hcard (HFin n)) ≤ G.res P by
    rw [hcard_hFin]; xrtrop +cash only [v.modG,nc])
    (mul_nonneg (by rtrop only [v.res]) qn))
  have t := (show Legal (fun i => r.sx.toll F (s i) L.good) by legal).sum_step n
  rw [r.sx.toll_constant _ _ f _ start,sub_zero] at t
  rw [←t, ←Scale.sum_const]
  focus_sum; intro i
  rw [sub_le_iff_le_add']
  apply (r.sx.toll_comp F (s (hval i)) _ f _).trans

  refine add_le_add le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show G.res (hcard A) ≤ G.res P by xrtrop +cash only [v.modG,ac]) qn)
  rw [←Scale.sum_const]
  focus_sum; intro j
  obtain ⟨k,hk⟩ := step (hval i) (by standardize; exact i.isLt) j
  apply (next_pay v L f _ _ k ?_).trans (bound k)
  simp only [mem_cap,mem_fiber]
  exact fun a ha b hb => hk _ ha.1 _ hb.1 ha.2 hb.2

variable [G.Small I] [G.Small D] [HFinite I] [HFinite D] [Nonempty I] [Nonempty D]

/-- Pay for retained mass by fill (Laser); control mean mass on
complement within good by fractional overlap; charge splitting to fees. -/
theorem laser_fee (v : OK c P) (L : r.Laser P p h) (f : F.Within 0 1) :
    G.res p * F.tr - ravg (fun d => fill (r.bare d) F) ≤
      h + (G.res P ^ 2 * G.res (hcard I)) * ravg (fun i => r.fee (seedRay c P i) F) := by
  rw [mul_assoc,←sum_eq_mul_ravg _]
  let q := Scale.sum (fun i => r.fee (seedRay c P i) F)
  have qn : 0 ≤ q := Scale.sum_nonneg (by legal) (fun i => r.fee_nonneg _ _)
  let z := r.sx.mass F L.good
  let k := X.dim - (r.sx.atSet L.good).dim
  let a d := r.sx.mass F (L.good ∩ₚ ¬ₚ(L.θ d))
  have e : z ≤ ravg (fun d => fill (r.bare d) F) + (h-k) + ravg a + G.res P^2 * q := by
    focus_sum; intro d
    apply (reads_pay v L f d q qn (fun i => Scale.single_le_sum (by legal)
      (fun _ => r.fee_nonneg _ _) i)).trans
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    apply (r.sx.mass_mono f (q:=L.θ d) (by simp)).trans
    apply (pay_marker (r.bare d) _ f).trans
    unfold k; linarith only [L.loss d]

  have b : ravg a ≤ (1-G.res p) * z :=
    r.sx.blackouts f L.θ L.good p L.nonneg L.le_one L.coverage
  have t : G.res p * (F.tr-z) ≤ k := by
    have n : 0 ≤ F.tr-z := by rw [←moment_top]; exact sub_nonneg.mpr (moment_mono f le_top)
    apply (mul_le_of_le_one_left n (show G.res p ≤ 1 by rtrop only [L.le_one,L.nonneg])).trans
    simpa [k,z,Screen.mass] using moment_slope f (le_top (a:=r.sx.atSet L.good))
  change _ ≤ h + G.res P^2 * q
  linarith only [e,t,b]

def headFactor (I : NSA.Obj.{0}) (P : ℝˢ) (ε : G.R) :=
  (G.res P ^ 2 * G.res (hcard I) *
    (G.res (initial P)^2 * G.res P + G.res P + 2))^2 / ε

omit [G.Small I] [HFinite I] [Nonempty I] in
theorem headFactor_props (v : OK c P) (sz : (hcard I : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    {ε : G.R} (pe : 0 < ε) (lo : 1 ≼ₐ[c.d] ε) :
    0 ≤ headFactor I P ε ∧ headFactor I P ε ≼ₐ[c.d] 1 := by
  unfold headFactor
  xrtrop +cash only [pe,lo,v.mod,sz]

omit [G.Small I] [G.Small D] [HFinite I] [HFinite D] [Nonempty I] [Nonempty D] in
private theorem absorb (x y ε : G.R) (pe : 0 < ε) :
    x*y ≤ ε + (x^2/ε)*y^2 := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ pe]
  linarith only [sq_nonneg (x*y-ε/2),sq_nonneg ε]

/-- Convert fees in `laser_fee` to work, allowing slack. -/
theorem dawn (v : OK c P) (L : r.Laser P p h) (f : F.Within 0 1)
    {ε : G.R} (pe : 0 < ε) :
    G.res p * F.tr - ravg (fun d => fill (r.bare d) F) ≤
      (h+ε) + headFactor I P ε * ravg (fun i => r.work (seedRay c P i) F) := by
  apply (laser_fee v L f).trans
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  focus_sum; intro i
  let w := seedRay c P i
  unfold headFactor
  change _ ≤ ε + _ * F.d (r.spin w F)^2
  apply le_trans _ (absorb _ _ _ pe)
  rw [mul_assoc _ _ (F.d (r.spin w F)),mul_comm _ (F.d (r.spin w F))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (G.small_card_pos I).le)
  apply ((r.axis _).width_le F).trans
  refine mul_le_mul_of_nonneg_left ?_ (d_nonneg ..)
  have b : (r.warm w).norm ^ 2 ≤ G.res (initial P)^2 * G.res P :=
    L.warm_norm v.initial_room (v.pose i)
  change (r.warm w).norm + _ ≤ _
  linarith only [b,(norm_unit f).trans L.dim_x,sq_nonneg (F.norm-1/2),
    sq_nonneg ((r.warm w).norm-1/2)]

end OAI.NumberTheory.EllipticRank.SAM
