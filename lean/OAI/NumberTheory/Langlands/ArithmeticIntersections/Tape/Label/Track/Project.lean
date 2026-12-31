module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Descend
import OAI.NumberTheory.Langlands.Profile.LayerInduction

/-!
# Projected contact

For arbitrary profiles: local two-band stack argument, then width
descent. Uses a strict underestimate of the desired height.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Tile G L} {d d' : ℝ}

open Filter
open scoped Topology

omit [EvalRank] in
private lemma patch {P x y z c v : ℝ}
    (lp : 0 < L) (p0 : 0 < P) (d0 : 0 ≤ d')
    (c0 : 0 < c) (cv : c < v) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (long : (x+y) * (P * Real.exp z) ≤ d)
    (short : d' ≤ (x+y-v) * (P * Real.exp z)) :
    ∃ (a b : ℝ) (I : FBand L),
      0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ a < x) ∧ (b = 0 ∨ b < y) ∧
      I.lo < z ∧ z < I.hi ∧ P * I.upper * (a+b) ≤ d ∧
      d' ≤ P * I.lower * (a+b-c) := by
  have pos := mul_pos p0 (Real.exp_pos z)
  have total : 0 < x+y := by
    have := nonneg_of_mul_nonneg_left (d0.trans short) pos
    linarith
  obtain ⟨θ,tpos,t1,small⟩ :
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ d' < P * Real.exp z * (θ*x+θ*y-c) := by
    have ct : Continuous (fun θ => P * Real.exp z * (θ*x+θ*y-c)) := by fun_prop
    have at1 : d' < P * Real.exp z * (1*x+1*y-c) := by
      linarith [mul_lt_mul_of_pos_left cv pos]
    have near := ((ct.continuousAt (x := 1)).eventually (lt_mem_nhds at1)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).and near).exists.imp
      (fun _ ⟨⟨e,f⟩,g⟩ => ⟨e,f,g⟩)
  let a := θ*x
  let b := θ*y
  have high : P * Real.exp z * (a+b) < d := by
    unfold a b
    linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right t1 total) pos]
  have up : Continuous (fun z => P * Real.exp z * (a+b)) := by fun_prop
  have lo : Continuous (fun z => P * Real.exp z * (a+b-c)) := by fun_prop
  obtain ⟨hi,⟨zhi,hiL⟩,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show z < z + L/2 by linarith))).and
    (((up.continuousAt (x := z)).eventually (gt_mem_nhds high)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨low,⟨lowL,lz⟩,le⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show z-L/2 < z by linarith))).and
    (((lo.continuousAt (x := z)).eventually (lt_mem_nhds small)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a,b,⟨low,hi,lz.trans zhi,by linarith⟩,
    mul_nonneg tpos.le x0,mul_nonneg tpos.le y0,?_,?_,lz,zhi,
    le_of_lt he,le_of_lt le⟩
  · unfold a
    rcases x0.eq_or_lt with h | h
    · left; rw [← h,mul_zero]
    right; exact mul_lt_of_lt_one_left h t1
  · unfold b
    rcases y0.eq_or_lt with h | h
    · left; rw [← h,mul_zero]
    right; exact mul_lt_of_lt_one_left h t1

variable [HaveTapeDepth]

omit [EvalRank] [HaveTapeDepth] in
private lemma money (s : Stride p) (u : G) (z : TimeGroup G) :
    aperture p z (z * s.step u) = logPrime p * Real.exp z.1.toAdd := by
  rw [aperture,Prod.fst_mul,toAdd_mul,s.step_time,min_eq_left]
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (pp.le.trans s.le_time))

private lemma project_cell (d0 : 0 ≤ d') (s : Stride p) (f g : Profile G)
    (U : Cell G) {c v : ℝ} (c0 : 0 < c) (cv : c < v)
    (pay : ∀ z ∈ U,
      let y := z * s.step (h e)
      (f z + g y) * aperture p z y ≤ d ∧ d' ≤ (f z + g y - v) * aperture p z y) :
    r.panel d' (U.layer c) ≤ r.panel d (f ⊔ g) ∧
      r.panel d' ((U.right (s.step (h e))).layer c) ≤ r.panel d (f ⊔ g) := by
  let S := s.step (h e)
  let Tag := ℝ × ℝ × ℝ
  let time (z : TimeGroup G) := z.1.toAdd
  let tag (z : TimeGroup G) : Tag := (time z,f z,g (z*S))
  have tm : Measurable tag := by
    exact (show Continuous time by unfold time; fun_prop).measurable.prodMk
      (f.measurable.prodMk (g.measurable.comp (continuous_id.mul continuous_const).measurable))
  obtain ⟨A,ah⟩ := f.isSignal.bdd
  obtain ⟨B,bh⟩ := g.isSignal.bdd
  let T := time '' closure (U : Set (TimeGroup G))
  let box := T ×ˢ (Icc 0 A ×ˢ Icc 0 B)
  let K := box ∩ ({x : Tag | (x.2.1+x.2.2)*(logPrime p * Real.exp x.1) ≤ d} ∩
    {x : Tag | d' ≤ (x.2.1+x.2.2-v)*(logPrime p * Real.exp x.1)})
  have tc : IsCompact T := U.compact.image (by unfold time; fun_prop)
  have kc : IsCompact K :=
    (tc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop)))
  have mt : MapsTo tag U K := by
    intro z hz
    refine ⟨⟨⟨z,subset_closure hz,rfl⟩,⟨Profile.nonneg_apply ..,?_⟩,
      ⟨Profile.nonneg_apply ..,?_⟩⟩,?_⟩
    · exact (le_abs_self _).trans (ah z)
    · exact (le_abs_self _).trans (bh _)
    · have k := pay z hz
      dsimp only at k
      rw [money] at k
      exact k
  refine Cell.subdivide tm kc mt
    (fun V => r.panel d' (V.layer c) ≤ r.panel d (f ⊔ g) ∧
      r.panel d' ((V.right S).layer c) ≤ r.panel d (f ⊔ g)) ?_ ?_ ?_
  · have z : (⊥ : Cell G).layer c = 0 :=
      bot_unique (Cell.layer_le.mpr fun _ h => False.elim h)
    have emp : (⊥ : Cell G).right S = ⊥ := by
      ext; rw [Cell.mem_right]; exact Iff.rfl
    rw [emp,z,r.panel_zero]; exact ⟨bot_le,bot_le⟩
  · rintro V W _ _ disj ⟨r1,r2⟩ ⟨r3,r4⟩
    have j : Halves (V ⊔ W) V W := ⟨rfl,disj⟩
    rw [(j.shift S).1,Cell.layer_sup,Cell.layer_sup,r.panel_sup d',r.panel_sup d']
    exact ⟨sup_le r1 r3,sup_le r2 r4⟩
  intro x hx
  obtain ⟨a,b,I,a0,b0,ha,hb,lo,hi,long,short⟩ :=
    patch r.val.tape.pos pp d0 c0 cv hx.1.2.1.1 hx.1.2.2.1 hx.2.1 hx.2.2
  have ev {c : ℝ} {k : Tag → ℝ} (ct : Continuous k) (hc : c = 0 ∨ c < k x) :
      ∀ᶠ y in 𝓝 x, 0 ≤ k y → c ≤ k y := by
    rcases hc with rfl|lt
    · exact Eventually.of_forall fun _ => id
    · filter_upwards [ct.continuousAt.eventually (lt_mem_nhds lt)] with y hy
      exact fun _ => le_of_lt hy
  let N := {y : Tag | y.1 ∈ I.region ∧ (0 ≤ y.2.1 → a ≤ y.2.1) ∧
      (0 ≤ y.2.2 → b ≤ y.2.2)}
  have hn : N ∈ 𝓝 x := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioc_mem_nhds lo hi),
      ev (continuous_fst.comp continuous_snd) ha,ev (continuous_snd.comp continuous_snd) hb]
      with y m u w
    exact ⟨m,u,w⟩
  refine ⟨N,hn,fun V _ m => ?_⟩
  have fg : V.layer a ≤ f := Cell.layer_le.mpr fun _ z => (m z).2.1 (Profile.nonneg_apply ..)
  have gg : (V.right S).layer b ≤ g := by
    refine Cell.layer_le.mpr fun z hz => ?_
    rw [Cell.mem_right] at hz
    have k : b ≤ g ((z*S⁻¹)*S) := (m hz).2.2 (Profile.nonneg_apply ..)
    rwa [inv_mul_cancel_right] at k
  let X : Tile G L := ⟨I,V,fun _ z => (m z).1⟩
  let Y := X.forward s (h e)
  have contain :
      (r.tile X).tri (X.D p) (a+b) ≤ r.panel d (f ⊔ g) :=
    (r.pair X s a0 b0 long).2.1.trans (by
      rw [r.panel_sup]
      exact sup_le_sup (r.panel_mono d fg) (r.panel_mono d gg))
  constructor
  · exact ((r.tile X).into_tri X.Dpos c0.le d0 short).trans contain
  · rw [(r.forward_share X s).tri] at contain
    exact ((r.tile Y).into_tri X.Dpos c0.le d0 short).trans contain

omit [HaveTapeDepth] in
public lemma continuous_gap_panel (d0 : 0 ≤ d) (x : r.S) :
    Continuous (fun f => gap (r.panel d f) x) := by
  refine LipschitzWith.continuous (K := ⟨d*t.mult,mul_nonneg d0 r.val.tape.mult_pos.le⟩)
    (LipschitzWith.of_dist_le_mul ?_)
  have h (f g) : gap (r.panel d f) x - gap (r.panel d g) x ≤ d * t.mult * dist f g :=
    (sub_le_iff_le_add.mpr (gap_triangle ..)).trans
      ((gap_le_rdist ..).trans (r.panel_dist d0 f g))
  intro f g
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h f g,dist_comm g f ▸ h g f⟩

public lemma project_le (d0 : 0 ≤ d') {j : ℤ} (ne : j ≠ 0) (f g u : Profile G)
    (pay : ∀ z,
      let y := z * hop p (h e) j
      0 < u z →
        (f z + g y) * aperture p z y ≤ d ∧
        d' ≤ (f z + g y - u z) * aperture p z y) :
    r.panel d' u ≤ r.panel d (f ⊔ g) := by
  refine layer_induction u (fun v => r.panel d' v ≤ r.panel d (f ⊔ g)) ?_ ?_ ?_ ?_
  · rw [r.panel_zero]; exact bot_le
  · intro x y _ _ _ hx hy
    rw [r.panel_sup]
    exact sup_le hx hy
  · intro U c v c0 cv high
    replace pay : ∀ z ∈ U,
        let y := z * hop p (h e) j
        (f z + g y) * aperture p z y ≤ d ∧
        d' ≤ (f z + g y - v) * aperture p z y := by
      intro z hz y
      obtain ⟨b,t⟩ := pay z ((c0.trans cv).trans_le (high z hz))
      refine ⟨b,t.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (high z hz) _) ?_)⟩
      exact mul_nonneg pp.le (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
    rcases lt_or_gt_of_ne ne with neg|pos
    · have jp := neg_pos.mpr neg
      let s := Stride.fromInt p jp
      let S := s.step (h e)
      let V := U.right (S⁻¹)
      have Sj : hop p (h e) j = S⁻¹ := by
        simp [S,s,Stride.fromInt,Stride.step,max_eq_left jp.le,hop]
      have eq : V.right S = U := by
        ext z
        rw [Cell.mem_right,Cell.mem_right,inv_inv,inv_mul_cancel_right]
      rw [← eq,sup_comm]
      refine (r.project_cell d0 s g f V c0 cv ?_).2
      intro z hz y
      rw [Cell.mem_right,inv_inv] at hz
      have k := pay (z*S) hz
      dsimp only at k
      rw [Sj,mul_inv_cancel_right] at k
      rw [add_comm (g z),show aperture p z y = aperture p y z from by
        unfold aperture; rw [min_comm]]
      exact k
    · refine (r.project_cell d0 (Stride.fromInt p pos) f g U c0 cv ?_).1
      simp only [Stride.fromInt,Stride.step,Int.toNat_of_nonneg pos.le]
      exact pay
  · simp only [← gap_nonpos]
    exact isClosed_le (r.continuous_gap_panel d0 _) continuous_const

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
