module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Trace

/-!
# Patching at both ends of the core
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open Box Band IsUltrametricDist

open Common

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}
variable {E : Type} [NormedField E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E]

lemma v_le (hc : c.Integral) {w : E} (hw : ‖w‖ < 1) (x) : ‖c.v w J x‖ ≤ ‖x‖ := by
  rw [Coord.v_apply]
  refine (norm_diff_le ..).trans (max_le ?_ le_rfl)
  rw [norm_smul,weight_unit w hw,one_mul]
  exact gal_contract hc ..

lemma cut_box [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (η : ℝ) (hη : 1 < η)
    (y : Box E (c.D J)) {r} {t} (e : pt t ≤ J) (hy : ‖down e y‖ ≤ r) :
    ∃ u v, y=u+v ∧ ‖down J.pt_hi u‖ ≤ η^4*r ∧ ‖down J.pt_lo v‖ ≤ η^4*r := by
  obtain ⟨f,h⟩ := cut hc J η hη
  have b0 := (pow_pos (one_pos.trans hη) 4).le
  have d0 := mul_nonneg b0 ((norm_nonneg _).trans hy)
  refine ⟨_,_,(sub_add_cancel y (right p E f y)).symm,
    test_norm p d0 (fun a => ?_),test_norm p d0 (fun a => ?_)⟩
  · rw [probe_down,map_sub,probe_right,mul_assoc]
    exact (h t e _).2.trans (mul_le_mul_of_nonneg_left (probe_side _ _ _ hy) b0)
  · rw [probe_down,probe_right,mul_assoc]
    exact (h t e _).1.trans (mul_le_mul_of_nonneg_left (probe_side _ _ _ hy) b0)

namespace Safe

variable [IsModuleTopology ℚ_[p] V]
variable (hc : c.Integral) {w : E} (hw : ‖w‖ < 1) {η : ℝ} (hη : 1 < η)
variable (hs : Safe c w (η^4))
variable (x : Box E (c.D (core p))) {r : ℝ} (hr : 0 < r)

include hc hw hr

lemma approx (e : J ≤ core p)
    (h : ∃ y, ‖down e x - c.v w J y‖ ≤ r) :
    ∃ y, ‖down e (x - c.v w (core p) y)‖ ≤ r := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := (down_dense (R:=E) hc e).exists_dist_lt y hr
  rw [dist_eq_norm] at hz
  refine ⟨z,?_⟩
  rw [map_sub,down_v,← sub_add_sub_cancel (down e x) (c.v w J y),← map_sub (c.v w J)]
  exact (norm_add_le_max ..).trans (max_le hy ((v_le hc hw _).trans hz.le))

include hη hs

lemma wing (e : J ≤ core p) (side : J.hi < d ∨ d < J.lo) {t}
    (i : pt t ≤ J) (h : ‖down (i.trans e) x‖ ≤ η*r) :
    ∃ y, ‖down e (x - c.v w (core p) y)‖ ≤ r ∧
      ‖down (i.trans e) y‖ ≤ η^5*r := by
  obtain ⟨z,hz⟩ := (hs J e side).1.2 (down e x)
  obtain ⟨y,hy⟩ := approx hc hw x hr e ⟨z,by rw [hz,sub_self,norm_zero]; exact hr.le⟩
  have s : (pt t).hi < d ∨ d < (pt t).lo := side.imp (lt_of_le_of_lt i.2) (fun a => a.trans_le i.1)
  refine ⟨y, hy, ((hs _ (i.trans e) s).2 _).trans ?_⟩
  rw [pow_succ η 4,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (one_pos.trans hη).le 4)
  rw [←down_v,← sub_sub_cancel (down (i.trans e) x) (down (i.trans e) (c.v w _ y)),← map_sub]
  refine (norm_diff_le ..).trans (max_le h ?_)
  rw [←down_down i e]
  exact ((down_le ..).trans hy).trans (le_mul_of_one_le_left hr.le hη.le)

lemma patch (h : ‖down (core_d p) x‖ ≤ r) :
    ∃ z, ‖x-c.v w (core p) z‖ ≤ η^9*r := by
  let L : Band := ⟨_,_,(lo_d p).le⟩
  let R : Band := ⟨_,_,(d_hi p).le⟩
  obtain ⟨a,ha,ea,ba⟩ := move (J:=core p) (I:=L) ⟨le_rfl,(d_hi p).le⟩ (lo_d p)
    (.inr ⟨rfl,rfl⟩) x hr (core_d p) h η hη
  obtain ⟨b,hb,eb,bb⟩ := move (J:=core p) (I:=R) ⟨(lo_d p).le,le_rfl⟩ (d_hi p)
    (.inl ⟨rfl,rfl⟩) x hr (core_d p) h η hη
  let I : Band := ⟨(core p).lo,a,ea.1⟩
  let J : Band := ⟨b,(core p).hi,eb.2⟩
  have e : I ≤ core p := ⟨le_rfl,ea.2⟩
  have e' : J ≤ core p := ⟨eb.1,le_rfl⟩
  obtain ⟨y,yl,ya⟩ := wing hc hw hη hs x hr e (.inl ha.2) I.pt_hi ba
  obtain ⟨z,zr,zb⟩ := wing hc hw hη hs x hr e' (.inr hb.1) J.pt_lo bb
  obtain ⟨yp,ym,rfl,ypb,ymb⟩ := cut_box hc η hη y ea ya
  obtain ⟨zp,zm,rfl,zpb,zmb⟩ := cut_box hc η hη z eb zb
  have m := le_mul_of_one_le_left hr.le (one_le_pow₀ (n:=9) hη.le)
  rw [← mul_assoc,← pow_add] at ypb ymb zpb zmb
  let u := yp + zm
  have aux {I J : Band} (e : I ≤ core p) (i : J ≤ I) (y)
      (hy : ‖down e (x-c.v w (core p) y)‖ ≤ r)
      (b : ‖down (i.trans e) (y-u)‖ ≤ η^9*r) :
      ‖down (i.trans e) (x-c.v w (core p) u)‖ ≤ η^9*r := by
    rw [← sub_add_sub_cancel x (c.v w (core p) y),← map_sub (c.v w _),map_add,down_v]
    refine (norm_add_le_max ..).trans (max_le ?_ ((v_le hc hw _).trans b))
    rw [← down_down i e]
    exact ((down_le ..).trans hy).trans m
  refine ⟨u,ends_test _ (aux e I.pt_lo _ yl ?_) (aux e' J.pt_hi _ zr ?_)⟩
  · unfold u
    rw [add_sub_add_left_eq_sub,map_sub]
    exact (norm_diff_le ..).trans (max_le ymb zmb)
  · unfold u
    rw [add_sub_add_right_eq_sub,map_sub]
    exact (norm_diff_le ..).trans (max_le zpb ypb)

lemma close
    (h : ∃ y, ‖down (core_d p) x-c.v w (pt d) y‖ ≤ r) :
    ∃ z, ‖x-c.v w (core p) z‖ ≤ η^9*r := by
  obtain ⟨y,hy⟩ := approx hc hw x hr (core_d p) h
  obtain ⟨z,hz⟩ := patch hc hw hη hs _ hr hy
  exact ⟨y+z, by rw [map_add,← sub_sub]; exact hz⟩

end Safe

lemma Safe.injective {w : E} {b} (hs : Safe c w b) :
    Function.Injective (c.v w (core p)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have aux {J} (e : J ≤ core p) (s : J.hi < d ∨ d < J.lo) : ‖down e x‖ ≤ 0 := by
    refine norm_le_zero_iff.mpr ((hs _ e s).1.1 ?_)
    rw [← down_v,hx,map_zero,map_zero]
  exact norm_le_zero_iff.mp (ends_test _ (aux _ (.inl (lo_d p))) (aux _ (.inr (d_hi p))))

open Filter Topology

lemma boundary [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (η : ℝ) (hη : 1 < η) :
    ∀ᶠ n in atTop, ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] (w : K), ‖w‖ = B.radX p d n →
      Function.Injective (c.v w (core p)) ∧ Function.Bijective (c.v w (pt Band.c)) ∧
      (∀ x, ‖x‖ ≤ η * ‖c.v w (pt Band.c) x‖) ∧
      (∀ x r, 0 < r → (∃ y, ‖Box.right p K (c.res (core_d p)) x - c.v w (pt d) y‖ ≤ r) →
        ∃ z, ‖x - c.v w (core p) z‖ ≤ η * r) := by
  obtain ⟨t,ht,h4,h9⟩ : ∃ t : ℝ, 1 < t ∧ t^4≤2 ∧ t^9≤η :=
    Eventually.exists (f:=𝓝[>] 1) (Eventually.and self_mem_nhdsWithin
      (Eventually.filter_mono nhdsWithin_le_nhds
        (((continuous_id'.pow 4).continuousAt.eventually (ge_mem_nhds (by norm_num))).and
          ((continuous_id'.pow 9).continuousAt.eventually (ge_mem_nhds (by simpa))))))
  have h4' : t^4≤η := (pow_le_pow_right₀ ht.le (show 4 ≤ 9 by decide)).trans h9
  filter_upwards [safe_eventually hc ht h4] with n H K _ _ _ w hw
  have s := H K w hw
  have l := s _ (core_lo p) (.inl (lo_d p))
  refine ⟨s.injective,l.1,fun x => (l.2 x).trans (mul_le_mul_of_nonneg_right h4' (norm_nonneg _)),
    fun x r hr h => ?_⟩
  obtain ⟨z,hz⟩ := Safe.close hc (hw.trans_lt (Ready.rad_lt_one ..)) ht s x hr h
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right h9 hr.le)⟩

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
