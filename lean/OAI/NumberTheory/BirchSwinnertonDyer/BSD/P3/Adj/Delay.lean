module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Locate

/-!
# Identification of the seam delay

At a stable site with place colors related by g and residue grid aligned
through g with Frobenius offset i, the label delay is forced by comparing
shifts. At a very long window the threshold valuation for y is window times
exp(label.t + y time), up to sublinear error; for x it is window times p^i
times exp(x time). A strict mismatch would make one scalar zero while
preserving substantial rank of the other; this contradicts grid recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker Common.Hodge
open scoped NNReal
attribute [-simp] End.one_def End.mul_def
-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}

open Set Filter Real TopologicalSpace
open scoped Topology

variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {x y : I} (xy : Twins x y) {E : Cut Seam}

local notation "Op" => TowerEnd X (pairAxes p x y)
local notation "wire" => S.wire p xy.ne
variable {L H : WindowActions p (TowerEnd X (pairAxes p x y))}

variable {B : ℝ}

omit [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P] in
private lemma reverse_rule [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ]
    [Controls P] [RefinesPole P] {x y : I} {E : Cut Seam} {B : ℝ}
    (hb : Bounded E.val B) {τ : ℝ}
    (hτ : ∀ u, 0 < E.val u → τ ≤ u.t)
    {s t : ℝ≥0} (h : t+2*(exp B * B) ≤ exp τ * s) (ne : y ≠ x) :
    FrameRule (seamCut y x (revCut E) : Cut T) (window p y t) (window p x s) := by
  have eq (u) : (revCut E).val u = exp u⁻¹.t * E.val u⁻¹ := by
    rw [coe_revCut,Seam.toProfile_rev,Profile.transpose_apply]
    simp [TimeType.R,exp_neg]
  apply rule_window _ _ _ _ (exp_pos (-τ)).le (mul_nonneg (exp_pos B).le hb.pos.le) _ _ _ ne
  · intro u hu
    rw [eq,mul_pos_iff_of_pos_left (exp_pos _)] at hu
    exact exp_le_exp.mpr (le_neg.mpr (hτ _ hu))
  · intro u
    rw [eq]
    by_cases hu : 0 < E.val u⁻¹
    · exact mul_le_mul (exp_le_exp.mpr (hb.top _ hu)) (hb.thick _) hu.le (exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (not_lt.mp hu)).trans
        (mul_nonneg (exp_pos _).le hb.pos.le)
  · rwa [exp_neg,inv_mul_le_iff₀ (exp_pos _)]

variable {s : ℝ≥0} {tests : Finset (k0 p × k0 p)} {i : ℤ} {g : Gp p}
  {wx wy : PhasePlace p} {tx ty : ℝ} {z : TimeAxis}

abbrev fr (p : Nat.Primes) := frobeniusEquiv (k0 p) p

/-- Grid alignment using the given residue tests. -/
def Align (tests : Finset (k0 p × k0 p)) (B : ℝ) (i : ℤ) (g : Gp p) : Prop :=
  ∃ r : Fin (count p B i) ↪ k0 p, ∀ u (j : ℤ),
    ((fr p ^ (j-i)) (g • r u), (fr p ^ j) (r u)) ∈ tests

variable {S xy} (f : Fused S xy L H) (k : Pack S xy L H s B tests)

local notation "evt" => OrbitTest.eval (Pack.t k) L H
local notation "view" t:max => wire (Pack.cp k) t (Pack.d k)
local notation "rk'" t:max => S.rank p xy.ne (Pack.cp k) t (Pack.d k)

include f in
private lemma align_knob (a : k0 p) (j : ℤ)
    (h : ((fr p ^ (j-i)) (g • a), (fr p ^ j) a) ∈ tests) :
    let r := algebraMap _ (TiltInt p) a
    knob L.t (j-i) (g • r) * evt = knob H.t j r * evt := by
  dsimp only
  rw [knob,knob,TiltInt.smul_algebraMap,TiltInt.phi_zpow_k0,TiltInt.phi_zpow_k0,
    ← WindowActions.residue_teich, ← WindowActions.residue_teich]
  exact ((k.t.eval_mul_iff f.joint _).mp (k.idem f)).1 _ _ (by rwa [k.exact_tests])

namespace Stable

variable (st : Stable B S xy L H s tests z tx ty wx wy)
  (eq : z.g = wx.transport * (ratPlace p).loc g * wy.transport⁻¹)
  (al : Align tests B i g)

include st f eq al in
private lemma small (t : ℝ≥0) {a : TiltInt p} (ha : ∃ K, Close K a) (j : ℤ)
    {Z X Y} (hz : Z ∈ 𝓝 z) (hx : X ∈ 𝓝 tx) (hy : Y ∈ 𝓝 ty) :
    ∃ k : Pack S xy L H s B tests, (∀ z, 0 < k.E.val z → z ∈ Z) ∧
      k.t.Bx ∩ period p ⊆ X ∧ k.t.By ∩ period p ⊆ Y ∧
      let e := k.t.eval L H
      S.rank p xy.ne k.cp t k.d (diff L.t H.t g i a j * e) ≤
        decay p B i t j * S.rank p xy.ne k.cp t k.d e := by
  obtain ⟨r,hr⟩ := al
  obtain ⟨K,ha,hc⟩ : ∃ K, Close K a ∧ ∀ u, Close K (algebraMap _ _ (r u)) := by
    obtain ⟨K,h⟩ := ha
    obtain ⟨K',c⟩ := Close.exists_grid r
    obtain ⟨_,u,v⟩ := exists_ge_ge K K'
    exact ⟨_,h.mono u,fun _ => (c _).mono v⟩
  have col (b : GQ) : {x | K.res x = K.res b} ∈ 𝓝 b :=
    K.continuous_res.continuousAt (show {K.res b} ∈ 𝓝 (K.res b) by simp)
  obtain ⟨k,hk,bx,by',px,py⟩ := st.get f
    (inter_mem hz (TimeType.continuous_g.continuousAt (col _))) hx hy
    (PhasePlace.continuous_transport.continuousAt (col _))
    (PhasePlace.continuous_transport.continuousAt (col _))
  refine ⟨k,fun _ h => (hk _ h).1,bx,by',?_⟩
  obtain ⟨eng⟩ := f.toWeld.engine k.cp k.bound t k.d _ (k.inert f) (k.idem f)
  let φ := wire k.cp t k.d
  have hx := f.left k.cp t k.d _ (kill_cover S xy t k.bound x)
  have hy := f.right k.cp t k.d _ (kill_cover S xy t k.bound y)
  have en := eng.inert
  have w := f.joint.map φ
  have link : Linked (L.map φ) (H.map φ) (φ (k.t.eval L H)) k.E.val B i t
      K wx.transport wy.transport g (L.map φ).t (H.map φ).t := {
    left := reads_stamp w.left hx (by rw [WindowActions.map_place,← map_mul,k.place_x f]) px
    right := reads_stamp w.right hy (by rw [WindowActions.map_place,← map_mul,k.place_y f]) py
    clear_x _ := ⟨w.left.clear_t _, w.clear_t _⟩
    clear_y _ := ⟨w.symm.clear_t _, w.right.clear_t _⟩
    event_x := en.left.t
    event_y := en.right.t
    scalar _ _ := (w.clear_t _).t _
    seam _ h := by rw [← eq]; exact (hk _ h).2
    picks := ⟨r, fun u => ⟨hc u,fun j => by
      simpa only [map_mul] using! congrArg φ (align_knob f k (r u) j (hr u j))⟩⟩ }
  dsimp only
  rw [Sounder.rank,diff,map_mul,map_sub]
  exact link.decays k.bound.one eng a ha j

private lemma at_value (v : ℚ≥0) (j : ℤ) :
    ∃ a : TiltInt p, (∃ K, Close K a) ∧
      Tilt.v ((TiltInt.phi ^ j) a).val = ↑(v : ℝ) ∧
      Tilt.v ((TiltInt.phi ^ (j-i)) (g • a)).val = ↑((v : ℝ) / (p.val : ℝ)^i) := by
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  let r := v / (p.val : ℚ≥0)^j
  let a := pFlatPow p r
  have vx : Tilt.v (g • a).val = ↑(r : ℝ) := by
    apply Eq.trans _ (v_pFlatPow p r)
    rw [TiltInt.coe_smul,valp_eq_valp_iff]
    exact (isometry_smul _ _).norm_map_of_map_zero (smul_zero _) _
  have hr : (r : ℝ) * (p.val : ℝ)^j = v := by simp [r,div_mul_cancel₀ _ (zpow_ne_zero j hp)]
  refine ⟨a,Close.exists_flat _,?_,?_⟩
  · rw [WeilGroup.v_phi (v_pFlatPow p r)]
    rw [hr]
  · rw [WeilGroup.v_phi vx,zpow_sub₀ hp,mul_div_assoc']
    rw [hr]

include st f eq al in
private lemma test (v : ℚ≥0) (n : ℕ)
    {Z X Y} (hz : Z ∈ 𝓝 z) (hx : X ∈ 𝓝 tx) (hy : Y ∈ 𝓝 ty) :
    ∃ k : Pack S xy L H s B tests, (∀ z, 0 < k.E.val z → z ∈ Z) ∧
      k.t.Bx ∩ period p ⊆ X ∧ k.t.By ∩ period p ⊆ Y ∧
      ∃ ax ay : TiltInt p,
        Tilt.v ax.val = ↑((v : ℝ) / (p.val : ℝ)^i) ∧
        Tilt.v ay.val = ↑(v : ℝ) ∧
        let e := k.t.eval L H
        S.rank p xy.ne k.cp (s + n • s) k.d
          ((H.t (AInf.teich ay) - L.t (AInf.teich ax))*e) <
          S.rank p xy.ne k.cp s k.d e := by
  rw [add_comm, ← succ_nsmul]
  have d := (tendsto_decay p B i ((n+1) • s)).mul_const ((n.succ : ℕ) : ℝ)
  obtain ⟨j,hj⟩ := (d.eventually (gt_mem_nhds (by simp : 0 * ((n.succ : ℕ) : ℝ) < 1))).exists
  obtain ⟨a,ha,vy,vx⟩ := at_value (g := g) (i := i) v j
  obtain ⟨k,b,c,m,t⟩ := st.small f eq al ((n+1) • s) ha j hz hx hy
  refine ⟨k,b,c,m,_,_,vx,vy,t.trans_lt ?_⟩
  rw [f.shift.rank_nsmul _ _ _ _ (k.idem f) (clear_calm (k.inert f).left), ← mul_assoc]
  exact mul_lt_of_lt_one_left k.rank_pos hj

private lemma wire_kill (t : ℝ≥0) (M : WindowActions p Op) {a : TiltInt p}
    {r : ℝ} (h : (M.map (view t)).Stamp 1 r)
    {b} (hb : M.time b * evt = evt)
    (hv : ∀ q ∈ b, ↑(r * exp q) ≤ Tilt.v a.val) :
    (view t) (M.t (AInf.teich a) * evt) = 0 := by
  rw [← hb,← mul_assoc,map_mul,map_mul]
  exact mul_eq_zero_of_left (h.depth _ _ hv) _

private lemma rat {l u : ℝ} (hl : 0 ≤ l) (h : l < u) : ∃ v : ℚ≥0, l < (v : ℝ) ∧ (v : ℝ) < u := by
  obtain ⟨v,a,b⟩ := exists_rat_btwn h
  exact ⟨⟨v,by exact_mod_cast (hl.trans a.le)⟩,a,b⟩

private lemma lift_hi {c : ℝ} {f : ℝ → ℝ} (h : Continuous f) {x}
    (hx : f x < c) : ∃ y > x, f y < c :=
  (show ∀ᶠ y in 𝓝[>] x, x < y ∧ f y < c from
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (h.continuousAt (gt_mem_nhds hx)))).exists

private lemma lift_lo {c : ℝ} {f : ℝ → ℝ} (h : Continuous f) {x}
    (hx : c < f x) : ∃ y < x, c < f y :=
  (show ∀ᶠ y in 𝓝[<] x, y < x ∧ c < f y from
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (h.continuousAt (lt_mem_nhds hx)))).exists

private lemma high {v e t : ℝ} (h : v < e * exp t) :
    {q | v ≤ e * exp q} ∈ 𝓝 t :=
  (continuous_const.mul continuous_exp).continuousAt (le_mem_nhds h)

private lemma low {v e t : ℝ} (h : e * exp t < v) :
    {q | e * exp q ≤ v} ∈ 𝓝 t :=
  (continuous_const.mul continuous_exp).continuousAt (ge_mem_nhds h)

variable (hb : 0 < B)
include f st eq al hb
local notation "pii" => (p.val : ℝ)^i

private lemma first_le (n : ℕ) :
    (n • s : ℝ≥0) * exp tx * pii ≤
      exp z.t * ((s + n • s : ℝ≥0) + 2 * B) * exp ty := by
  have pp : 0 < pii := by have := p.prop.pos; positivity
  by_contra! h
  obtain ⟨v,hv,gu⟩ := rat (by positivity) h
  let t := s + n • s
  obtain ⟨τ,τz,g⟩ := lift_hi (f := fun a => exp a * (t + 2*B) * exp ty) (by fun_prop) hv
  let w : ℝ≥0 := ⟨exp τ * (t + 2*B),by positivity⟩
  have hz : {z : TimeAxis | z.t ≤ τ} ∈ 𝓝 z :=
    TimeType.continuous_t.continuousAt (ge_mem_nhds τz)
  obtain ⟨k,zk,xk,yk,ax,ay,vx,vy,h⟩ :=
    st.test f eq al v n hz (high ((div_lt_iff₀ pp).mpr gu)) (low (e := (w:ℝ)) g)
  have rel := f.shift.rank_left k.cp s (n • s) k.d _ (clear_calm (k.inert f).left)
    _ (k.time_x f).2.1 ax (fun _ u => vx.trans_le (WithTop.coe_le_coe.mpr (xk u)))
  have kill := kill_right (p:=p) S xy t w k.bound zk le_rfl
  have zz := wire_kill k t H (a := ay) (f.right k.cp t k.d w kill)
    (k.time_y f).2.1 (fun _ u => (WithTop.coe_le_coe.mpr (yk u)).trans_eq vy.symm)
  apply h.not_ge
  rw [Sounder.rank,Sounder.rank,sub_mul,map_sub,zz,zero_sub,End.coeHom_neg,rk_neg]
  exact rel

omit hb in
private lemma second_le (n : ℕ) :
    (exp z.t * (n • s : ℝ≥0) - 2 * (exp B * B)) * exp ty ≤
      (s + n • s : ℝ≥0) * exp tx * pii := by
  have pp : 0 < pii := by have := p.prop.pos; positivity
  by_contra! h
  obtain ⟨v,hv,gu⟩ := rat (by positivity) h
  obtain ⟨τ,τz,g⟩ := lift_lo
    (f := fun a => (exp a * (n • s : ℝ≥0) - 2*(exp B*B)) * exp ty) (by fun_prop) gu
  let w : ℝ≥0 := ⟨_, (pos_of_mul_pos_left (lt_of_le_of_lt v.cast_nonneg g)
    (exp_pos _).le).le⟩
  have hz : {z : TimeAxis | τ ≤ z.t} ∈ 𝓝 z :=
    TimeType.continuous_t.continuousAt (le_mem_nhds τz)
  obtain ⟨k,zk,xk,yk,ax,ay,vx,vy,h⟩ :=
    st.test f eq al v n hz (low ((lt_div_iff₀ pp).mpr hv)) (high (e := (w:ℝ)) g)
  have rel := f.shift.rank_right k.cp s (n • s) w k.d
    (reverse_rule k.bound zk (le_of_eq (sub_add_cancel ..)) xy.ne.symm)
    _ (clear_calm (k.inert f).left) (clear_calm (k.inert f).right)
    _ (k.time_y f).2.1 ay (fun _ u => vy.trans_le (WithTop.coe_le_coe.mpr (yk u)))
  have zz := wire_kill k (s+n • s) L (a := ax)
    (f.left k.cp _ k.d _ (kill_left _ _ le_rfl))
    (k.time_x f).2.1 (fun _ u => (WithTop.coe_le_coe.mpr (xk u)).trans_eq vx.symm)
  apply h.not_ge
  rw [Sounder.rank,Sounder.rank,sub_mul,map_sub,zz,sub_zero]
  exact rel

lemma delay : tx + i * Phase.period p = z.t + ty := by
  have slope {a b : ℝ} (c : ℝ) (h : ∀ n : ℕ, n * s * a ≤ n * s * b + c) :
      a ≤ b := by
    by_contra! lt
    obtain ⟨n,hn⟩ := exists_nat_gt (c / (s * (a-b)))
    rw [div_lt_iff₀ (mul_pos (show 0 < (s:ℝ) from st.dur_pos f) (sub_pos.mpr lt))] at hn
    linarith only [hn,h n]
  apply exp_injective
  have hp := p.prop.pos
  rw [exp_add,exp_add,Phase.period,← log_zpow,exp_log (by positivity)]
  apply le_antisymm
  · refine slope (exp z.t * (s + 2*B)* exp ty) (fun n => ?_)
    have hn := st.first_le f eq al hb n
    rw [nsmul_eq_mul] at hn
    push_cast at hn
    linarith only [hn]
  · refine slope (s * exp tx * pii + 2 * (exp B * B)* exp ty) (fun n => ?_)
    have hn := st.second_le f eq al n
    rw [nsmul_eq_mul] at hn
    push_cast at hn
    linarith only [hn]

end Stable
end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
