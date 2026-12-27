module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Quant

/-!
# Uniform price for one operation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe Vol Real

private theorem ceil_bound {t : ℝ} (ht : 0 ≤ t) :
    (⌈exp t⌉₊ : ℝ) ≤ exp (t+1) :=
  (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    ((add_le_add le_rfl (one_le_exp ht)).trans (exp_twice t))

private theorem budget (m : ℕ) (root : Contact) {v : ℝ} (hv : 0 ≤ v) :
    ∃ C : ℝ, 2*v+10 ≤ C ∧ ∀ n : ℝ, 0 ≤ n →
      ∃ (j : ℕ) (r : ℝ), root.Quota j (exp (-n)) ∧
        0 ≤ r ∧ (j : ℝ) ^ (m+1) ≤ exp r ∧
        (j : ℝ) ^ (m+3) * height m v r n ≤ exp (C*(1+n)) := by
  let S := 2 / root.gap
  have := root.gap_pos
  have hs : 0 < S := by positivity
  let p := ((m+3 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  let k := ((m+1 : ℕ) : ℝ)
  have hk : 0 < k := by positivity
  let M := p*(1+S)
  have hM : 0 < M := by positivity
  let C := 2*v+10 + (2*M + k*(M+k+v+4))
  refine ⟨C,le_add_of_nonneg_right (by positivity),fun n hn => ?_⟩
  obtain ⟨j,q,hj⟩ := root.quota_exists_bound (exp_pos (-n))
  let r := p*(S+n)
  have hr : 0 ≤ r := by positivity
  have bound : (j : ℝ) ^ (m+3) ≤ exp r := by
    rw [show 2 / _ = S*exp n by rw [exp_neg]; unfold S; field_simp] at hj
    unfold r p
    rw [exp_nat_mul,exp_add]
    exact pow_le_pow_left₀ (by positivity)
      (hj.le.trans ((add_le_add le_rfl (one_le_exp hn)).trans
        (by rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le))) _
  refine ⟨j,r,q,hr,
    (pow_le_pow_right₀ (by exact_mod_cast q.1) (by omega)).trans bound,?_⟩
  refine (mul_le_mul bound (ceil_bound (t:=r + (k*(r+n+1+k+v+2)+1)+2) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add,exp_le_exp]
  apply sub_nonneg.mp
  unfold r C M
  ring_nf
  positivity

variable {R : Realization} {A : Finset ℝ} {X : R.Rect} {d : Desk}
  {U V : R.sat.C} {c : Contact} {g : ℝ → Arc} {C : ℝ}

namespace Scene

variable (s : Scene R d A X)

theorem stage_wide : s.stage g c ≤ d.arc X c.mult :=
  d.arc_mono (s.center_le _) le_rfl

variable [R.World]

theorem active (hc : 2*X.volume+10 ≤ C)
    {x : L R U} (hx : through (s.stage g c) (cls x)) (hs : SmallLabel x 1) :
    Active C (c.band g) (s.H c x) := by
  have hw := hx.mono s.stage_wide
  refine active_of_roof (s.carries_H hx) (fun P r => ?_)
  have idle : Idle A X := s.ref
  have l := idle.le_fill r
  have o : Based d (show R.Rect from fill A X P) :=
    (fill_out s.inactive ..).trans s.atDesk
  refine ⟨_,o.traces_H s (on_fill _ _ _) l hw,fun v hv e t ht =>
    le_trans (ocost_mono _ ?_) (o.cost_H (hw.mono (d.arc_mono l le_rfl))
      (r:=X.volume+v) ?_ (s:=0) (by rwa [exp_zero]) t)⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    apply sub_nonneg.mp
    have := X.volume_nonneg
    ring_nf; positivity
  · rw [idle.volume r,exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp X.volume]) e P.volume_nonneg (exp_pos _).le

theorem uniform (root : Contact) (X : R.Rect) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ (A : Finset ℝ), A.card = m → ∀ (d : Desk) (s : Scene R d A X)
      {U} {x : L R U} {g}, through (s.stage g root) (cls x) → SmallLabel x 1 →
        Uniform C (root.band g) (s.H root x) := by
  have := X.volume_nonneg
  obtain ⟨C,hc,budget⟩ := budget m root this
  refine ⟨C,by linarith,?_⟩
  rintro A rfl d s U x g hx hs
  refine ⟨fun V B f => ∃ c ≤ root, ∃ g, ∃ x : L R V,
    through (s.stage g c) (cls x) ∧ SmallLabel x 1 ∧ B = c.band g ∧ f = s.H c x,
    ?_,root,le_rfl,g,x,hx,hs,rfl,rfl⟩
  clear hx hs U x g
  rintro V _ _ ⟨c,le,g,x,hx,hs,rfl,rfl⟩
  have hw := hx.mono s.stage_wide
  refine ⟨s.active hc hx hs,fun a =>
    ⟨c,le,g,_,hx.pull a,hs.res a,rfl,s.res_H hw a⟩,fun t ht => ?_⟩
  obtain ⟨j,r,q,r0,hr,k⟩ := budget t ht
  have q' : c.Quota j (exp (-t)) := ⟨q.1,q.2.trans
    (mul_le_mul_of_nonneg_left (Contact.gap_anti le) (exp_pos _).le)⟩
  let M := height A.card X.volume r t
  obtain ⟨T,sub,W,a,h,w,y,e,hy,good⟩ := s.quant j q.1 hx hs t r (by positivity) hr
  refine ⟨W,a,h,w,T.Stream M,inferInstance,fun i => T.band (T.collect i),
    fun i => s.H (T.node (T.collect i)) (y i.1),?_,?_,fun i => ?_⟩
  · rw [s.res_H hw,← e]
    exact s.H_mesh q.1 (fun i => T.idx i.1) y (fun i => (hy i).1.mono (T.cell_le _))
  · rwa [T.card_stream,Nat.cast_mul,Nat.cast_pow]
  · have h : T.node (T.collect i) ≤ c := c.mesh_le ..
    exact ⟨⟨_,h.trans le,T.center i.1.1,_,(hy i.1).1,(hy i.1).2,rfl,rfl⟩,
      good i,⟨Contact.slope_mono h,sub _⟩,T.thin q' _⟩

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
