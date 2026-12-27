module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Setup.Poll

/-!
# Ballot generators solve all requests
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Setup

variable (P : Setup) {X Y Z : P.R}

/-! ### Profiles

Tilt by a finite list of reference cuts simultaneously across the
ballots and limit. -/

abbrev Profile (X : P.R) := Tilt (P.Family X)

def now (p : P.Profile X) (v : Ballot P) : Tilt (v.t.Cut X) :=
  p.via (fun A ↦ A v)

def later (p : P.Profile X) : Tilt (P.LC X) := p.via P.cut

def pre (x : P.Mark X) (p : P.Profile X) (v : Ballot P) : Degree (v.t.Cut X) :=
  (v.t.d x).tilt (P.now p v)

def post (x : P.Mark X) (p : P.Profile X) : Degree (P.LC X) :=
  (P.δ x).tilt (P.later p)

theorem now_weight (p : P.Profile X) (v : Ballot P) : (P.now p v).weight = p.weight :=
  Tilt.weight_via ..

theorem relax (x : P.Mark X) (p : P.Profile X) :
    Relaxed P.w (P.J.obj X) (P.pre x p) (P.post x p) :=
  (P.relaxed x).tilt (Tilt.fits_via P.scaled p fun _ ↦ rfl)

theorem call_lim (x : P.Mark X) (p : P.Profile X) (s : ℝ) :
    Tendsto (fun v : Ballot P ↦ v.t.w * (P.pre x p v).call s)
      P.u (𝓝 ((P.post x p).call s)) :=
  (P.relax x p).tendsto_call s

theorem support (x : P.Mark X) (p : P.Profile X) :
    ∃ l h : ℝ, l ≤ h ∧ ∀ v, (P.pre x p v).Supported l h := by
  obtain ⟨r,n,h⟩ := Trial.bounds x
  exact ⟨-r,r+p.weight, by linarith only [n, p.weight_nonneg],
    fun v ↦ P.now_weight p v ▸ (h v.t).tilt (P.now p v)⟩

theorem support_neutral (p : P.Profile X) (v : Ballot P) :
    (P.pre (P.base X) p v).Supported (-v.t.err) (v.t.err + p.weight) :=
  P.now_weight p v ▸ (v.t.base_support X).tilt (P.now p v)

theorem winner (x : P.Mark X) (p : P.Profile X) (s : ℝ) :
    (P.post x p).Wins s (P.cut (fun v ↦ (P.pre x p v).level s)) :=
  (P.relax x p).wins (.of_forall fun v ↦ (P.pre x p v).wins_level s)

theorem winner_recovery (x : P.Mark X) (p : P.Profile X) (s : ℝ) {a}
    (ha : (P.post x p).Wins s a) :
    ∃ A, P.cut A = a ∧ (∀ᶠ v : Ballot P in P.u, (v.t.d x).Rat (A v)) ∧
      Tendsto (fun v : Ballot P ↦ v.t.score x (P.now p v) s (A v)) P.u
        (𝓝 ((P.post x p).call s)) := by
  obtain ⟨A,E,rat,t⟩ := (P.relax x p).recover ha.rat
  change P.cut A = a at E
  refine ⟨A,E,rat.mono (fun _ hv ↦ (Degree.tilt_rat ..).mp hv), ?_⟩
  subst a
  rw [← ha.2]
  refine (t.sub ((P.tends A).const_mul s)).congr (fun v ↦ ?_)
  rw [Trial.Q, Trial.score, pre, w]
  ring

theorem winner_pay (x : P.Mark X) (p : P.Profile X) (s : ℝ) (A : P.Family X)
    (h : Tendsto (fun v : Ballot P ↦ v.t.pay x (P.now p v) s (A v)) P.u
      (𝓝 ((P.post x p).call s))) :
    (P.post x p).Wins s (P.cut A) := by
  have b : -1 < (P.post x p).call s := lt_of_lt_of_le (by norm_num) (Degree.call_nonneg ..)
  have k : ↑((P.post x p).call s + s * size (P.cut A)) ≤ P.post x p (P.cut A) := by
    apply (P.relax x p).le A (h.add ((P.tends A).const_mul s))
    filter_upwards [h.eventually (lt_mem_nhds b)] with v hv
    obtain ⟨rat,e⟩ := v.t.good_pay hv
    refine ⟨rat.tilt _, ?_⟩
    rw [e, Trial.score, Trial.Q, pre, w]
    exact le_of_eq (by ring)
  obtain ⟨hr,hv⟩ := Degree.coe_le_iff.mp k
  exact Degree.wins_of_ge hr (le_sub_iff_add_le.mpr hv)

end Setup

variable {P : Setup} {X Y : P.R}

/-- Generator of the final cut closure. -/
def Req.cut (i : Req P X) : P.LC X := P.cut (fun v ↦ v.get i)

def Aim.family (a : Aim P X) : P.Family X := fun v ↦ v.eval a

def Aim.cut (a : Aim P X) : P.LC X := P.cut a.family

namespace Aim

@[simp] theorem cut_old (a : P.Cut X) : (old a).cut = P.old a :=
  (P.old_cut a).symm

@[simp] theorem cut_direct (i : Req P X) : (direct i).cut = i.cut := rfl

@[simp] theorem cut_left (Y : P.R) (i : Req P X) :
    (left Y i).cut = P.cyl.left Y i.cut :=
  P.cut_left Y (fun v ↦ v.get i)

@[simp] theorem cut_pull (f : X ⟶ Y) (i : Req P Y) :
    (pull f i).cut = i.cut.pull (P.J.map f) :=
  P.cut_pull f (fun v ↦ v.get i)

end Aim

namespace Req

variable (i : Req P X)

def profile : P.Profile X := i.refs.via Aim.family

theorem now (v : Ballot P) : P.now i.profile v = v.q i :=
  Tilt.via_via ..

theorem later : P.later i.profile = i.refs.via Aim.cut :=
  Tilt.via_via ..

def degree := P.post i.mark i.profile

theorem size_cut : size i.cut = i.ρ :=
  tendsto_nhds_unique (P.tends _) i.tendsto_secondary

theorem ξ_eq : i.ξ = i.degree.call i.price := by
  have h : Tendsto (fun v : Ballot P ↦ v.call i) P.u (𝓝 (i.degree.call i.price)) := by
    refine (P.call_lim i.mark i.profile i.price).congr fun v ↦ ?_
    rw [Setup.pre, i.now, Ballot.call, Trial.call]
  exact le_antisymm (le_of_tendsto_of_tendsto' i.tendsto_primary h
    (fun v ↦ v.t.pay_le ..)) (i.le_ξ h (.of_forall fun _ ↦ le_rfl))

theorem wins : i.degree.Wins i.price i.cut := by
  refine P.winner_pay i.mark i.profile i.price _ ?_
  have h := i.tendsto_primary
  rw [i.ξ_eq] at h
  exact h.congr (fun v ↦ by rw [i.now, Ballot.primary])

theorem rat (x : P.Mark X) : (P.δ x).Rat i.cut :=
  P.δ_rat i.mark x ((Degree.tilt_rat ..).mp i.wins.rat)

theorem size_le {a} (ha : i.degree.Wins i.price a) : size a ≤ size i.cut := by
  obtain ⟨A,rfl,rat,h⟩ := P.winner_recovery _ _ _ ha
  rw [i.size_cut]
  refine i.le_ρ A rat ?_ (P.tends A)
  rw [i.ξ_eq]
  exact h.congr (fun v ↦ by rw [i.now])

theorem cut_eq : i.cut = i.degree.level i.price :=
  eq_of_le_of_size_le i.wins.le_level (i.size_le (i.degree.wins_level _))

theorem form_degree (x : P.Mark X) (q) (s) :
    (form x q s).degree = (P.δ x).tilt (q.via Aim.cut) := by
  rw [degree, Setup.post, later, form_refs, form_mark]

theorem form_wins (x : P.Mark X) (q) (s) :
    ((P.δ x).tilt (q.via Aim.cut)).Wins s (form x q s).cut :=
  form_degree x q s ▸ (form x q s).wins

end Req

/-! ### Discrepancy -/

namespace Setup

variable (P) {Z : P.R}

def gap (a : P.LC X) (b : P.LC Y) := size (P.cyl.rect a b) - size a * size b

theorem gap_lim (A : P.Family X) (B : P.Family Y) :
    Tendsto (fun v : Ballot P ↦ v.t.gap (A v) (B v)) P.u
      (𝓝 (P.gap (P.cut A) (P.cut B))) := by
  rw [gap, ← P.cut_rect]
  exact (P.tends _).sub ((P.tends A).mul (P.tends B))

theorem gap_comm (a : P.LC X) (b : P.LC Y) : P.gap a b = P.gap b a := by
  rw [gap, gap, ← P.cyl.rect_braid a b, size_push_of_mono, mul_comm]

theorem gap_top (X : P.R) (b : P.LC Y) : P.gap (⊤ : P.LC X) b = 0 := by
  rw [P.gap_comm, gap, Cyl.rect_top, P.cyl_size, P.top_size, sub_self]

theorem gap_bot (X : P.R) (b : P.LC Y) : P.gap (⊥ : P.LC X) b = 0 := by
  simp [gap]

theorem gap_old (a : P.Cut X) (b : P.LC Y) : P.gap (P.old a) b = 0 := by
  rw [P.gap_comm, gap, P.rect_old, P.old_size, sub_self]

theorem gap_left (a : P.LC X) (b : P.LC Y) (Z : P.R) :
    P.gap (P.cyl.left Z a) b = P.gap a b * P.m Z := by
  have k := P.cyl.rect_assoc b a (⊤ : P.LC Z)
  rw [Cyl.rect_top, Cyl.rect_top] at k
  rw [P.gap_comm, P.gap_comm a b, gap, gap, ← k, size_push_of_mono, P.cyl_size, P.cyl_size]
  ring

theorem gap_sum (a : P.LC X) (b : P.LC Y) (c : P.LC Z) :
    P.gap (sumCut P.J a b) c = P.gap a c + P.gap b c := by
  rw [P.gap_comm, P.gap_comm a, P.gap_comm b, gap, gap, gap, rect_split, pair_size, size_sum]
  ring

theorem left_cont (X Y : P.R) : Continuous (P.cyl.left (X := X) Y) := by
  apply LipschitzWith.continuous (K := ⟨P.m Y, P.nn Y⟩)
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← Cyl.left_sup, ← Cyl.left_inf,
    P.cyl_size, P.cyl_size, ← sub_mul, mul_comm]
  exact le_rfl

theorem gap_cont (X : P.R) (b : P.LC Y) : Continuous (fun a : P.LC X ↦ P.gap a b) :=
  (continuous_size.comp
    ((LengthLattice.lip_inf_right _).continuous.comp (P.left_cont X Y))).sub
    (continuous_size.mul continuous_const)

/-- Supermodularity. -/
theorem gap_super (a a' : P.LC X) (b : P.LC Y) :
    P.gap a b + P.gap a' b ≤ P.gap (a ⊓ a') b + P.gap (a ⊔ a') b := by
  simp only [gap, sub_add_sub_comm, ← add_mul, size_inf_add_size_sup]
  rw [← size_inf_add_size_sup, Cyl.rect_inf_rect, inf_idem]
  exact sub_le_sub (add_le_add le_rfl (size_mono (sup_le
    (P.cyl.rect_mono le_sup_left le_rfl) (P.cyl.rect_mono le_sup_right le_rfl)))) le_rfl

open scoped NNReal

def bias (p : Tilt (P.LC X)) (b : P.LC Y) :=
  (p.map fun i ↦ (i.2 : ℝ) * P.gap i.1 b).sum

theorem bias_cons (p : Tilt (P.LC X)) (i) (b : P.LC Y) :
    P.bias (i::p) b = i.2 * P.gap i.1 b + P.bias p b := by simp [bias]

theorem unit_bias (a : P.LC X) (b : P.LC Y) :
    P.bias [(a,1)] b = P.gap a b := by simp [bias]

theorem bias_zero (p : Tilt (P.LC X)) (b : P.LC Y)
    (h : ∀ i ∈ p, P.gap i.1 b = 0) : P.bias p b = 0 := by
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  rw [h i hi, mul_zero]

private theorem trial_bias (t : Trial P) (p : Tilt (t.Cut X)) (i) (b : t.Cut Y) :
    t.bias (i::p) b = i.2 * t.gap i.1 b + t.bias p b := by
  rw [Trial.bias, Trial.bias, Tilt.via_cons, Tilt.score_cons, Tilt.score_cons, top_inf_eq,
    inf_comm, Trial.gap, Cyl.rect, Trial.Q, Trial.Q, Trial.Q]
  ring

theorem bias_lim (p : P.Profile X) (B : P.Family Y) :
    Tendsto (fun v : Ballot P ↦ v.t.bias (P.now p v) (B v)) P.u
      (𝓝 (P.bias (P.later p) (P.cut B))) := by
  induction p with
  | nil => simp [now, later, bias, Trial.bias]
  | cons i p ih =>
    rw [later, Tilt.via_cons, P.bias_cons]
    refine (((P.gap_lim i.1 B).const_mul _).add ih).congr fun v ↦ ?_
    rw [now, now, Tilt.via_cons, P.trial_bias]

end Setup
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
