module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Fork

/-!
# Row pricing for one addition

Each nonzero subtree gets its row, by recursion; at a zero node
we can simply stop and rate the zero symbol free. A Catalog records
all these rates for use in extraction of residuals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] (v : Hall s I P R)
variable {v} (d : Scene s P) {b : v.Ledger}
variable {J : Node s.n} {j : ℕ}

namespace Scene

def Input (b : v.Ledger) :=
  Rated b d.u.s d.A d.w d.F ∧ Rated b d.v.s d.B d.w d.F

def Row (J : Node s.n) (j) (b : v.Ledger) :=
  Rated b (d.tree J) (d.H J) (d.W J) (d.work J j)

end Scene

def Tolls (J : Node s.n) (t : Bool) (b : v.Ledger) :=
  Rated b (J.pay t) (Real.log (J.pay t)) 0 (3*s.n)

inductive Scene.Catalog (d : Scene s P) (b : v.Ledger) : Node s.n → ℕ → Prop where
  | mk {J : Node s.n} {j : ℕ} : d.Row J j b →
    (0 < J.dia → d.tree J ≠ 0 → ∀ t, Tolls J t b) →
    (0 < J.dia → d.tree J ≠ 0 → ∀ t, Scene.Catalog d b (J.kid t) (j-1)) →
    Scene.Catalog d b J j

namespace Scene

variable {d}

lemma Catalog.row (h : d.Catalog b J j) : d.Row J j b := by cases h; assumption

lemma Catalog.next (h : d.Catalog b J (j+1)) (hJ : 0 < J.dia) (hx : d.tree J ≠ 0) (t) :
    Tolls J t b ∧ d.Catalog b (J.kid t) j := by
  cases h with
  | mk _ h g => exact ⟨h hJ hx t,g hJ hx t⟩

private lemma stem_bid (hx : d.Input b) (t) (pay : Tolls J t b)
    (row : d.Row (J.kid t) j b) :
    Bid b (d.H J) (d.W J) ((d.work J (j+1)-5*s.n)/s.D) (v.stem d J t) := by
  have hz : Rated b (d.z t).s (cond t d.A d.B) d.w d.F := by
    cases t; exact hx.2; exact hx.1
  exact ((Bid.mul pay row).mul (hz.pow _)).mono (J.pay_reserve t d.A d.B)
    (by rw [zero_add,d.width_edge])
    (by rw [← add_div,← add_div,d.work_edge])

private lemma rebate {u} (hx : d.Input b) (hy : ∀ t, Tolls J t b ∧ d.Row (J.kid t) j b)
    (e : u*mass (j+1) = s.row)
    (h : Burst d b J u (mass (j+1)) 2 3) :
    Bid b (s.row * d.H J) (s.row • d.W J) (s.row * d.work J (j+1) / s.D - 1)
      (v.chip (d.tree J) ^ s.row) := by
  have stem (t) := stem_bid hx t (hy t).1 (hy t).2
  let F := (d.work J (j+1)-5*s.n)/s.D
  have fact : s.row * d.work J (j+1)/s.D = s.row*F + 5 := by
    unfold F
    field_simp [s.D0.ne']
    linear_combination 5*s.row_mul'
  have nn : 0 ≤ F := (stem true).budget
  rw [Burst,e] at h
  refine h.elim (.zero (mul_nonneg (Nat.cast_nonneg _) d.H0)
    (by rw [fact]; linarith [mul_nonneg (Nat.cast_nonneg s.row) nn]))
    (fun _ _ => Bid.add) ?_
  rintro _ ⟨l,r,le,_,_,rfl,c⟩
  have lt : u*l + u*r ≤ s.row := by rw [← mul_add,← e]; gcongr
  refine (((stem false).pow _).mul ((stem true).pow _) |>.mul c.bid).mono ?_ ?_ ?_
  · rw [add_zero,← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt) d.H0
  · rw [add_zero,← add_smul]
    exact fun k => Nat.mul_le_mul_right _ lt
  · rw [fact,← add_mul,← Nat.cast_add]
    change _ * F + 3 ≤ _
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt) nn]

end Scene

namespace Plan

private lemma leaf (hs : Slot s J j) (hJ : J.dia = 0) :
    Plan (mass j*s.t^5) (d.Input (v:=v)) fun b => d.Catalog b J j := by
  refine (scalar_row Nat.zero_lt_one hs (by simp [Scale.margin]; positivity)).map ?_
  intro b _ h
  refine .mk ?_ (fun hx => (hx.ne' hJ).elim) (fun hx => (hx.ne' hJ).elim)
  simp only [Nat.cast_one,Real.log_one] at h
  rw [Scene.Row,Scene.tree,J.val_leaf _ _ hJ,
    Scene.W,hJ,zero_smul]
  exact h.mono d.H0 d.work_base

private def Local (J : Node s.n) (j) (b : v.Ledger) :=
  d.Input b ∧ ∀ t, Tolls J t b ∧ d.Catalog b (J.kid t) j

private lemma local_row (hs : Slot s J (j+1)) (hJ : 0 < J.dia) (hne : d.tree J ≠ 0) :
    Plan (3*mass (j+1)+1) (Local (v:=v) d J j) fun b => d.Catalog b J (j+1) := by
  suffices h : Plan (3*mass (j+1)+1) (Local (v:=v) d J j) (d.Row J (j+1)) by
    exact h.map fun _ prem row => .mk row (fun _ _ t => (prem.2 t).1) (fun _ _ t => (prem.2 t).2)
  obtain ⟨u,e,h⟩ := fork_row (p:=Local (v:=v) d J j) d hs hJ hne
  refine mint_rate s.row_le d.H0 (d.work_nonneg ..) ?_
    (v.chip_tiny (d.safe hs) ((d.low_small hs).trans hs.margin_le)
      (fun k => (d.width_small hs k).trans hs.margin_le)) ?_
  · apply le_trans _ (pow_le_pow_right₀ s.t1 (show 5 ≤ 9 by decide))
    rw [div_le_iff₀ s.D0,mul_comm _ (s.D:ℝ),← s.row_mul',mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.work_small hs) (by positivity)
  · exact h.map fun b prem g => Scene.rebate prem.1
      (fun t => ⟨(prem.2 t).1,(prem.2 t).2.row⟩) e g

private lemma catalog (hs : Slot s J j) :
    Plan (mass j*(j+1)*s.t^6) (d.Input (v:=v)) fun b => d.Catalog b J j := by
  have cheap (j : ℕ) : mass j*s.t^5 ≤ mass j*(j+1)*s.t^6 :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.pow_le_pow_right s.tpos (by decide))
  induction j generalizing J with
  | zero => exact (leaf d hs hs.leaf).mono (cheap _)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos J.dia with hJ|hJ
    · exact (leaf d hs hJ).mono (cheap _)
    by_cases hx : d.tree J = 0
    · refine free fun _ _ => .mk ?_ (fun _ h => (h hx).elim) (fun _ h => (h hx).elim)
      rw [Scene.Row,hx]
      exact .zero d.H0 (d.work_nonneg ..)
    have edge (t) := (scalar_row (J.pay_pos t) hs (hs.pay_bound t)).pair (ih (hs.down t))
    refine ((((edge false).pair (edge true)).map ?_).cut (local_row d hs hJ hx)).mono ?_
    · exact fun _ hp h => ⟨hp,fun t => by cases t; exact h.1; exact h.2⟩
    · have hl : 2*s.t^5+3+1 ≤ s.t^6 := by
        rw [pow_succ]
        linarith [Nat.mul_le_mul_left (s.t^5) s.big,show 0 < s.t^5 from pow_pos s.tpos _]
      rw [mass_succ]
      linarith [Nat.mul_le_mul_left (2*mass j) hl,mass_pos j]

lemma root_catalog :
    Plan (s.N*s.t^8) (d.Input (v:=v)) fun b => d.Catalog b (Node.top s.n) (s.d+1) := by
  refine (catalog d (s.slot _)).mono ?_
  rw [Scale.large_mass]
  calc
    _ ≤ s.N*s.t*s.t*s.t^6 := by
      apply Nat.mul_le_mul_right _ (Nat.mul_le_mul _ _)
      · linarith [s.hi,Nat.mul_le_mul_left s.N s.big]
      · linarith [s.depth]
    _ = _ := by ring

private lemma x_tiny : v.Tiny (v.chip d.x.s) := by
  apply v.chip_tiny (.ts _ le_rfl)
  · apply le_trans _ s.wall_big
    exact (TSec.height_add d.eqn).trans ((lse_le _ _).trans
      (add_le_add (max_le d.u_small d.v_small) log_two_small.le))
  · intro k
    apply le_trans _ s.wall_big
    exact (show (d.x.width k : ℝ) ≤ (s.t:ℝ)^2 by exact_mod_cast d.width k).trans
      (le_add_of_nonneg_right zero_le_one)

lemma add :
    Plan (s.N*s.t^9) (d.Input (v:=v)) fun b =>
      Rated b d.x.s (lse d.A d.B) d.w (d.F + (8*((s.d:ℝ)+1)+5)) := by
  have h := v.chip_root d.x s.n s.row
  rw [s.row_mul,← d.root] at h
  have g := (root_catalog d).pair ((v.chip_print d.x s.D).adjust h)
  have nf := d.nonneg
  refine (mint_full (d.A0.trans (left_le_lse ..)) (by positivity) ?_
    (x_tiny d) (g.map ?_)).mono ?_
  · have hd : (s.d:ℝ)+8 ≤ s.t := by exact_mod_cast s.depth
    apply le_trans _ (pow_le_pow_right₀ s.t1 (show 5 ≤ 9 by decide))
    linarith [d.short,le_self_pow₀ s.t1 (by decide : 4 ≠ 0),
      mul_le_mul_of_nonneg_left s.big' (show 0 ≤ (s.t:ℝ)^4 by positivity)]
  · rintro b _ ⟨hc,c⟩
    refine (c.bid (Rated.pow hc.row s.row)).mono ?_ ?_ ?_
    · rw [← s.row_mul',mul_assoc]
      exact mul_le_mul_of_nonneg_left (Node.reserve_global ..) (by positivity)
    · rw [Scene.W,Node.dia_top,← mul_smul,s.row_mul]
    · apply le_of_eq
      rw [Scene.work,Node.dia_top,← eq_sub_iff_add_eq,div_eq_iff s.D0.ne',← s.row_mul']
      push_cast; ring
  · have h : 0 < s.N*s.t^8 := Nat.mul_pos s.Npos (pow_pos s.tpos _)
    linarith [Nat.mul_le_mul_left (s.N*s.t^8) s.big]

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
