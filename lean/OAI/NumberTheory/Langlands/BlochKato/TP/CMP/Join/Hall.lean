module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Tiny

/-!
# A tiny rectangular test built from plateau windows

A ladder of plateau windows of successively increasing radii and heights.
The smaller windows will serve for attachments; the larger ones complete
a short test. The same completion is used later in amplification.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

structure Hall where
  r : ℝ
  pos : 0 < r
  height : ℝ
  high : 0 < height

namespace Hall

variable (A : Hall)

def rad (n : ℕ) := 4 ^ n * A.r

theorem rad_pos (n) : 0 < A.rad n := mul_pos (by positivity) A.pos

theorem step (n) : A.rad (n+1) = 4 * A.rad n := by
  simp [rad,pow_succ']; ring

theorem grows : Monotone A.rad :=
  monotone_nat_of_le_succ (fun n ↦ by rw [step]; linarith [A.rad_pos n])

theorem base (n) : A.r ≤ A.rad n := by
  simpa [rad] using A.grows (Nat.zero_le n)

def roof : ℕ → ℝ
  | 0 => A.height
  | n+1 =>
    let m := Real.exp (2 * A.rad n) * roof n
    m + Real.exp (4 * A.rad n) * m + A.r

def reach (n : ℕ) := Real.exp (2 * A.rad n) * A.roof n

theorem roof_pos (n) : 0 < A.roof n := by
  induction n with
  | zero => exact A.high
  | succ n ih =>
    have := A.pos
    rw [roof]
    positivity

theorem le_reach (n) : A.roof n ≤ A.reach n :=
  le_mul_of_one_le_left (A.roof_pos n).le
    (Real.one_le_exp (by linarith [A.rad_pos n]))

theorem reach_pos (n) : 0 < A.reach n := (A.roof_pos n).trans_le (A.le_reach n)

theorem gap (n) : A.roof n + A.r ≤ A.roof (n+1) := by
  rw [roof]
  exact add_le_add ((A.le_reach n).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (A.reach_pos n).le))) le_rfl

theorem rises : Monotone A.roof := monotone_nat_of_le_succ
  fun n ↦ (le_add_of_nonneg_right A.pos.le).trans (A.gap n)

def win (n) := Win.plateau (-A.rad n) (A.rad n) (A.roof n) A.pos

theorem hub (n) {t} (h : |t| ≤ A.rad n) : A.win n t = A.roof n :=
  Win.plateau_eq _ (A.roof_pos n).le (abs_le.mp h).1 (abs_le.mp h).2

theorem bounds (n) : (A.win n).Bounds (2*A.rad n) (A.roof n) :=
  (Win.bounds_plateau A.pos (A.roof_pos n).le).mono
    (by linarith [A.base n]) le_rfl

theorem short {n h} (sm : 4 * A.rad n < h) : (A.win n).Short h :=
  Win.short_plateau _ (by linarith [A.base n])

theorem mono : Monotone A.win := fun _ _ l ↦
  Win.plateau_mono _ (neg_le_neg (A.grows l)) (A.grows l) (A.rises l)

theorem margin {i j} (lt : i < j) : Inside (A.win i) (A.win j) A.r := by
  intro x y h l
  have by' : |y| ≤ A.rad (i+1) := by
    rw [A.step]
    calc
      _ ≤ |x| + |x-y| := by simpa using abs_sub (x) (x-y)
      _ ≤ _ := by linarith [(A.bounds i).range x h,A.base i,A.pos]
  rw [A.hub _ (by'.trans (A.grows lt))]
  exact (add_le_add ((A.bounds i).high x) le_rfl).trans ((A.gap i).trans (A.rises lt))

theorem tall (n) {u : Win} (high : ∀ t : ℝ, 0 ≤ t → t ≤ A.r → A.roof n ≤ u t) :
    A.r * A.height ≤ u.mass := by
  have g := Win.mass_lower u A.pos.le high
  rw [sub_zero] at g
  exact (mul_le_mul_of_nonneg_left
    (show A.height ≤ A.roof n from A.rises (Nat.zero_le n)) A.pos.le).trans g

theorem mass (n) : A.r * A.height ≤ (A.win n).mass :=
  A.tall n (fun t p q ↦ (A.hub _ (by rw [abs_of_nonneg p]; exact q.trans (A.base n))).ge)

variable {K s t : Finset ℕ} {x : Box}

/-- Fits in any later fan. -/
abbrev Fits (n : ℕ) (x : Box) (s : Finset ℕ) : Prop :=
  x.Bounds s (4*A.rad n) (A.reach n)

def star (n : ℕ) (s : Finset ℕ) (ne : s.Nonempty) : Fan :=
  Fan.star s (s.min' ne) (min'_mem ..) (A.win n)

theorem later {i j} (lt : i < j) (ne : s.Nonempty) (g : A.Fits i x s) :
    x ∈ (A.star j s ne).mask := by
  apply Fan.star_contains _ _ g
  intro t ht
  rw [A.hub _ (ht.trans ((A.step i).ge.trans (A.grows lt)))]
  apply lt_of_lt_of_le _ (A.rises (Nat.succ_le_of_lt lt))
  rw [roof]
  exact lt_add_of_pos_right _ A.pos

theorem fits {n ne} (many : 1 < s.card)
    (hx : x ∈ (A.star n s ne).mask) :
    A.Fits n x s :=
  ((Fan.star_bounds _ (A.bounds n)).box
    (by linarith [A.rad_pos n]) many hx).mono Subset.rfl (by linarith) le_rfl

theorem pad_fit {n d} (hx : Under (fun _ ↦ A.win n) x s d) :
    A.Fits n x s := by
  have r i hi := abs_le.mp ((A.bounds n).range _ ((x.pos i).trans (hx i hi)))
  exact ⟨fun i hi j hj ↦ by
      rw [Box.lag,abs_le]; constructor <;> linarith [r i hi, r j hj],
    fun i hi ↦ (hx i hi).le.trans (((A.bounds n).high _).trans (A.le_reach n))⟩

theorem projects {i j} (lt : i < j) (hs : s.Nonempty) (ht : t.Nonempty)
    (st : s ⊂ t) : A.star i t ht ≤ A.star j s hs := by
  refine ⟨st.1,fun _ hx ↦ A.later lt _ ?_⟩
  exact (A.fits (lt_of_le_of_lt hs.card_pos (card_lt_card st)) hx).mono st.1 le_rfl le_rfl

def stage (n : ℕ) (K s : Finset ℕ) := n+1 + (K.card - s.card)

theorem stage_gt (n K s) : n < stage n K s := by unfold stage; omega

theorem stage_le (n) (p : Play K s) : stage n K s ≤ n + K.card := by
  have := p.1.card_pos
  have := card_le_card p.sub
  unfold stage; omega

theorem stage_lt (n) (p : Play K t) (st : s ⊂ t) :
    stage n K t < stage n K s := by
  have := card_le_card p.sub
  have := card_lt_card st
  unfold stage; omega

def tent (n : ℕ) (K : Finset ℕ) : FanPlan K where
  fan s p := A.star (stage n K s) s p.1
  face _ := rfl
  anti p q h := by
    rcases eq_or_ssubset_of_subset h with rfl|l
    · exact le_rfl
    exact A.projects (stage_lt _ q l) _ _ l

theorem petite (n K) {δ} (tiny : 4*A.rad (n+K.card) ≤ δ) :
    Petite (A.tent n K) δ := by
  intro s p x hx i hi j hj
  have g := (Fan.star_bounds _ (A.bounds (stage n K s))).span
    (by linarith [A.rad_pos (stage n K s)]) hx i hi j hj
  apply g.trans
  linarith [A.grows (stage_le n p)]

end Hall

structure Camp (b : ℕ → ℝ) (h : ℝ) (K : Finset ℕ) (n : ℕ) extends Hall where
  big (i : ℕ) : i ∈ K → b i < r * height
  tiny : 4 * toHall.rad (n + K.card) < h

def Brief {I : Finset ℕ} (F : FanPlan I) (h : ℝ) :=
  ∀ (s) (p : Play I s), (F.fan s p).Short h

namespace Camp

variable {b : ℕ → ℝ} {h : ℝ} {K : Finset ℕ} {n : ℕ}
  (C : Camp b h K n)

abbrev test := C.tent n K

theorem small {k} (le : k ≤ n + K.card) : (C.win k).Short h :=
  C.short ((mul_le_mul_of_nonneg_left (C.grows le) (by norm_num)).trans_lt C.tiny)

theorem brief : Brief C.test h :=
  fun _ p _ _ ↦ C.small (Hall.stage_le n p)

theorem firm : Firm C.test.plan b h (fun _ ↦ C.win n) :=
  firm_plan _
    (fun _ _ ↦ C.small (by omega))
    (fun i hi ↦ (C.big i hi).trans_le (C.mass n))
    (fun _ _ _ _ g ↦ C.later (Hall.stage_gt ..) _ (C.pad_fit g))

open Filter in
theorem find (b : ℕ → ℝ) (hp : 0 < h) (K : Finset ℕ) (n : ℕ)
    {δ : ℝ} (dp : 0 < δ) :
    ∃ C : Camp b h K n, Petite C.test δ := by
  obtain ⟨r,rp,l⟩ := exists_between
    (div_pos (lt_min hp dp) (show (0:ℝ) < 4 * 4^(n+K.card) by positivity))
  have ev : ∀ᶠ H in atTop, ∀ i ∈ K, b i < r * H :=
    (eventually_all_finset ..).mpr fun i _ ↦
      (tendsto_id.const_mul_atTop rp).eventually (eventually_gt_atTop _)
  obtain ⟨H,p,g⟩ := ((eventually_gt_atTop (0:ℝ)).and ev).exists
  let A : Hall := ⟨r,rp,H,p⟩
  have v : 4*A.rad (n+K.card) < min h δ := by
    rw [lt_div_iff₀ (by positivity)] at l
    simpa only [Hall.rad,A] using (show 4 * (4^(n+K.card) * r) < _ by linarith only [l])
  obtain ⟨v₁,v₂⟩ := lt_min_iff.mp v
  exact ⟨⟨A,g,v₁⟩,A.petite n K v₂.le⟩

end Camp

namespace Hall
open Real

variable (A : Hall) (n : ℕ)

def mesh := A.r / 4

theorem mesh_pos : 0 < A.mesh := div_pos A.pos (by norm_num)

def link := Win.plateau (-A.rad n + A.mesh) (A.rad n) (A.roof n) A.pos

theorem lip : -A.rad n + A.mesh ≤ 0 := by
  unfold mesh
  linarith [A.base n,A.pos]

theorem link_mass : A.r * A.height ≤ (A.link n).mass :=
  A.tall n (fun _ p q ↦
    (Win.plateau_eq A.pos (A.roof_pos n).le
      ((A.lip n).trans p) (q.trans (A.base n))).ge)

theorem link_le : A.link n ≤ A.win n :=
  Win.plateau_mono _ (le_add_of_nonneg_right A.mesh_pos.le) le_rfl le_rfl

private def ramp (x : ℝ) := A.roof n * smoothTransition (x / A.r + 1)

private theorem rising : Monotone (A.ramp n) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left
    (smoothTransition.monotone
      (add_le_add (div_le_div_of_nonneg_right h A.pos.le) le_rfl))
    (A.roof_pos n).le

private theorem shape {a b : ℝ} (ab : a ≤ b) (t) :
    Win.plateau a b (A.roof n) A.pos t =
      min (A.ramp n (t-a)) (A.ramp n (b-t)) := by
  have one (x : ℝ) (p : 0 ≤ x) : smoothTransition (x / A.r + 1) = 1 :=
    smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg p A.pos.le))
  simp only [Win.plateau,max_eq_left (A.roof_pos n).le,ramp]
  rcases le_total t a with h|h
  · rw [one (b-t) (by linarith),mul_one,mul_one]
    exact (min_eq_left (mul_le_of_le_one_right (A.roof_pos n).le
      (smoothTransition.le_one _))).symm
  · rw [one (t-a) (by linarith),one_mul,mul_one]
    exact (min_eq_right (mul_le_of_le_one_right (A.roof_pos n).le
      (smoothTransition.le_one _))).symm

theorem between {x y z} (p : x ≤ y) (q : y ≤ z) (t) :
    min (A.win n (t-x)) (A.win n (t-z)) ≤ A.win n (t-y) := by
  simp only [win,A.shape n (show -A.rad n ≤ A.rad n by linarith [A.rad_pos n])]
  exact le_min
    (min_le_of_right_le (min_le_of_left_le (A.rising n (by linarith))))
    (min_le_of_left_le (min_le_of_right_le (A.rising n (by linarith))))

theorem link_eq {d e} (eq : e = d + A.mesh) (t) :
    A.link n (t-d) = min (A.win n (t-d)) (A.win n (t-e)) := by
  have le : d ≤ e := eq.symm ▸ le_add_of_nonneg_right A.mesh_pos.le
  rw [link,A.shape n ((A.lip n).trans (A.rad_pos n).le),
    show t-d-(-A.rad n + A.mesh) = t-e- -A.rad n by linarith]
  simp only [win,A.shape n (show -A.rad n ≤ A.rad n by linarith [A.rad_pos n])]
  apply le_antisymm
  · exact le_min
      (min_le_min (A.rising n (by linarith)) le_rfl)
      (min_le_min le_rfl (A.rising n (by linarith)))
  · exact le_min (min_le_of_right_le (min_le_left ..))
      (min_le_of_left_le (min_le_right ..))

end Hall
end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
