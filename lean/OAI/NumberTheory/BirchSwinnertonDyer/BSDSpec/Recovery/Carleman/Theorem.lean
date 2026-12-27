module
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Kit


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
open FP Filter Metric

def lookup (l : List ℤ) (n : ℕ) := l[n]?.getD 0

open Classical in
/-- The germ expression. The output format ("card") is simply the tuple
(H, N, o, l, a) of height, stage, observation list, previously determined
traces (by index, zero off prime powers, list extended by zeros), and rank. The domain
is `aperture H (view o)`. `readCard` specifies a function of z (also
extended outside this disk, in general not holomorphically). -/
def readCard (H N : ℕ) (o : Obs) (l : List ℤ) (a : ℤ) : ℂ → ℂ :=
  if Scale H N then
    expression (lookup l) H N (rawV H N) (seenList (lookup l) H N o) a
  else fun _ => 0

def FullResult : Prop :=
  ∃ (traces : ℕ × ℕ × Obs → List ℤ) (rank : ℕ × Obs → ℤ),
    F traces ∧ F rank ∧
    (∀ H N o l a, AnalyticOnNhd ℂ (readCard H N o l a) (aperture H (view o))) ∧
    AC (fun p : (ℕ × ℕ × Obs × List ℤ × ℤ) × Gauss =>
      readCard p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 (embed p.2)) ∧
    ∀ T H, OpenHeight T H →
      (∀ k ≤ slots H, ∀ o, Received T H k o →
        ∀ n ≤ limit H, (traces (H,k,o))[n]? = some (tr T n)) ∧
      ∀ r g, Charter T H g r →
        (∀ o, Located T H o → closedBall 0 (2*r) ⊆ aperture H (view o)) ∧
        (∀ o, Received T H 0 o →
          rank (H,o) = T.A.rank ∧
          ∀ N, 2 ≤ N → N ≤ H^2 →
            ∀ l, (∀ m < N, lookup l m = tr T m) →
              ∀ z ∈ closedBall 0 (2*r),
                ‖readCard H N o l (rank (H,o)) z - g z‖ ≤ 6 * H * fee H N)

section
variable {α : Type} [Code α] {n : α → ℕ}

@[fun_prop] lemma slots_F (h : F n) : F (fun x => slots (n x)) := by
  unfold slots; with_reducible_and_instances fun_prop

@[fun_prop] lemma limit_F (h : F n) : F (fun x => limit (n x)) := by
  unfold limit; with_reducible_and_instances fun_prop

@[fun_prop] lemma lookup_F {l : α → List ℤ} (hl : F l) (hn : F n) :
    F (fun x => lookup (l x) (n x)) := by
  unfold lookup; with_reducible_and_instances fun_prop

@[fun_prop] lemma solution_FR {k : α → ℕ} {b : α → ℕ → Game.Table}
    (hn : F n) (hk : F k)
    (hb : FC (fun x : α × ℕ × ℕ × ℕ => b x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    FR (fun x => solution (n x) (k x) (b x)) := by
  unfold solution mean; with_reducible_and_instances fun_prop

end

lemma OpenHeight.final_scale {T H} (h : OpenHeight T H) : Scale H (limit H) :=
  ⟨h.floor,(limit_log ((show 200 ≤ start by decide).trans h.floor)).1,limit_le⟩

theorem FullResult.result (h : FullResult) : Result := by
  obtain ⟨traces,rank,ft,fr,-,⟨q,fq,hq⟩,h⟩ := h
  let card (x : ℕ × Obs) :=
    (x.1, limit x.1, x.2, traces (x.1,0,x.2), rank x)
  refine ⟨fun x => traces (x.1,slots x.1,x.2), rank,
    fun x => q ((card x.1,x.2),x.1.1^2), ?_, fr, ?_, fun T => ?_⟩
  · with_reducible_and_instances fun_prop
  · unfold card; with_reducible_and_instances fun_prop
  obtain ⟨r,g,hg⟩ := eventually_charter T
  obtain ⟨_,c⟩ := hg.exists
  have normd (z) (hz : z ∈ closedBall (0:ℂ) r) := c.normalized
    ((mem_closedBall_zero_iff.mp hz).trans (by linarith [c.pos]))
  refine ⟨r,g,c.pos,fun z hz => (normd z hz).1,c.center,fun z hz => (normd z hz).2, ?_⟩
  filter_upwards [hg, eventually_open T] with H d j o
  obtain ⟨ht,u⟩ := h T H j
  obtain ⟨-,he⟩ := u r g d
  constructor
  · intro ho p k hp hj hl
    rw [ht _ le_rfl _ ho _ (le_limit.mpr hl), tr_pow _ hp hj]
  intro ho
  have st := j.final_scale
  obtain ⟨hr,h⟩ := he o ho
  have i := h _ st.lo limit_le (traces (H,0,o))
    (fun m hm => by simp [lookup,ht 0 (Nat.zero_le _) o ho m hm.le])
  refine ⟨hr,fun z hz b hb => st.delivery d (mem_closedBall_zero_iff.mp hz)
    (by simpa [ulp] using hb) (fun w hw => i w (mem_closedBall_zero_iff.mpr hw))
    (hq (card (H,o), b) _)⟩

lemma aperture_interior (H : ℕ) (o : Obs) :
    closedBall (0:ℂ) (1/(4*(H+1:ℝ))) ⊆ aperture H (view o) := by
  intro z hz
  rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)] at hz
  have e : 0 ≤ (H:ℝ) := Nat.cast_nonneg H
  refine ⟨by nlinarith [norm_nonneg z], fun p _ hp => ?_⟩
  exact le_of_mul_le_mul_left
    (show (H+1:ℝ) * _ ≤ _ by linarith [norm_nonneg (project p.1)]) (by linarith)

private lemma enter : 2 ≤ limit start :=
  (limit_log (by decide)).1

private lemma card_analytic (H N : ℕ) (o : Obs) (l : List ℤ) (a : ℤ) :
    AnalyticOnNhd ℂ (readCard H N o l a) (aperture H (view o)) := by
  unfold readCard
  split
  · rename_i h
    have s := stage h
    exact fun _ hz => (s.expression_at (s.aperture_seen hz) _ _).1
  exact fun _ _ => analyticAt_const

section
variable {α : Type} [Code α] {H N k : α → ℕ} {o : α → Obs} {l : α → List ℤ}

private lemma card_AC (hH : F H) (hN : F N) (ho : F o) (hl : F l)
    {r : α → ℤ} {z : α → ℂ} (hr : F r) (hz : FC z) :
    AC (fun x => readCard (H x) (N x) (o x) (l x) (r x) (z x)) := by
  classical
  let P x := Scale (H x) (N x)
  have hp : F P := by unfold P; with_reducible_and_instances fun_prop
  let D x := if P x then (H x, N x) else (start,2)
  have d : F D := by unfold D; with_reducible_and_instances fun_prop
  have g x : Scale (D x).1 (D x).2 := by
    unfold D
    split
    · exact ‹P x›
    · exact ⟨le_rfl,le_rfl,enter.trans limit_le⟩
  have h := expression_AC (t := fun x => lookup (l x)) d.fst d.snd g
    (by with_reducible_and_instances fun_prop) ho
    (show AR (fun x => r x) by with_reducible_and_instances fun_prop) hz
  refine (AF.ite hp h (show AC (fun _ : α => 0) by
    with_reducible_and_instances fun_prop)).congr (fun x => ?_)
  simp only [readCard, D, P]
  split <;> rfl

/-- Get tables computed at finite precision, using symmetry. -/
private lemma rational_tables (hH : F H) (hN : F N) (ho : F o) (hl : F l) (hk : F k) :
    ∃ b : α → ℕ → Game.Table,
      FC (fun x : α × ℕ × ℕ × ℕ => b x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      ∀ x, start ≤ H x → 2 ≤ N x → N x ≤ limit (H x) →
        Approximate (H x)
          (tables (lookup (l x)) (H x) (N x) (k x) (rawV (H x) (N x)) (o x)) (b x) := by
  let D x :=
    if start ≤ H x ∧ 2 ≤ N x ∧ N x ≤ limit (H x) then (H x,N x) else (start,2)
  have hd : F D := by unfold D; with_reducible_and_instances fun_prop
  have g (x) : Scale (D x).1 (D x).2 ∧ (D x).2 ≤ limit (D x).1 := by
    unfold D
    split
    · rename_i h
      exact ⟨⟨h.1,h.2.1,h.2.2.trans limit_le⟩,h.2.2⟩
    · exact ⟨⟨le_rfl,le_rfl,enter.trans limit_le⟩,enter⟩
  let val (p : α × ℕ × ℕ × ℕ) :=
    tables (lookup (l p.1)) (D p.1).1 (D p.1).2 (k p.1)
      (rawV (D p.1).1 (D p.1).2) (o p.1) (p.2.1 % J (D p.1).1) p.2.2.1 p.2.2.2
  have h : AC val := by
    refine tables_AC ?_ ?_ (fun p => (g p.1).1) ?_ ?_ ?_ ?_ ?_ ?_
      (fun p => (g p.1).2) (fun _ => Nat.mod_lt _ (J_pos _)) <;>
      with_reducible_and_instances fun_prop
  obtain ⟨u,fu,e⟩ := AF.approx h
  refine ⟨fun x j i n => u ((x,j,min i n,max i n), (H x)^2), ?_,
    fun x high lo hi j hj => ⟨fun i n => by simp [min_comm,max_comm], fun i n => ?_⟩⟩
  · with_reducible_and_instances fun_prop
  let a := tables (lookup (l x)) (H x) (N x) (k x) (rawV (H x) (N x)) (o x) j
  have r : a (min i n) (max i n) = a i n := by
    rcases le_total i n with h'|h'
    · rw [min_eq_left h', max_eq_right h']
    rw [min_eq_right h', max_eq_left h']
    exact program_symm _ _
  have eq : D x = (H x,N x) := ite_eq_left ⟨high,lo,hi⟩
  change ‖_ - a i n‖ ≤ _
  rw [← r]
  simpa only [val,eq,Nat.mod_eq_of_lt hj] using e (x,j,min i n,max i n) ((H x)^2)

end

private abbrev Input := ℕ × ℕ × Obs

private lemma trace_list :
    ∃ g : Input → List ℤ, F g ∧ ∀ T H, OpenHeight T H → ∀ k ≤ slots H, ∀ o,
      Received T H k o → ∀ m ≤ limit H, (g (H,k,o))[m]? = some (tr T m) := by
  obtain ⟨b,fb,hb⟩ := rational_tables
    (H := fun x : Input × List ℤ => x.1.1) (N := fun x => x.2.length)
    (o := fun x => x.1.2.2) (l := fun x => x.2.reverse) (k := fun x => x.1.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  let step (x : Input × List ℤ) :=
    if IsPrimePow x.2.length then round (solution x.1.1 x.1.2.1 (b x)) else 0
  have hs : F step := by unfold step; with_reducible_and_instances fun_prop
  refine ⟨(fun i => (tape step i ((i.1:ℤ)^3) (limit i.1+1)).reverse),
    (hs.recur.comp (g := fun i : Input => (i, (i.1:ℤ)^3, limit i.1+1))
      (by with_reducible_and_instances fun_prop)).reverse, fun T H j k hk o ho m hm => ?_⟩
  have high := j.floor
  have key (n : ℕ) (hn : n ≤ limit H + 1) :
      tape step (H,k,o) ((H:ℤ)^3) n = ((List.range n).map (tr T)).reverse := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hi : n ≤ limit H := Nat.le_of_succ_le_succ hn
      let l := ((List.range n).map (tr T)).reverse
      have len : l.length = n := by simp [l]
      have next : step ((H,k,o),l) = tr T n := by
        unfold step
        simp only [len]
        split
        · rename_i pp
          have t := stage ⟨high,pp.one_lt,hi.trans limit_le⟩
          exact j.accurate pp hi t hk ho (t := lookup l.reverse) (fun n' hj => by simp [l,lookup,hj])
            (by simpa only [len] using hb ((H,k,o),l) high (len.symm ▸ pp.one_lt) (len.symm ▸ hi))
        rename_i not_pp
        simp [tr,not_pp]
      have low : Real.sqrt n ≤ H := Real.sqrt_le_iff.mpr
        ⟨by positivity, by exact_mod_cast hi.trans limit_le⟩
      have small : |tr T n| ≤ (H:ℤ)^3 := by
        rw [pow_succ]
        have hH : amp T ≤ (H:ℝ)^2 := by nlinarith [j.amp_bound, start_re high]
        exact_mod_cast (tr_bound T n).trans (mul_le_mul hH low (by positivity) (by positivity))
      rw [tape, ih (by omega), next, min_eq_right (abs_le.mp small).2,
        max_eq_right (abs_le.mp small).1]
      simp [List.range_succ]
  simp [key _ le_rfl,Nat.lt_succ_of_le hm]

theorem fullResult : FullResult := by
  obtain ⟨g,fg,hg⟩ := trace_list
  obtain ⟨q,fq,hq⟩ := AF.approx
    (show AR (fun x : ℕ × Obs => massRead x.1 x.2) by with_reducible_and_instances fun_prop)
  let rank (x : ℕ × Obs) := round (q (x,3))
  refine ⟨g,rank,fg,?_,card_analytic,?_,fun T H j => ⟨hg T H j, fun r f c => ?_⟩⟩
  · unfold rank; with_reducible_and_instances fun_prop
  · apply card_AC <;> with_reducible_and_instances fun_prop
  refine ⟨fun _ ho => (closedBall_subset_closedBall
    (by linarith [c.pos])).trans (c.located_aperture ho), fun o ho => ?_⟩
  have hr : rank (H,o) = T.A.rank := by
    have s := stage j.final_scale
    have e := (abs_sub_le ..).trans (add_le_add (hq (H,o) 3) (c.mass_read s.toScale ho))
    rw [abs_le, ulp] at e
    unfold rank
    rw [round_eq_iff]
    push_cast
    constructor <;> linarith
  refine ⟨hr, fun N lo hi l hl z hz => ?_⟩
  have u : Scale H N := ⟨j.floor,lo,hi⟩
  rw [hr, readCard, ite_eq_left u, Int.cast_natCast]
  exact (j.ready (stage u)).germ_seen c ho hl (mem_closedBall_zero_iff.mp hz)

/-- Disk recovery theorem (also the corruption extension for traces). -/
theorem result : Result := fullResult.result

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
