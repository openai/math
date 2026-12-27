module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Redeem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Tight

/-!
# Extracting bills from tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Real
open scoped NNReal Classical

namespace Lab

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Pencil}

variable {C : Canvas} {a : ι → ℚ} {I : Index}

private lemma tighten {σ : Scale} {F : Level} {p : Pole}
    (c : Coords σ) {x : Lists I c}
    (hp : p.Valid F) (hx : BB σ F p x) {m} (hm : Slow σ m) :
    ∀ᶠ r in pairs σ I, ∀ j (v : AbsPlace), v.IsArch →
      m r.n * v.abs (delta x r j) ≤ σ.rad r.n (p (.inl v)) := by
  have struct : BB σ F 0 (fun n (_ : I n) (_ : c n) ↦ m n) := by
    refine ⟨Eventually.of_forall fun _ _ ↦ natCast_mem _ _,?_,?_⟩
    · intro v ε hε
      filter_upwards [hm ε hε] with n hm _
      rw [Pole.zero_apply,zero_add]
      by_cases hv : v.IsArch
      · rw [hv.abs_natCast]; exact hm
      exact (AbsPlace.abs_natCast_le_one hv _).trans ((σ.rad_zero n).symm.le.trans
        (σ.rad_mono _ hε.le))
    · refine ⟨{.infinite ratInf},Eventually.of_forall fun _ _ v hv ↦
        AbsPlace.abs_natCast_le_one (fun h : v.IsArch ↦ hv (Finset.mem_singleton.mpr (show v.base = .infinite ratInf from h))) _⟩
  have hb : BB σ F p (fun n i j ↦ (m n : Qbar)*x n i j) := by
    rw [← zero_add p]
    exact Bound.mul struct hx
  filter_upwards [BB.pairs_exact c hb hp] with r h j v hv
  simpa only [delta,Pi.sub_apply,← mul_sub,map_mul,hv.abs_natCast] using (h j).2 v

open Ops

/-- Tightened bound with mixed norm. -/
lemma fine {p : Pole} {x : Lists I (Canvas.Box P a)}
    (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x)
    {q : ℕ → Pole} {b : ℕ → ℝ} {c : ℝ}
    (h : ∀ n : ℕ, q n + b n • Pole.H = (n.factorial : ℝ) • p + c • Pole.H) :
    ∀ᶠ r in pairs (C.scale ι) I,
      Fine C.F (Canvas.degrees P a r.n) (q r.n) (b r.n)
        (Canvas.inflate P _ (delta x r)) := by
  let d := C.coords P a
  let cap := Mixed.cap P
  have cp : 0 < cap := Mixed.cap_pos _
  let m := ⌈cap / exp c⌉₊
  have hm : Slow (C.scale ι) (fun n ↦ (d.card n+1)*m) :=
    (d.slow.add (.const _ _)).mul (.const _ _)
  filter_upwards [BB.pairs_exact d hx hp,tighten d hp hx hm] with r hr hr'
  let B := Canvas.Box P a r.n
  have hx' := (Canvas.all_coeff_inflate P _ (delta x r) _ Exact.zero).mpr hr
  refine ⟨Canvas.pure_inflate _ _ _,fun _ i ↦ (hx' i).1,fun v ↦ ?_⟩
  let R := (C.scale ι).rad r.n (p (.inl v))
  rw [h,Pole.add_apply,Pole.smul_apply,Pole.smul_apply,Pole.H_inl]
  split
  case isFalse hv =>
    rw [mul_zero,add_zero]
    exact Mixed.norm_le_finite hv (fun i ↦ (hx' i).2 v)
  rename_i hv
  rw [mul_one,exp_add,Canvas.inflate_def]
  let A : ℝ := Fintype.card B
  have ha : 0 < A+1 := by unfold A; positivity
  have rp : 0 < R := exp_pos _
  refine (Mixed.norm_sum ..).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ ↦ R*exp c/(A+1)) (fun i _ ↦ ?_)).trans ?_
  · refine (Mixed.norm_smul ..).trans ((mul_le_mul_of_nonneg_left (Mixed.norm_ofMon ..)
      (v.abs.nonneg _)).trans ?_)
    rw [le_div_iff₀ ha, ← div_le_iff₀ (exp_pos _), mul_right_comm,mul_div_assoc]
    have ht := hr' i v hv
    push_cast at ht
    refine (mul_le_mul_of_nonneg_left (Nat.le_ceil (cap/exp c))
      (mul_nonneg (v.abs.nonneg _) ha.le)).trans ?_
    rw [mul_assoc,mul_comm]
    exact ht
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (div_nonneg (by positivity) ha.le)).trans (mul_div_cancel₀ _ ha.ne').le

variable (L : Lab P)

abbrev unpacked (n) := Canvas.inflate P (L.deg n)

def ambient (q : Pole) (b : ℝ) (n : ℕ) (x) :=
  Fine L.C.F (L.deg n) q b (L.unpacked n x)

def leaf (q : Pole) (b : ℝ) (n : ℕ) (m : Marker P) (t) (x) :=
  (mark L.C.F m).Pass (L.deg n,L.K n,q) b (L.K n*t) (L.unpacked n x)

lemma decode {q b n} {e : Term (Marker P)} {t} (T : Ticket e t) {x}
    (h : T.Fill (L.ambient q b n) (L.leaf q b n) x) :
    Bill (mark L.C.F) e (L.deg n,L.K n,q) (b+T.depth) (L.K n*t) (L.unpacked n x) := by
  have hk := (L.K_pos n).le
  induction T generalizing x with
  | void => rw [show x = 0 from h,map_zero]; exact Bill.zero
  | atom => rw [Ticket.depth,add_zero,Bill.atom]; exact h.2
  | const hz =>
    rw [Ticket.depth,add_zero]
    exact ⟨h,.inl (mul_le_mul_of_nonneg_left hz hk)⟩
  | inf _ _ i j =>
    rw [Bill.inf,Ticket.depth]
    exact ⟨(i h.1).mono (add_le_add le_rfl (le_max_left ..)) le_rfl,
      (j h.2).mono (add_le_add le_rfl (le_max_right ..)) le_rfl⟩
  | shift _ i =>
    have := i h
    rw [mul_sub] at this
    exact this
  | scale _ hc i =>
    rw [Bill.scale hc,mul_div_assoc]
    exact i h
  | trivial hz hc =>
    rw [Bill.scale_zero hc,Ticket.depth,add_zero]
    exact ⟨h,.inl (mul_le_mul_of_nonneg_left hz hk)⟩
  | corner _ _ hz i j =>
    rw [Ticket.depth]
    refine ((i h.1).mono (add_le_add le_rfl (le_max_left ..)) le_rfl).corner
      ((j h.2).mono (add_le_add le_rfl (le_max_right ..)) le_rfl) ?_
    rw [← mul_add]
    gcongr
  | split _ _ i j =>
    obtain ⟨-,y,y',rfl,hy,hy'⟩ := h
    rw [Ticket.depth,map_add]
    refine ((i hy).add (j hy')).mono ((lse_le ..).trans ?_) le_rfl
    rw [← add_max,add_assoc]
    gcongr
    exact log_two_small.le

omit [Fintype ι] [DecidableEq ι] in
lemma K_top : Tendsto (fun n ↦ (L.K n : ℝ)) L.C.u.f atTop :=
  (L.C.scale ι).k_real.atTop_mul_const L.pos

variable {L} [∀ i, (P i).IsArith]

lemma fine_leaf {q : ℕ → Pole} {b : ℕ → ℝ} {c : ℝ}
    (hb : ∀ n : ℕ, q n + b n • Pole.H = (n.factorial : ℝ) • L.p + c • Pole.H)
    {m : Marker P} (hm : m.AtLevel L.C.F) {s t} (h : s < t)
    {x : Lists I (Canvas.Box P L.a)}
    (hx : BB (L.C.scale ι) L.C.F L.p x)
    (hx' : In (L.C.read P L.a L.p I x) ((L.sensor m).level t)) :
    ∀ᶠ r in pairs (L.C.scale ι) I, L.leaf (q r.n) (b r.n) r.n m s (delta x r) := by
  rw [sensor_level] at hx'
  cases m with
  | jet =>
    rw [Canvas.mark,Canvas.in_jetScore L.valid hm hx] at hx'
    filter_upwards [fine L.valid hx hb,hx', (L.K_top.comp (pairs_tendsto (L.C.scale ι) I))
      |>.eventually (eventually_ge_atTop (1/(t-s)))] with r hd hj hK
    rw [Canvas.vanish_iff_order] at hj
    refine ⟨hd,le_trans ?_ hj⟩
    rw [Canvas.rows,← mul_assoc,_root_.ENat.natCast_le_natCast,Nat.ceil_le]
    have : 1 ≤ (L.K r.n : ℝ)*(t-s) := (div_le_iff₀ (by linarith)).mp hK
    change _ ≤ (⌊(L.K r.n : ℝ)*t⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one ((L.K r.n : ℝ)*t)]
  | pin d =>
    rw [Canvas.in_mark L.valid hx hm,Canvas.leaf] at hx'
    unfold leaf
    rw [mark]
    split
    next hd =>
      obtain ⟨y,he,hy⟩ := (_root_.ite_eq_left hd).mp hx'
      have dval : d.Valid L.C.F := ⟨hd.1,hm hd⟩
      have hb' (n) : q n - (L.K n*t)⁺ • d + b n • Pole.H =
          (n.factorial : ℝ) • (L.p - (L.r*t)⁺ • d) + c • Pole.H := by
        rw [smul_sub,L.cut,sub_add_eq_add_sub,hb,sub_add_eq_add_sub]
      filter_upwards [(cost_sub_zero_iff_pairs ..).mp he,
          fine (L.valid.sub (dval.smul _)) hy hb'] with r he hy
      rw [he]
      exact (pin P L.C.F hd.2.le).mono hy le_rfl (mul_le_mul_of_nonneg_left h.le (L.K_pos _).le)
    next hd =>
      rcases (_root_.ite_eq_right hd).mp hx' with hz|hz
      · filter_upwards [fine L.valid hx hb] with r hd
        have hs : s ≤ 0 := by nlinarith [L.pos]
        exact ⟨hd,.inl (mul_le_mul_of_nonneg_left hs (L.K_pos _).le)⟩
      filter_upwards [(cost_zero_iff_pairs _).mp hz] with r hr
      rw [delta,hr,sub_self,map_zero]
      exact Gauge.zero _

/-- Extract at any fixed slightly lower threshold. Any constant archimedean
tightening; fixed-tree ticket valid uniformly. -/
theorem extract {q : ℕ → Pole} {b : ℕ → ℝ} {c : ℝ}
    (hb : ∀ n : ℕ, q n + b n • Pole.H = (n.factorial : ℝ) • L.p + c • Pole.H)
    {e : Term (Marker P)} (he : ∀ m ∈ e.vars, m.AtLevel L.C.F) {s t} (h : s < t)
    {x : Lists I (Canvas.Box P L.a)}
    (hx : BB (L.C.scale ι) L.C.F L.p x)
    (hx' : In (L.C.read P L.a L.p I x) ((e.eval L.sensor).level t)) :
    ∀ᶠ r in pairs (L.C.scale ι) I,
      Bill (mark L.C.F) e (L.deg r.n,L.K r.n,q r.n) (b r.n)
        (L.K r.n*s) (L.unpacked r.n (delta x r)) := by
  obtain ⟨T,hT⟩ := Ticket.issue L.sensor L.valid
    (fun m ↦ (L.C.mark_bounded ..).scale _) e h
  have hb' (n) : q n + (b n-T.depth) • Pole.H =
      (n.factorial : ℝ) • L.p + (c-T.depth) • Pole.H := by
    rw [sub_smul,sub_smul,← add_sub_assoc,hb,add_sub_assoc]
  filter_upwards [hT (fun n ↦ L.ambient (q n) (b n-T.depth) n)
      (fun n ↦ L.leaf (q n) (b n-T.depth) n)
      (fun hy ↦ fine L.valid hy hb') (fun m hm _ _ lt _ _ ↦ fine_leaf hb' (he m hm) lt)
      hx hx'] with r hr
  simpa using L.decode T hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Lab
