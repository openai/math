module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
Scalar and bit requests at any site.
Recovery: buy powers via already having each corresponding (uniformly lowered) item.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

open MvPolynomial (C)
open scoped NNRat

variable {s : Scale} {b d : ℝ} {x : Book N}

theorem Kit.live_control_C {K : Kit s p N L} {t} {a : L → QpBar p}
    (h : K.Control (0,t) a) : K.Live t (fun l => C (a l)) :=
  Osc.live_control_C (fun hr => h hr)

variable [Process] [Helpers] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}

private theorem scalar_paid (hK : K.Good)
    {z : L → c.s.ι → QpBar p} (hc : K.Control x z)
    (h : ∀ l, Rate c.frame (z l) b) :
    Paid c P K ((Tray.option b (fun l i => C (z l i))).stamp x) := by
  let B : Tray c.s p L := Tray.option b (fun l i => C (z l i))
  have hb : B.Legal K.osc :=
    Tray.legal_option.mpr (fun l => Osc.legal_C_iff.mpr (h l).adm)
  let m (l : L) (j : Bool) (_ : Unit) := if j then z l else 1
  have hm : K.Control x m := by
    intro l l' hr
    ext j
    simp [m,hc hr]
  have rate : ∀ l (j : B.I) (i : (Tray.one : Tray c.s p L).I),
      Rate c.frame (m l j i) (B.score j - 0 - 0) := by
    intro l j i
    rw [sub_zero,sub_zero]
    cases j
    · exact Rate.one
    · exact h l
  refine ⟨hK,hb.stamp _,fun {T} ht => ?_⟩
  have eq : ∀ l (j : B.I), ∀ᶠ n in c.s.U,
      B.val j l n = ∑ᶠ i, m l j i n • (Tray.one : Tray c.s p L).val i l n := by
    intro l j
    refine .of_forall fun n => ?_
    cases j <;> simp [m,B,finsum_eq_sum_of_fintype,Algebra.smul_def]
  simpa only [Tray.one_stamp,total_one_pair hK ht,EReal.coe_zero,Probe.shift_zero] using
    controlled_tray (P := P) (x := x) (d := 0) hK Tray.legal_one hb ht m hm rate eq

theorem Available.scalar (hK : K.Good)
    {z : L → c.s.ι → QpBar p} (hc : K.Control x z)
    (h : ∀ l, Rate c.frame (z l) b) :
    Available c P K ⟨x,b,fun l i => C (z l i)⟩ := by
  refine .of_paid hK fun g H hg hs => ?_
  rw [Offer.token_tray]
  exact scalar_paid hg ((hc.pull g).extend hs) (fun _ => h _)

theorem Available.scalar_const (hK : K.Good)
    {z : c.s.ι → QpBar p} (h : Rate c.frame z b) :
    Available c P K ⟨x,b,fun _ i => C (z i)⟩ :=
  .scalar hK (fun _ _ _ => rfl) (fun _ => h)

theorem Supply.control_C (hK : K.Good)
    {z : L → QpBar p} (hc : K.Control x z) (hz : ∀ l, Grade (z l) b) :
    Supply c P K x (fun l => C (z l)) b := by
  refine .of_step fun q => ?_
  let w (l : L) (i : c.s.ι) := z l ^ c.frame.len q i
  have hw : K.Control x w := fun _ _ hr => by funext; unfold w; rw [hc hr]
  have eq : power c.frame q (fun l => C (z l)) = (fun l i => C (w l i)) := by
    funext l i
    simp [power_apply,w]
  have hp : K.Open (fun l => C (z l)) := ⟨0,Kit.here_C _⟩
  have legal := hp.power c.frame q
  rw [eq] at legal
  rw [Offer.step,eq]
  refine .scalar hK hw fun l => ⟨Osc.legal_C_iff.mp (legal l), ?_⟩
  intro d hd
  filter_upwards [c.frame.cast_len q] with i hi
  refine ((hz l).pow _).mono ?_
  rw [hi, mul_right_comm (q : ℝ)]
  gcongr

theorem Supply.const (hK : K.Good) {z : QpBar p} (hz : Grade z b) :
    Supply c P K x (fun _ => C z) b :=
  .control_C hK (fun _ _ _ => rfl) (fun _ => hz)

theorem Supply.neg {Z} (h : Supply c P K x Z b) : Supply c P K x (-Z) b := by
  have hh := (Supply.const h.good grade_one.neg).mul h
  have e : (fun _ => C (-1)) * Z = -Z := by funext; simp
  rwa [e,zero_add] at hh

variable {u : Set L}

omit [Finite L] [Helpers] [Process] in
private theorem bit_open : K.Open (bit u) :=
  ⟨0,Kit.here_bit _⟩

omit [Finite L] [Helpers] [Process] in
theorem power_bit (f : Frame s) {q} (hq : 0 < q) (l : L) :
    power f q (bit (p := p) u) l =ᶠ[s.U] (fun _ => bit u l) := by
  filter_upwards [f.len_pos hq] with i hi
  by_cases h : l ∈ u <;> simp [power_apply,bit,h,hi.ne']

theorem available_step_bit {q} (hq : 0 < q) :
    Available c P K (.step c.frame x (bit u) 0 q) ↔ Available c P K (.record x u) :=
  ⟨fun h => h.weaker (Kit.legal_singleton.mp (Kit.legal_record (x := x))) (by simp)
    (power_bit _ hq),
   fun h => h.weaker (bit_open.power _ _) (by simp) (fun l => (power_bit _ hq l).symm)⟩

theorem supply_bit :
    Supply c P K x (bit u) 0 ↔ Available c P K (.record x u) :=
  ⟨fun h => (available_step_bit one_pos).mp (h.step _),
   fun h => .of_pos fun _ hq => (available_step_bit hq).mpr h⟩

theorem charge_full_bit :
    Charge c P K (full c.frame x (bit u) 0) d ↔ Charge c P K {.record x u} d := by
  constructor
  · intro h
    refine h.follow ?_
    rintro _ rfl
    exact supply_bit.mp (.of_full h.target (Kit.full_add ..))
  · intro h
    refine h.follow ?_
    rintro _ ⟨q,rfl⟩
    exact (supply_bit.mpr (.of_mem h.target (.inr rfl))).step q

/-- Buy a record by paying for just one copy. -/
theorem Charge.record_token (hK : K.Good)
    (h : ∀ {M : Type} [Finite M] (g : M → L)
      {H} (_ : Kit.Good H) (_ : (K.pull g).Sub H)
      {T : Stamp c.s p N M}, T.Legal H.osc →
        total c (P.pull g) H ((Offer.record x (g ⁻¹' u)).token.pair T) ≤
          (total c (P.pull g) H T).shift d) :
    Charge c P K {.record x u} d where
  good := hK
  legal := Kit.legal_record
  bound g _ hg hs _ ht := by
    rw [Set.image_singleton,Offer.pull_record,total_add_record hg ht, ← total_token_record hg ht]
    exact h g hg hs ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

open scoped NNRat
variable [Process] [Helpers] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}
variable {A : Tray c.s p L} {x : Book N} {d : ℝ}

/-- An entire menu costs `d`, if its items are available at scores lowered by `d`. -/
theorem total_tray_loss (hK : K.Good) (ht : T.Legal K.osc)
    (h : ∀ i, Available c P K ⟨x,A.score i - d,A.val i⟩) :
    total c P K ((A.stamp x).pair T) ≤ (total c P K T).shift d := by
  have ha : ReadyTray c P K x (A.shift (-d)) := by
    refine ⟨hK,fun i => ?_⟩
    simpa only [Tray.item,Tray.shift,sub_eq_add_neg] using h i
  have legal : A.Legal K.osc := ha.legal
  refine (total_makes_cost hK ha.legal legal ht ?_).trans
    (Probe.shift_mono (ha.paid.le ht) le_rfl)
  intro i
  rw [sub_eq_add_neg]
  exact Tray.makes_item (A := A.shift (-d)) i

/-- Add an offer if powers available at a uniform loss independent of exponent. -/
theorem Charge.of_powers (hK : K.Good)
    (h : ∀ n : ℕ, Available c P K ⟨a.site, n * a.score - d, a.val ^ n⟩) :
    Charge c P K {a} d := by
  have hp : Proper K.osc a.val := by simpa using (h 1).proper
  refine ⟨hK,Kit.legal_singleton.mpr hp, ?_⟩
  intro M _ g H hg hs T ht
  rw [Set.image_singleton,total_add_singleton hg (hp.context hK g hg hs) ht]
  refine iSup_le fun n => ?_
  rw [Offer.powers_tray]
  refine total_tray_loss hg ht fun i => ?_
  exact (h i.val).context g hg hs

/-- Recover a step from itself at a lower score, and a possibly large multiple
at the target score. -/
theorem Charge.recover_pow {v : Waves c.s p L} {b : ℝ} {m : ℕ}
    (hm : 0 < m) (hle : d ≤ b)
    (hl : Available c P K ⟨x,d,v⟩) (hh : Available c P K ⟨x,m*b,v^m⟩) :
    Charge c P K {⟨x,b,v⟩} (m * (b-d)) := by
  refine .of_powers hl.good fun n => ?_
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r, r < m ∧ n = r + m*q :=
    ⟨_,_,Nat.mod_lt n hm,(Nat.mod_add_div _ _).symm⟩
  dsimp only
  rw [pow_add,pow_mul]
  refine ((hl.pow r).mul (hh.pow q)).lower ?_
  push_cast
  nlinarith [mul_nonneg (show (0:ℝ) ≤ m - r from sub_nonneg.mpr (by exact_mod_cast hr.le))
    (sub_nonneg.mpr hle)]

variable {b : ℝ} {Z : Signal p L} {q r : ℚ≥0}

theorem Charge.recover_step (hq : 0 < q) (hdiv : ∃ m : ℕ, q = r * m)
    (hle : d ≤ b)
    (hl : Available c P K (.step c.frame x Z d r))
    (hh : Available c P K (.step c.frame x Z b q)) :
    Charge c P K {.step c.frame x Z b r} (q * (b-d)) := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm : 0 < m := by by_contra! he; simp [Nat.le_zero.mp he] at hq
  have hh' : Available c P K ⟨x,m*((r:ℝ)*b),power c.frame r Z ^ m⟩ := by
    refine hh.weaker (hl.pow m).proper ?_ (fun _ =>
      (power_len_mul_natCast ..).mono fun _ hi => hi _)
    push_cast
    exact le_of_eq (by ring)
  rw [show ((r * m : ℚ≥0) : ℝ) * (b-d) = m*(r*b-r*d) by push_cast; ring]
  exact .recover_pow hm (by gcongr) hl hh'

/-- Recover the full request if it was supplied at a lower intercept. -/
theorem Charge.recover (hz : K.Open Z) (hq : 0 < q) (hle : d ≤ b)
    (hl : Supply c P K x Z d) (hh : Available c P K (.step c.frame x Z b q)) :
    Charge c P K (full c.frame x Z b) (q * (b-d)) :=
  .of_fine hz ((fine_dvd q).frequently.mono fun _ hdiv =>
    .recover_step hq hdiv hle (hl.step _) hh)

/-- A bit request at a negative score pays for the record up to a scalar loss. -/
theorem Charge.recover_bit {u : Set L} (hq : 0 < q) (hd : d ≤ 0)
    (hl : Available c P K (.step c.frame x (bit u) d q)) :
    Charge c P K {.record x u} (-(q*d)) := by
  refine .record_token hl.good fun g H hg hs T ht => ?_
  rw [Offer.token_tray]
  refine total_tray_loss hg ht ?_
  rintro (_|_)
  · exact (Available.one hg).lower (sub_le_self _ (neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd)))
  · refine (hl.context g hg hs).weaker
      (Kit.legal_singleton.mp (Kit.legal_record (x := x))) ?_ (fun l =>
        power_bit c.frame hq (g l))
    simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
