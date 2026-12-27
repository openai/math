module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Flow

/-!
# Claiming the residuals

We clip at the endpoints of an interval. Bounds from the
completed statistics pay the residual charges, after removing
both specified symbols.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

structure Clip (s : Scale) (Q : ℕ) (J : Bend) where
  l : ℕ
  r : ℕ
  left : s.coin Q * J.l = s.coin l
  right : s.coin Q * J.r = s.coin r

variable {s : Scale} {Q q : ℕ} {J : Bend}

namespace Clip

variable (c : Clip s Q J)

private lemma real {x : ℚ≥0} {k : ℕ} (h : s.coin Q * x = s.coin k) :
    Q * ((x:ℚ) : ℝ) = k := by
  have := congrArg (fun y : ℚ≥0 => (y:ℝ)) h
  simp only [NNRat.cast_mul,s.cast_coin,div_mul_eq_mul_div] at this
  simpa using (div_left_inj' s.D0.ne').mp this

lemma l_eq : (Q:ℝ)*J.a = c.l := real c.left
lemma r_eq : (Q:ℝ)*J.b = c.r := real c.right

lemma le : c.l+c.r ≤ Q := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,← c.l_eq,← c.r_eq,← mul_add]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast J.small.le)

def rest := Q-(c.l+c.r)

lemma rest_eq : (c.rest:ℝ) = Q*J.gap := by
  rw [rest,Nat.cast_sub c.le,Nat.cast_add,← c.l_eq,← c.r_eq,Bend.gap]
  push_cast; ring

end Clip

lemma Scale.fee_global {F : ℝ} (hq : q ≤ s.t*s.D) (hf : F ≤ 2*(s.t:ℝ)^4) :
    q*F ≤ (s.t:ℝ)^6 * s.D := by
  have ht : (2:ℝ) ≤ s.t := le_trans (by norm_num) s.big'
  calc
    _ ≤ q * (2*(s.t:ℝ)^4) := by gcongr
    _ ≤ (s.t*s.D) * (s.t*(s.t:ℝ)^4) := by gcongr; exact_mod_cast hq
    _ = _ := by ring

lemma Scale.final_fee (s : Scale) : (s.t:ℝ)^11 + 1 ≤ (s.t:ℝ)^12 := by
  linarith [mul_le_mul_of_nonneg_right s.big' (show 0 ≤ (s.t:ℝ)^11 by positivity),
    one_le_pow₀ s.t1 (n:=11)]

variable {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] {v : Hall s I P R}
variable (d : Scene s P)

namespace Clip

variable (c : Clip s Q J)

def price (c : Clip s Q J) := Q * J.h₂ + c.rest * max d.A d.B

def Valid (c : Clip s Q J) (b : v.Ledger) :=
  Covers b (c.price d) (c.rest • d.w) ((s.t:ℝ)^11)

lemma clip_zero (b : v.Ledger) : c.Valid d b 0 := by
  have := d.A0; have := J.h₂_nonneg
  exact Covers.zero (by unfold price; positivity) (by positivity)

def product (c : Clip s Q J) (v : Hall s I P R) :=
  v.chip d.u.s ^ c.l * v.chip d.v.s ^ c.r

variable {d} {b : v.Ledger}

lemma pull (h : d.Input b) (hq : Q = q*s.n) (hQ : 0 < Q) (hs : Q ≤ s.t*s.D)
    {i j a k : ℕ} {p : ℝ} (stats : Stats (Node.top s.n) q (i+a) (j+k) p)
    {z : R} (hz : Covers b (p + a*d.A + k*d.B) ((a+k) • d.w) ((s.t:ℝ)^9) z)
    (hl : (Q:ℝ)*J.a ≤ i) (hr : (Q:ℝ)*J.b ≤ j) :
    ∃ x, v.chip d.u.s ^ i * v.chip d.v.s ^ j * z = c.product d v * x ∧ c.Valid d b x := by
  have size := stats.size
  rw [Node.dia_top,← hq] at size
  have tip : p ≤ Q * J.h₂ :=
    stats.on (by positivity) (by exact_mod_cast hq) J
      (hl.trans (Nat.cast_le.mpr (by omega))) (hr.trans (Nat.cast_le.mpr (by omega)))
  rw [c.l_eq,Nat.cast_le] at hl
  rw [c.r_eq,Nat.cast_le] at hr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hr
  have u := h.1.clean (by rw [← d.uw]; exact .ts _ d.u_le) l
    (Scale.fee_global (by omega) d.short)
  have w := h.2.clean (by rw [← d.vw]; exact .ts _ d.v_le) r
    (Scale.fee_global (by omega) d.short)
  have e : l+r+(a+k) = c.rest := by unfold rest; omega
  refine ⟨_,?_,((u.mul w).mul hz).mono ?_ ?_ ?_⟩
  · unfold product; ring
  · calc
      _ ≤ Q*J.h₂ + (((l:ℝ)+a)*d.A + ((r:ℝ)+k)*d.B) := by linarith
      _ ≤ _ := by
        rw [price,← e,add_add_add_comm l,Nat.cast_add,add_mul _ _ (max ..),Nat.cast_add,Nat.cast_add]
        gcongr
        · exact le_max_left ..
        · exact le_max_right ..
  · rw [← add_smul,← add_smul,e]
  · apply le_trans _ (pow_le_pow_right₀ s.t1 (show 10 ≤ 11 by decide))
    linarith [one_le_pow₀ s.t1 (n:=9),pow_le_pow_right₀ s.t1 (show 6 ≤ 9 by decide),
      mul_le_mul_of_nonneg_right s.big' (show 0 ≤ (s.t:ℝ)^9 by positivity)]

lemma fix {g : v.Ledger → Prop} :
    Plan 1 g fun b => Correction b (c.product d v)
      (v.d.T d.u (s.coin Q * J.l) * v.d.T d.v (s.coin Q * J.r)) := by
  rw [c.left,c.right]
  exact ((v.chip_print d.u c.l).add (v.chip_print d.v c.r)).adjust
    ((v.printed _ _).add (v.printed _ _))

variable (d)

lemma at_sharp {ε δ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (herr : (s.coin Q : ℝ)*δ ≤ ε) (ha : d.A ≤ d.u.height+δ) (hb : d.B ≤ d.v.height+δ) :
    v.cost (c.price d) (c.rest • d.w) ≤
      onAxis v.i (J.sharp d.u d.v (s.coin Q)) + Box.ball ε := by
  refine gap_le v.i hε ?_ (fun k => ?_)
  · rw [price,c.rest_eq,mul_assoc,← mul_add,← div_mul_eq_mul_div,← s.cast_coin,Bend.fee]
    push_cast
    apply le_trans _ (add_le_add le_rfl herr)
    rw [← mul_add,add_assoc]
    apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) (by positivity)
    have hm : max d.A d.B ≤ max d.u.height d.v.height + δ := by
      rw [← max_add_add_right]; exact max_le_max ha hb
    apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ (J.gap:ℝ) by exact_mod_cast J.gap_pos.le)).trans
    rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left hδ
      (by exact_mod_cast J.gap_le_one))
  · apply le_trans _ (le_add_of_nonneg_right hε)
    simp [d.uw,TSec.widths,s.cast_coin,c.rest_eq,div_mul_eq_mul_div]

end Clip

section
variable {d} {m : ℕ} {S : Fin m → Bend}
variable (c : ∀ i, Clip s Q (S i))

lemma Flow.collect {x loss} {b : v.Ledger} (hin : d.Input b)
    (hq : Q = q*s.n) (hQ : 0 < Q) (hs : Q ≤ s.t*s.D)
    (hit : ∀ j k : ℕ, j+k ≤ Q → Q ≤ j+k+loss →
      ∃ i, (Q:ℝ)*(S i).a ≤ j ∧ (Q:ℝ)*(S i).b ≤ k)
    (hx : Flow d b (Node.top s.n) q loss ((s.t:ℝ)^9) x) :
    ∃ y : Fin m → R, x = ∑ i, (c i).product d v * y i ∧ ∀ i, (c i).Valid d b (y i) := by
  refine Sums.elim (Q:=fun x => ∃ y : Fin m → R,
    x = ∑ i, (c i).product d v * y i ∧ ∀ i, (c i).Valid d b (y i)) hx
      ⟨fun _ => 0,by simp,fun _ => Clip.clip_zero ..⟩ ?_ ?_
  · rintro _ _ ⟨y,rfl,hy⟩ ⟨z,rfl,hz⟩
    exact ⟨fun i => y i+z i,by simp [mul_add,Finset.sum_add_distrib],
      fun i => Covers.add (hy i) (hz i)⟩
  · rintro _ ⟨l,r,_,_,_,stats,lost,z,rfl,hz⟩
    have size := stats.size
    rw [Node.dia_top,← hq] at size
    obtain ⟨i,a,k⟩ := hit l r (by omega) (by omega)
    obtain ⟨y,e,hy⟩ := (c i).pull hin hq hQ hs stats hz a k
    refine ⟨fun j => if i=j then y else 0,by simp [e],fun j => ?_⟩
    beta_reduce
    split
    · subst j; exact hy
    · exact Clip.clip_zero ..

end

lemma Plan.release {ε δ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ha : d.A ≤ d.u.height+δ) (hb : d.B ≤ d.v.height+δ)
    {m : ℕ} {S : Fin m → Bend} (hm : m ≤ s.t)
    {L} (alarm : Alarm s S L)
    {u} (hu : 0 < u) (hq : Q = u*s.n*s.n) (hs : Q ≤ s.t*s.D)
    (herr : (s.coin Q : ℝ)*δ ≤ ε) (c : ∀ i, Clip s Q (S i)) :
    Plan (s.N*s.t^10) (d.Input (v:=v)) fun b =>
      ∃ w : Fin m → R,
        v.d.T d.x (s.coin Q) =
          ∑ i, v.d.T d.u (s.coin Q * (S i).l) * v.d.T d.v (s.coin Q * (S i).r) * w i ∧
        ∀ i, Claim b ε (w i) (onAxis v.i ((S i).sharp d.u d.v (s.coin Q))) := by
  obtain ⟨vl,W,wd,hit⟩ := alarm
  subst Q
  refine (((route d hu hs vl wd).pair (many (fun i => (c i).fix (d:=d)))).map ?_).mono ?_
  · rintro b hin ⟨flow,corr⟩
    obtain ⟨y,e,hy⟩ := flow.collect c hin rfl (by have := s.npos; positivity) hs
      (fun j k => hit u j k hu)
    choose z hz cz using corr
    refine ⟨fun i => y i * z i,e.trans (Finset.sum_congr rfl fun i _ => by rw [hz]; ring),
      fun i => ⟨_,_,?_,(c i).at_sharp d hε hδ herr ha hb⟩⟩
    exact (Covers.mul (hy i) (cz i)).mono (by simp) (by simp) s.final_fee
  · have : s.t ≤ s.N*s.t^9 :=
      (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ s.Npos)
    linarith [Nat.mul_le_mul_left (s.N*s.t^9) s.big]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
