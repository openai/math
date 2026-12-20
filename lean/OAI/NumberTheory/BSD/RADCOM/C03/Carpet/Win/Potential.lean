module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Marker

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} (Q : Carpet S) {A B C : S.Obj}

def error (x : Q.Cut A) (y : Q.Cut B) := len (Q.box x y) - len x * len y

lemma error_eq_zero (x : Q.Cut A) (y : Q.Cut B) :
    Q.error x y = 0 ↔ Q.Orth x y := sub_eq_zero

lemma error_comm (x : Q.Cut A) (y : Q.Cut B) : Q.error x y = Q.error y x := by
  rw [error, error, Q.len_box_comm, mul_comm]

@[simp] lemma error_bot (A) (y : Q.Cut B) : Q.error (⊥ : Q.Cut A) y = 0 := by
  simp [error, len_bot_eq]

@[simp] lemma error_top (A) (y : Q.Cut B) : Q.error (⊤ : Q.Cut A) y = 0 := by
  rw [error, Q.top_box, Q.len_left, sub_self]

lemma error_iso {f : S.Hom A B} (hf : S.IsIso f) (x) (y : Q.Cut C) :
    Q.error (Q.map f x) y = Q.error x y := by
  rw [Q.error_comm, Q.error_comm x, error, ← Q.map_whisker_box hf,
    Q.len_map_iso (hf.whisker C), Q.len_map_iso hf]
  rfl

private lemma algebra {l x X t β p q bp bq hp hq d D y Jp Jq : ℝ}
    (hl : 0 < l) (hβ : 0 < β) (len : q - p = l)
    (box : X * l = bq - bp) (price : y * l = hq - hp)
    (grade : Jq - Jp ≤ (D + y * X) * l) (u : ℝ) :
    let cp := bp - p * x
    let cq := bq - q * x
    let Fp := Jp - x * hp - p * d + (2 * β * x - t) * cp
    let Fq := Jq - x * hq - q * d + (2 * β * x - t) * cq
    let s := d - t * x + β * x^2
    let s' := D - t * X + β * X^2
    Fq - Fp + (u - y) * (cq - cp) ≤ l * (u^2 / (4 * β) + (s' - s)) := by
  have square : 0 ≤ u^2/(4*β) - u * (X - x) + β * (X - x)^2 := by
    field_simp
    linarith only [sq_nonneg (u - 2*β*(X-x))]
  -- eliminate q,bq,hq
  rw [sub_eq_iff_eq_add.mp len, sub_eq_iff_eq_add.mp box.symm,
    sub_eq_iff_eq_add.mp price.symm]
  dsimp only
  linear_combination grade + l * square

namespace Ballot

variable {P : Carpet S} {σ : Setup P} (W : Ballot σ) {H : S.Obj}

def err (i : Ticket P) (x : W.Q.Cut H) := W.Q.error x (W.vote i.req)

@[simp] lemma err_bot (i : Ticket P) : W.err i (⊥ : W.Q.Cut H) = 0 :=
  W.Q.error_bot ..

@[simp] lemma err_top (i : Ticket P) : W.err i (⊤ : W.Q.Cut H) = 0 :=
  W.Q.error_top ..

def F (i : Ticket P) (s : Tint (W.Q.Cut H)) (x) :=
  let y := W.vote i.req
  let t := W.tint i.req
  (W.Q.joint s t).deg (W.Q.box x y) -
    len y * (W.Q.dyed s).deg x -
    len x * (W.Q.dyed t).deg y +
    (2 * i.req.beta * len y - i.req.strike) * W.err i x

lemma F_bot (i : Ticket P) (s : Tint (W.Q.Cut H)) : W.F i s ⊥ = 0 := by
  unfold F
  dsimp only
  rw [err_bot, W.Q.bot_box, (W.Q.full_joint _ _).deg_bot, (W.Q.full_dyed _).deg_bot, len_bot_eq]
  ring

namespace Winner

variable {W} (hw : W.Winner)

include hw in
lemma F_top (i : Ticket P) (s : Tint (W.Q.Cut H)) :
    W.F i s ⊤ = s.w * (W.err i s.u + W.err i s.v) := by
  unfold F
  dsimp only
  rw [err_top, W.Q.top_box, W.Q.joint_deg, W.Q.dyed_deg, W.Q.dyed_deg,
    hw.cylinders.left (W.reg_vote _), W.Q.col_left, W.Q.row_left, s.val_top]
  unfold err error
  ring

lemma local_bound (i : Ticket P) {s : Tint (W.Q.Cut H)} (m : W.Step s) (u : ℝ) :
    W.F i s m.q.x - W.F i s m.p.x +
        (u - (m.lens hw).price) * (W.err i m.q.x - W.err i m.p.x) ≤
      m.width * (u^2 / (4 * i.req.beta) + ((m.ballot hw).score i - W.score i)) := by
  let y := W.vote i.req
  let t := W.tint i.req
  let L := m.lens hw
  let t' := (m.ballot hw).tint i.req
  have grade :
      (W.Q.joint s t).deg (W.Q.box m.q.x y) - (W.Q.joint s t).deg (W.Q.box m.p.x y) ≤
        ((L.Q.dyed t').deg (L.dot y) + L.price * len (L.dot y)) * L.width :=
    L.grade_ineq (W.reg_left (W.reg_vote i.req) H)
      (t := t) (t' := t') rfl (L.read (m.allowed hw) _) (L.read (m.allowed hw) _)
  exact algebra (t := i.req.strike) (x := len y) (d := (W.Q.dyed t).deg y) L.pos i.req.pos
    (show len m.q.x - len m.p.x = L.width from rfl)
    (L.len_dot y) L.price_mul grade u

/-- Compatibility with scores on earlier tickets. This is the
input from earlier steps of the induction when conditioning. -/
def Earlier (i : Ticket P) (s : Tint (W.Q.Cut H)) : Prop :=
  ∀ (m : W.Step s) j, j < i → W.score j ≤ (m.ballot hw).score j

variable {hw}

lemma local_small {i} {s : Tint (W.Q.Cut H)} (h : Earlier hw i s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ m : W.Step s, m.mesh ≤ δ → ∀ u,
      W.F i s m.q.x - W.F i s m.p.x +
          (u - (m.lens hw).price) * (W.err i m.q.x - W.err i m.p.x) ≤
        m.width * (u^2 / (4 * i.req.beta) + ε) := by
  obtain ⟨δ, hδ, h'⟩ := hw.sharp i _ hε
  refine ⟨δ, hδ, fun m hm u => (hw.local_bound i m u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (sub_le_iff_le_add'.mpr (h' _ hm (h m)))) m.pos.le

lemma neutral_local {i} {s : Tint (W.Q.Cut H)} (h : Earlier hw i s)
    {p q : W.Mark s} (pq : p ≤ q) (lo : 0 ≤ q.t) (hi' : p.t ≤ 2 * s.w) :
    W.F i s q.x - W.F i s p.x ≤
      (len q.x - len p.x) * ((2 * s.w)^2 / (4 * i.req.beta)) := by
  refine Mark.global (fun p => W.F i s p.x) _ pq
    (fun _ _ _ e => (congrArg (W.F i s) e).ge) fun ε hε => ?_
  obtain ⟨δ, hδ, hi⟩ := local_small h hε
  refine ⟨δ, hδ, fun m hp hq hm => ?_⟩
  have he := hi m hm (m.lens hw).price
  rw [sub_self, zero_mul, add_zero] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) m.pos.le)
  have lo : 0 ≤ (m.lens hw).price := lo.trans (hq.2.trans (m.lower hw))
  have hi : (m.lens hw).price ≤ 2 * s.w := (m.upper hw).trans (hp.2.trans hi')
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ lo hi _)
    (mul_nonneg (by norm_num) i.req.pos.le)

lemma neutral_bound {i} {s : Tint (W.Q.Cut H)} (h : Earlier hw i s)
    (hn : σ.N H) :
    s.w * (W.err i s.u + W.err i s.v) ≤
      W.Q.rk H * ((2 * s.w)^2 / (4 * i.req.beta)) := by
  have b := (W.neutral hw.zero hn).band
  let p : W.Mark s := ⟨2*s.w, ⊥, Mark.opt_bot b (by rw [zero_add])⟩
  let q : W.Mark s := ⟨0, ⊤, Mark.opt_top b (by rw [neg_zero])⟩
  have pq : p ≤ q := ⟨bot_le, mul_nonneg (by norm_num) s.nonneg⟩
  have he := neutral_local h pq le_rfl le_rfl
  simp only [p, q, F_bot, hw.F_top, len_bot_eq, sub_zero] at he
  exact he

variable {i : Ticket P} {s : Tint (W.Q.Cut H)}

lemma flux (h : Earlier hw i s) (nonpos : ∀ p : W.Mark s, W.err i p.x ≤ 0)
    {p q : W.Mark s} (pq : p ≤ q) (u : ℝ) :
    (W.F i s q.x + (u - q.t) * W.err i q.x) -
        (W.F i s p.x + (u - p.t) * W.err i p.x) ≤
      (len q.x - len p.x) * (u^2 / (4 * i.req.beta)) := by
  refine Mark.global (fun p => W.F i s p.x + (u - p.t) * W.err i p.x) _ pq ?_ ?_
  · intro a b hab e
    rw [e]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right (sub_le_sub le_rfl hab.2) (nonpos b))
  intro ε hε
  obtain ⟨δ, hδ, bound⟩ := local_small h hε
  refine ⟨δ, hδ, fun m _ _ hm => ?_⟩
  refine le_trans ?_ (bound m hm u)
  have qp := mul_le_mul_of_nonpos_right (sub_le_sub (le_refl u) (m.lower hw)) (nonpos m.q)
  have pp := mul_le_mul_of_nonpos_right (sub_le_sub (le_refl u) (m.upper hw)) (nonpos m.p)
  linarith only [qp, pp]

lemma tangent_zero {a c : ℝ} (h : ∀ u : ℝ, 0 < u → u * a ≤ c * u^2) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨u, hu, hlt⟩ := exists_pos_mul_lt ha c
  linarith only [mul_lt_mul_of_pos_left hlt hu, h u hu]

lemma vanish (h : Earlier hw i s) (nonpos : ∀ p : W.Mark s, W.err i p.x ≤ 0)
    (top : W.F i s ⊤ = 0) (p : W.Mark s) :
    W.err i p.x = 0 ∧ W.F i s p.x = 0 := by
  obtain ⟨l, r, hl, hr, h₁, h₂⟩ := p.bracket
  have upper (u) : W.F i s p.x + (u - p.t) * W.err i p.x ≤
      len p.x * (u^2 / (4 * i.req.beta)) := by
    have h' := flux h nonpos h₁ u
    rwa [hl, F_bot, err_bot, len_bot_eq, mul_zero, add_zero, sub_zero, sub_zero] at h'
  have h0 : W.F i s p.x + (0 - p.t) * W.err i p.x = 0 := by
    refine le_antisymm (by simpa using upper 0) ?_
    have h' := flux h nonpos h₂ 0
    simpa [hr, top] using h'
  have he : W.err i p.x = 0 := by
    refine le_antisymm (nonpos p) (neg_nonpos.mp ?_)
    refine tangent_zero (c := len p.x / (4 * i.req.beta)) fun u _ => ?_
    linear_combination upper (-u) - h0
  exact ⟨he, by rwa [he, mul_zero, add_zero] at h0⟩

lemma step_good (h : Earlier hw i s) (nonpos : ∀ p : W.Mark s, W.err i p.x ≤ 0)
    (top : W.F i s ⊤ = 0) (m : W.Step s) :
    W.score i ≤ (m.ballot hw).score i := by
  have e := hw.local_bound i m 0
  obtain ⟨hp, hp'⟩ := vanish h nonpos top m.p
  obtain ⟨hq, hq'⟩ := vanish h nonpos top m.q
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ m.pos
  simpa [hp, hp', hq, hq'] using e

/-- (I) and (II) of the first induction. -/
structure Stable (hw : W.Winner) (i : Ticket P) : Prop where
  sign {N} (x : W.Q.Cut N) : (∀ j < i, W.err j x = 0) → W.err i x ≤ 0
  protect {N} {s : Tint (W.Q.Cut N)} :
    (∀ j ≤ i, W.err j s.u = 0 ∧ W.err j s.v = 0) →
    (∀ p : W.Mark s, W.err i p.x = 0) ∧
    (∀ m : W.Step s, W.score i ≤ (m.ballot hw).score i)

lemma earlier_of_stable (ih : ∀ j < i, Stable hw j)
    (refs : ∀ j < i, W.err j s.u = 0 ∧ W.err j s.v = 0) :
    Earlier hw i s :=
  fun m j hj => ((ih j hj).protect (fun k hk => refs k (hk.trans_lt hj))).2 m

lemma stable_sign_neutral (ih : ∀ j < i, Stable hw j) (hn : σ.N H)
    (x : W.Q.Cut H) (hx : ∀ j < i, W.err j x = 0) : W.err i x ≤ 0 := by
  refine tangent_zero (c := 2 * W.Q.rk H / (4 * i.req.beta)) fun u hu => ?_
  let s : Tint (W.Q.Cut H) := ⟨x, x, u, hu.le⟩
  have h : Earlier hw i s :=
    earlier_of_stable ih (fun j hj => ⟨hx j hj, hx j hj⟩)
  have b := neutral_bound h hn
  dsimp only [s] at b
  linear_combination b / 2

lemma stable_sign (ih : ∀ j < i, Stable hw j)
    (x : W.Q.Cut H) (hx : ∀ j < i, W.err j x = 0) : W.err i x ≤ 0 := by
  obtain ⟨B, hn, f, _, g⟩ := σ.input.vary H
  have eq (j) : W.err j (W.Q.map f x) = W.err j x :=
    W.Q.error_iso g.iso ..
  rw [← eq]
  exact stable_sign_neutral ih hn _ (fun j hj => (eq j).trans (hx j hj))

lemma stable (hw : W.Winner) (i : Ticket P) : Stable hw i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine ⟨stable_sign ih, ?_⟩
    intro H s refs
    have h := earlier_of_stable ih (s := s) fun j hj => refs j hj.le
    have nonpos (p : W.Mark s) : W.err i p.x ≤ 0 :=
      stable_sign ih p.x fun j hj =>
        ((ih j hj).protect (fun k hk => refs k (hk.trans hj.le))).1 p
    have top : W.F i s ⊤ = 0 := by
      rw [hw.F_top, (refs i le_rfl).1, (refs i le_rfl).2, add_zero, mul_zero]
    exact ⟨fun p => (vanish h nonpos top p).1, step_good h nonpos top⟩

end Winner
end Ballot
end OAI.NumberTheory.BSD.RADCOM.Carpet
