module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Milestones

/-!
# Basic properties of trials

Trials preserve total degrees; degree on old regular cuts can only
increase, while preserving variation differences. Slope widths are
bounded uniformly over trials on each symbol, via the glide to a
neutral.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P}
variable {A B C : S.Obj}

lemma Neutral.band (h : P.Neutral A) : P.Band A 0 where
  upper hx := by rw [zero_mul]; exact h.nonpos hx
  lower hx := by rw [zero_mul, h.total, add_zero]; exact h.nonpos hx

lemma Band.weaken {c d : ℝ} (h : P.Band A c) (le : c ≤ d) : P.Band A d where
  upper hx := (h.upper hx).trans (mul_le_mul_of_nonneg_right le (len_nonneg _))
  lower hx := (h.lower hx).trans (by gcongr; exact sub_nonneg.mpr (P.len_le_rk _))

lemma dist_bot (P : Carpet S) (x : P.Cut A) : dist x ⊥ = len x := by
  rw [dist_eq_d1, d1, gap_of_ge bot_le, gap_of_le bot_le, len_bot_eq, sub_zero, add_zero]

lemma dist_top (P : Carpet S) (x : P.Cut A) : dist x ⊤ = P.rk A - len x := by
  rw [dist_eq_d1, d1, gap_of_le le_top, gap_of_ge le_top, zero_add]

lemma Band.glide {c k : ℝ} {f : S.Hom A B} (h : P.Band B c) (g : P.Glide f k) :
    P.Band A (k + c) where
  upper hx := by
    have hl := (abs_le.mp (g.move.lip hx (P.reg_bot A))).1
    rw [P.map_bot, deg_bot, deg_bot, dist_bot] at hl
    have hu := h.upper ((g.move.reg _).mpr hx)
    rw [P.len_map_iso g.iso] at hu
    linarith only [hu, hl]
  lower hx := by
    have hl := (abs_le.mp (g.move.lip hx (P.reg_top A))).1
    rw [P.map_top g.iso, dist_top] at hl
    have hu := h.lower ((g.move.reg _).mpr hx)
    rw [P.len_map_iso g.iso, ← P.rk_iso g.iso] at hu
    linarith only [hu, hl]

/-- Original self-trial. -/
def Setup.refl (σ : Setup P) : Trial σ where
  Q := P
  e := .refl P
  tol := 0
  tol_nonneg := le_rfl
  tol_le := zero_le_one
  sym := σ.input.toSym
  total _ := rfl
  glide g := g
  band hn := (σ.input.neutral hn).band
  orth := σ.input.toPure.orth
  reg_strip hx hx' _ hy := σ.input.toGrid.reg_strip hx hx' hy
  bound_strip hx hx' h hy := (σ.input.toGrid.deg_strip hx hx' h hy).ge
  twist_strip g _ _ _ _ hx hx' h hy := by
    simp only [Emb.refl]
    rw [σ.input.toGrid.deg_strip hx hx' h hy,
      σ.input.toGrid.deg_strip hx hx' h ((g.move.reg _).mpr hy),
      P.len_map_iso g.iso, P.rk_iso g.iso]
    ring

lemma Setup.uniform (σ : Setup P) (A) :
    ∃ c, 0 ≤ c ∧ ∀ T : Trial σ, T.Q.Band A c := by
  obtain ⟨B, hn, f, k, g⟩ := σ.input.vary A
  exact ⟨k + 1, add_nonneg g.nonneg zero_le_one, fun T =>
    ((T.band hn).weaken T.tol_le).glide (T.glide g)⟩

namespace Trial

variable (T : Trial σ)

lemma rk (A) : T.Q.rk A = P.rk A := T.e.rk A

lemma total_one : T.Q.total 1 = 0 := by
  rw [T.total]
  exact σ.input.toGrid.total_one

lemma total_mul (A B) :
    T.Q.total (A * B) = T.Q.total A * T.Q.rk B + T.Q.rk A * T.Q.total B := by
  simp only [T.total, T.rk, σ.input.toGrid.total_mul]

lemma reg_right {x : T.Q.Cut A} (hx : T.Q.Reg x) (B) :
    T.Q.Reg (T.Q.right x B) := by
  simpa using T.reg_strip hx hx le_rfl (P.reg_bot B)

lemma bound_right {x : T.Q.Cut A} (hx : T.Q.Reg x) (B) :
    T.Q.deg x * T.Q.rk B + len x * T.Q.total B ≤ T.Q.deg (T.Q.right x B) := by
  rw [T.rk, T.total]
  simpa using T.bound_strip hx hx le_rfl (P.reg_bot B)

lemma twist_right {f : S.Hom B C} {k} (g : P.Glide f k)
    {x : T.Q.Cut A} (hx : T.Q.Reg x) :
    T.Q.deg (T.Q.right x C) - T.Q.deg (T.Q.right x B) =
      len x * (T.Q.total C - T.Q.total B) := by
  rw [T.total, T.total]
  simpa using T.twist_strip g hx hx le_rfl (P.reg_bot B)

lemma reg_left {y : T.Q.Cut B} (hy : T.Q.Reg y) (A) :
    T.Q.Reg (T.Q.left A y) :=
  ((T.sym.glide_braid ..).move.reg _).mpr (T.reg_right hy A)

lemma left_deg {y : T.Q.Cut B} (hy : T.Q.Reg y) (A) :
    T.Q.deg (T.Q.left A y) = T.Q.deg (T.Q.right y A) :=
  (T.sym.glide_braid ..).move.deg (T.reg_right hy A)

lemma bound_left {y : T.Q.Cut B} (hy : T.Q.Reg y) (A) :
    T.Q.total A * len y + T.Q.rk A * T.Q.deg y ≤ T.Q.deg (T.Q.left A y) := by
  rw [T.left_deg hy, mul_comm, mul_comm _ (T.Q.deg y), add_comm]
  exact T.bound_right hy A

lemma reg_cut {x : P.Cut A} (hx : P.Reg x) : T.Q.Reg (T.e.cut x) := by
  have h := T.reg_strip (T.Q.reg_bot 1) (T.Q.reg_top 1) bot_le hx
  rw [bot_strip, top_box] at h
  rwa [← T.Q.one_left (T.e.cut x), T.Q.reg_map_transport]

lemma better : T.e.Better where
  total := T.total
  reg := T.reg_cut
  deg {A x} hx := by
    rw [← T.Q.one_left (T.e.cut x), T.Q.deg_map_transport]
    have h := T.bound_strip (T.Q.reg_bot 1) (T.Q.reg_top 1) bot_le hx
    rw [show T.Q.deg (⊤ : T.Q.Cut 1) = 0 from T.total_one, T.Q.rk_one, bot_strip, top_box] at h
    simpa only [deg_bot, len_bot_eq, zero_mul, sub_self, sub_zero, add_zero, one_mul, zero_add]
      using h
  glide := T.glide
  diff g x hx := by
    rw [← T.Q.one_left (T.e.cut x), T.Q.deg_map_transport,
      ← T.Q.one_left (T.e.cut (P.map _ x)), T.Q.deg_map_transport]
    have h := T.twist_strip g (T.Q.reg_bot 1) (T.Q.reg_top 1) bot_le hx
    rw [T.Q.rk_one] at h
    simpa only [bot_strip, top_box, len_bot_eq, zero_mul, sub_zero, one_mul, zero_add] using h

lemma reg_graph (f : S.Hom A B) : T.Q.Reg (T.Q.graph f) := by
  rw [← T.e.graph]
  exact T.reg_cut (σ.input.reg_graph f)

lemma reg_map (f : S.Hom A B) {x} (hx : T.Q.Reg x) : T.Q.Reg (T.Q.map f x) :=
  T.Q.reg_map f (T.sym.split A B) (T.reg_graph f) hx

lemma reg_comap (f : S.Hom A B) {y} (hy : T.Q.Reg y) : T.Q.Reg (T.Q.comap f y) :=
  T.Q.reg_comap f (T.sym.split A B) (T.reg_graph f) hy

lemma zero_total (hn : σ.N A) : T.Q.total A = 0 :=
  (T.total A).trans (σ.input.neutral hn).total

lemma neutral (hz : T.tol = 0) (hn : σ.N A) : T.Q.Neutral A where
  total := T.zero_total hn
  nonpos hx := by simpa [hz] using (T.band hn).upper hx

lemma input (hz : T.tol = 0) (hp : T.Q.Pure) (hg : T.Q.Grid)
    (hd : ∀ A, Dense {x : T.Q.Cut A | T.Q.Reg x}) :
    T.Q.Input σ.N where
  toSym := T.sym
  toPure := hp
  toGrid := hg
  reg_graph := T.reg_graph
  dense := hd
  one := σ.input.one
  mul := σ.input.mul
  neutral := T.neutral hz
  vary A := by
    obtain ⟨B, hn, f, k, g⟩ := σ.input.vary A
    exact ⟨B, hn, f, k, T.glide g⟩

end Trial

namespace Ballot
variable (W : Ballot σ)

lemma reg_read {A} (u : Ref P A) : W.Q.Reg (W.read u) := by
  cases u with
  | old x hx => exact W.reg_cut hx
  | gen r => exact W.reg_vote r
  | cyl r B => exact W.reg_right (W.reg_vote r) B
  | pre f r => exact W.reg_comap f (W.reg_vote r)

lemma patch (i : Ticket P) {x : W.Q.Cut i.A} (hx : W.Q.Reg x) :
    ∃ V : Ballot σ, V.tol = W.tol ∧ V.score i = W.objective i.req x ∧
      ∀ j, j < i → V.score j = W.score j := by
  let v (j : Ticket P) : {y : W.Q.Cut j.A // W.Q.Reg y} :=
    ⟨W.vote j.req, W.reg_vote _⟩
  let v' := Function.update v i ⟨x, hx⟩
  let V : Ballot σ := ⟨W.toTrial, fun {_} r => (v' r.ticket).val, fun r => (v' r.ticket).property⟩
  have here : V.vote i.req = x := congrArg Subtype.val (Function.update_self i _ v)
  have there {A} (r : Request P A) (h : r.ticket < i) : V.vote r = W.vote r :=
    congrArg Subtype.val (Function.update_of_ne h.ne _ v)
  have lt {A} (r : Request P A) {j : Ticket P} (hle : j ≤ i) (h : r.depth < j.depth) :
      r.ticket < i :=
    lt_of_lt_of_le (Ticket.lt_of_depth_lt (i := r.ticket) h) hle
  have read (j : Ticket P) (hle : j ≤ i) {A} (u : Ref P A) (h : u.depth < j.depth) :
      V.read u = W.read u := by
    cases u with
    | old => rfl
    | gen r =>
      rw [Ref.depth] at h
      exact there r (lt r hle h)
    | cyl r B =>
      rw [Ref.depth] at h
      exact congrArg (W.Q.right · B) (there r (lt r hle h))
    | pre f r =>
      rw [Ref.depth] at h
      exact congrArg (W.Q.comap f) (there r (lt r hle h))
  have score (j : Ticket P) (hle : j ≤ i) :
      V.score j = W.objective j.req (V.vote j.req) := by
    have hu := read j hle _ j.req.u_lt
    have hv := read j hle _ j.req.v_lt
    simp only [Ballot.score, objective, tint, Tint.map, hu, hv]
    rfl
  refine ⟨V, rfl, (score i le_rfl).trans (congrArg _ here), fun j h =>
    (score j h.le).trans (congrArg _ (there j.req h))⟩

lemma objective_bot (r : Request P A) : W.objective r ⊥ = 0 := by
  simp [objective, Tint.val, len_bot_eq]

namespace Sharp
variable {W} (hw : W.Sharp)
include hw

lemma objective_le (r : Request P A) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ B : Ballot σ, B.tol ≤ δ →
      (∀ j, j < r.ticket → W.score j ≤ B.score j) →
      ∀ x, B.Q.Reg x → B.objective r x ≤ W.score r.ticket + ε := by
  obtain ⟨δ, hδ, H⟩ := hw.sharp r.ticket ε hε
  refine ⟨δ, hδ, fun B ht he x hx => ?_⟩
  obtain ⟨V, ht', hs, he'⟩ := B.patch r.ticket hx
  exact hs.ge.trans (H V (ht'.le.trans ht) fun j hj => (he j hj).trans (he' j hj).ge)

lemma optimal (r : Request P A) {x} (hx : W.Q.Reg x) :
    W.objective r x ≤ W.objective r (W.vote r) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := hw.objective_le r ε hε
  exact H W (hw.zero.le.trans hδ.le) (fun _ _ => le_rfl) x hx

end Sharp

lemma Winner.dense_reg {W : Ballot σ} (h : W.Winner) (A) :
    Dense {x : W.Q.Cut A | W.Q.Reg x} :=
  (h.dense A).mono (by rintro _ ⟨r, rfl⟩; exact W.reg_vote r)

/-- The non-degree part of a score is uniformly bounded above. -/
lemma bonus_bound (σ : Setup P) (r : Request P A) :
    ∃ K, ∀ W : Ballot σ, ∀ x, W.objective r x ≤ W.Q.deg x + K := by
  refine ⟨r.refs.w * (P.rk A + P.rk A) + |r.strike| * P.rk A +
    r.beta * P.rk A ^ 2, fun W x => ?_⟩
  rw [objective, sub_eq_add_neg, ← neg_mul, ← W.rk, ← add_assoc, ← add_assoc]
  have ht : (W.tint r).val x ≤ r.refs.w * (W.Q.rk A + W.Q.rk A) :=
    mul_le_mul_of_nonneg_left (add_le_add (W.Q.len_le_rk _) (W.Q.len_le_rk _)) r.refs.nonneg
  have hs := mul_le_mul (neg_le_abs r.strike) (W.Q.len_le_rk x) (len_nonneg _) (abs_nonneg _)
  exact add_le_add (add_le_add (add_le_add le_rfl ht) hs)
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (len_nonneg _) (W.Q.len_le_rk _) _) r.pos.le)

lemma score_bound (σ : Setup P) (i : Ticket P) :
    ∃ C, ∀ W : Ballot σ, W.score i ≤ C := by
  obtain ⟨c, hc, h⟩ := σ.uniform i.A
  obtain ⟨K, hK⟩ := bonus_bound σ i.req
  refine ⟨c * P.rk i.A + K, fun W => (hK W (W.vote i.req)).trans ?_⟩
  rw [← W.rk]
  exact add_le_add (((h W.toTrial).upper (W.reg_vote i.req)).trans
    (mul_le_mul_of_nonneg_left (W.Q.len_le_rk _) hc)) le_rfl

def trivial (σ : Setup P) : Ballot σ :=
  ⟨σ.refl, fun _ => ⊥, fun _ => P.reg_bot _⟩

end Ballot

namespace Win

/-- Assembly of conditioning theorem from milestones. -/
theorem theory [Existence] [Conditioning] [Peeling] : Theory := by
  constructor
  intro S' P' N h
  obtain ⟨W, hw⟩ := Existence.winner (Setup.mk N h)
  have prod := Conditioning.product W hw
  obtain ⟨grid, upper⟩ := Peeling.peel _ prod
  exact ⟨W.Q, W.input hw.zero prod.toPure grid hw.dense_reg, upper, W.e, W.better⟩

end Win

end OAI.NumberTheory.BSD.RADCOM.Carpet
