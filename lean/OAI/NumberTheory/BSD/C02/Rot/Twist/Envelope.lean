module

public import OAI.NumberTheory.BSD.C02.Rot.Twist.Bundle

/-!
## Twist envelope

On sparse runs (error negligible compared to copies) take the asymptotic
upper envelope of values per copy. For convenience and generality define
by admissible slopes: those valid with *some constant* multiplier on the
error term, even when there are zero copies.

Includes `Pool.estimate`: the twist envelope satisfies `Estimate`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Twist
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable {E : Type}

/-- Sites triplicated along a wall. Only minimal structure for now. -/
structure Sheet (E : Type) where
  d : E → E → ℝ
  radius : E → ℝ
  nonneg : ∀ x, 0 ≤ radius x
  page : E → Page
  switch : E → E → Prop
  via (x y) (ne : page x ≠ page y) : ∃ u v, page x = page u ∧ switch u v ∧
    page v = page y ∧ d x u + d v y = d x y

variable {H : Sheet E}

/-- Geometry for one twist setting. Finitely many possible foldings. -/
structure Frame (H : Sheet E) where
  S : Type
  d : S → S → ℝ
  o : S
  self : d o o = 0
  I : Type
  [fintype : Fintype I]
  [active : Nonempty I]
  fold : I → E → S
  radius (i x) : d o (fold i x) ≤ H.radius x
  flat (i : I) {x y} (e : H.page x = H.page y) :
    d (fold i x) (fold i y) = H.d x y
  wall (i j : I) {x y} (e : H.switch x y) : fold i x = fold j y

attribute [instance] Frame.fintype Frame.active

/-- Deck with lengths and one folding per color. -/
structure Run (G : Frame H) where
  D : Deck
  l : D.Col → ℕ
  i : D.Col → G.I

def Frame.size (G : Frame H) : ℝ := 1 + Fintype.card G.I

lemma Frame.one_le_size (G : Frame H) : 1 ≤ G.size := by simp [size]

lemma Frame.size_nonneg (G : Frame H) : 0 ≤ G.size := zero_le_one.trans G.one_le_size

namespace Deck

variable (D : Deck) (l : D.Col → ℕ)

lemma copies_nonneg : 0 ≤ D.copies l := by
  rw [copies_eq]; exact D.total_nonneg (fun _ => Nat.cast_nonneg _)

lemma logTag_nonneg : 0 ≤ D.logTag := Real.log_natCast_nonneg _

lemma overhead_nonneg : 0 ≤ D.overhead l := by
  rw [overhead_eq]; exact D.total_nonneg (fun _ => Real.log_nonneg (by simp))

end Deck

variable {K X Y : Type} [Field K] [Finite X] [Finite Y]
variable {C : Tariff K} {G : Frame H}

namespace Run
variable (R : Run G)

abbrev m : ℝ := R.D.copies R.l

def err : ℝ := R.D.logTag + G.size * R.D.overhead R.l

lemma logTag_le : R.D.logTag ≤ R.err :=
  le_add_of_nonneg_right (mul_nonneg G.size_nonneg (R.D.overhead_nonneg _))

lemma size_overhead_le : G.size * R.D.overhead R.l ≤ R.err :=
  le_add_of_nonneg_left R.D.logTag_nonneg

lemma overhead_le : R.D.overhead R.l ≤ R.err :=
  (le_mul_of_one_le_left (R.D.overhead_nonneg _) G.one_le_size).trans R.size_overhead_le

lemma err_nonneg : 0 ≤ R.err := R.D.logTag_nonneg.trans R.logTag_le

lemma m_nonneg : 0 ≤ R.m := R.D.copies_nonneg _

abbrev load (p : Book G.S K) (L : Layout E X) (T : X → K) :=
  R.D.load H.page G.o (G.fold ∘ R.i) p R.l L T

end Run

/-- Allowed prices vary by geometry. Sparse runs available. -/
structure Pool (H : Sheet E) (C : Tariff K) where
  ok (G : Frame H) : Book G.S K → Prop
  perfect {G : Frame H} {p} (hp : ok G p) : Perfect G.d C p
  sparse (ε : ℝ) (he : 0 < ε) :
    ∃ (G : Frame H) (p : Book G.S K) (R : Run G), ok G p ∧ 0 < R.m ∧ R.err ≤ ε * R.m

lemma Sheet.bounded (H : Sheet E) (s : Finset E) :
    ∃ r, 0 ≤ r ∧ ∀ x ∈ s, H.radius x ≤ r := by
  obtain ⟨r,hr⟩ := (s.finite_toSet.image H.radius).bddAbove
  exact ⟨max 0 r, le_max_left .., fun x hx => le_max_of_le_right (hr ⟨x,hx,rfl⟩)⟩

lemma wb_le {x y : WithBot ℝ} (h : ∀ r : ℝ, y < ↑r → x ≤ ↑r) : x ≤ y := by
  by_contra! e
  obtain ⟨z,hz,hx⟩ := exists_between e
  cases z with
  | bot => exact hz.not_ge bot_le
  | coe r => exact hx.not_ge (h r hz)

lemma wb_le_add {x y : WithBot ℝ} {r : ℝ}
    (h : ∀ a : ℝ, y < ↑a → x ≤ ↑(a + r)) : x ≤ y + ↑r := by
  refine wb_le fun b hb => ?_
  have hz : y < ↑(b-r) := by
    cases y
    · simp
    · simpa [← WithBot.coe_add, lt_sub_iff_add_lt] using hb
  simpa using h _ hz

lemma wb_gt (x : WithBot ℝ) : ∃ r : ℝ, x < ↑r := by
  cases x with
  | bot => exact ⟨0, by simp⟩
  | coe r => exact ⟨r+1, WithBot.coe_lt_coe.mpr (by simp)⟩

lemma wb_le_add₂ {x y z : WithBot ℝ}
    (h : ∀ a b : ℝ, y < ↑a → z < ↑b → x ≤ ↑(a + b)) : x ≤ y + z := by
  have step (b : ℝ) (hb : z < ↑b) : x ≤ y + ↑b := wb_le_add fun a ha => h a b ha hb
  cases y with
  | bot =>
    obtain ⟨b,hb⟩ := wb_gt z
    simpa using step b hb
  | coe a =>
    rw [add_comm]
    exact wb_le_add fun b hb => by rw [add_comm, WithBot.coe_add]; exact step b hb

namespace Pool
variable (P : Pool H C)

/-- A real slope is admissible with a *uniform* error coefficient. -/
def Admissible (L : Layout E X) (T : X → K) (r : ℝ) :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ (G : Frame H) p, P.ok G p → ∀ R : Run G,
    R.load p L T ≤ ↑(R.m * r + R.err * b)

/-- Twist envelope. -/
def book : Book E K where
  val L T := sInf ((↑) '' {r | P.Admissible L T r})

variable {P} {L : Layout E X} {M : Layout E Y} {T : X → K} {r : ℝ}

lemma Admissible.mono (h : P.Admissible L T r) {s} (hs : r ≤ s) : P.Admissible L T s := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,fun G p hp R => (h G p hp R).trans (WithBot.coe_le_coe.mpr
    (add_le_add (mul_le_mul_of_nonneg_left hs R.m_nonneg) le_rfl))⟩

lemma Admissible.mv (h : P.Admissible L T r) {A : Matrix Y X K} (ha : IsLocal L M A)
    {s : ℝ} (hs : C.feeOp A ≤ ↑s) : P.Admissible M (HeckeWeil.T.mv A T) (r+s) := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b,hb,fun G p hp R => ?_⟩
  rw [mul_add, add_right_comm, WithBot.coe_add]
  exact (R.D.load_mv _ _ _ (P.perfect hp).toGeneral R.l ha hs T).trans
    (add_le_add (h G p hp R) le_rfl)

variable (P)

private lemma exists_admissible' [Nonempty X] (L : Layout E X) (T) :
    ∃ r, P.Admissible L T r := by
  obtain ⟨r,hr,e⟩ := H.bounded L.finite_supp.toFinset
  obtain ⟨m,hm⟩ := wb_gt (C.mass T)
  have hc := add_nonneg C.c_nonneg hr
  refine ⟨m + r * Real.log (Nat.card X), C.c + r, hc, fun G p hp R => ?_⟩
  rw [mul_comm R.err]
  refine (R.D.load_upper _ _ _ (P.perfect hp).toGeneral R.l
    (G.self.trans_le hr) ?_ hm.le).trans (WithBot.coe_le_coe.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left R.logTag_le hc)))
  exact fun c u hu => (G.radius _ _).trans (e u (L.finite_supp.mem_toFinset.mpr hu))

lemma admissible_zero (L : Layout E X) (r) : P.Admissible L 0 r := by
  let N := Layout.subsingle E Unit
  obtain ⟨a,ha⟩ := P.exists_admissible' N 0
  have e := ha.mv (IsLocal.zero N L) (s := r-a) (by rw [C.feeOp_eq_bot.mpr rfl]; exact bot_le)
  have eq : mv (0 : Matrix X Unit K) 0 = 0 := by ext; simp [mv_apply]
  simpa [eq] using e

lemma exists_admissible (L : Layout E X) (T) : ∃ r, P.Admissible L T r := by
  cases isEmpty_or_nonempty X with
  | inl _ =>
    rw [show T = 0 from Subsingleton.elim ..]
    exact ⟨0,P.admissible_zero L 0⟩
  | inr _ => exact P.exists_admissible' L T

lemma le_val {x : WithBot ℝ} (h : ∀ a, P.Admissible L T a → x ≤ ↑a) :
    x ≤ P.book.val L T := by
  obtain ⟨a,ha⟩ := P.exists_admissible L T
  refine le_csInf ⟨_,a,ha,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩
  exact h b hb

lemma Admissible.val {P : Pool H C} (h : P.Admissible L T r) : P.book.val L T ≤ ↑r :=
  csInf_le ⟨⊥,fun _ _ => bot_le⟩ ⟨r,h,rfl⟩

lemma adm (h : P.book.val L T < ↑r) : P.Admissible L T r := by
  by_contra ne
  exact h.not_ge (P.le_val fun a ha =>
    WithBot.coe_le_coe.mpr (le_of_not_gt fun e => ne (ha.mono e.le)))

lemma val_zero (L : Layout E X) : P.book.val L 0 = ⊥ :=
  le_bot_iff.mp (wb_le fun r _ => (P.admissible_zero L r).val)

/-- Sparse-run criterion for lower bounds. -/
lemma lower (h : ∀ ε : ℝ, 0 < ε → ∃ (G : Frame H) (p : Book G.S K) (R : Run G),
    P.ok G p ∧ 0 < R.m ∧ R.err ≤ ε * R.m ∧ ↑(R.m * (r - ε)) ≤ R.load p L T) :
    ↑r ≤ P.book.val L T := by
  refine P.le_val fun a ha => WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun δ hd => ?_)
  obtain ⟨b,hb,g⟩ := ha
  let ε := δ / (b+1)
  have bp : 0 < b+1 := by positivity
  have eq : ε * (b+1) = δ := div_mul_cancel₀ _ bp.ne'
  obtain ⟨G,p,R,hp,hm,he,hr⟩ := h ε (div_pos hd bp)
  apply le_of_mul_le_mul_right _ hm
  rw [← eq]
  linarith only [WithBot.coe_le_coe.mp (hr.trans (g G p hp R)),
    mul_le_mul_of_nonneg_right he hb]

lemma entry (L : Layout E X) (T) (x) : C.scalar (T x) ≤ P.book.val L T := by
  cases e : C.scalar (T x) with
  | bot => exact bot_le
  | coe r =>
    refine P.lower fun ε he => ?_
    obtain ⟨G,p,R,hp,hm,es⟩ := P.sparse ε he
    refine ⟨G,p,R,hp,hm,es,?_⟩
    let y : R.D.Index (R.D.Stack R.l X) := (Classical.ofNonempty,fun _ _ _ => x)
    refine le_trans ?_ ((P.perfect hp).entry _ _ y)
    simp only [Deck.tensor, y, tpow, tpi, C.scalar_prod, e]
    simp only [show ∀ c, (∑ _ : Fin (R.l c), (r : WithBot ℝ)) = R.l c • (r : WithBot ℝ)
      from fun c => by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]]
    change _ ≤ R.D.total (fun c => R.l c • (r : WithBot ℝ))
    rw [Deck.total_copies]
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ he.le) hm.le)

lemma ordered : Ordered C P.book where
  val_eq_bot {X} _ {L T} := by
    constructor
    · intro e
      exact funext fun x => C.scalar_eq_bot.mp (le_bot_iff.mp ((P.entry L T x).trans_eq e))
    · rintro rfl; exact P.val_zero L
  val_mv ha T := wb_le_add₂ fun _ _ h h' => ((P.adm h).mv ha h'.le).val

lemma tmul_le (L : Layout E X) (M : Layout E Y) (T U) :
    P.book.val (L.prod M) (tmul T U) ≤ P.book.val L T + P.book.val M U := by
  refine wb_le_add₂ fun a b ha hb => Admissible.val ?_
  obtain ⟨c,hc,e⟩ := P.adm ha
  obtain ⟨d,hd,f⟩ := P.adm hb
  refine ⟨c+d,add_nonneg hc hd,fun G p hp R => ?_⟩
  rw [mul_add, mul_add, add_add_add_comm, WithBot.coe_add]
  exact (R.D.load_tmul _ _ _ (P.perfect hp).toGeneral R.l L M T U).trans
    (add_le_add (e G p hp R) (f G p hp R))

lemma factor (L : Layout E X) (M : Layout E Y) (T U)
    (a : Page) (ha : ∀ u ∈ L.supp, H.page u = a) (r : ℝ)
    (hr : ∀ (G : Frame H) p, P.ok G p → ∀ i, p.val (L.map (G.fold i)) T = ↑r) :
    ↑r + P.book.val M U ≤ P.book.val (L.prod M) (tmul T U) := by
  refine P.le_val fun x hx => ?_
  obtain ⟨b,hb,g⟩ := hx
  have adm : P.Admissible M U (x-r) := by
    refine ⟨b,hb,fun G p hp R => ?_⟩
    have e : R.load p (L.prod M) (tmul T U) = ↑(R.m * r) + R.load p M U :=
      R.D.load_factor _ _ _ (P.perfect hp).toGeneral R.l L M T U a ha
        (fun c => hr G p hp (R.i c))
    rw [← WithBot.add_le_add_iff_left (WithBot.coe_ne_bot (a := R.m * r)), ← e,
      ← WithBot.coe_add, ← add_assoc, ← mul_add, add_sub_cancel]
    exact g G p hp R
  refine (add_le_add (le_refl (r : WithBot ℝ)) adm.val).trans_eq ?_
  rw [← WithBot.coe_add, add_sub_cancel]

section movement

variable (M : Layout E Y) (T' : X × Y → K)

private abbrev leg (u : E) := P.book.val ((Layout.atom u X).prod M) T'

private lemma flat {u v : E} (e : H.page u = H.page v) :
    P.leg M T' v ≤ P.leg M T' u + ↑(H.d u v * Real.log (Nat.card X)) := by
  refine wb_le_add fun x hx => Admissible.val ?_
  obtain ⟨b,hb,g⟩ := P.adm hx
  refine ⟨b,hb,fun G p hp R => ?_⟩
  rw [mul_add, add_right_comm, WithBot.coe_add]
  exact (R.D.load_move _ _ _ (P.perfect hp).toGeneral R.l M T' e
    (fun c => (G.flat _ e).le)).trans (add_le_add (g G p hp R) le_rfl)

private lemma wall {u v : E} (e : H.switch u v) : P.leg M T' v ≤ P.leg M T' u := by
  refine wb_le fun x hx => Admissible.val ?_
  obtain ⟨b,hb,g⟩ := P.adm hx
  have hc := add_nonneg (H.nonneg u) C.c_nonneg
  refine ⟨b + (H.radius u + C.c), add_nonneg hb hc, fun G p hp R => ?_⟩
  let i : G.I := Classical.ofNonempty
  rw [mul_add, ← add_assoc, WithBot.coe_add]
  refine (R.D.load_wall _ _ _ (P.perfect hp).toGeneral R.l M T' (G.fold i u)
    (u := u) (v := v)
    (fun c => (G.wall _ i e).trans (G.wall i i e).symm)
    (fun c => (G.wall i _ e).symm)).trans (add_le_add (g G p hp R) (WithBot.coe_le_coe.mpr ?_))
  rw [mul_comm R.err]
  exact mul_le_mul (add_le_add (G.radius i u) le_rfl) R.logTag_le R.D.logTag_nonneg hc

lemma move (u v : E) :
    P.book.val ((Layout.atom v X).prod M) T' ≤
      P.book.val ((Layout.atom u X).prod M) T' + ↑(H.d u v * Real.log (Nat.card X)) := by
  by_cases e : H.page u = H.page v
  · exact P.flat M T' e
  obtain ⟨x,y,a,b,c,d⟩ := H.via u v e
  rw [← d, add_mul, WithBot.coe_add, ← add_assoc]
  exact (P.flat M T' c).trans (add_le_add ((P.wall M T' b).trans (P.flat M T' a)) le_rfl)

end movement

end Pool
end OAI.NumberTheory.BSD.C02.Rot.Twist

/-! Envelope pricing of powers, sums, and tools to transfer to perfect prices. -/

namespace OAI.NumberTheory.BSD.C02.Rot.Twist
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable {E : Type}
variable {K X Y : Type} [Field K] [Finite X] [Finite Y]
variable {C : Tariff K} {H : Sheet E} {G : Frame H}

namespace Deck

variable (D : Deck) {l k : D.Col → ℕ}

lemma copies_add (l k : D.Col → ℕ) :
    D.copies (l+k) = D.copies l + D.copies k := by
  simp only [copies_eq, Pi.add_apply, Nat.cast_add, total_add]

lemma copies_mul (l : D.Col → ℕ) (n : ℕ) :
    D.copies (fun c => l c * n) = D.copies l * n := by
  simp only [copies_eq, Nat.cast_mul, total_mul_const]

lemma overhead_mono (h : ∀ c, k c ≤ l c) :
    D.overhead k ≤ D.overhead l := by
  rw [overhead_eq, overhead_eq]
  exact D.total_le fun c => Real.log_le_log (by positivity)
    (add_le_add le_rfl (Nat.cast_le.mpr (h c)))

lemma overhead_mul (l : D.Col → ℕ) (n : ℕ) :
    D.overhead (fun c => l c * n) ≤ n * D.overhead l := by
  rw [overhead_eq, overhead_eq, ← total_const_mul]
  refine D.total_le fun c => ?_
  rw [← Real.log_pow, Nat.cast_mul, mul_comm]
  exact Real.log_le_log (by positivity) (one_add_mul_le_pow (by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (Nat.cast_nonneg _)) _)

lemma copies_mod (l : D.Col → ℕ) {n : ℕ} (hn : 0 < n) :
    D.copies (fun c => l c % n) ≤ D.overhead l * (n / Real.log 2) := by
  rw [copies_eq, overhead_eq, ← total_mul_const]
  refine D.total_le fun c => ?_
  rcases Nat.eq_zero_or_pos (l c) with e|hp
  · simp [e]
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_div_assoc', le_div_iff₀ log, mul_comm (Real.log _)]
  refine mul_le_mul (Nat.cast_le.mpr (Nat.mod_lt _ hn).le) ?_ log.le (Nat.cast_nonneg _)
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (show 2 ≤ 1 + l c by omega)

end Deck

namespace Run

variable (R : Run G)

abbrev resize (k : R.D.Col → ℕ) : Run G := { R with l := k }

lemma err_resize {k : R.D.Col → ℕ} (h : ∀ c, k c ≤ R.l c) :
    (R.resize k).err ≤ R.err :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (R.D.overhead_mono h) G.size_nonneg)

lemma err_resize_mul (n : ℕ) :
    (R.resize (fun c => R.l c * n)).err ≤ R.err * (1+n) := by
  rw [mul_add, mul_one]
  refine add_le_add R.logTag_le ((mul_le_mul_of_nonneg_left (R.D.overhead_mul R.l n)
    G.size_nonneg).trans ?_)
  rw [mul_comm (n:ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right R.size_overhead_le (Nat.cast_nonneg _)

end Run

namespace Pool

variable {P : Pool H C} {L : Layout E X} {T : X → K} {x : ℝ}

lemma Admissible.power (h : P.Admissible L T x) (n : ℕ) :
    P.Admissible (L.pow n) (tpow T n) (n * x) := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨(1+n)*b, by positivity, fun G p hp R => ?_⟩
  rw [Run.load, ← R.D.load_pow _ _ _ (P.perfect hp).toGeneral, ← mul_assoc,
    ← mul_assoc, Run.m, ← Deck.copies_mul]
  exact (h G p hp (R.resize _)).trans (WithBot.coe_le_coe.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (R.err_resize_mul n) hb)))

lemma Admissible.of_power {n : ℕ} (hn : 0 < n)
    (h : P.Admissible (L.pow n) (tpow T n) (n * x)) :
    P.Admissible L T x := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨r,h0⟩ := P.exists_admissible L T
  let u := max (r-x) 0
  have hu : 0 ≤ u := le_max_right ..
  have hr : r ≤ x + u := by linarith only [show r-x ≤ u from le_max_left ..]
  obtain ⟨b,hb,k⟩ := h0.mono hr
  have hc : 0 ≤ (n / Real.log 2) := by positivity
  refine ⟨a+b+(n / Real.log 2)*u, by positivity, fun G p hp R => ?_⟩
  let l c := R.l c / n
  let j c := R.l c % n
  have eq : j + (fun c => l c * n) = R.l := funext fun c => Nat.mod_add_div' ..
  have em : R.m = (R.resize j).m + (R.resize l).m * n := by
    change R.D.copies R.l = R.D.copies j + R.D.copies l * n
    rw [← eq, Deck.copies_add, Deck.copies_mul]
  have loss : (R.resize j).m ≤ R.err * (n / Real.log 2) :=
    (R.D.copies_mod _ hn).trans (mul_le_mul_of_nonneg_right R.overhead_le hc)
  rw [Run.load, ← eq]
  apply (R.D.load_split _ _ _ (P.perfect hp).toGeneral ..).trans
  rw [R.D.load_pow _ _ _ (P.perfect hp).toGeneral]
  apply (add_le_add (k G p hp (R.resize j)) (h G p hp (R.resize l))).trans
  rw [← WithBot.coe_add, WithBot.coe_le_coe, em]
  have ej : (R.resize j).err ≤ R.err := R.err_resize (fun _ => Nat.mod_le ..)
  have el : (R.resize l).err ≤ R.err := R.err_resize (fun _ => Nat.div_le_self ..)
  linarith only [mul_le_mul_of_nonneg_right loss hu, mul_le_mul_of_nonneg_right ej hb,
    mul_le_mul_of_nonneg_right el ha]

variable (P)

lemma power (L : Layout E X) (T) (n : ℕ) :
    P.book.val (L.pow n) (tpow T n) = n • P.book.val L T := by
  rcases n.eq_zero_or_pos with e|hn
  · subst n
    obtain ⟨x,hx⟩ := P.exists_admissible L T
    apply le_antisymm
    · simpa using (hx.power 0).val
    · simpa [tpow, tpi] using P.entry (L.pow 0) (tpow T 0) Fin.elim0
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have cast (y : ℝ) : (↑y : WithBot ℝ) = n • ((y/n : ℝ) : WithBot ℝ) := by
    rw [← WithBot.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
  apply le_antisymm
  · refine wb_le fun y hy => ?_
    have h : P.book.val L T < ↑(y / n : ℝ) :=
      lt_of_not_ge fun ne => hy.not_ge ((cast y).trans_le (nsmul_le_nsmul_right ne n))
    simpa only [mul_div_cancel₀ _ pos.ne'] using ((P.adm h).power n).val
  · refine P.le_val fun y hy => ?_
    have hz : P.Admissible L T (y/n) := .of_power hn (by rwa [mul_div_cancel₀ _ pos.ne'])
    rw [cast]
    exact nsmul_le_nsmul_right hz.val n

private lemma crude (L : Layout E X) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ (G : Frame H) p, P.ok G p →
      ∃ t : Finset G.S, G.o ∈ t ∧ (∀ i, ∀ u ∈ L.supp, G.fold i u ∈ t) ∧
        Crude p t (G.size * w) := by
  let s := L.finite_supp.toFinset
  obtain ⟨r,hr,sr⟩ := H.bounded s
  have hc := C.c_nonneg
  refine ⟨C.c + (1 + s.card) * (r + C.c), by positivity, fun G p hp => ?_⟩
  let f (x : G.I × E) := G.fold x.1 x.2
  let t := insert G.o ((Finset.univ ×ˢ s).image f)
  have ho : G.o ∈ t := Finset.mem_insert_self ..
  have ht (y) (hy : y ∈ t) : G.d G.o y ≤ r := by
    rcases Finset.mem_insert.mp hy with e|hy
    · rw [e, G.self]; exact hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (G.radius _ _).trans (sr _ (Finset.mem_product.mp hx).2)
  refine ⟨t,ho,fun i u hu => Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i,u), Finset.mem_product.mpr ⟨Finset.mem_univ _, L.finite_supp.mem_toFinset.mpr hu⟩,rfl⟩),
    (((P.perfect hp).fold ⟨_,ho⟩).mono ?_).crude⟩
  have count : (t.card : ℝ) ≤ G.size * (1 + s.card) := by
    unfold Frame.size
    norm_cast
    refine (Finset.card_insert_le ..).trans
      ((Nat.add_le_add_right Finset.card_image_le 1).trans ?_)
    rw [Finset.card_product, Finset.card_univ, add_mul, mul_add, mul_add]
    omega
  have rate := (P.perfect hp).rate_le G.o ⟨_,ho⟩
  have cost := Finset.sum_le_card_nsmul t _ _ ht
  rw [nsmul_eq_mul] at cost
  linarith only [rate, cost, mul_le_mul_of_nonneg_right count (add_nonneg hr hc),
    mul_le_mul_of_nonneg_right G.one_le_size hc]

omit P in
private lemma err_refine (R : Run G) {D : Deck} {g} (hg : R.D.Refines D g)
    {k : D.Col → ℕ} (h : ∀ c, k c ≤ R.l (g c)) :
    (Run.mk D k (R.i ∘ g) : Run G).err ≤ R.err :=
  add_le_add hg.logTag_le (mul_le_mul_of_nonneg_left
    ((D.overhead_mono (l := R.l ∘ g) h).trans_eq (hg.overhead _)) G.size_nonneg)

private lemma binary {s : Finset E} (hs : s.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (sr : ∀ x ∈ s, H.radius x ≤ r)
    (L : Layout E X) (hL : L.supp ⊆ s) (M : Layout E Y) (T U A) :
    P.book.val (L.prod M) (tmul (T+U) A) ≤
      max (P.book.val (L.prod M) (tmul T A)) (P.book.val (L.prod M) (tmul U A)) +
        ↑(Deck.binaryCost C s r) := by
  refine wb_le_add fun y hy => Admissible.val ?_
  obtain ⟨a,ha,ta⟩ := P.adm (max_lt_iff.mp hy).1
  obtain ⟨b,hb,ub⟩ := P.adm (max_lt_iff.mp hy).2
  obtain ⟨w,hw,mk⟩ := P.crude (L.prod M)
  refine ⟨a+b+4*w, by positivity, fun G p hp R => ?_⟩
  obtain ⟨t,ho,ht,hc⟩ := mk G p hp
  let z := R.m*y + R.err * (a+b)
  refine (R.D.binary H.page G.o (G.fold ∘ R.i) (P.perfect hp).toGeneral R.l L M T U A
    hs hL hr (fun c u hu => (G.radius _ _).trans (sr u hu)) ho
    (fun c => ht (R.i c)) hc (b := ↑z) ?_).trans ?_
  · intro D g hg k l e
    let R₁ : Run G := ⟨D,k,R.i ∘ g⟩
    let R₂ : Run G := ⟨D,l,R.i ∘ g⟩
    have mass : R₁.m + R₂.m = R.m := by
      change D.copies k + D.copies l = _
      rw [← Deck.copies_add, e, hg.copies]
    have e₁ : R₁.err ≤ R.err := err_refine R hg fun c =>
      (Nat.le_add_right ..).trans_eq (congrFun e c)
    have e₂ : R₂.err ≤ R.err := err_refine R hg fun c =>
      (Nat.le_add_left ..).trans_eq (congrFun e c)
    apply (add_le_add (ta G p hp R₁) (ub G p hp R₂)).trans
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    dsimp only [z]; rw [add_add_add_comm, ← add_mul, mass, mul_add]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right e₁ ha)
      (mul_le_mul_of_nonneg_right e₂ hb))
  · rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
    dsimp only [z, Run.m]
    linarith only [mul_le_mul_of_nonneg_right R.size_overhead_le hw]

/-- The twist envelope is a pricing estimate, hence the pointwise maximum of
its perfect draws, which come with the reservoir property. -/
theorem estimate : Estimate H.d C P.book where
  toOrdered := P.ordered
  tmul_le := P.tmul_le
  move M u v T := P.move M T u v
  power := P.power
  binary {s} hs := by
    obtain ⟨r,hr,sr⟩ := H.bounded s
    refine ⟨_,Deck.binaryCost_nonneg C s hr,?_⟩
    exact fun {X Y} _ _ {L} => P.binary hs hr sr L

/-- A page wire at full rate on all foldings remains at full rate on all draws. -/
lemma exact_pair {q : Book E K} (h : Draw P.book q)
    [DecidableEq E] (u v : E) (hu : H.page u = H.page v)
    (he : ∀ (G : Frame H) p, P.ok G p → ∀ [DecidableEq G.S] (i : G.I),
      p.rate {G.fold i u, G.fold i v} = G.d (G.fold i u) (G.fold i v) + C.c) :
    q.rate {u,v} = H.d u v + C.c := by
  have s := (h.perfect P.estimate).toGeneral
  apply le_antisymm (s.rate_pair_le ..)
  have pos : 0 < Real.log (Nat.card Bool) := Real.log_pos (by simp)
  rw [← mul_le_mul_iff_left₀ pos, ← WithBot.coe_le_coe, ← s.val_wire]
  refine h.lower _ _ _ (fun M A => P.factor _ M _ A (H.page v) ?_ _ ?_)
  · intro x hx
    rcases Layout.supp_prod _ _ hx with hx|hx
    · exact (congrArg H.page (Layout.supp_atom _ _ hx)).trans hu
    · exact congrArg H.page (Layout.supp_atom _ _ hx)
  · intro G p hp i
    have rwmap : (Layout.wire u v Bool).map (G.fold i) =
        Layout.wire (G.fold i u) (G.fold i v) Bool := by simp [Layout.wire]
    rw [rwmap, (P.perfect hp).val_wire, he G p hp, G.flat i hu]

end Pool
end OAI.NumberTheory.BSD.C02.Rot.Twist
