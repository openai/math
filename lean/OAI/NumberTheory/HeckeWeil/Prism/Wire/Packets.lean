module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Mux

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T

variable {R : Type} [Fintype R]
variable (v : Studio R)

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

/-- Occupations at two sets of taps. -/
abbrev Notes (R : Type) := Bool → R → ℕ

/-- Degree. -/
def deg {S : Type} [Fintype S] (u : S → ℕ) := ∑ z, u z

/-- Total degree. -/
def load (n : Notes R) := ∑ i, deg (n i)

/-- Total occupations. -/
def row (n : Notes R) (z) := ∑ i, n i z

lemma deg_row (n : Notes R) : deg (row n) = load n := Finset.sum_comm

open scoped Classical in
/-- Single-occupation word. -/
def ping (i : Bool) (z : R) : Notes R := fun j t => if i = j then if z = t then 1 else 0 else 0

open scoped Classical in
omit [Fintype R] in
lemma row_ping (i) (z y : R) : row (ping i z) y = if z = y then 1 else 0 := by simp [ping, row]

lemma deg_ping (i j) (z : R) : deg (ping i z j) = if i = j then 1 else 0 := by
  classical
  simp [ping, deg]

lemma load_ping (i) (z : R) : load (ping i z) = 1 := by simp [load, deg_ping]

/-- Rest words. -/
abbrev Tail (R : Type) [Fintype R] := {n : Notes R // load n ≠ 1}

/-- Duplex words. -/
abbrev Band (R : Type) [Fintype R] := Tail R ⊕ Bool × R

/-- Corresponding tape words. -/
def play : Band R → Notes R := Sum.elim Subtype.val (Function.uncurry ping)

lemma play_inj : Function.Injective (play (R := R)) := by
  rintro (n | ⟨i, z⟩) (m | ⟨j, y⟩) h
  · exact congrArg _ (Subtype.ext h)
  · exact (n.2 ((congrArg load h).trans (load_ping ..))).elim
  · exact (m.2 ((congrArg load h.symm).trans (load_ping ..))).elim
  · have : ping i z i z = ping j y i z := congrFun (congrFun h i) z
    simp [ping] at this
    split_ifs at this; simp_all

lemma play_surj : Function.Surjective (play (R := R)) := by
  intro n
  by_cases e : load n = 1
  · obtain ⟨i, z, h⟩ : ∃ i z, n i z ≠ 0 := by
      by_contra! hz; simp [load, deg, hz] at e
    have le (j y) : ping i z j y ≤ n j y := by
      unfold ping; split
      · split
        · subst j y; exact Nat.pos_of_ne_zero h
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    refine ⟨.inr (i, z), funext fun j => funext fun y => ?_⟩
    have k : ∑ u : Bool × R, ping i z u.1 u.2 = ∑ u : Bool × R, n u.1 u.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact (load_ping i z).trans e.symm
    exact (Finset.sum_eq_sum_iff_of_le (fun _ _ => le ..)).mp k _ (Finset.mem_univ (j, y))
  · exact ⟨.inl ⟨n, e⟩, rfl⟩

/-- Strike part of total score. -/
def charge (n : Notes R) : ℝ := ∑ i, deg (n i) * v.strike i

lemma charge_ping (i) (z : R) : v.charge (ping i z) = v.strike i := by simp [charge, deg_ping]

variable (K : Type) [Field K]

/-- Occupation packet (`t` per occupation besides strike). -/
@[reducible] def tape (x : Setting) (J t : ℝ) : Feat K where
  X := Notes R
  v := View.copy (hub J) row ⊔ View.pi (fun i => View.atom (v.posn x i) (R → ℕ))
  sep := fun _ _ h => funext fun i => (h (v.posn x i)).2 i rfl
  s n := load n * t + v.charge n
  hs := by
    refine .add (.site (hub J) ?_) ?_
    · intro n m h
      dsimp only
      rw [← deg_row, ← deg_row, h.1 rfl]
    · unfold charge
      refine scoreWeightSum (fun i (n : Notes R) => deg (n i) * v.strike i) Finset.univ ?_
      intro i _
      exact .site (v.posn x i) fun n m h => by rw [show n i = m i from h.2 i rfl]
  val _ := 1

/-- Tape as packet on duplex words. -/
@[reducible] def reels (x : Setting) (J t : ℝ) : Feat K :=
  (v.tape K x J t).comap play play_inj

/-- Occupation packet at zero setting, outside degree one. -/
@[reducible] def rest (J t : ℝ) : Feat K :=
  (v.tape K 0 J t).cut {n | load n ≠ 1}

/-- Direct sum of rest and shifted flash at chosen setting. -/
@[reducible] def duplex (x : Setting) (J t k : ℝ) : Feat K :=
  (v.rest K J t).mux ((v.flash K x J).shift (t + k)) (v.grid J)

variable {x : Setting} {a : Site} {J t u k : ℝ}

lemma tape_away (hx : v.Covers x) (ha : a ∉ v.C) (n m : Notes R) :
    (v.tape K x J t).v.rel a n m ↔ (a = hub J → row n = row m) :=
  and_iff_left fun i h => (ha (h.symm ▸ hx i)).elim

lemma tape_local (hx : v.Covers x) : (v.tape K x J t).Local (v.grid J) :=
  (Feature.local_iff ..).mpr fun _ h n m =>
    (v.tape_away K hx (fun k => h (v.grid_mono J k)) n m).mpr
      fun e => (h (e.symm ▸ v.hub_grid J)).elim

lemma rest_local : (v.rest K J t).Local (v.grid J) :=
  fun _ ⟨_, _, h⟩ => v.tape_local K v.home ⟨_, _, h⟩

lemma reels_right {i z y} :
    (v.reels K x J t).v.rel a (.inr (i, z)) (.inr (i, y)) ↔
      ((a = hub J → z = y) ∧ (a = v.posn x i → z = y)) := by
  change ((a = hub J → row (ping i z) = row (ping i y)) ∧
    ∀ j, a = v.posn x j → ping i z j = ping i y j) ↔ _
  constructor
  · rintro ⟨r, c⟩
    refine ⟨fun e => ?_, fun e => ?_⟩
    · simpa [row_ping] using congrFun (r e) y
    · simpa [ping] using congrFun (c i e) y
  · rintro ⟨r, c⟩
    refine ⟨fun e => by rw [r e], fun j e => ?_⟩
    by_cases h : i = j
    · subst j; rw [c e]
    · ext; simp [ping, h]

omit [Fintype R] in
lemma row_ping_eq {i j} {z y : R} :
    row (ping i z) = row (ping j y) ↔ z = y := by
  refine ⟨fun h => by simpa [row_ping] using congrFun h y, ?_⟩
  rintro rfl; ext; simp [row_ping]

lemma row_mixed (n : Tail R) (i) (z) : row n.val ≠ row (ping i z) := by
  intro e; apply n.2
  rw [← deg_row, e, deg_row, load_ping]

lemma duplex_left {n m : Tail R} :
    (v.duplex K x J t k).v.rel a (.inl n) (.inl m) ↔ (v.tape K 0 J t).v.rel a n.val m.val :=
  Feature.mux_left

lemma duplex_right {p q : Bool × R} :
    (v.duplex K x J t k).v.rel a (.inr p) (.inr q) ↔ (v.flash K x J).v.rel a p q :=
  Feature.mux_right

lemma duplex_tag (ha : a ∈ v.grid J) :
    (v.duplex K x J t k).v.Has a Sum.isRight := Feature.mux_sep ha

lemma duplex_local (hx : v.Covers x) :
    (v.duplex K x J t k).Local (v.grid J) :=
  Feature.Local.mux (v.zero_grid J) (v.rest_local K) (v.flash_local K hx J)

lemma duplex_away (hx : v.Covers x) (ha : a ∉ v.C) (p q : Band R) :
    (v.duplex K x J t k).v.rel a p q ↔ (a = hub J → row (play p) = row (play q)) := by
  rcases eq_or_ne a (hub J) with rfl | ne
  · rcases p with n | ⟨i, z⟩ <;> rcases q with m | ⟨j, y⟩
    · exact (v.duplex_left K).trans (v.tape_away K v.home ha n m)
    · exact iff_of_false (fun e => Bool.false_ne_true (v.duplex_tag K (v.hub_grid J) e))
        (fun e => row_mixed n _ _ (e rfl))
    · exact iff_of_false (fun e => Bool.false_ne_true (v.duplex_tag K (v.hub_grid J) e).symm)
        (fun e => row_mixed m _ _ (e rfl).symm)
    · have h := v.flash_away K (J := J) (a := hub J) (x := x)
        (fun e => ha (e.symm ▸ v.zero)) (fun i e => ha (e.symm ▸ hx i))
      exact (v.duplex_right K).trans ((h _ _).trans (forall_congr' fun _ => row_ping_eq.symm))
  · exact iff_of_true ((Feature.local_iff ..).mp (v.duplex_local K hx) a
      (by simp [grid, ha, ne]) p q) (fun e => (ne e).elim)

/-- Message needed in cloud for converting between tape and duplex. -/
def msg : Band R → Option Bool × Notes R :=
  Sum.elim (fun n => (none, n.val)) (fun p => (some p.1, 0))

lemma duplex_msg : (v.duplex K x J t k).v.Has 0 msg := by
  rintro (n | ⟨i, z⟩) (m | ⟨j, y⟩) h
  · have h := (v.duplex_left K).mp h
    exact Prod.ext rfl (funext fun i => h.2 i v.cloud0.symm)
  · exact (Bool.false_ne_true (v.duplex_tag K (v.zero_grid J) h)).elim
  · exact (Bool.false_ne_true (v.duplex_tag K (v.zero_grid J) h).symm).elim
  · exact Prod.ext (congrArg some (v.flash_branch K ((v.duplex_right K).mp h))) rfl

lemma route (hx : v.Covers x) (p q : Band R) (h : a ∈ v.C → msg p = msg q) :
    (v.reels K x J t).v.rel a p q ↔ (v.duplex K x J u k).v.rel a p q := by
  by_cases ha : a ∈ v.C
  · have e := h ha
    rcases p with n | ⟨i, z⟩ <;> rcases q with m | ⟨j, y⟩
    · obtain rfl := Subtype.ext (Prod.mk.inj e).2
      exact iff_of_true ((v.reels K x J t).v.refl a _) ((v.duplex K x J u k).v.refl a _)
    · cases (Prod.mk.inj e).1
    · cases (Prod.mk.inj e).1
    · obtain rfl := Option.some.inj (Prod.mk.inj e).1
      exact (v.reels_right K).trans ((v.duplex_right K).trans (v.flash_same K)).symm
  · exact (v.tape_away K (t := t) hx ha ..).trans (v.duplex_away K hx ha p q).symm

lemma certify (p q : Band R)
    (chk : ∀ i, ∃ l, play p i = play l i ∧ msg l = msg q) : msg p = msg q := by
  rcases q with m | ⟨j, y⟩
  · refine congrArg _ (play_inj (funext fun i => ?_))
    obtain ⟨n | ⟨k, z⟩, e, h⟩ := chk i
    · obtain rfl := Subtype.ext (Prod.mk.inj h).2; exact e
    · cases (Prod.mk.inj h).1
  · have h (i) : deg (play p i) = if j = i then 1 else 0 := by
      obtain ⟨n | ⟨k, z⟩, e, h⟩ := chk i
      · cases (Prod.mk.inj h).1
      · obtain rfl := Option.some.inj (Prod.mk.inj h).1
        rw [e]; exact deg_ping ..
    rcases p with n | ⟨i, z⟩
    · have : load (play (.inl n)) = 1 := by simp [load, h]
      exact (n.2 this).elim
    · have e := (deg_ping i j z).symm.trans (h j)
      obtain rfl : i = j := by simpa using e
      rfl

lemma reels_cert (hx : v.Covers x) (p : Band R) (l)
    (h : ∀ a ∈ v.C, ∃ q : Band R, (v.reels K x J t).v.rel a p q ∧ msg q = l) :
    msg p = l := by
  obtain ⟨q, _, rfl⟩ := h 0 v.zero
  exact certify _ _ fun i =>
    let ⟨m, e, f⟩ := h _ (hx i)
    ⟨m, e.2 i rfl, f⟩

lemma duplex_val (p : Band R) : (v.duplex K x J t k).val p = 1 := by
  rcases p with n | p
  · rfl
  · exact v.flash_val ..

/-- Message code score. -/
def bill (B b : ℝ) (l : Option Bool × Notes R) : ℝ :=
  l.1.elim 0 (fun _ => -b) + load l.2 * (-B)

lemma account (B b t) (p : Band R) :
    (v.reels K x J (t + B)).s p + bill B b (msg p) =
    (v.duplex K x J t (B - b)).s p := by
  rcases p with n | ⟨i, z⟩
  · change load n.val * (t + B) + v.charge n.val + (0 + load n.val * (-B)) =
      load n.val * t + v.charge n.val
    ring
  · change load (ping i z) * (t + B) + v.charge (ping i z) + (-b + load (R := R) 0 * (-B)) =
      (v.flash K x J).s (i, z) + _
    rw [load_ping, charge_ping, flash_score, show load (R := R) 0 = 0 by simp [load, deg]]
    dsimp only
    push_cast
    ring

lemma bill_neg (B b) (l : Option Bool × Notes R) :
    bill (-B) (-b) l = -bill B b l := by
  rcases l with ⟨_ | _, _⟩ <;> dsimp [bill] <;> ring

omit [Fintype R] in
lemma Cne : v.C.Nonempty := ⟨_, v.zero⟩

/-- Message GHZ. -/
@[reducible] def postage (B b) := ghz K v.Cne (bill (R := R) B b)

variable {K} {T : Tariff K} [Quiet T] [SaleAPI]
variable (P : Price Site T)

lemma reels_sale : sale P (v.reels K x J t) = sale P (v.tape K x J t) :=
  sale_congr P play play_surj (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)

lemma duplex_le (hx : v.Covers x) (B b) :
    sale P (v.duplex K x J t (B - b)) ≤
      sale P (v.tape K x J (t + B)) + sale P (v.postage K B b) := by
  rw [← reels_sale]
  refine sale_stamp P v.Cne (Equiv.refl (Band R)) msg (bill B b) (v.reels_cert K hx)
    (fun _ p q h e => (v.route K hx p q e).mp h)
    (fun p => (v.duplex_val K (x := x) (J := J) (t := t) (k := B - b) p).symm)
    (fun p => (v.account K B b t p).ge)

lemma tape_le (hx : v.Covers x) (B b) :
    sale P (v.tape K x J (t + -B)) ≤
      sale P (v.duplex K x J t (-B - -b)) + sale P (v.postage K B b) := by
  rw [← reels_sale]
  refine sale_stamp P v.Cne (Equiv.refl (Band R)) msg (bill B b) ?_
    (fun _ p q h e => (v.route K hx p q e).mpr h) (v.duplex_val K)
      (fun p => ?_)
  · exact fun _ _ h => let ⟨_, e, f⟩ := h 0 v.zero; (v.duplex_msg K e).trans f
  · rw [← account, bill_neg, neg_add_cancel_right]; exact le_rfl

variable [Nonempty R] [Price.ScoreRules]

lemma duplex_mass (hx : v.Covers x) (pos : 0 < v.w J) :
    mass (v.w J) (sale P (v.duplex K x J t k)) =
      mass (v.w J) (sale P (v.rest K J t)) +
      mass (v.w J) (↑(P.hubReal v.r (v.dial K x) J + (t + k))) := by
  rw [w, duplex, mass_mux P (v.zero_grid J) pos (v.rest_local K)
    (show ((v.flash K x J).shift (t + k)).Local _ from v.flash_local K hx J),
    sale_shift, v.sale_flash, ← EReal.coe_add]

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
