module
public import OAI.NumberTheory.BSD.C02.Tent.Bud
public import OAI.NumberTheory.BSD.C02.Tent.Synthesis
public import OAI.NumberTheory.BSD.C02.Charge.Charge
public import OAI.NumberTheory.BSD.C02.Courier.Ledger
public import OAI.NumberTheory.BSD.C02.Chime.API
public import OAI.NumberTheory.BSD.C02.Courier.API
public import OAI.NumberTheory.BSD.C02.Rot.Exists
import OAI.NumberTheory.BSD.C02.Tent.SynthesisProof

/-!
# Rendering single-copy tensors

* Caption: how to read a physical finite tensor as a Cart request
  (and a score), for pricing and for the shear equivalences.
* Box: realizing the X rays as specified using synthesis.
* Sale: certified price excess; safety included to ensure that finite
  prices converge to the Bell prices at all hot markets.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Bell Filter

variable [Timbre] {p : Nat.Primes} {A B : Slot} {x : Plane}
variable {D : Pouch p A} {C : Cart p A} {r : ℝ}

/-! ## Captions -/

/-- After centering at `x` the tensor matches the cart (up to bonus),
and the cart grants a full record at `x`. -/
structure Caption (D : Pouch p A) (x : Plane) (C : Cart p A) (r : ℝ) : Prop where
  eq : Silk.bell p (fun t => (D t).send (· + x)) = C.run * Bell.cash r
  grant : C.Gives (hold p x id)

theorem Caption.at_zero (h : Caption D 0 C r) :
    Silk.bell p D = C.run * Bell.cash r := by
  rw [← h.eq]
  congr 1
  funext t
  rw [show (· + (0:Plane)) = id from funext (fun _ => add_zero _), Silk.send_id]

theorem Caption.congr (h : Caption D x C r) {C'} (e : C.Equiv C') :
    Caption D x C' r :=
  ⟨h.eq.trans (congrArg (· * _) e.eq), e.given.trans h.grant⟩

variable [RunFacts]

theorem Caption.reindex (h : Caption D x C r) (e : A ≃ B) :
    Caption (fun t => (D t).reindex e) x (C.pull e.symm) r where
  eq := by
    have re (t) :
        ((D t).reindex e).send (· + x) = ((D t).send (· + x)).reindex e :=
      Silk.send_map ..
    simp only [re]
    rw [Silk.bell_reindex, h.eq, map_mul, pull_cash, Cart.run_pull]
  grant := by
    have g := h.grant.pull e.symm
    rw [Cart.pull_hold] at g
    exact g.held (fun _ _ h => e.symm.injective h)

theorem Caption.kron (h : Caption D x C r) {E : Pouch p B} {C' r'}
    (h' : Caption E x C' r') :
    Caption (A:=A * B) (fun t => (D t).kron (E t)) x
      (C.pull Prod.fst + C'.pull Prod.snd) (r+r') where
  eq := by
    have re (t) :
        ((D t).kron (E t)).send (· + x) =
          ((D t).send (· + x)).kron ((E t).send (· + x)) :=
      Silk.send_join ..
    simp only [re]
    rw [Silk.bell_kron,h.eq,h'.eq,map_mul,map_mul,pull_cash,pull_cash,
      Cart.run_add,Cart.run_pull,Cart.run_pull,cash_add,mul_mul_mul_comm]
  grant := by
    have g := (h.grant.pull Prod.fst).add (h'.grant.pull Prod.snd)
    rw [Cart.pull_hold,Cart.pull_hold] at g
    exact g.fst.held_pair g.snd

theorem Caption.repeat (h : Caption D x C r) (I : Type) [Fintype I] [DecidableEq I] :
    Caption (A:=.of (I → A)) (fun t => Silk.kronPi fun _ : I => D t) x
      (∑ i : I, C.pull (fun a => a i)) (Fintype.card I * r) where
  eq := by
    have re (t) :
        (Silk.kronPi (fun _ : I => D t)).send (· + x) =
          Silk.kronPi fun _ : I => (D t).send (· + x) := by
      simp only [Silk.kronPi,Silk.send_pi,Silk.send_map]
    simp only [re]
    rw [Silk.bell_kronPi,h.eq,Cart.run_sum,
      show Fintype.card I * r = ∑ _i : I, r by simp, cash_sum]
    simp only [map_mul,pull_cash,Cart.run_pull,Finset.prod_mul_distrib]
  grant := by
    refine Cart.Gives.held_pi (fun i => Cart.Gives.trans (.single (Finset.mem_univ i)) ?_)
    have g := h.grant.pull (fun a : I → A => a i)
    rw [Cart.pull_hold] at g
    exact g

theorem caption_origin (A : Slot) (x : Plane) :
    Caption (Pouch.hold p A) x (hold p x id) 0 where
  eq := by simp [Pouch.hold,Silk.send_record,Silk.bell_record,Cart.run_hold]
  grant := .refl

theorem caption_staff (A : Slot) (t : ℝ) (x : Plane) :
    Caption (fun _ => Silk.staff (Cp p) A t) x
      (hold p x id + hold p (vert t + x) id)
      (-(Real.log (Nat.card A) * t) / 2) where
  eq := by
    simp only [Silk.staff,Silk.send_bonus,Silk.send_prod,Silk.send_record,zero_add]
    rw [Silk.bell_bonus,Silk.bell_prod,Silk.bell_record,Silk.bell_record,
      Cart.run_add,Cart.run_hold,Cart.run_hold]
  grant := .left

/-- Invisibility criterion. -/
theorem Caption.fix (h : Caption D 0 C r) {e : A ≃ A} (he : (C.pull e.symm).Equiv C) :
    Silk.bell p (fun t => (D t).reindex e) = Silk.bell p D := by
  rw [((h.reindex e).congr he).at_zero,h.at_zero]

variable [Charge] [Synthesis]

/-! ## Bud -/

namespace Box

variable {K : NF} {s : Scale} (T : Target K s) (N : Modulus) (v : K.Pl) (n d : ℕ+)

omit [Synthesis] in
theorem grant (h : ℝ) (R : Turn) (x : Plane) :
    record v.1 id (loc x) ≤ (Bud.cart T N v n d h R x).run := by
  unfold Bud.cart
  apply le_trans _ (Charge.branch_hold _ _ _ _ _ _)
  rw [Cart.run_hold]
  exact record_le _ _ (fun _ _ e => (Bud.full T N n).inj e)

private theorem can :
    Can v.1 (Bud.row T N n) ((n:ℝ)^40) n
      (fun h R x => (Bud.cart T N v n d h R x).run * Bell.cash (Bud.bonus T n d h)) := by
  let f := fun r : ℝ => n * Bud.ψ T n (r/d)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hd : (1:ℝ) ≤ d := by exact_mod_cast d.pos
  have hf : IsTent (n * (n/d)) f :=
    ((flare_isTent ..).comp_div (by positivity)).mul (by positivity)
  have e : n * ((n:ℝ)/d) ≤ (n:ℝ)^40 := by
    apply le_trans _ (pow_le_pow_right₀ hn (by decide : 2 ≤ 40))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hd) (by positivity)
  have c := Synthesis.can_branch (Bud.row T N n) (Bud.color T v) 0
    (Bud.sym T N n) (Bud.order T n) (H:=n) (by positivity) (by positivity) hf
  refine ((c.mono e).reward (Bud.bonus T n d 1)).congr fun h _ _ R x => ?_
  apply congrArg₂ (· * ·)
  · have eq : branch x (Bud.color T v) 0 (Bud.sym T N n) (Bud.order T n) (wave f h R) =
        Bud.cart T N v n d h R x := by
      refine congrArg _ (funext fun q => ?_)
      unfold wave f; ring
    rw [eq,mul_comm]
    exact ((RunFacts.stock _).absorbs.mono (grant _ _ _ _ _ _ _ _)).eq
      (stock_record ..).pos
  · congr 1
    unfold Bud.bonus; ring

theorem exists_display : ∃ b : Bud T, b.Displays (fun C => C.run) := by
  choose X hX h using can T
  have fits N v : Note.Fits (A:=Bud.row T N) (fun n d => X N v n d) := {
    free n d := (hX N v n d).free
    holds n d := (hX N v n d).holds
    small := ⟨1, Eventually.of_forall fun n d t s hs =>
      by rw [one_mul]; exact (hX N v n d).radius t hs⟩
  }
  exact ⟨⟨X,fits⟩,h⟩

variable {T} {b : Bud T} (hb : b.Displays (fun C => C.run))
include hb
omit [Synthesis]

theorem caption_chip {h : ℝ} (hh : 0 ≤ h) (hn : h ≤ n) (x) :
    Caption ((b.chip N v).dilate h n d) x (Bud.cart T N v n d h ident x)
      (Bud.bonus T n d h) where
  eq := hb N v n d h hh hn ident x
  grant := by
    rw [Cart.Gives, Cart.run_hold]
    exact grant ..

variable (T) in
/-- The X cart: product over box coordinates, reindexed onto the register. -/
def cart (h : ℝ) (x : Plane) : Cart v.1 (letter (T.lab N) n) :=
  (∑ i : T.X n, (Bud.cart T N v n d h ident x).pull (fun a => a i)).pull
    (Bud.pack T N n).symm

open scoped Classical in
theorem caption {h : ℝ} (hh : 0 ≤ h) (hn : h ≤ n) (x) :
    Caption ((b.X N v).dilate h n d) x (cart T N v n d h x)
      (Fintype.card (T.X n) * Bud.bonus T n d h) := by
  rw [show (b.X N v).dilate h n d = _ from funext (fun _ => Bud.X_dilate ..)]
  exact ((caption_chip N v n d hb hh hn x).repeat (T.X n)).reindex (Bud.pack T N n)

omit hb in
theorem chip_zero (x : Plane) :
    (Bud.cart T N v n d 0 ident x).Equiv (hold v.1 x id) := by
  simp only [Bud.cart,mul_zero,zero_mul]
  exact (Charge.branch_zero ..).trans (Cart.hold_id (Bud.full ..).inj)

omit hb in
theorem cart_zero (x : Plane) :
    (cart T N v n d 0 x).Equiv (hold v.1 x id) := by
  classical
  let := (letter (T.lab N) n).fin
  unfold cart
  rw [Cart.pull_sum]
  refine Cart.Equiv.trans (Cart.Equiv.sum (fun i _ =>
    ((chip_zero N v n d x).pull _).pull _)) ?_
  simp only [Cart.pull_hold]
  exact (Cart.hold_pi v.1 x (Bud.pack T N n).symm).symm.trans (Cart.hold_id (Equiv.injective _))

theorem collapse :
    Silk.bell v.1 ((b.X N v).dilate 0 n d) = Silk.bell v.1 (Note.origin v.1 (letter (T.lab N)) n d) := by
  rw [((caption N v n d hb le_rfl (by positivity) 0).congr (cart_zero ..)).at_zero,
     Silk.bell_record, Cart.run_hold]
  simp [Bud.bonus]

end Box

end OAI.NumberTheory.BSD.C02.Tent

/-! ## Single-copy price excess at separation H -/
namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Bell Filter

variable {p : Nat.Primes} {A B : Slot} {D E : Pouch p A} {H z : ℝ}

abbrev fusion (D E : Pouch p A) (H : ℝ) : Pouch p A :=
  fun t => ((D t).offset H).prod (E t)

abbrev fused (D E : Pouch p A) (H : ℝ) :=
  Silk.bell p (fusion D E H)

/-- Price equal to z after baseline subtraction (at all Bell markets),
with safety to also ensure the observed price on actual tensors converges. -/
structure Sale (D E : Pouch p A) (H z : ℝ) : Prop where
  safe : (fused D E H).Safe
  cost (M : Market p) : M.cost (fused D E H) = H * Real.log (Nat.card A) + z

theorem fused_eq :
    fused D E H = Bell.slide (wall H) (Silk.bell p D) * Silk.bell p E := by
  unfold fused fusion
  rw [Silk.bell_prod,Silk.bell_offset]

variable [Chime.API]

theorem Caption.safe [Timbre] [RunFacts] [CourierAPI] {x C r}
    (h : Caption D x C r) : C.run.Safe := by
  have e := h.grant.le
  rw [Cart.run_hold] at e
  exact ⟨(safe_id_record p A (loc x)).lower.mono e, CourierAPI.upper _⟩

/-- The left cart sits at wall H, the right cart at zero. -/
theorem sale [Timbre] [RunFacts] [CourierAPI] {C C' r r'}
    (h : Caption D (wall H) C r) (h' : Caption E 0 C' r')
    (w : ∀ M : Market p,
      M.cost (C + C').run + r + r' = H * Real.log (Nat.card A) + z) :
    Sale D E H z := by
  have eq : fused D E H = (C + C').run * Bell.cash (r+r') := by
    unfold fused fusion
    rw [Silk.bell_prod]
    unfold Silk.offset
    rw [h.eq,h'.at_zero,
      Cart.run_add,cash_add,mul_mul_mul_comm]
  have s : (C + C').run.Safe := by rw [Cart.run_add]; exact h.safe.mul h'.safe
  exact ⟨by rw [eq]; exact s.cash_mul _, fun M => by rw [eq,M.cost_cash s,← add_assoc,w]⟩

theorem Sale.reindex (h : Sale D E H z) (e : A ≃ B) :
    Sale (fun t => (D t).reindex e) (fun t => (E t).reindex e) H z := by
  have eq : fused (A:=B) (fun t => (D t).reindex e) (fun t => (E t).reindex e) H = pull p e.symm (fused D E H) := by
    rw [fused_eq,fused_eq,Silk.bell_reindex,Silk.bell_reindex,slide_pull,map_mul]
  exact ⟨by rw [eq]; exact h.safe.pull e.symm.injective, fun M => by
    rw [eq,M.cost_pull h.safe,h.cost,Nat.card_congr e]⟩

theorem Sale.repeat (h : Sale D E H z) (I : Type) [Fintype I] [DecidableEq I] :
    Sale (A:=.of (I → A))
      (fun t => Silk.kronPi fun _ : I => D t)
      (fun t => Silk.kronPi fun _ : I => E t) H (Nat.card I * z) := by
  have eq : fused (A:=.of (I → A))
      (fun t => Silk.kronPi fun _ : I => D t)
      (fun t => Silk.kronPi fun _ : I => E t) H =
      ∏ i, pull p (fun a : I → A => a i) (fused D E H) := by
    rw [fused_eq,Silk.bell_kronPi,Silk.bell_kronPi,map_prod]
    simp only [slide_pull,fused_eq,map_mul,Finset.prod_mul_distrib]
  refine ⟨by rw [eq]; exact Safe.pi (fun _ => h.safe), fun M => ?_⟩
  rw [eq,M.cost_pi _ (fun _ => h.safe)]
  change _ = H * Real.log (Nat.card (I → A)) + _
  rw [h.cost,Nat.card_fun,Nat.cast_pow,Real.log_pow,
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul]
  ring

omit [Chime.API] in
private theorem hot_nonempty [Rot.InvariantPF] {K : NF} (v : K.Pl) (t) :
    Nonempty (Rot.Hot v.1 t) :=
  let ⟨m⟩ := Rot.InvariantPF.exists_pf K
  (m.fin t v).nonempty.map (m.hot t v)

private def dirac {ι : Type*} (i : ι) : RankCircuits.Mean ι where
  avg f := f i
  const _ := rfl
  add _ _ := rfl
  const_mul _ _ := rfl
  mono _ _ h := h i

private theorem Sale.tendsto (h : Sale D E H z) (P : ∀ t, Rot.Hot p t) :
    Tendsto (fun t => ((P t).rate.ask (fusion D E H t).dev).toReal -
      H * Real.log (Nat.card A)) divF (nhds z) := by
  let m : Market p := ⟨fun t => dirac (P t)⟩
  have ht : Tendsto (fun t => ((P t).rate.ask (fusion D E H t).dev).toReal)
      divF (nhds (m.cost (fused D E H))) :=
    m.tendsto_cost h.safe
  rw [h.cost] at ht
  simpa using ht.sub_const (H * Real.log (Nat.card A))

omit [Chime.API] in
private theorem ask_fusion {t} (P : Rate p t) :
    P.ask (fusion D E H t).dev = (Silk.cross H (D t) (E t)).dev.price P.P := by
  unfold Rate.ask RankCircuits.Bose.Device.price
  simp only [finsum_eq_sum_of_fintype]
  rfl

omit [Chime.API] in
private theorem eventually_all {ι : Type*} {α : ι → Type*} [∀ i, Nonempty (α i)]
    {P : (i : ι) → α i → Prop} {l : Filter ι} (h : ∀ f : ∀ i, α i, ∀ᶠ i in l, P i (f i)) :
    ∀ᶠ i in l, ∀ x, P i x := by
  have choose_x (i : ι) : ∃ x, P i x → ∀ y, P i y := by
    by_cases hi : ∀ y, P i y
    · exact ⟨Classical.ofNonempty, fun _ => hi⟩
    obtain ⟨x,hx⟩ := not_forall.mp hi
    exact ⟨x,fun e => (hx e).elim⟩
  choose f hf using choose_x
  exact (h f).mono hf

/-- Convergence uniformly over admissible hot prices. We pass a place
explicitly to ensure the family is nonempty at every temperature. -/
theorem Sale.expands [Rot.InvariantPF] {K : NF} {v : K.Pl} {D E : Pouch v.1 A}
    (h : Sale D E H z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in divF, ∀ P : Rot.Hot v.1 t,
      |((Silk.cross H (D t) (E t)).dev.price P.rate.P).toReal -
        H * Real.log (Nat.card A) - z| < ε := by
  let := hot_nonempty v
  refine eventually_all fun P => ((h.tendsto P).eventually (Metric.ball_mem_nhds _ hε)).mono ?_
  intro t ht
  simpa only [Metric.mem_ball, ask_fusion, Real.dist_eq] using ht

end OAI.NumberTheory.BSD.C02.Tent

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Bell

/-- Render a collection of digits in one pouch (no need for rotation
or rescaling here). -/
theorem caption_digits [Timbre] [RunFacts] [Synthesis] {p : Nat.Primes}
    {A : Slot} {ι X : Type} [Fintype ι]
    {f : A → X} (hinj : Function.Injective f)
    (y : ι → A → Ainf p) (k : ι → ℕ) {u : ι → ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ i, IsTent B (u i)) (r : ℝ) :
    ∃ D : Pouch p A, D.Fits B ∧ ∀ x,
      Caption D x (hold p x f + ∑ i, digit x (y i) (k i) (fun q => u i q.fst)) r := by
  have h : Plays p A B 1
      (fun d R x => ∑ i, digit x (y i) (k i) (wave (u i) d R)) :=
    Plays.sum (fun i => Synthesis.can_digit A (y i) (k i) hb zero_le_one (hu i)) hb _
  obtain ⟨D,fit,eq⟩ := Can.reward h r
  refine ⟨D,fit,fun x => ⟨?_, .inl (Cart.hold_id hinj).gives⟩⟩
  have e (i : ι) : wave (u i) 1 ident = (fun q => u i q.fst) :=
    funext fun _ => one_mul _
  rw [Cart.run_add,(Cart.hold_id hinj).eq,Cart.run_hold]
  have pose : Pouch.pose D 1 ident x = fun t => (D t).send (· + x) :=
    funext fun t => by rw [Pouch.pose,Silk.dilate_one]; rfl
  simpa only [Pouch.bell,pose,e,one_mul] using!
    eq 1 zero_le_one le_rfl ident x

end OAI.NumberTheory.BSD.C02.Tent
