module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic

/-!
# Lengths localized at scalar depth events

See also [lengths at literal places](../H/Place.lean). Here we need
lengths already over the stabilized lattice and without choosing
a specific place; this will allow probing the joint depth readings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory H Filter Topology

universe u
variable {A : Arith.{u}}

namespace Realm

variable {X : A.C} {a b c : Realm X}

def Accounts (a b : Realm X) : Prop := wt (a ⊔ b) = wt b

lemma Accounts.gle (h : Accounts a b) : GLE a b (gap a b) := ⟨h,le_rfl⟩

lemma Accounts.left (h : Accounts a b) (k : c ≤ a) : Accounts c b :=
  (h.gle.mono k le_rfl).fin

lemma Accounts.right (h : Accounts a b) (k : b ≤ c) : Accounts a c :=
  (h.gle.mono le_rfl k).fin

lemma nested_accounts (k : b ≤ a) (h : wt b = wt a) : Accounts a b := by
  rwa [Accounts,sup_eq_left.mpr k,eq_comm]

lemma nested_gap (k : b ≤ a) : gap a b = valn a - valn b := by
  rw [gap,sup_eq_left.mpr k]

variable [Bundle X] {s t : Ray A}

def duty (s : Ray A) (a b : Realm X) : ℝ := gap a (b ⊔ slide s a)

lemma gle_duty (s : Ray A) (a b : Realm X) : GLE a (b ⊔ slide s a) (duty s a b) :=
  ((nested_accounts (slide_le s a) (wt_slide ..)).right le_sup_right).gle

lemma duty_nonneg (s : Ray A) (a b : Realm X) : 0 ≤ duty s a b :=
  (gle_duty s a b).nonneg

lemma duty_mono (le : s ≤ t) (a b : Realm X) : duty s a b ≤ duty t a b :=
  ((gle_duty t a b).mono le_rfl (sup_le_sup le_rfl (slide_anti _ le))).le

lemma duty_le (s : Ray A) (h : Accounts a b) : duty s a b ≤ gap a b :=
  (h.gle.mono le_rfl le_sup_left).le

lemma duty_balance (s : Ray A) (a b : Realm X) :
    duty s a b + gap (slide s a) b = gap a b := by
  rw [duty,gap,sup_comm b,← sup_assoc,sup_eq_left.mpr (slide_le ..),gap,gap]
  ring

lemma duty_lip (s : Ray A) (a : Realm X) {r : ℝ} (h : GLE b c r) :
    duty s a c ≤ duty s a b + r :=
  ((gle_duty s a b).trans (h.sup_right _)).le

lemma duty_shuttle (s : Ray A) (a b : Realm X) :
    duty s (a ⊔ b) b = duty s a (a ⊓ b) := by
  rw [duty,duty,slide_sup,sup_comm (slide _ _), ← sup_assoc,
    sup_eq_left.mpr (slide_le _ b), inf_comm, sup_comm (b ⊓ a),
    ← sup_inf_assoc_of_le b (slide_le ..), sup_comm (slide _ _)]
  let d := b ⊔ slide s a
  change gap (a ⊔ b) d = gap a (d ⊓ a)
  rw [gap,gap,sup_assoc,sup_eq_right.mpr (show b ≤ d from le_sup_left),
    sup_eq_left.mpr (show d ⊓ a ≤ a from inf_le_right), sup_comm]
  linarith [valn_modular d a]

lemma duty_chain (s : Ray A) (le : b ≤ a) (c : Realm X) :
    duty s a c ≤ duty s a b + duty s b c := by
  refine ((gle_duty s a b).trans ?_).le
  have h := (gle_duty s b c).mono le_rfl (sup_le_sup le_rfl (slide_mono s le))
  simpa [sup_assoc] using h.sup_right (slide s a)

lemma chain_duty (hs : 0 ≤ s) (ba : b ≤ a) (cb : c ≤ b) (h : Accounts a c) :
    duty s a b + duty s b c ≤ duty (s+s) a c := by
  have h₁ := ((h.right cb).left (slide_le s a)).gle.slide s
  rw [← add_slide hs hs] at h₁
  have h₂ := (h.left ((slide_le s b).trans ba)).gle
  have ht : gap a c = gap a b + gap b c := by
    rw [nested_gap (cb.trans ba),nested_gap ba,nested_gap cb]; ring
  linarith [(h₁.trans h₂).le,duty_balance s a b,duty_balance s b c,duty_balance (s+s) a c]

def lens (s : Ray A) (a b : Realm X) : ℝ := ⨆ n : ℕ, duty (n • s) a b

lemma lens_nonneg (s : Ray A) (a b : Realm X) : 0 ≤ lens s a b :=
  Real.iSup_nonneg fun _ => duty_nonneg ..

lemma lens_le (s : Ray A) (h : Accounts a b) : lens s a b ≤ gap a b :=
  ciSup_le fun _ => duty_le _ h

lemma duty_bdd (s : Ray A) (h : Accounts a b) :
    BddAbove (Set.range fun n : ℕ => duty (n • s) a b) :=
  ⟨gap a b, Set.forall_mem_range.mpr fun _ => duty_le _ h⟩

lemma duty_len (s : Ray A) (h : Accounts a b) (n : ℕ) :
    duty (n • s) a b ≤ lens s a b :=
  le_ciSup (duty_bdd s h) n

lemma tendsto_lens (hs : 0 ≤ s) (h : Accounts a b) :
    Tendsto (fun n : ℕ => duty (n • s) a b) atTop (𝓝 (lens s a b)) :=
  tendsto_atTop_ciSup (fun _ _ le => duty_mono (nsmul_le_nsmul_left hs le) _ _) (duty_bdd s h)

lemma lens_lip (s : Ray A) (h : Accounts a b) {r : ℝ} (le : GLE b c r) :
    lens s a c ≤ lens s a b + r :=
  ciSup_le fun n => (duty_lip _ _ le).trans (add_le_add (duty_len s h n) le_rfl)

lemma lens_chain (hs : 0 ≤ s) (ba : b ≤ a) (cb : c ≤ b) (h : Accounts a c) :
    lens s a c = lens s a b + lens s b c := by
  have ab := h.right cb
  have bc := h.left ba
  refine le_antisymm (ciSup_le fun n => (duty_chain _ ba c).trans
    (add_le_add (duty_len _ ab n) (duty_len _ bc n))) ?_
  apply le_of_tendsto ((tendsto_lens hs ab).add (tendsto_lens hs bc))
  exact Eventually.of_forall fun n => (chain_duty (nsmul_nonneg hs n) ba cb h).trans
    (by rw [← add_nsmul]; exact duty_len _ h _)

lemma lens_filtration (hs : 0 ≤ s) (ba : b ≤ a) (ca : c ≤ a) (h : Accounts a c) :
    lens s a c = lens s a (b ⊔ c) + lens s b (b ⊓ c) := by
  rw [lens_chain hs (sup_le ba ca) le_sup_right h]
  simp only [lens,duty_shuttle]

lemma duty_coin [Shifts A] {F : Level} (v : Place F) {u : ℝ} (hu : 0 ≤ u)
    (a b : Subobject X) :
    duty (u • coin A F v) (orig a) (orig b) = (A.shiftAt F v u).redGap a b := by
  rw [duty,coin_slide _ hu,← orig_sup, gap_orig, Depth.redGap]

lemma lens_coin [Shifts A] {F : Level} (v : Place F) {a b : Subobject X}
    (h : liftCut a ≤ liftCut b) :
    lens (coin A F v) (orig a) (orig b) = (A.shiftAt F v).localGap a b := by
  have h' : Accounts (orig a) (orig b) := by
    simp only [Accounts,← orig_sup,wt_orig,vol,← size_liftCut,liftCut_sup,sup_eq_right.mpr h]
  exact tendsto_nhds_unique (tendsto_lens (coin_nonneg ..) h')
    (((Shift.tendsto_localGap _ h).comp tendsto_natCast_atTop_atTop).congr fun n => by
      rw [← Nat.cast_smul_eq_nsmul ℝ,duty_coin v (Nat.cast_nonneg _)]; rfl)

end Realm

open Realm Tape

lemma Mark.accounts {X : A.C} [Bundle X] {b a x : Realm X} {m p : ℝ}
    (h : Mark b a x m p) : Accounts b x := nested_accounts h.above h.full

lemma Mark.gap_eq {X : A.C} [Bundle X] {b a x : Realm X} {m p : ℝ}
    (h : Mark b a x m p) : gap b x = p := (nested_gap h.above).trans h.price

lemma Mark.duty_band {X : A.C} [Bundle X] {b a x : Realm X} {m p : ℝ}
    (h : Mark b a x m p) {s t : Ray A} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    duty t b (a ⊔ slide s b) = m * cost (s ⊓ t) := by
  rw [duty,sup_assoc,← inf_slide]
  exact (h.band (le_inf hs ht)).gap_eq

variable [Shifts A] (T : Tape A) [T.Good]
variable {F : Level} {w : ℝ} {P Q R S D : Rx} {s : Ray A}

def event (s : Ray A) (w : ℝ) (D P Q : Rx) :=
  lens s (L T w D) (orig (T.sumKernel w D P Q))

lemma event_symm (s : Ray A) (w : ℝ) (D P Q : Rx) :
    event T s w D P Q = event T s w D Q P := by rw [event,sumKernel_comm]; rfl

lemma event_nonneg (s : Ray A) (w : ℝ) (D P Q : Rx) :
    0 ≤ event T s w D P Q := lens_nonneg ..

variable [H.Good A] [T.Detection]

lemma event_coin (h : Square F w D P Q) (v : Place F) :
    event T (coin A F v) w D P Q = T.placeLen w D P Q v :=
  lens_coin v (h.full T)

lemma event_le (h : Square F w D P Q) (s : Ray A) :
    event T s w D P Q ≤ P.contact Q :=
  (lens_le s (mark T h).accounts).trans_eq (mark T h).gap_eq

lemma event_mono (h : Square F w D P Q) (k : Square F w D R S)
    (r : R ≤ P) (u : S ≤ Q) (s : Ray A) :
    event T s w D R S ≤ event T s w D P Q ∧
    R.contact S - event T s w D R S ≤ P.contact Q - event T s w D P Q := by
  let m := mark T h
  let m' := mark T k
  have le := orig_mono (h.sum_anti T k r u)
  refine ⟨(lens_lip s m.accounts (GLE.of_le le)).trans_eq (add_zero _), ?_⟩
  unfold event
  suffices g : GLE (orig (T.sumKernel w D R S)) (orig (T.sumKernel w D P Q))
      (P.contact Q - R.contact S) by
    linarith [lens_lip s m'.accounts g]
  rw [gle_nested le,m.full,m'.full]
  exact ⟨rfl, by linarith [m.price,m'.price]⟩

lemma event_add (hs : 0 ≤ s) (h : Square F w D (P+R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    event T s w D (P+R) Q = event T s w D P Q + event T s w (D+P) R Q := by
  unfold event L
  rw [← h.sum_first T hp hr, ← h.sum_second T hp hr,orig_sup,orig_inf]
  exact lens_filtration hs (orig_mono ((h.first hp hr).le_left T))
    (mark T h).above (mark T h).accounts

/-! ### Fatou assembly on thin slats -/

open _root_.MeasureTheory MeasureTheory Rx

variable {d p p' : Profile}

/-- Nonnegative charge for contact squares, at fixed opponent.
Both event length and the remainder qualify. -/
structure Charge (F : Level) (w : ℝ) (Q : Rx) where
  f : Rx → Rx → ℝ
  nn {D P : Rx} : Square F w D P Q → 0 ≤ f D P
  add {D P R : Rx} : Square F w D (P+R) Q → P.Reg F → R.Reg F →
    f D (P+R) = f D P + f (D+P) R
  mono {D P R : Rx} : Square F w D P Q → Square F w D R Q → R ≤ P → f D R ≤ f D P

def eventCharge (F : Level) (w : ℝ) (Q : Rx) (hs : 0 ≤ s) : Charge F w Q where
  f D P := event T s w D P Q
  nn _ := event_nonneg ..
  add := event_add T hs
  mono h k le := (event_mono T h k le le_rfl s).1

def remainderCharge (F : Level) (w : ℝ) (Q : Rx) (hs : 0 ≤ s) : Charge F w Q where
  f D P := P.contact Q - event T s w D P Q
  nn h := sub_nonneg.mpr (event_le T h _)
  add h hp hr := by
    rw [event_add T hs h hp hr, Rx.contact_add_left hp.reg.bv hr.reg.bv h.right.reg.bv]
    ring
  mono h k le := (event_mono T h k le le_rfl s).2

namespace Charge

variable (C : Charge F w Q) {δ : ℝ}

def Floor (δ : ℝ) (x : F.Time) (c : ℝ) : Prop :=
  ∀ ⦃d p⦄, Square F w (ofSeam d) (ofSeam p) Q → Thin p x δ →
    p.mu * c ≤ C.f (ofSeam d) (ofSeam p)

def Bound (δ : ℝ) (p : Profile) (r : ℝ) : Prop :=
  ∃ f : F.Time → ℝ, 0 ≤ f ∧ Integrable f ∧ (∫ x, f x) ≤ r ∧
    ∀ᵐ x, ∀ c, C.Floor δ x c → p.down F x * c ≤ f x

structure Covered (δ : ℝ) (p : Profile) : Prop where
  reg : p.Regular F
  ok ⦃d : Profile⦄ : Square F w (ofSeam d) (ofSeam p) Q →
    C.Bound δ p (C.f (ofSeam d) (ofSeam p))

lemma zeroBound {r} (hr : 0 ≤ r) (hp : p.down F =ᵐ[volume] 0) :
    C.Bound δ p r :=
  ⟨0,le_rfl,integrable_zero _ _ _,by simpa,hp.mono fun x hx c _ => by simp [hx]⟩

lemma zeroCovered : C.Covered δ 0 :=
  ⟨.zero, fun _ h => zeroBound C (C.nn h) .rfl⟩

variable {C}

lemma Covered.add (hp : C.Covered δ p) (hq : C.Covered δ p') :
    C.Covered δ (p+p') := by
  refine ⟨hp.reg.add hq.reg, fun d h => ?_⟩
  rw [ofSeam_add] at h ⊢
  have r := Reg.ofSeam hp.reg
  have r' := Reg.ofSeam hq.reg
  obtain ⟨f,n,i,l,hf⟩ := hp.ok (h.first r r')
  have s := h.second r r'
  rw [← ofSeam_add] at s
  obtain ⟨g,m,j,l',hg⟩ := hq.ok s
  rw [C.add h r r',← ofSeam_add]
  refine ⟨f+g,add_nonneg n m,i.add j,(integral_add i j).trans_le (add_le_add l l'),?_⟩
  filter_upwards [hf,hg] with x hf hg c hc
  change (p.down F x + p'.down F x) * _ ≤ _
  rw [add_mul]
  exact add_le_add (hf c hc) (hg c hc)

variable (C)

lemma covered_of_thin (hp : p.Regular F)
    (small : ∀ x, p.down F x ≠ 0 → Thin p x δ) :
    C.Covered δ p := by
  refine ⟨hp,fun d h => ?_⟩
  have nn (x) : 0 ≤ p.down F x := hp.nonneg _
  have i := p.integrable_down F
  rcases (Profile.mu_nonneg hp.nonneg).eq_or_lt with e | pos
  · rw [hp.atLevel.mu_eq] at e
    exact C.zeroBound (C.nn h) ((integral_eq_zero_iff_of_nonneg nn i).mp e.symm)
  refine ⟨fun x => p.down F x * (C.f (ofSeam d) (ofSeam p) / p.mu),
    fun x => mul_nonneg (nn x) (div_nonneg (C.nn h) pos.le),i.mul_const _,?_,?_⟩
  · rw [integral_mul_const,← hp.atLevel.mu_eq,mul_div_cancel₀ _ pos.ne']
  refine .of_forall fun x c hc => ?_
  by_cases ne : p.down F x = 0
  · simp [ne]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' pos).mpr (hc h (small x ne))) (nn x)

lemma slat {I : Strip F} {a : ℝ} (ha : 0 ≤ a) (pos : 0 < δ) (fit : I.b - I.a ≤ δ) :
    C.Covered δ (a • I.slat) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (a/δ)
  have nz : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let b := a/n
  have lo : 0 ≤ b := by unfold b; positivity
  have hi : b ≤ δ := (div_le_iff₀ nz).mpr ((div_lt_iff₀' pos).mp hn).le
  have hp := I.regular.smul lo
  have h : C.Covered δ (b • I.slat) := by
    apply C.covered_of_thin hp
    intro x hx
    have core {x} (k : (b • I.slat).down F x ≠ 0) : x ∈ I.core :=
      by_contra fun ne => k (by simp [Strip.slat_down,ne])
    refine ⟨⟨hp,fun y => ?_⟩,?_⟩
    · simp only [Profile.down_smul, Strip.slat_down]
      split; simpa; simpa using pos.le
    intro y hy
    obtain ⟨⟨_,_⟩,g⟩ := core hx
    obtain ⟨⟨_,_⟩,g'⟩ := core hy
    exact (tube_iff_mem ..).mpr ⟨abs_le.mpr (by constructor <;> linarith),g'.trans g.symm⟩
  have times (m : ℕ) : C.Covered δ (m • (b • I.slat)) := by
    induction m with
    | zero => rw [zero_smul]; exact C.zeroCovered
    | succ m ih => rw [succ_nsmul]; exact ih.add h
  have := times n
  rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul, show n*b = a from mul_div_cancel₀ _ nz.ne'] at this

lemma cuts {G : Fence} (pos : 0 < δ) (fine : G.Fine δ)
    (hp : p.Regular F) (k : G.Cuts p) : C.Covered δ p := by
  obtain ⟨s,a,g,t⟩ := Fence.panels k hp
  let q := ∑ I ∈ s, a I • I.slat
  have cov : C.Covered δ q :=
    Finset.sum_induction _ _ (fun _ _ => Covered.add) C.zeroCovered
      (fun I hi => C.slat (g I hi).2.1.le pos (fine.gap (g I hi).1))
  simp only [Strip.panel,← ofSeam_sum] at t
  change (ofSeam p).Trim (ofSeam q) at t
  have ae : q.down F =ᵐ[volume] p.down F := by
    have i := p.integrable_down F
    have j := q.integrable_down F
    have z : (∫ x, (p.down F - q.down F) x) = 0 := by
      rw [integral_sub' i j, ← hp.atLevel.mu_eq, ← cov.reg.atLevel.mu_eq]
      exact sub_eq_zero.mpr (integral_congr_ae t.ae.symm)
    have e := (integral_eq_zero_iff_of_nonneg
      (fun x => sub_nonneg.mpr (t.le.1 _)) (i.sub j)).mp z
    exact e.mono fun _ h => (sub_eq_zero.mp h).symm
  refine ⟨hp,fun d h => ?_⟩
  have k' := h.smaller (.ofSeam cov.reg) h.right t.le le_rfl
  obtain ⟨f,n,i,l,hf⟩ := cov.ok k'
  refine ⟨f,n,i,l.trans (C.mono h k' t.le),?_⟩
  filter_upwards [hf,ae] with x hx e
  rwa [← e]

/-- Fatou lower estimate obtained by decorating thin step pieces
with their price per unit mass. -/
lemma lower {a : F.Time → ℝ} (h : Square F w (ofSeam d) (ofSeam p) Q)
    (i : Integrable (fun x => p.down F x * a x))
    (density : ∀ᵐ x, 0 < p.down F x → ∀ c < a x, ∀ᶠ δ in 𝓝[>] 0, C.Floor δ x c) :
    (∫ x, p.down F x * a x) ≤ C.f (ofSeam d) (ofSeam p) := by
  let G := Fence.dyadic zero_lt_one
  let q n := (G n).lower p
  let δ (n : ℕ) := (1 : ℝ) / 2^n
  have pos n : 0 < δ n := by unfold δ; positivity
  have lim : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
       .of_forall pos⟩
  have hp : p.Regular F := h.left.reg
  have app n : C.Bound (δ n) (q n) (C.f (ofSeam d) (ofSeam p)) := by
    have cov := C.cuts (pos n) (Fence.fine_dyadic zero_lt_one n) ((G n).lower_reg hp)
      ((G n).cuts_lower hp.lsc)
    have le : ofSeam (q n) ≤ ofSeam p := ⟨(G n).lower_le hp.lsc,le_rfl⟩
    have k := h.smaller (.ofSeam cov.reg) h.right le le_rfl
    obtain ⟨f,e,j,l,s⟩ := cov.ok k
    exact ⟨f,e,j,l.trans (C.mono h k le),s⟩
  choose f nn j l s using app
  refine le_of_tendsto
    (tendsto_integral_of_dominated_convergence _
      (fun n => (i.inf (j n)).aestronglyMeasurable) i.norm ?_ ?_)
    (.of_forall fun n => (integral_mono (i.inf (j n)) (j n) inf_le_right).trans (l n))
  · refine fun n => .of_forall fun x => ?_
    rw [Pi.inf_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans (nn n x)),
      (min_le_left _ _).trans (le_abs_self _)⟩
  · filter_upwards [density, ae_all_iff.mpr s] with x hx sx
    refine tendsto_order.mpr ⟨fun b hb => ?_,fun _ ht => .of_forall fun n =>
      lt_of_le_of_lt (min_le_left _ _) ht⟩
    rcases (show 0 ≤ p.down F x from hp.nonneg _).eq_or_lt with hz|hn
    · apply Eventually.of_forall
      refine fun n => lt_min hb (lt_of_lt_of_le ?_ (nn n x))
      rwa [← hz,zero_mul] at hb
    obtain ⟨c,bc,ca⟩ := exists_between ((div_lt_iff₀' hn).mpr hb)
    have t : Tendsto (fun n => (q n).down F x) atTop (𝓝 (p.down F x)) :=
      Fence.tendsto_lower _ hp.lsc _
    filter_upwards [lim.eventually (hx hn c ca),
      (t.mul_const c).eventually (lt_mem_nhds ((div_lt_iff₀' hn).mp bc))]
      with n h lo using lt_min hb (lo.trans_le (sx n c h))

end Charge

/-! ### Event inversion -/

variable {ρ : Measure F.Time} {q : Profile} {x : F.Time}

/-- The component of displacement over a depth event. -/
structure Selects (s : Ray A) (ρ : Measure F.Time) : Prop where
  nn : 0 ≤ s
  part : ρ ≤ gammaTotal F
  lim {f} : High f →
    Tendsto (fun n : ℕ => cost (depth T f ⊓ n • s)) atTop (𝓝 (∫ y, f y ∂ρ))

namespace Selects

variable {T} (sel : Selects T s ρ)
include sel

lemma band {X : A.C} [Bundle X] {b a z : Realm X} {m c : ℝ} (h : Mark b a z m c)
    (k : Center q x) :
    lens s b (a ⊔ slide (depth T (view q x)) b) = m * pred ρ q x := by
  have nn := depth_nn T k.high
  exact tendsto_nhds_unique (tendsto_lens sel.nn (h.band nn).accounts)
    (((sel.lim k.high).const_mul _).congr fun _ =>
      (h.duty_band nn (nsmul_nonneg sel.nn _)).symm)

lemma thin (k : Center q x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃d p⦄, Square F w (ofSeam d) (ofSeam p) (ofSeam q) → Thin p x δ →
      |event T s w (ofSeam d) (ofSeam p) (ofSeam q) - p.mu * pred ρ q x| ≤ p.mu * ε := by
  filter_upwards [shrink T k he] with δ sh d p h th
  have m := mark T h
  rw [← ofSeam_add,seam_sum,mu_ofSeam] at m
  have b := m.band (depth_nn T k.high)
  have wide : (d+p+q).mu < w := by
    rw [← mu_ofSeam,ofSeam_add,ofSeam_add]
    exact h.wide
  obtain ⟨u,v⟩ := sh p th h.prior.reg wide
  rw [event,seam_sum, ← sel.band m k, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (lens_lip s b.accounts v),
    sub_le_iff_le_add'.mpr (lens_lip s m.accounts u)⟩

lemma formula (h : Square F w (ofSeam d) (ofSeam p) (ofSeam q)) :
    event T s w (ofSeam d) (ofSeam p) (ofSeam q) = bill ρ p q := by
  have hp : p.Regular F := h.left.reg
  have hq : q.Regular F := h.right.reg
  have sep : p ⊓ q = 0 := congrArg Rx.seam h.apart
  have ae := ae_center hp hq sep
  have i := pred_slot hp hq sep sel.part
  have j := pred_slot hp hq sep le_rfl
  refine le_antisymm ?_ ?_
  · suffices t : bill (gammaTotal F) p q - bill ρ p q ≤
        (remainderCharge T F w (ofSeam q) sel.nn).f (ofSeam d) (ofSeam p) by
      simp only [remainderCharge, bill_total hp hq sep,seam_contact] at t
      linarith only [t]
    rw [bill,bill,← integral_sub j i]
    simp_rw [← mul_sub]
    refine Charge.lower (a := fun x => pred (gammaTotal F) q x - pred ρ q x) _ h
      (by simp only [mul_sub]; exact j.sub i) ?_
    filter_upwards [ae] with x hx pos c hc
    have k := hx pos
    filter_upwards [sel.thin (w := w) k (half_pos (sub_pos.mpr hc)),
      k.price_total (half_pos (sub_pos.mpr hc))] with δ h₁ h₂ d p h th
    simp only [remainderCharge,seam_contact]
    linarith only [(abs_le.mp (h₁ h th)).2, (abs_le.mp (h₂ p th)).1]
  · exact (eventCharge T F w (ofSeam q) sel.nn).lower h i
      (ae.mono fun x hx pos c hc => (sel.thin (w := w) (hx pos) (sub_pos.mpr hc)).mono
        fun δ hp _ _ h th => by
          simp only [eventCharge]
          linarith only [(abs_le.mp (hp h th)).1])

lemma inv : reverse ρ = ρ := by
  refine inversion sel.part fun p q hp hq sep => ?_
  obtain ⟨w,wide⟩ := exists_gt (p+q).mu
  have h := seam_square (w := w) .zero hp hq sep (by rwa [zero_add])
  rw [← sel.formula h, ← sel.formula h.symm,event_symm]

end Selects

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
