module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Play
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry

/-! Mass, transport and sparsity penalty for twists. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real

variable {P R K : Type} {page : P → R} {s : Scene P}

namespace Plan
open Fintype

variable (A : Plan page s) (L : A.J → ℕ)

def mass := ∑ j, ∑ _ : A.B j, (L j : ℝ)

def bits := ∑ j, ∑ _ : A.B j, (1 + log (L j + 1))

def penalty := log (card A.W) + card s.U * A.bits L

lemma mass_nonneg : 0 ≤ A.mass L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma bits_nonneg : 0 ≤ A.bits L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg zero_le_one (log_nonneg (by simp))

lemma wins : 0 ≤ log (card A.W) :=
  log_nonneg (by exact_mod_cast Fintype.card_pos (α := A.W))

lemma unit : (1:ℝ) ≤ card s.U := by exact_mod_cast Fintype.card_pos (α := s.U)

lemma penalty_ge_log : log (card A.W) ≤ A.penalty L :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (A.bits_nonneg L))

lemma penalty_nonneg : 0 ≤ A.penalty L :=
  A.wins.trans (A.penalty_ge_log L)

lemma penalty_ge : card s.U * A.bits L ≤ A.penalty L :=
  le_add_of_nonneg_left A.wins

lemma penalty_ge_bits : A.bits L ≤ A.penalty L :=
  (le_mul_of_one_le_left (A.bits_nonneg L) unit).trans (A.penalty_ge L)

lemma penalty_mono {L L' : A.J → ℕ} (h : ∀ j, L j ≤ L' j) :
    A.penalty L ≤ A.penalty L' := by
  unfold penalty bits
  gcongr
  exact h _

lemma short_mass {M : A.J → ℕ} (n : ℕ) (h : ∀ j, M j ≤ n) :
    A.mass M ≤ n * A.penalty L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.penalty_ge_bits L)
    (Nat.cast_nonneg n))
  unfold bits
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun _ _ =>
    (Nat.cast_le.mpr (h j)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (log_nonneg (by simp))))

variable [Field K]

lemma dispatch (F : TF P K) (t : Ten P K) (o : P) {r : ℝ}
    (h : ∀ i, F.logVal (t.val i) ≤ (r : WithBot ℝ))
    {D : Type} [Fintype D] (alph : D → Type) [∀ d, Finite (alph d)] (p : D → P)
    (f : t.I → (d : D) → alph d) (hf : Function.Injective f)
    (hm : t.fmt.Morph (Format.legs p) f) :
    F t ≤ ((r + ∑ d, F.dist o (p d) * log (Nat.card (alph d)) : ℝ) : WithBot ℝ) := by
  rw [WithBot.coe_add, ← finsum_eq_sum_of_fintype]
  refine (F.teleport (f := Format.leg o t.I) (x := fun _ => o) f hf
    (fun _ _ _ he _ e => by rw [he e]) hm t.val).trans (add_le_add ?_ le_rfl)
  simpa only [F.width_singleton, zero_mul, WithBot.coe_zero, add_zero] using!
    F.entry_bound (s := {o}) ((Box.leg o t.I).tensor t.val)
      (Format.leg_on (Finset.mem_singleton_self o) _) h

lemma val_prod_le (l : LogVal K) {I : Type} (s' : Finset I) (x : I → K) (r : I → ℝ)
    (h : ∀ i, l (x i) ≤ (r i : WithBot ℝ)) :
    l (∏ i ∈ s', x i) ≤ ((∑ i ∈ s', r i : ℝ) : WithBot ℝ) := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, l.map_mul, Finset.sum_insert hi, WithBot.coe_add]
    exact add_le_add (h i) ih

lemma twist_entry (l : LogVal K) (t : Ten P K) {r : ℝ}
    (h : ∀ i, l (t.val i) ≤ (r : WithBot ℝ)) (x) :
    l ((A.twist L t).val x) ≤ ((A.mass L*r : ℝ) : WithBot ℝ) := by
  unfold twist
  rw [film_val]
  simp only [mass, Finset.sum_mul]
  refine val_prod_le _ _ _ _ (fun j => val_prod_le _ _ _ _ (fun _ => ?_))
  rw [Ten.pow_val, show (L j : ℝ)*r = ∑ _ : Fin (L j), r by simp]
  exact val_prod_le _ _ _ _ (fun _ => h _)

lemma transmit (F : TF s.Q K) (t : Ten P K) {r : ℝ}
    (h : ∀ i, F.logVal (t.val i) ≤ (r : WithBot ℝ)) {s₀} (ht : t.On s₀)
    (o : s.Q) (rad : P → ℝ) (hb : ∀ j p, p ∈ s₀ → F.dist o (A.f j p) ≤ rad p) :
    F (A.twist L t) ≤
    ((A.mass L * (r + ∑ p : s₀, rad p * t.rate p) +
      F.dist o s.o * log (card A.W) : ℝ) : WithBot ℝ) := by
  let D := Σ j, A.B j × Fin (L j) × s₀
  let alph (d : Option D) := d.elim A.W (fun a => t.alphabet a.2.2.2)
  let point (d : Option D) := d.elim s.o (fun a => A.f a.1 a.2.2.2)
  have : ∀ d, Finite (alph d) := by
    rintro (_|d)
    · exact inferInstanceAs (Finite A.W)
    · exact inferInstanceAs (Finite (t.alphabet d.2.2.2))
  let code (x : (A.twist L t).I) : (d : Option D) → alph d
    | none => x.1
    | some d => t.coord d.2.2.2 (x.2 d.1 d.2.1 d.2.2.1)
  refine (dispatch F _ o (A.twist_entry L F.logVal t h) alph point code
    ?inj ?morph).trans (WithBot.coe_le_coe.mpr ?_)
  case inj =>
    intro x y e
    exact Prod.ext (congrFun e none) (funext fun j => funext fun b => funext fun k =>
      Format.On.inject ht (funext fun p => congrFun e (some ⟨j,b,k,p⟩)))
  case morph =>
    rintro q x y h (_ | ⟨j,b,k,p⟩) e
    · exact h.1 e
    · exact Box.coord_eq.mpr (h.2 j b p e k)
  rw [sum_option, mul_add, add_assoc, add_comm (A.mass L * ∑ p : s₀, rad p * t.rate p)]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · simp [alph,point,Nat.card_eq_fintype_card]
  · rw [sum_sigma]
    simp only [mass, Finset.sum_mul, sum_prod_type]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => ?_
    let c := ∑ p : s₀, rad p * t.rate p
    rw [show (L j : ℝ)*c = ∑ _ : Fin (L j), c by simp]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hb j p p.property) (t.rate_nonneg p)

lemma single_page (F : TF s.Q K) {t : Ten P K} {s₀} (ht : t.On s₀)
    (i : R) (hs : ∀ p ∈ s₀, page p = i) {r : ℝ}
    (h : ∀ j, F (t.push (A.f j)) = (r : WithBot ℝ)) :
    F (A.twist L t) = ((A.mass L*r : ℝ) : WithBot ℝ) ∧
    ∀ u, F (A.twist L (t*u)) =
      ((A.mass L*r : ℝ) : WithBot ℝ) + F (A.twist L u) := by
  let t' j := t ^ L j
  have cost : F (A.plain t') = ((A.mass L*r : ℝ) : WithBot ℝ) := by
    simp only [plain,t',Ten.push_pow,F.pi,F.pow,h,finsum_eq_sum_of_fintype,
      mass,Finset.sum_mul,WithBot.coe_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← nsmul_eq_mul, WithBot.coe_nsmul]
  have same := A.film_const i hs (t := t') (fun j => Box.On.pow ht _)
  rw [← cost]
  refine ⟨A.film_plain F same, fun u => ?_⟩
  rw [twist_mul]
  exact A.film_mul F same _

/-- One job, one bundle. -/
def blank (page : P → R) (s : Scene P) : Plan page s where
  W := Unit
  J := Unit
  label _ := Classical.ofNonempty
  B _ := Unit
  perm _ _ _ := Equiv.refl _

open Filter Topology

lemma large (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * (1 + log (n + 1)) ≤ ε*n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h₂ : Tendsto (fun n : ℕ => log (n + 1)/((n : ℝ)+1)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h := ((h₁.add h₂).const_mul c).eventually
    (gt_mem_nhds (show c*(0+0) < ε/2 by simpa))
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  change c * (1/_ + _/_) < _ at hn
  rw [← add_div, ← mul_div_assoc] at hn
  refine (div_lt_iff₀ (by positivity)).mp hn |>.le.trans ?_
  nlinarith [show (1:ℝ) ≤ n from by exact_mod_cast hn']

lemma remove_penalty {a b c : ℝ}
    (h : ∀ (z : Plan page s) (n), z.mass n * a ≤ z.mass n * b + c*z.penalty n) :
    a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,hn,hn'⟩ := ((large (c * card s.U) hε).and (eventually_gt_atTop (0:ℕ))).exists
  have hb : (n:ℝ)*a ≤ n*b + (c * card s.U) * (1 + log (n+1)) := by
    simpa [blank,mass,penalty,bits, mul_assoc] using h (blank page s) (fun _ => n)
  exact le_of_mul_le_mul_left (a := (n:ℝ)) (by linarith) (by positivity)

lemma film_width (F : TF s.Q K) {rad : P → ℝ}
    (hb : ∀ i p, F.dist s.o (s.fold i p) ≤ rad p)
    {b : A.J → Box P} {s₀} (ht : ∀ j, (b j).On s₀) :
    ∃ S, (A.box b).On S ∧ F.width S ≤ card s.U * ∑ p : s₀, rad p := by
  classical
  let d (a : Option (s.U × s₀)) := a.elim s.o (fun z => s.fold z.1 z.2)
  refine ⟨Finset.univ.image d, ?_, ?_⟩
  · exact Box.On.prod
      (Format.leg_on (Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩) _)
      (Box.pi_on fun j => Box.pi_on fun _ =>
        Format.On.map (ht j) (fun p hp => Finset.mem_image.mpr
          ⟨some (A.label j, ⟨p,hp⟩), Finset.mem_univ _, rfl⟩))
  · refine (F.width_image_le _ (fun _ => s.o) d).trans ?_
    have he : Finset.univ.image (fun _ : Option (s.U × s₀) => s.o) = {s.o} := by
      ext; simp; exact eq_comm
    rw [he, F.width_singleton, zero_add, sum_option, show d none = s.o from rfl,
      F.dist_self, zero_add, sum_prod_type]
    trans ∑ _ : s.U, ∑ p : s₀, rad p
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hb i p
    · simp

end Plan

variable {D : Type 1} {scene : D → Scene P}
variable [Field K] {l : LogVal K}

/-- A nonempty system of old functionals, with uniform per-position radius
bounds. -/
structure Market (page : P → R) (scene : D → Scene P) (l : LogVal K) where
  test : (d : D) → TF (scene d).Q K → Prop
  rad : P → ℝ
  witness : ∃ d F, test d F
  val {d F} : test d F → F.logVal = l
  bound {d F} : test d F →
    ∀ i p, F.dist (scene d).o ((scene d).fold i p) ≤ rad p

namespace Market

variable (M : Market page scene l) {t u : Ten P K} {r r' : ℝ}

lemma rad_nonneg (p : P) : 0 ≤ M.rad p := by
  obtain ⟨d,F,hF⟩ := M.witness
  exact (F.dist_nonneg ..).trans (M.bound hF Classical.ofNonempty p)

/-- Cost per copy upper bound up to constant times sparsity penalty. -/
def Cheap (t : Ten P K) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ d F, M.test d F →
    ∀ (A : Plan page (scene d)) (L : A.J → ℕ),
      F (A.twist L t) ≤ ((A.mass L * r + c * A.penalty L : ℝ) : WithBot ℝ)

lemma mono (h : M.Cheap t r) (he : r ≤ r') : M.Cheap t r' := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun d F hF A L => (h d F hF A L).trans (WithBot.coe_le_coe.mpr
    (add_le_add (mul_le_mul_of_nonneg_left he (A.mass_nonneg L)) le_rfl))⟩

lemma restrict (hu : M.Cheap u r) (h : l.Restr t u) : M.Cheap t r := by
  obtain ⟨c,hc,hu⟩ := hu
  refine ⟨c,hc,fun d F hF A L => le_trans ?_ (hu d F hF A L)⟩
  apply A.film_le F; intro
  rw [M.val hF]
  exact h.pow _

lemma mul (ht : M.Cheap t r) (hu : M.Cheap u r') :
    M.Cheap (t*u) (r+r') := by
  obtain ⟨c,hc,ht⟩ := ht
  obtain ⟨b,hb,hu⟩ := hu
  refine ⟨c+b, add_nonneg hc hb, fun d F hF A L =>
    (A.twist_mul_le ..).trans ((add_le_add (ht d F hF A L) (hu d F hF A L)).trans ?_)⟩
  rw [← WithBot.coe_add, mul_add, add_mul, add_add_add_comm]

lemma fare {s₀ : Finset P} (ht : t.On s₀)
    (h : ∀ i, l (t.val i) ≤ (r : WithBot ℝ)) :
    M.Cheap t (r + ∑ p : s₀, M.rad p * t.rate p) := by
  refine ⟨0, le_rfl, fun d F hF A L => ?_⟩
  simpa only [F.dist_self, zero_mul] using
    A.transmit L F t (by rwa [M.val hF]) ht _ M.rad (fun _ _ _ => M.bound hF ..)

lemma finite (t : Ten P K) : ∃ r, M.Cheap t r := by
  let g := fun i => l (t.val i)
  obtain ⟨b,hb⟩ := (Set.finite_range g).bddAbove
  obtain ⟨r,hr⟩ : ∃ r : ℝ, b ≤ (r : WithBot ℝ) := by
    cases b
    · exact ⟨0,bot_le⟩
    · exact ⟨_,le_rfl⟩
  exact ⟨_, M.fare t.on_support (fun i => (hb (Set.mem_range_self i)).trans hr)⟩

lemma scalar [Nonempty P] (x : K) (r : ℝ) :
    M.Cheap (Ten.scalar x) r ↔ l x ≤ (r : WithBot ℝ) := by
  let t := Ten.scalar (P := P) x
  have ht : t.On ∅ := Box.unit_on _
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨d,F,hF⟩ := M.witness
    cases he : l x
    · exact bot_le
    · apply WithBot.coe_le_coe.mpr
      refine Plan.remove_penalty (page := page) (s := scene d) (c := c) fun A L => ?_
      have := h d F hF A L
      rw [(A.single_page L F ht (page Classical.ofNonempty) (by simp) ?_).1] at this
      · exact WithBot.coe_le_coe.mp this
      · intro; simp [t,M.val hF,he]
  · intro h
    simpa using! M.fare ht (fun _ => h)

lemma root (n : ℕ) (hn : 0 < n) (h : M.Cheap (t^n) (n*r)) :
    M.Cheap t r := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨r',c,hc,h'⟩ := M.finite t
  let D₀ := |r'-r|
  have hD : 0 ≤ D₀ := abs_nonneg _
  refine ⟨b+c+n*D₀, by positivity, fun d F hF A L => ?_⟩
  let B j := L j / n
  let C j := L j % n
  have hL (j) : C j + n*B j = L j := Nat.mod_add_div ..
  have hm : A.mass L = A.mass C + n*A.mass B := by
    unfold Plan.mass
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => by
      exact_mod_cast (hL j).symm
  have hcost :
      F (A.twist L t) ≤ F (A.twist C t) + F (A.twist B (t^n)) := by
    refine le_trans ?_ (A.film_mul_le F ..)
    apply le_of_eq
    refine A.film_iso F fun j =>
      (Ten.Iso.ofEq (congrArg (fun k => t^k) (hL j).symm)).trans
        ((Ten.Iso.powAdd ..).trans (.mul (.refl _) (.powMul ..)))
  refine hcost.trans ((add_le_add (h' d F hF A C) (h d F hF A B)).trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe, hm]
  have h₁ : A.penalty C ≤ A.penalty L :=
    A.penalty_mono fun _ => Nat.mod_le ..
  have h₂ : A.penalty B ≤ A.penalty L :=
    A.penalty_mono fun _ => Nat.div_le_self ..
  have h₃ : A.mass C * (r'-r) ≤ n*A.penalty L*D₀ :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (A.mass_nonneg C)).trans
      (mul_le_mul_of_nonneg_right (A.short_mass L n (fun _ => (Nat.mod_lt _ hn).le)) hD)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hb]

end Market
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
