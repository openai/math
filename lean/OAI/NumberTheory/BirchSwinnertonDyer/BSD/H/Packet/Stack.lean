module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Upgrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Pot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Ordinary

@[expose] public section
noncomputable section

/-!
Bit stacks, charging and probing (marker ingredients).
-/

/-!
Sharp gauges for readings clustered about two poles 0,B,
after triangular change. Cost above P log 2 roughly (a/L) log B / 2
on a fat octave. If probing, subtract credit (a/L) c / 2.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Packet

open Real

variable {I A C : Type} [Fintype I]

def pad (Q u b : ℝ) := (log b - u)/2 + 3/Q

/-- Adjusted readings clustered near 0 and b. Log radius u.
This hypothesis certifies a sensor. -/
structure Newton (Q : ℝ) (z : I → A → ℤ) (u : I → ℝ) (b : I → ℕ)
    (bands : I → Band) : Prop where
  one : 1 ≤ Q
  coarse (i) : Q * exp (u i) ≤ b i
  shear : ∃ q : I → I → ℚ, (∀ i j, q i j ≠ 0 → (bands j).a < (bands i).a) ∧
    ∀ i x, ∃ p : ℝ, (p = 0 ∨ p = b i) ∧
      |z i x - (∑ j, (q i j : ℝ) * z j x) - p| +
        ∑ j, |(q i j : ℝ)| * exp (u j) ≤ 2 * exp (u i) / Q

namespace Newton

private lemma pair {Q u b y r p : ℝ} (one : 1 ≤ Q) (h : Q * exp u ≤ b) (hr : 0 ≤ r)
    (hp : p = 0 ∨ p = b)
    (hnear : |y-p| + r ≤ 2 * exp u / Q) :
    (|y| + (exp u + r)) * (|y-b| + (exp u + r)) ≤
      exp (2*(u + pad Q u b)) := by
  have ep := exp_pos u
  have qp : 0 < Q := zero_lt_one.trans_le one
  have eb : exp u ≤ b := (le_mul_of_one_le_left ep.le one).trans h
  have bp : 0 < b := ep.trans_le eb
  have fe : 3/Q + 1 ≤ exp (3/Q) := add_one_le_exp _
  have n : |y-p| + (exp u + r) ≤ exp u * exp (3/Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left fe ep.le)
    rw [mul_add,← mul_div_assoc,mul_one]
    exact (show _ ≤ 2 * exp u / Q + exp u by linarith).trans
      (add_le_add (div_le_div_of_nonneg_right (by linarith) qp.le) le_rfl)
  have far : |y-p| + b + (exp u + r) ≤ b * exp (3/Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left fe bp.le)
    rw [mul_add,← mul_div_assoc,mul_one,← sub_le_iff_le_add,
      le_div_iff₀ qp]
    rw [le_div_iff₀ qp] at hnear
    linarith only [eb,h,hnear]
  have eq : exp (2*(u + pad Q u b)) = (exp u * exp (3/Q)) * (b * exp (3/Q)) := by
    rw [show 2*(u + pad Q u b) = (u+3/Q)+(log b+3/Q) by unfold pad; ring,
      exp_add,exp_add,exp_add,exp_log bp]
  rw [eq]
  rcases hp with rfl|eq
  · rw [sub_zero] at n far
    have : |y-b| ≤ |y| + b := by simpa [abs_of_pos bp] using abs_sub y b
    exact mul_le_mul n ((add_le_add this le_rfl).trans far) (by positivity) (by positivity)
  · rw [eq] at n far
    rw [mul_comm]
    have : |y| ≤ |y-b| + b := by simpa [abs_of_pos bp] using abs_add_le (y-b) b
    exact mul_le_mul n ((add_le_add this le_rfl).trans far) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [Places F]

private lemma rat (σ : IPlace F) (x : ℚ) :
    σ.abs (x : F) = |(x : ℝ)| := by
  apply (Places.infinite_spec σ _).trans
  rw [← NumberField.InfinitePlace.norm_embedding_eq]
  simp

variable {Q : ℝ} {z : I → A → ℤ} {u : I → ℝ} {b : I → ℕ} {bands : I → Band}
  (g : Newton Q z u b bands)

def cert (g : Newton Q z u b bands) : Sensor.Cert (fun i x => (z i x : F)) bands where
  u i _ := u i
  v i _ := pad Q (u i) (b i)
  nonneg i _ := by
    have qp := zero_lt_one.trans_le g.one
    have ep := exp_pos (u i)
    have ub := (le_mul_of_one_le_left ep.le g.one).trans (g.coarse i)
    have lb := (le_log_iff_exp_le (ep.trans_le ub)).mpr ub
    exact add_nonneg (by linarith) (by positivity)
  gauge := by
    obtain ⟨q,tri,w⟩ := g.shear
    refine ⟨fun i j => q i j,fun i => b i,fun i j n => tri i j (by intro e; simp [e] at n),?_⟩
    intro i x σ
    let y : ℚ := z i x - ∑ j, q i j * z j x
    dsimp
    simp only [rat]
    have y0 := rat σ y
    have y1 := rat σ (y - b i)
    unfold y at y0 y1
    push_cast at y0 y1
    rw [y0,y1]
    obtain ⟨p,hp,near⟩ := w i x
    exact pair g.one (g.coarse i) (by positivity) hp near

variable [Finite A]

lemma vanilla (z : I → A → F) (bands : I → Band) :
    Nonempty (Sensor.Cert z bands) := by
  have hw (i) (σ : IPlace F) : ∃ w, ∀ x, σ.abs (z i x) ≤ exp w := by
    obtain ⟨w,hw⟩ := (Set.finite_range (fun x => σ.abs (z i x))).bddAbove
    exact ⟨w,fun x => (hw (Set.mem_range_self x)).trans
      (by linarith [add_one_le_exp w])⟩
  choose w hw using hw
  exact ⟨Sensor.vanilla bands w (fun i x σ => hw i σ x) (fun _ => 0)⟩

open NumberField
open scoped Classical in
def sensor (F : Type) [Field F] [NumberField F] [Places F]
    (g : Newton Q z u b bands) (e : Axis) : Sensor F A where
  I := I
  z i x := z i x
  integral i x (v : FPlace F) := by
    apply (v.norm_le_one_iff _).mpr
    exact v.toPrime.valuation_le_one (⟨(z i x : F),isIntegral_intCast (R := ℤ) _⟩ : 𝓞 F)
  axis := e
  band := bands
  certs bs := if h : bands = bs then h ▸ g.cert else (vanilla _ bs).some

variable (e : Axis)

variable (F) in
lemma coeff (i : I) :
    (g.sensor F e).fee i = u i ∧
    arch ((g.sensor F e).cert.v i) = pad Q (u i) (b i) := by
  simp [Sensor.fee,Sensor.cert,sensor,cert,arch_const]

/-- Potential cost of installing the Newton gauge, with possible probe credit.
`T` bounds a/L uniformly (e.g. one million). -/
lemma pot
    (X : Stock F C) (f : C → A) (r : X.Ready e) {a P T : ℝ} (ha : 0 ≤ a)
    (c L : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hL : ∀ i, 0 < L i) (ratio : ∀ i, a / L i ≤ T)
    (fat : ∀ i, Fat a P (u i - c i) (pad Q (u i) (b i)) (L i) (1/Q) (bands i))
    (hp : T * (∑ i, (|u i|+c i)) ≤ P)
    (ht : let s := g.sensor F e
      (X.install f s).height ≤ X.height + s.charge (X.installTariff f s) -
        ∑ i : I, c i * s.actMinus (X.installTariff f s) i) :
    (X.install f (g.sensor F e)).pot e a P ≤
      X.pot e a P +
        ∑ i, ((a/L i) * ((log (b i) - c i)/2) + P * log 2 + (3*T+1)/Q) := by
  refine (X.pot_install f (g.sensor F e) r ha c hc ht ?_).trans ?_
  · apply le_trans _ hp
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [(g.coeff F e i).1,← mul_div_assoc,mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (abs_nonneg _) (hc i))
    exact (div_le_div_of_nonneg_left ha (hL i) (fat i).left).trans (ratio i)
  · refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    rw [(g.coeff F e i).1,(g.coeff F e i).2]
    apply (fat i).cost.trans
    have hQ := zero_lt_one.trans_le g.one
    unfold pad
    linear_combination mul_le_mul_of_nonneg_right (ratio i) (show 0 ≤ 3/Q by positivity)

end BSD.H.Packet.Newton

/-!
Bit and pad bit sensed as D*bit + pad on a fat octave.

* The pad agrees (even D, above 2).
* When D is a power of 2, the bit can be probed above 2 at the price of another single binary
  sensor (sensing the pad), **credited** for the depth log D
  of the new reading on the octave.

No packet multiplicity here.
-/

namespace BSD.H.Packet

open Real NumberField

variable {F K A B : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {X : Stock F A} {Y : Stock F B} {e : Axis} {g : K →ₐ[ℚ] F}

-- As in Slot.total_weight
variable (F) in
private lemma weights (p : Nat.Primes) :
    ∃ S : Finset (FPlace F), (∀ v ∈ S, v.p = p) ∧ ∑ v ∈ S, wf v = 1 := by
  refine ⟨Finset.univ.map (Function.Embedding.subtype (fun v => v.below ℚ = ratPlace p)),?_,?_⟩
  · intro v hv
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hv
    change v.1.p = p
    rw [← v.1.p_below ℚ,v.2]
    rfl
  · rw [Finset.sum_map]
    change ∑ v : {v : FPlace F // v.below ℚ = ratPlace p},
      (v.1.localDegree : ℝ) / Module.finrank ℚ F = 1
    rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,FPlace.localDegree_rat,one_mul]
    exact div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')

def digit (D : ℕ) (x y : Fin 2) : ℤ := D * x.val + y.val

structure PairTag (X : Stock F A) (e : Axis) (g : K →ₐ[ℚ] F)
    (D : ℕ) (I : Band) (x y : A → Fin 2) : Prop where
  wide : 2 * I.a < I.b
  tag : X.Tagged e g I 1 (fun t => digit D (x t) (y t))

namespace PairTag
variable {D : ℕ} {I : Band} {x y : A → Fin 2} {v : FPlace F}

lemma yields (h : PairTag X e g D I x y) {q : B → A} (k : X.Yields e Y q) :
    PairTag Y e g D I (x ∘ q) (y ∘ q) :=
  ⟨h.wide,h.tag.yields k⟩

lemma agree (h : PairTag X e g D I x y) (r : X.Ready e) (hd : 2 ∣ D) (hv : v.p.val = 2) :
    X.Agree e v y := by
  intro u
  have m := r.agrees_octave h.tag (by rw [hv]; exact_mod_cast h.wide) u
  rw [hv] at m
  unfold digit at m
  obtain ⟨d,rfl⟩ := hd
  push_cast at m
  rw [mul_assoc,mul_assoc] at m
  omega

private lemma cancel (h : PairTag X e g D I x y) (hd : 0 < D)
    (hy : X.Tagged e g I 1 (fun t => (y t).val)) :
    PairTag X e g 0 I x x := by
  refine ⟨h.wide,Stock.Tagged.cancel (c := D) (by exact_mod_cast hd.ne') ?_⟩
  exact (h.tag.sub hy).congr (by intro t _; simp [digit])

private lemma depth (h : PairTag X e g D I x y) (hd : ∃ k : ℕ, D = 2 ^ k)
    (hv : v.p.val = 2) {J : Band} (sub : J.Inside I) (P : Page) :
    Deep (log D) ((X.alg v).pr.proj P (J.cell e)
      (X.mic v (fun t => CPlus.embed v (y t).val))) := by
  rw [← sub_zero ((X.alg v).pr.proj P _ _),
    ← Stock.tagged_one_iff.mp h.tag v P J sub,
    ← map_sub,← map_sub]
  apply (X.alg v).deep_proj
  apply Listener.deep
  intro t
  rw [Pi.sub_apply,← map_sub,Deep,CPlus.norm_embed]
  have abs := v.abs_p
  rw [hv] at abs
  push_cast at abs
  change v.abs _ ≤ _
  have cast (z : ℤ) : g (z : 𝓞 K) = z := by simp
  rw [cast]
  obtain ⟨k,rfl⟩ := hd
  unfold digit
  push_cast
  rw [add_comm,sub_add_cancel_left, AbsoluteValue.map_neg, map_mul,map_pow,abs,exp_neg,
    exp_log (by positivity),inv_pow]
  apply mul_le_of_le_one_right (by positivity)
  rcases show (x t).val = 0 ∨ (x t).val = 1 by omega with e|e <;> simp [e]

private lemma height (h : PairTag X e g D I x y) (hd : ∃ k : ℕ, D = 2 ^ k)
    (hn : 0 ≤ log D) (s : Sensor F (Fin 2)) [Subsingleton s.I] (i : s.I)
    (ax : s.axis = e) (eq : ∀ t, s.z i t = t.val) (sub : (s.band i).Inside I) :
    (X.install y s).height ≤ X.height + s.charge (X.installTariff y s) -
      log D * s.actMinus (X.installTariff y s) i := by
  subst e
  obtain ⟨S,over,w⟩ := weights F ⟨2,Nat.prime_two⟩
  refine (X.height_install_le y s S).trans (sub_le_sub le_rfl ?_)
  rw [← one_mul (_ * _), ← w, Finset.sum_mul]
  obtain ⟨J,ij,sub⟩ := sub.between
  refine Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
    (X.probe_gain y s v default i hn ij ?_) (wf_pos v).le)
  simp only [eq]
  exact h.depth hd (by rw [over v hv]) sub _

private lemma binary (J : Band) {Q : ℝ} (hq : 1 ≤ Q) :
    Newton Q (fun (_ : Unit) (i : Fin 2) => i.val) (fun _ => -log Q) (fun _ => 1)
      (fun _ => J) := by
  have qp := zero_lt_one.trans_le hq
  refine ⟨hq,fun i => ?_,fun _ _ => 0, by simp,fun _ i => ⟨i.val,?_,?_⟩⟩
  · rw [exp_neg,exp_log qp,mul_inv_cancel₀ qp.ne',Nat.cast_one]
  · exact_mod_cast show i.val = 0 ∨ i.val = 1 from by omega
  · simp; positivity

lemma probe (h : PairTag X e g D I x y) (r : X.Ready e)
    (hd : ∃ k : ℕ, D = 2 ^ k) (hv : v.p.val = 2)
    {a P Q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ Q) (hp : (a/I.a) * (log Q + log D) ≤ P) :
    ∃ Z : Stock F A,
      X.Yields e Z id ∧
      (∀ {B : Type} {Y : Stock F B} {q : B → A}, Z.Yields e Y q → Y.Agree e v (x ∘ q)) ∧
      Z.pot e a P ≤ X.pot e a P +
        (-(a/I.a) * (log D/2) + P * log 2 + (3*(a/I.a)+1)/Q) := by
  have qp := zero_lt_one.trans_le hq
  obtain ⟨J,fat,sub⟩ := fat_inner a P (-log Q - log D) (pad Q (-log Q) 1) I rfl
    h.wide (one_div_pos.mpr qp)
  let n := binary J hq
  let s := n.sensor F e
  have dpos : 0 < D := by obtain ⟨k,rfl⟩ := hd; positivity
  have hn : 0 ≤ log D := log_nonneg (by exact_mod_cast dpos)
  have eq (i) : s.z () i = i.val := Int.cast_natCast _
  have cont := X.continues_install y s
  refine ⟨_,cont.yields (X.ready_install y s),?_,?_⟩
  · have tag : PairTag (X.install y s) e g D J x y :=
      ⟨fat.wide,(h.tag.continues cont).narrow sub.1.le sub.2.le⟩
    have c := tag.cancel dpos (Stock.tagged_install y s () (fun _ _ => by simp [eq]))
    intro _ Y q k
    exact (c.yields k).agree k.ready (dvd_zero _) hv
  · apply (n.pot e X y r ha (fun _ => log D) (fun _ => I.a) (fun _ => hn) (fun _ => I.pos)
      (fun _ => le_rfl) (fun _ => by simpa using fat)
      (by simpa [abs_of_nonneg (log_nonneg hq)] using hp) ?_).trans_eq
    · simp [neg_div]
    · have : Subsingleton s.I := inferInstanceAs (Subsingleton Unit)
      simpa using h.height hd hn s () rfl eq sub

end BSD.H.Packet.PairTag

/-!
Sense several versions of the bit, each with one pad.
Primary amplitude DQ³ and larger arch radius Q,
secondary amplitude D but radius 1/Q. Adjust by the primary reading
for a sharp Newton gauge on each secondary, paying only for a bit.
-/

namespace BSD.H.Packet.Stack

open NumberField Real

variable {I : Type}

abbrev A (I : Type) := Fin 2 × (Option I → Fin 2)

def amp (D Q : ℕ) : Option I → ℕ
  | none => D*Q^3
  | some _ => D

def z (D Q : ℕ) (i : Option I) (x : A I) : ℤ :=
  digit (amp D Q i) x.1 (x.2 i)

private def b (D Q : ℕ) : Option I → ℕ
  | none => D*Q^3
  | some _ => 1

private def u (Q : ℕ) : Option I → ℝ
  | none => log Q
  | some _ => -log Q

private def q (Q : ℕ) : Option I → Option I → ℚ
  | some _, none => (Q^3)⁻¹
  | _, _ => 0

lemma cases_two (i : Fin 2) : i.val = 0 ∨ i.val = 1 := by omega

private lemma le_one (i : Fin 2) : (i.val : ℝ) ≤ 1 := by
  rcases cases_two i with h|h <;> simp [h]

variable [Fintype I] {D Q : ℕ}

private lemma newton (hd : 0 < D) (hq : 0 < Q) (bands : Option I → Band)
    (lt : ∀ i, (bands none).a < (bands (some i)).a) :
    Newton Q (z D Q) (u Q) (b D Q) bands := by
  have Q1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq
  have Qp := zero_lt_one.trans_le Q1
  refine ⟨Q1,?_,q Q,?_,?_⟩
  · rintro (_|i)
    · rw [b,u,exp_log Qp,← sq]
      push_cast
      exact (pow_le_pow_right₀ Q1 (by decide : 2 ≤ 3)).trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd))
    · simp [b,u,exp_neg,exp_log Qp,Qp.ne']
  · rintro (_|i) (_|j) <;> simp [q,lt]
  rintro (_|i) x
  · refine ⟨(D*Q^3) * x.1.val,?_,?_⟩
    · rcases cases_two x.1 with h|h <;> simp [h,b]
    · simp [q,z,digit,amp,u,exp_log Qp,Qp.ne']
  · refine ⟨(x.2 (some i)).val,by exact_mod_cast cases_two _,?_⟩
    simp [q,Fintype.sum_option,z,digit,amp,u,exp_log Qp,exp_neg]
    rw [← le_sub_iff_add_le,abs_le]
    have n := Nat.cast_nonneg (α := ℝ) (x.2 none).val
    constructor <;> field_simp <;> linarith [le_one (x.2 none)]

variable {F K : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]

local notation "N" => (Fintype.card (Option I) : ℝ)

private lemma card : log (Nat.card (A I)) = (N + 1) * log 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [A,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [log_mul (by positivity) (by positivity),log_pow]
  ring

lemma stock (e : Axis) (g : K →ₐ[ℚ] F) (hd : 0 < D) (hq : 0 < Q)
    {a P T : ℝ} (ha : 0 ≤ a)
    (L : Option I → ℝ) (pos : 0 < L none) (ratio : a / L none = T)
    (lt : ∀ i, L none < L (some i))
    (price : T * (N * log Q) ≤ P) :
    ∃ (X : Stock F (A I)) (bands : Option I → Band),
      X.Ready e ∧
      (∀ i, (bands i).a = L i) ∧
      (∀ i, PairTag X e g (amp D Q i) (bands i) Prod.fst (fun x => x.2 i)) ∧
      X.pot e a P ≤ T * (log (amp (I := I) D Q none) / 2) - P * log 2 +
        N * (3*T+1)/Q := by
  have Lmin : ∀ i, L none ≤ L i := by rintro (_|i); exact le_rfl; exact (lt i).le
  have Lp i := pos.trans_le (Lmin i)
  choose bands fh left using fun i => fat a P (u Q i) (pad Q (u Q i) (b D Q i)) (Lp i)
    (show (0:ℝ) < 1/Q by positivity)
  have n := newton hd hq bands (fun i => by rw [left,left]; exact lt i)
  let s := n.sensor F e
  obtain ⟨Y,r,en,ht⟩ := fresh F (A I) e
  refine ⟨_,bands,Y.ready_install id s,left,fun i =>
    ⟨(fh i).wide,Stock.tagged_install id s i (fun x _ => ?_)⟩,?_⟩
  · simp; rfl
  have au (i : Option I) : |u Q i| = log Q := by
    have lq : 0 ≤ log Q := log_nonneg (by exact_mod_cast hq)
    cases i <;> simp [u,abs_of_nonneg lq]
  apply (n.pot e Y id r ha (fun _ => 0) L (fun _ => le_rfl) Lp
    (fun i => (div_le_div_of_nonneg_left ha pos (Lmin i)).trans_eq ratio)
    (by simpa using fh)
    (by simpa [au] using price)
    (by simpa using Y.height_install id s)).trans
  rw [Stock.pot,en,card,Fintype.sum_option,ratio]
  simp [b,amp]
  linear_combination (mul_le_mul_of_nonneg_left ht ha)

end BSD.H.Packet.Stack

end OAI.NumberTheory.BirchSwinnertonDyer
