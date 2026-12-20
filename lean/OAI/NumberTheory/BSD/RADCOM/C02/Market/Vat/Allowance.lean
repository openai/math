module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Formula
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Tilt

/-!
# Archimedean charge

Compare the menu with one using an ideal cast for the submitted show
(only), to apply convexity without eating a substantial archimedean
charge at size zero.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner
open scoped Pointwise

variable {K α : Type} [Field K] {D : Deck}

def idealAt (σ : Arch K) (q : XCfg.Script K) (j) :=
  ((q.q.hit j).good.ideal σ).some

def idealPress (σ : Arch K) : Press K ℂ :=
  ⟨σ, fun q j => (idealAt σ q j).Z⟩

namespace Allowance

variable (σ : Arch K) (q : XCfg.Script K)

def cap := max 0 (∑ j, (idealAt σ q j).cap)
lemma cap_nn : 0 ≤ cap σ q := le_max_left ..

def drift (t : ℕ+) := ∑ j, (idealAt σ q j).ε t

lemma drift_lim : Tendsto (drift σ q) atTop (𝓝 0) := by
  simpa using! (tendsto_finsetSum Finset.univ fun j _ => (idealAt σ q j).tends)

variable [NumberField K] {σ} {B : TPM.Board D K} {t : ℕ+}
variable (p : B.Panel (.arch σ) t)

private lemma distance (x y) :
    (plain p.price).q.dist (D.a.site x) (D.a.site y) = dist x y + 1/(t:ℝ) :=
  p.dist x y

abbrev realCast := (Press.truePress σ).archCast p.price
abbrev idealCast := (idealPress σ).archCast p.price

private lemma compare (j) {s} (hs : 0 ≤ s) :
    let a := idealAt σ q j
    let c := (q.q.hit j).card
    let ir := (idealCast p).fire q 0 s j
    let ar := (realCast p).fire q 0 s j
    ir ≤ (dummy (D:=D) (P:=plain p.price)).fire q 0 s j + coin (s*c.Δ+a.ε t) ∧
    ir ≤ ar + coin a.cap ∧
    (s = 1 → ar ≤ ir + coin (c.budget + a.ε t)) := by
  let h := q.q.hit j
  have hd : p.price.dist (put D 0 s h.col) (put D 0 s h.row) =
      s*h.card.H+1/(t:ℝ) := by
    rw [← h.width, ← spot_dist 0 hs]
    exact distance p _ _
  obtain ⟨_,lo,a,_,b⟩ := (idealAt σ q j).compare (α:=q.A × q.ξ)
    t (h.sym ∘ Prod.snd) p.price _ _ s hs hd
  exact ⟨lo,a,b⟩

variable (f : α → q.A)

lemma at_right {r} (hr : 0 ≤ r) :
    (idealCast p).token q f 0 r ≤ (realCast p).token q f 0 r + coin (cap σ q) :=
  (Casting.token_le (fun j => (compare q p j hr).2.1) f).trans
    (add_le_add le_rfl (coin_mono (le_max_right ..)))

lemma at_mid :
    (realCast p).token q f 0 1 ≤ (idealCast p).token q f 0 1 +
      coin (q.q.charge + drift σ q t) := by
  rw [Show.charge, drift, ← Finset.sum_add_distrib]
  exact Casting.token_le (fun j => (compare q p j zero_le_one).2.2 rfl) _

variable (σ) in
def left (t : ℕ+) := toll q (fun _ => 1/t) (1/t) + drift σ q t

variable (σ) in
omit [NumberField K] in
lemma left_lim : Tendsto (left σ q) atTop (𝓝 0) := by
  have e : Tendsto (fun t : ℕ+ => 1 / (t:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop pnat_real
  have c : Continuous (fun a => toll q (fun _ => a) a) := by unfold toll; fun_prop
  simpa only [toll_zero, zero_add] using! (c.continuousAt.tendsto.comp e).add (drift_lim σ q)

variable [Finite α] [Nonempty α]

lemma at_left :
    (idealCast p).token q f 0 0 ≤ stamp (plain p.price) 0 f + coin (left σ q t) := by
  have d (x) : (plain p.price).q.dist (D.S.core 0) (put D 0 0 x) = 1/t := by
    rw [← put_zero D 0 0, put, put, distance, spot_dist _ le_rfl, zero_mul, zero_add]
  have e : (plain p.price).q.width {D.S.core 0} = 1/t := by
    simpa [put_zero,QPrice.dist] using d 0
  have eq : left σ q t = migrate (plain p.price) q 0 0 + drift σ q t := by
    simp only [left,migrate,d,e]
  rw [eq,map_add,← add_assoc,← Scene.core_zero]
  refine le_trans ?_ (add_le_add (dummy_le _ q f 0 0) le_rfl)
  exact Casting.token_le (fun j => by simpa using (compare q p j le_rfl).1) _

omit [NumberField K] [Nonempty α] in
private lemma adjust {L : Type} [Field L] {m : Market D.S.Site L} {n : ℕ}
    {a b : Ledger m α} {c e : ℝ} (h : a ≤ b + coin c) (u : Ledger m (Fin n → α))
    (g : cost (u + repeatBy (Fin n) b) ≤ ↑(n*e)) :
    cost (u + repeatBy (Fin n) a) ≤ ↑(n*(e+c)) := by
  apply (cost_mono (add_le_add le_rfl (repeatBy_le h))).trans
  rw [map_add (repeatBy _), repeatBy_coin, ← add_assoc, cost_coin, Fintype.card_fin, mul_add, EReal.coe_add]
  exact add_le_add g le_rfl

variable (σ) (M : Mesh) (n : ℕ) (x : XCfg D.S K α)

private def forced (s : Corner → ℝ) : Listing D ℂ (Fin n → α) :=
  fun t b d => Add.add (((Press.truePress σ).jar M n t b).menu (scale d.s x))
    {repeatBy (Fin n) (((idealPress σ).cast t b).token q f (d.s*0) (d.s*s d.k))}

private lemma forced_trace {θ} {s : Corner → ℝ} (hs : affine θ s) :
    Trace θ False (n * (fees M).total x + n * Press.levs q)
      (forced σ q f M n x s) :=
  Trace.add ((Press.truePress σ).tour_static False.elim x)
    (((idealPress σ).exact_token q f (c:=fun _ => 0) (by simp [affine]) hs False.elim).replicate n).trace

variable {σ}

omit [Finite α] [Nonempty α] in
private lemma forced_here (s : Corner → ℝ) (k) :
    forced σ q f M n x s t (glow p) (hereAt k) =
      Add.add ((archJar p.price M n σ).menu x)
        {repeatBy (Fin n) ((idealCast p).token q f 0 (s k))} := by
  simp only [forced, hereAt, scale_one, one_mul, idealCast, archJar]
  rw [Press.archCast_eq, Press.archCast_eq]
  rfl

variable {n x f}
variable [TPM.Buckets] {u : Ultrafilter ℕ+}

lemma high_charge (hu : u.toFilter ≤ atTop)
    (hn : 0 < n) (hx : x.Valid) (hf : x.Holds 0 f) {r : ℝ} (hr : 1 ≤ r)
    (S : TPM.Sample B u (.arch σ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in S.f.toFilter,
      high M n i.2 (x + play q f 0 1) ≤
       (1-1/r)*high M n i.2 x +
       (high M n i.2 (x + play q f 0 r) + cap σ q)/r +
       q.q.charge + (|left σ q i.1| + |drift σ q i.1| + ε) := by
  have ht : 1/r ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr hr⟩
  have hs : affine (1/r) (triple 0 r 1) := by
    simp [affine, triple, show r ≠ 0 by positivity]
  filter_upwards [(forced_trace σ q f M n x hs).convex hu S ht
    (mul_pos (Nat.cast_pos.mpr hn) hε)] with i h
  rw [high_arch, high_arch, high_arch]
  simp only [forced_here, triple] at h
  let j := archJar i.2.price M n σ
  have hj : j.Good := archJar_good _ _ _ _ hn
  let a := j.peak x
  let b := j.peak (x + play q f 0 r)
  let l := left σ q i.1
  specialize h (n * (a+l)) (n * (b+cap σ q)) ?_ ?_
  · rintro _ ⟨v,hv,_,(rfl : _ = _),rfl⟩
    apply adjust (at_left q i.2 f)
    exact le_trans (cost_mono (Jar.box_hand hv hf).eq.le) (hj.le_peak hx.sep hv)
  · rintro _ ⟨v,hv,_,(rfl : _ = _),rfl⟩
    apply adjust (at_right q i.2 f (by positivity : 0 ≤ r))
    apply hj.le_peak hx.sep.add
    rw [map_add, Jar.menu_play]
    exact Set.add_mem_add hv (.inr rfl)
  apply hj.peak_le hx.sep.add
  rw [map_add, Jar.menu_play]
  rintro _ ⟨v,hv,_,hw,rfl⟩
  rcases hw with rfl|rfl
  · simp only [add_zero]
    apply (hj.le_peak hx.sep hv).trans
    rw [EReal.coe_le_coe_iff]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha : a ≤ b := hj.peak_mono hx.sep _
    have hc : 0 ≤ q.q.charge := Finset.sum_nonneg fun k _ => (q.q.hit k).good.nonneg
    change a ≤ _ * a + (b + _)/r + _ + _
    have hg : 1/r * a ≤ (b + cap σ q) / r := by
      rw [one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (ha.trans (le_add_of_nonneg_right (cap_nn ..))) (by positivity)
    exact le_trans (by linarith only [hg,hc] : a ≤ (1-1/r)*a + (b+cap σ q)/r + q.q.charge)
      (le_add_of_nonneg_right (by positivity))
  · specialize h _ ⟨v,hv,_,rfl,rfl⟩
    rw [mul_left_comm (1-1/r), mul_left_comm (1/r), ← mul_add, ← mul_add] at h
    refine (adjust (at_mid q i.2 f) v h).trans (EReal.coe_le_coe ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change _ ≤ (1-1/r)*a + (b + _)/r + _ + (|l| + _ + _)
    have hl : (1-1/r)*l ≤ |l| := by
      rw [← one_mul |l|]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr ht.2)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) (abs_nonneg _))
    rw [show (b + cap σ q)/r = 1/r * (b + cap σ q) by ring]
    linarith only [hl, le_abs_self (drift σ q i.1)]

end Allowance

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
