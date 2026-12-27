module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectQuick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SupportSplit


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial

open Probe Probe.RAb _root_.CategoryTheory CategoryTheory P3.Vol Filter Topology Real
open scoped ENNReal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound P2 P3 CoeffMod Box Log

variable {R : Realization}

private theorem near (D : R.Rect) : Dyadic.Near (R.V D).arch (R.V D).incl := by
  intro U x
  have h := R.V_round D (Part.top_apply x)
  rw [Part.add_apply] at h
  refine h.bind ?_
  rintro _ a ⟨y,z,hy,hz,t⟩
  rw [Part.image_apply] at hy
  apply hy.mono
  rintro _ b ⟨w,_,e⟩
  refine ⟨w, ?_⟩
  rw [e,Pre.res_comp,←t,PreAb.res_add, ← sub_sub,sub_self,zero_sub]
  exact (R.V D).arch.gauge.neg_mem (((R.V D).arch.ball 1).res b hz)

private theorem lat (R : Realization) (p : Growth) :
    ∃ q : Growth, ∀ {D E : R.Rect} (F : Reductions D E) (u : ℝ), F.Small u p →
      ∃ (f : R.V D ⟶ R.V E) (h : f.Integral),
        (∀ m hm, f.disc h ≫ red E m = red D m ≫ F.map m hm) ∧
        ∀ v ≥ u, ocost f.arch (q v) ≤ tiny v := by
  obtain ⟨q,fixed⟩ := Reductions.fix R p
  obtain ⟨s,expand⟩ := real_extend R.sat q
  refine ⟨s,?_⟩
  intro D E F u h
  obtain ⟨g,hg,b⟩ := fixed F u h
  obtain ⟨f,hf,w⟩ := expand (R.V D).arch (R.V E).arch (R.V D).incl
    (g ≫ (R.V E).incl) u (near D) (fun v hv => by
      erw [Part.preimage_comp, ← R.digitBall_zero_eq, ← R.digitBall_zero_eq]
      exact b v hv)
  exact ⟨Lat.ofDisc _ _ f g hf.symm, Lat.integral_ofDisc .., by rw [Lat.ofDisc_disc]; exact hg, w⟩

variable {ι : Type} {b : Budget ι}

theorem stabilize {D E : ι → R.Rect}
    (hb : b.Light) (hD : Fast b D) (hE : Fast b E)
    (F : ∀ i, Reductions (D i) (E i)) (p : Growth) (h : ∀ i, (F i).Small (b.u i) p) :
    ∃ g : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i),
      R.plot.Good b (fun i => (g i).matrix) ∧
      ∀ i m hm, (R.readLabel (g i)).app (cyc m) = (F i).map m hm := by
  obtain ⟨q,l⟩ := lat R p
  choose f hf eqn w using fun i => l _ _ (h i)
  have t : Lat.ScaledTame b f := by
    refine (.of_integral ?_ hf : Lat.ScaledTame _ f).mono hb.basic_linLe.le
    apply weight_iff.mpr
    refine ⟨q, fun i v hv => ?_⟩
    rw [zero_add]
    change ocost _ (q (|b.u i| + v)) ≤ _
    refine (w i _ (by linarith [le_abs_self (b.u i)])).trans ?_
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
      (le_add_of_nonneg_left (abs_nonneg _))))
  choose g hg using fun i => R.readV_lift (t.tame.single i) (hf i)
  refine ⟨g, (R.good_iff_readV _ hD hE).mpr (by simp_rw [hg]; exact t), fun i m hm => ?_⟩
  rw [← cancel_epi (red (D i) m), ← eqn]
  simp only [red, NatTrans.naturality]
  congr 1
  symm
  apply Lat.Hom.disc_eq
  rw [← hg]
  exact R.disc_readV (g i)

variable {D E : R.Rect}

private theorem crt_zero (f : R.label D ⟶ R.label E) {m} (hm : 1 < m)
    (h : ∀ p : Nat.Primes, ∀ n, p.val ^ n ∣ m → f.app (cyc (p.val ^ n)) = 0) :
    f.app (cyc m) = 0 := by
  have kill {a b} (ha : 1 < a) (g : f.app (cyc b) = 0) :
      a • f.app (cyc (a*b)) = 0 :=
    (red_zero_iff _ _ (by omega) _).mp (by rw [red_nat]; exact g)
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p n hp _ => exact h ⟨p,hp⟩ n (dvd_refl _)
  | coprime a b ha hb c i j =>
    rw [← one_nsmul (f.app _), ← addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← c]
    apply Nat.dvd_gcd
    · exact addOrderOf_dvd_of_nsmul_eq_zero (kill ha
        (j hb fun p n d => h p n (d.trans (dvd_mul_left ..))))
    · rw [mul_comm]
      exact addOrderOf_dvd_of_nsmul_eq_zero (kill hb
        (i ha fun p n d => h p n (d.trans (dvd_mul_right ..))))

abbrev Tests (D E : R.Rect) :=
  ∀ p n, (R.eye p n).obj (R.rectW.obj D) ⟶ (R.eye p n).obj (R.rectW.obj E)

def Covers (t : Tests D E) (m : ℕ) (f : R.rectW.obj D ⟶ R.rectW.obj E) : Prop :=
  ∀ p n, p.val ^ n ∣ m → (R.eye p n).map f = t p n

theorem sensed_iff (p : Nat.Primes) (n : ℕ) (f g : R.rectW.obj D ⟶ R.rectW.obj E) :
    (R.eye p n).map f = (R.eye p n).map g ↔
    (R.readLabel f).app (cyc (p.val ^ n)) = (R.readLabel g).app (cyc (p.val ^ n)) := by
  rw [Realization.eye, ← cancel_mono (R.evalRect _ E).hom, R.evalRect_read, R.evalRect_read, cancel_epi]
  rfl

theorem Covers.same {f g : R.rectW.obj D ⟶ R.rectW.obj E} {t : Tests D E} {m}
    (hf : Covers t m f) (hg : Covers t m g) (hm : 1 < m) :
    (R.readLabel f).app (cyc m) = (R.readLabel g).app (cyc m) := by
  rw [← sub_eq_zero]
  exact crt_zero (R.readLabel f - R.readLabel g) hm
    (fun p n d => sub_eq_zero.mpr ((sensed_iff ..).mp ((hf _ _ d).trans (hg _ _ d).symm)))

def Sample (t : Tests D E) (S : Set ℝ) (u : ℝ) (p : Growth) : Prop :=
  ∀ v ≥ u, ∀ m : ℕ, 1 < m → log m ≤ exp v →
    ∃ f, Covers t m f ∧ f.over (R.palette S) ∧ R.digitCost (R.readLabel f) m 4 (exp (p v)) ≤ tiny v

variable {t : Tests D E} {u : ℝ} {p : Growth} {S : Set ℝ}

private theorem Sample.exists_cover (h : Sample t S u p) {m} (hm : 1 < m) :
    ∃ f, Covers t m f ∧ f.over (R.palette S) := by
  obtain ⟨v,hv,w⟩ := ((eventually_ge_atTop u).and
    (tendsto_exp_atTop.eventually (eventually_ge_atTop (log m)))).exists
  exact (h v hv _ hm w).imp fun _ a => ⟨a.1,a.2.1⟩

private theorem Sample.reductions (h : Sample t S u p) :
    ∃ F : Reductions D E, F.Small u p ∧
      ∀ m hm, ∃ f, Covers t m f ∧ (R.readLabel f).app (cyc m) = F.map m hm := by
  choose f hf s using fun m hm => h.exists_cover (m := m) hm
  let F : Reductions D E :=
    ⟨fun m hm => (R.readLabel (f m hm)).app _, by
      intro m n hm hn d
      have a : Covers t m (f n hn) := fun _ _ c => hf n hn _ _ (c.trans d)
      rw [(hf m hm).same a hm, NatTrans.naturality]⟩
  refine ⟨F,?_,fun _ _ => ⟨_,hf _ _,rfl⟩⟩
  intro v hv m hm sm
  obtain ⟨g,hg,_,c⟩ := h v hv m hm sm
  dsimp only [F]
  rw [(hf m hm).same hg hm]
  exact c

private theorem Sample.over (h : Sample t S u p) {g : R.rectW.obj D ⟶ R.rectW.obj E}
    (hg : ∀ p n, (R.eye p n).map g = t p n) :
    g.over (R.palette S) := by
  intro j i
  let P : Nat.Primes := ⟨2,Nat.prime_two⟩
  apply R.Asupport_of_reduce P
  intro n
  have : NeZero (P.val ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  obtain ⟨f,hf,s⟩ := h.exists_cover (one_lt_pow₀ P.prop.one_lt (Nat.succ_ne_zero n))
  have e := (sensed_iff P n g f).mp
    ((hg P n).trans (hf P n (pow_dvd_pow _ n.le_succ)).symm)
  have k : R.reduce (P.val ^ n) (g.matrix j i) = R.reduce (P.val ^ n) (f.matrix j i) := by
    change End.coeHom _ = End.coeHom _
    rw [← R.readLabel_cyc, ← R.readLabel_cyc,e]
  rw [k]
  exact R.reduce_Asupport _ (s j i)

theorem realize {D E : ι → R.Rect}
    (hb : b.Light) (hD : Fast b D) (hE : Fast b E)
    (t : ∀ i, Tests (D i) (E i)) (S : ι → Set ℝ) (p : Growth)
    (h : ∀ i, Sample (t i) (S i) (b.u i) p) :
    ∃ g : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i),
      R.plot.Good b (fun i => (g i).matrix) ∧
      (∀ i, (g i).over (R.palette (S i))) ∧
      ∀ i p n, (R.eye p n).map (g i) = t i p n := by
  choose F small s using fun i => (h i).reductions
  obtain ⟨g,hg,r⟩ := stabilize hb hD hE F p small
  have k i P n : (R.eye P n).map (g i) = t i P n := by
    by_cases hn : n = 0
    · subst n
      exact (R.eye_zero ..).eq_of_src ..
    have hm := one_lt_pow₀ P.prop.one_lt hn
    obtain ⟨f,hf,c⟩ := s i _ hm
    rw [← hf P n (dvd_refl _),sensed_iff,r i _ hm,c]
  exact ⟨g,hg,fun i => (h i).over (k i), k⟩

/-- Conversely the basic bound, even linear in input radius, on every reduction. -/
private theorem digit_cost (f : R.rectW.obj D ⟶ R.rectW.obj E) (m : ℕ)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    R.digitCost (R.readLabel f) m r (r * exp t) ≤ ocost (R.readV f).arch t := by
  refine (R.digitCost_dvd _ (dvd_zero m) _ _).trans ?_
  rw [Realization.digitCost, R.digitBall_zero_eq, R.digitBall_zero_eq,
    Ban.ocost_scaled_preimage _ _ hr, mul_comm r]
  change Probe.h _ ((((R.V E).arch.ball _).preimage (R.V E).incl).preimage
    ((R.readLabel f).app EW.Z)) ≤ _
  erw [← Part.preimage_comp, R.disc_readV f, Part.preimage_comp]
  exact h_preimage_le ..

theorem price_of_good {D E : ι → R.Rect}
    (hD : Fast b D) (hE : Fast b E)
    (f : ∀ i, Op (D i) (E i)) (hf : R.plot.Good b (fun i => (f i).matrix)) :
    ∃ q : Growth, ∀ i, ∀ v ≥ b.u i, ∀ m, Price m (f i) (exp (q v)) (exp (-v)) := by
  obtain ⟨q,hq⟩ := ((R.good_iff_readV f hD hE).mp hf).tame.arch_bound
  refine ⟨q, fun i v hv m => ⟨(exp_pos _).le, (exp_pos _).le, fun _ hr => ?_⟩⟩
  exact (digit_cost _ _ hr _).trans (hq v ((b.one_le_u i).trans hv) i (by
    rwa [abs_of_pos (zero_lt_one.trans_le (b.one_le_u i))]))


/-- At fixed relative parameter, price log-radius linear in the scale. -/
theorem sharp {D E : ι → R.Rect}
    (hD : Fast b D) (hE : Fast b E)
    (f : ∀ i, Op (D i) (E i)) (hf : R.plot.Good b (fun i => (f i).matrix))
    (hv : b.v = 0) (ht : ∀ i, 1 ≤ b.T i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i m, Price m (f i) (exp (C * b.T i)) ((exp (-(b.T i)))^2) := by
  obtain ⟨p,hp⟩ := ((R.good_iff_readV f hD hE).mp hf).weight
  refine ⟨p 2, p.nonneg _, fun i m => ⟨(exp_pos _).le, sq_nonneg _, fun _ hr => ?_⟩⟩
  refine (digit_cost _ _ hr _).trans ?_
  have h := hp i 2 (by norm_num)
  rw [hv,Pi.zero_apply, abs_zero, zero_add, zero_add, scale, max_eq_right (ht i)] at h
  rwa [sq, ← exp_add, ← neg_add, ← mul_two, mul_comm (p 2)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial
