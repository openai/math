module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Amplification
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Portfolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Mellin

/-!
# From earnings to metric laws and trail realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology H2 Row Approx Sync
open CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)

section
variable {F : Type} [Field F] [NumberField F] [Places F]
  {v : FPlace F} (σ : Scale) (z : Site v)
  {τ : Option Scale} {A B : Label τ} {x y : Tune v.p A}

lemma measure_play (hx : (x z.n).Act) (hy : (y z.n).Act)
    {b} (h : (x z.n).Earn (y z.n) b) :
    vol (play σ z x) = vol (play σ z y) ∧
      dist (play σ z x) (play σ z y) ^ 2 = power σ z.n b := by
  apply Stage.same_vol _ _ (pair_listen σ z hx) (pair_listen σ z hy).aligned
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [quote_listen σ z h d hd,EReal.toReal_coe,mul_div_cancel₀]
  positivity

lemma vol_play (h : (x z.n).Act) : vol (play σ z x) = 0 := by
  rw [(measure_play σ z (y := 0) h .zero h.left.choose_spec).1,play_zero,vol_zero]

lemma play_eq (hx : (x z.n).Act) (hy : (y z.n).Act)
    (h : (x z.n).Earn (y z.n) 0) :
    play σ z x = play σ z y := by
  simpa using (measure_play σ z hx hy h).2

lemma play_congr (hx : (x z.n).Act) (e : x z.n = y z.n) :
    play σ z x = play σ z y :=
  play_eq σ z hx (by rw [← e]; exact hx) (by rw [← e]; exact hx.self)

lemma fix_play {r : Tune v.p B}
    (hx : (x z.n).Act) (hr : (r z.n).Act)
    (e : A ⊗ B ≅ A ⊗ B)
    (h : let p := (x z.n).tensor (r z.n)
         p.Earn (p.pull (e.hom.e z.n).symm) 0) :
    (radio σ z τ).act e ((radio σ z τ).ten (play σ z x) (play σ z r)) =
      (radio σ z τ).ten (play σ z x) (play σ z r) := by
  have g : (Tune.tensor x r z.n).Act := hx.tensor hr
  rw [← Tune.play_tensor σ z hx hr,← Tune.play_act σ z g e]
  symm
  exact play_eq σ z g (g.pull _) h

namespace Loop
variable {K D E : Type} [NormedField K]

lemma tensor_zero (x : Loop K D) (R) :
    (x.tensor (0 : Loop K E)).reel R =
      Reel.pull Prod.fst (x.reel R) * Reel.record 0 id := by
  ext t
  rw [← ((x.tensor (0 : Loop K E)).holds R t).mul_record]
  simp only [reel_tensor,reel_zero,Reel.pull_record, Pi.mul_apply,
    Reel.record_apply, id_eq]
  rw [mul_assoc, mul_comm (Factor.record _ Prod.snd)]
  rw [Factor.Holds.mul_record]
  · rfl
  exact fun _ _ b => congrArg Prod.snd (Factor.holds_record (K := K) _ id b)

lemma pull_tensor_zero (x : Loop K D) (e : Equiv.Perm (D × E))
    (h : ∀ a, (e a).1 = a.1) :
    (x.tensor 0).pull e = x.tensor 0 := by
  ext R t
  simp only [reel_pull,tensor_zero,map_mul,Reel.pull_pull,Reel.pull_record,id_eq,
    Pi.mul_apply,Reel.record_apply,h]
  exact congrArg (_ * ·) (Factor.record_congr _ fun _ _ => e.injective.eq_iff)

end Loop

lemma control_zero_play
    (hx : (x z.n).Act)
    (g : ∀ n, A n → Equiv.Perm (B n)) :
    (radio σ z τ).act (Label.control g) ((radio σ z τ).ten (play σ z x)
      (0 : (stage σ z).geo.pt ((labels τ F).obj B))) =
      (radio σ z τ).ten (play σ z x) (0 : (stage σ z).geo.pt ((labels τ F).obj B)) := by
  rw [← play_zero]
  apply fix_play σ z hx .zero
  simp only [Pi.zero_apply]
  rw [Loop.pull_tensor_zero _ _ (fun _ => rfl)]
  exact (hx.tensor .zero).self

namespace Loop

variable {K D E : Type} [NormedField K] [Finite D] [Finite E]

/-- Designed single-letter earnings on a ray. -/
structure Phrase (x : ℝ → Loop K D) (g : ℝ) : Prop where
  zero : x 0 = 0
  earn {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Earn (x t) (x u) (g * (t-u)^2)

namespace Phrase

variable {x : ℝ → Loop K D} {g : ℝ}

lemma pull (h : Phrase x g) (e : E ≃ D) : Phrase (fun t => (x t).pull e) g where
  zero := by rw [h.zero,zero_pull]
  earn ht hu := (h.earn ht hu).pull _

lemma copy (h : Phrase x g) (ι : Type) [Fintype ι] :
    Phrase (fun t => pi (fun _ : ι => x t)) (Nat.card ι * g) where
  zero := by rw [h.zero,pi_zero]
  earn ht hu := by rw [mul_assoc]; exact (h.earn ht hu).copy ι

lemma act (h : Phrase x g) {t} (ht : 0 ≤ t) : Act (x t) where
  self := by simpa using h.earn ht ht
  left := by rw [← h.zero]; exact ⟨_,h.earn ht le_rfl⟩
  right := by rw [← h.zero]; exact ⟨_,h.earn le_rfl ht⟩

end Phrase
end Loop

lemma power_mul (n) (b c : ℝ) : power σ n (b * c) = power σ n b * c := by
  unfold power
  ring

def Melody {p : Nat.Primes} (x : ℝ → Tune p A) (g : ℕ → ℝ) : Prop :=
  ∀ n, Loop.Phrase (fun t => x t n) (g n)

namespace Melody

variable {x : ℝ → Tune v.p A} {g : ℕ → ℝ} (h : Melody x g)
include h

lemma start : x 0 = 0 := funext fun n => (h n).zero

lemma zero : play σ z (x 0) = 0 := by rw [h.start,play_zero]

lemma dist_sq {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (play σ z (x t)) (play σ z (x u)) ^ 2 = power σ z.n (g z.n) * (t-u)^2 :=
  (measure_play σ z ((h _).act ht) ((h _).act hu) ((h _).earn ht hu)).2.trans (power_mul ..)

lemma vol_zero {t} (ht : 0 ≤ t) : vol (play σ z (x t)) = 0 := vol_play _ _ ((h _).act ht)

lemma ray : CAT.Ray (fun t => play σ z (x t)) (dist (play σ z (x 1)) 0) := by
  intro t u ht hu
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  have e : dist (play σ z (x 1)) 0 ^ 2 = power σ z.n (g z.n) := by
    simpa [h.zero σ z] using h.dist_sq σ z zero_le_one le_rfl
  rw [h.dist_sq σ z ht hu,mul_pow,sq_abs,e,mul_comm]

lemma realizes {b d t} (hg : power σ z.n (g z.n) ≤ b) (hd : 0 < d) (ht : 0 < t) :
    RealizesAt σ ((labels τ F).obj A) z (amp (x t)) (play σ z (x t)) (t*d) (t*(b/(2*d))) := by
  have le : power σ z.n (g z.n) * t^2 / (2*(t*d)) ≤ t*(b/(2*d)) := by
    field_simp
    exact hg
  refine ⟨_,pair_listen σ z ((h _).act ht.le),rfl,?_,?_⟩
  · change (z.siteMap σ).quote (listen σ z (x t)) _ _ ≤ _
    rw [← listen_zero,← h.start,quote_listen _ _ ((h _).earn ht.le le_rfl) _ (mul_pos ht hd),
      power_mul,sub_zero]
    exact EReal.coe_le_coe_iff.mpr le
  · change (z.siteMap σ).quote _ (listen σ z (x t)) _ ≤ _
    rw [← listen_zero,← h.start,quote_listen _ _ ((h _).earn le_rfl ht.le) _ (mul_pos ht hd),
      power_mul,zero_sub,neg_sq]
    exact EReal.coe_le_coe_iff.mpr le

end Melody

end

variable {F : P2.Level} {σ : Scale} {A : Label σ} {S : Finset (FPlace F)}

abbrev Score (S : Finset (FPlace F)) (A : Label σ) :=
  ∀ v : S, ℝ → Tune v.val.p A

def trail (x : Score S A) : Path S A :=
  fun v z t => play σ z (x v t)

def wagon (x : Score S A) : Wagon S ((labels σ F).obj A).shape :=
  fun t v => amp (x v t)

/-- Laws at every place with the same asymptotic speed. -/
def Song (x : Score S A) (a : ℝ) : Prop :=
  ∃ g : ℕ → ℝ, (∀ v, Melody (x v) g) ∧ Tendsto (fun n => power σ n (g n)) σ.f (𝓝 a)

namespace Song
variable {x : Score S A} {a : ℝ}

lemma law (h : Song x a) : Law (trail x) a := by
  obtain ⟨_,m,l⟩ := h
  exact ⟨fun v z => (m v).zero σ z,
    fun v z _ ht => (m v).vol_zero σ z ht,
    _,l,fun v z _ _ => (m v).dist_sq σ z⟩

lemma fit (h : Song x a) : Fit (trail x) (wagon x) := by
  obtain ⟨g,m,l⟩ := h
  constructor
  · exact Eventually.of_forall fun _ => ⟨0, fun v _ =>
      ⟨(m v).zero ..,(m v).ray ..,(m v).vol_zero _ _ zero_le_one⟩⟩
  intro d hd
  refine ⟨(a+1)/(2*d),?_⟩
  filter_upwards [l.eventually (ge_mem_nhds (lt_add_one a))]
    with n hg v r t ht using (m v).realizes σ ⟨n,r⟩ hg hd ht

end Song
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
