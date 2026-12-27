module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Interleave

/-!
# Adelic twist rates

If all tests in a market are balanced, the market rate inherits an
analogous theorem. `Rate.Rich` is the condition. Note the transfer
also constructs local rates but they are not needed in the condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real _root_.Filter Filter Topology

variable {P K : Type} [Field K]

namespace Rate
variable {l : LogVal K} {C : Finset P → ℝ} (R : Rate l C)
variable {t : Ten P K}

def real (t : Ten P K) : ℝ := (R.price t).unbotD 0

lemma coe_real (ht : t.NZ) : (R.real t : WithBot ℝ) = R.price t := by
  obtain ⟨r,hr⟩ := R.exists_price ht
  rw [real,hr]; rfl

lemma real_of_not_nz (ht : ¬ t.NZ) : R.real t = 0 := by
  rw [real,R.price_eq_bot_iff.mpr ht]; rfl

lemma cheap_real (ht : t.NZ) {ε : ℝ} (hε : 0 < ε) :
    R.cheap t (R.real t + ε) :=
  (R.price_le_iff.mp (R.coe_real ht).ge) ε hε

lemma real_le (ht : t.NZ) {r} (h : R.cheap t r) :
    R.real t ≤ r :=
  WithBot.coe_le_coe.mp ((R.coe_real ht).le.trans (R.price_le h))

lemma Exposed.le_real {R} {G : TF P K} (h : (R : Rate l C).Exposed G) (t) :
    G.real t ≤ R.real t := by
  by_cases ht : t.NZ
  · rw [← WithBot.coe_le_coe, G.coe_real ht, R.coe_real ht]
    exact h.le t
  · rw [R.real_of_not_nz ht,G.real_eq_zero ht]

lemma attain_real (hR : R.Root) (t) :
    ∃ G, R.Exposed G ∧ G.real t = R.real t := by
  obtain ⟨G,hG,ht⟩ := R.attaining hR t
  exact ⟨G,hG,by rw [real,← ht]; rfl⟩

variable [NumberField K] [Places K]

/-- Rate version of weak balance: the locals are actual functionals. -/
def Rich : Prop :=
  ∀ d : Demand P K, ∃ p : FPlace K → TF P K,
    (∀ v, (p v).logVal = placeVal v d.r d.pos) ∧
    (∀ v t, Ten.BasicAt t v → (p v).real t ≤ R.real t) ∧
    (∑ v ∈ d.s, wf v * (R.real d.t - (p v).real d.t) ≤ d.r * d.t.logHeight)

end Rate

variable {R : Type} {page : P → R}
variable [NumberField K] [Places K]

namespace Plan

variable {s : Scene P} (A : Plan page s) (L : A.J → ℕ)
variable {t : Ten P K}

lemma twist_basic {v : FPlace K} (h : t.BasicAt v) :
    (A.twist L t).BasicAt v := by
  let z j := t ^ L j
  have hb : (A.plain z).BasicAt v :=
    Ten.BasicAt.pi fun j => Ten.BasicAt.pi fun _ => h.pow _
  rintro ⟨w,x⟩
  erw [A.film_rotate z w x]
  exact hb _

lemma twist_test (h : Test t) : Test (A.twist L t) :=
  ⟨A.twist_nz _ h.nz, fun v => A.twist_basic _ (h.basic v)⟩

lemma twist_height (ht : t.NZ) :
    (A.twist L t).logHeight =
      log (Fintype.card A.W)/2 + A.mass L*t.logHeight := by
  let z j := t ^ L j
  have hn (j : A.J) : ((z j).push (A.f j)).NZ := ht.pow _
  have hz (j : A.J) := (Ten.pi_nz (fun _ : A.B j => (z j).push (A.f j))).mpr fun _ => hn j
  have hp : (A.plain z).NZ := (Ten.pi_nz _).mpr hz
  have h₁ : H.logHeight (fun _ : A.W => (1:K)) = log (Fintype.card A.W)/2 := by
    simp [H.logHeight, H.archNorm_eq, log_sqrt (Nat.cast_nonneg _)]
  have h₂ : (A.plain z).logHeight = A.mass L*t.logHeight := by
    unfold plain
    rw [Ten.logHeight_pi hz]
    simp only [mass,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ten.logHeight_pi (fun _ => hn j)]
    exact Finset.sum_congr rfl fun _ _ => Ten.logHeight_pow ht _
  rw [← h₂, ← h₁]
  refine Eq.trans ?_ (H.logHeight_prod
    (a := fun _ : A.W => (1:K)) (by simp [funext_iff]) hp)
  let e : (A.film z).I ≃ A.W × (A.plain z).I :=
    { toFun := fun x => (x.1,A.rotate z x.1 x.2)
      invFun := fun x => (x.1,(A.rotate z x.1).symm x.2)
      left_inv := fun x => Prod.ext rfl (symm_apply_apply ..)
      right_inv := fun x => Prod.ext rfl (apply_symm_apply ..) }
  refine H.logHeight_equiv e (A.film z).val _ fun ⟨w,x⟩ => ?_
  rw [one_mul]; exact A.film_rotate z w x

end Plan

namespace Market

variable {D : Type 1} {scene : D → Scene P}
variable (M : Market page scene (.trivial K))

def Balanced : Prop := ∀ d F, M.test d F → HasBalance False F

variable (hM : M.Balanced)

def place (hM : M.Balanced) {r : ℝ} (hr : 0 < r) (v : FPlace K) :
    Market page scene (placeVal v r hr) where
  test d G := ∃ F, M.test d F ∧ Local F v hr G
  rad := M.rad
  witness := by
    obtain ⟨d,F,hF⟩ := M.witness
    obtain ⟨G,hG,-⟩ := (hM d F hF).one_local v hr
    exact ⟨d,G,F,hF,hG⟩
  val := by
    rintro _ _ ⟨_,_,hG⟩; exact hG.logVal
  bound := by
    rintro _ _ ⟨F,hF,hG⟩ i p
    exact (hG.dist ..).trans (M.bound hF i p)

variable [Finite R] [Nonempty P]

lemma place_le {v : FPlace K} {r : ℝ} (hr : 0 < r) {t} (ht : Ten.BasicAt t v) :
    (M.place hM hr v).rate.real t ≤ M.rate.real t := by
  by_cases hn : t.NZ
  · refine le_of_forall_pos_le_add fun ε he => Rate.real_le _ hn ?_
    obtain ⟨c,hc,h⟩ := M.rate.cheap_real hn he
    refine ⟨c,hc, ?_⟩
    rintro d G ⟨F,hF,hG⟩ A L
    exact (hG.apply_le (A.twist_basic L ht)).trans (h d F hF A L)
  · rw [Rate.real_of_not_nz _ hn,Rate.real_of_not_nz _ hn]

lemma place_sum (d : Demand P K) :
    ∑ v ∈ d.s, wf v * (M.rate.real d.t - (M.place hM d.pos v).rate.real d.t) ≤
      d.r*d.t.logHeight := by
  let g := M.rate.real d.t
  let b v := (M.place hM d.pos v).rate.real d.t
  let H := d.r*d.t.logHeight
  let S := ∑ v ∈ d.s, wf v * (g - b v)
  let W := 1 + ∑ v ∈ d.s, wf v
  have hW : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => (wf_pos _).le)
  suffices hh : g ≤ g + (H-S)/W by
    have : 0 ≤ (H-S)/W := by linarith
    change S ≤ H
    linarith [(le_div_iff₀ hW).mp this]
  refine le_of_forall_pos_le_add fun ε he => M.rate.real_le d.test.nz ?_
  obtain ⟨a,ha,h⟩ := M.rate.cheap_real d.test.nz he
  choose c hc hc' using (fun v => show (M.place hM d.pos v).Cheap d.t (b v+ε) from
    Rate.cheap_real (M.place hM d.pos v).rate d.test.nz he)
  let C := a + d.r + ∑ v ∈ d.s, wf v * c v
  refine ⟨C/W, div_nonneg (add_nonneg (add_nonneg ha d.pos.le)
    (Finset.sum_nonneg fun v _ => mul_nonneg (wf_pos v).le (hc v))) hW.le, ?_⟩
  intro i F hF A L
  let z := A.twist L d.t
  have hz : Test z := A.twist_test L d.test
  let m := A.mass L
  let p := A.penalty L
  let E := F.real z - m*(g+ε)
  have hE : E ≤ a*p :=
    (sub_le_iff_le_add').mpr (WithBot.coe_le_coe.mp
      ((F.coe_real hz.nz).le.trans (h i F hF A L)))
  obtain ⟨G,hG⟩ := (hM i F hF).answer ⟨z,hz,d.s,d.r,d.pos⟩
  have hb : ∑ v ∈ d.s, wf v * (E + m*(g-b v) - c v*p) ≤ m*H + d.r*p := by
    refine le_trans ?_ (hG.budget.trans ?_)
    · refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (wf_pos _).le
      have : (G v).real z ≤ m*(b v+ε) + c v*p :=
        WithBot.coe_le_coe.mp (((G v).coe_real hz.nz).le.trans
          (hc' v i (G v) ⟨F,hF,hG.loc v hv⟩ A L))
      unfold E loss; dsimp only; linarith only [this]
    · change d.r*z.logHeight ≤ _
      unfold z H m
      rw [Plan.twist_height _ _ d.test.nz]
      have : log (Fintype.card A.W)/2 ≤ p := by
        unfold p; linarith only [A.wins,A.penalty_ge_log L]
      linarith only [mul_le_mul_of_nonneg_left this d.pos.le]
  have hmain : W*E ≤ m*(H-S) + C*p := by
    have eq : (∑ v ∈ d.s, wf v) * E + m*S - (∑ v ∈ d.s, wf v*c v)*p =
        ∑ v ∈ d.s, wf v * (E + m*(g-b v) - c v*p) := by
      unfold S
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    unfold C W
    linarith only [eq, hb, hE]
  refine (F.coe_real hz.nz).ge.trans (WithBot.coe_le_coe.mpr ?_)
  change F.real z ≤ m*(g + (H-S)/W + ε) + C/W*p
  have := (le_div_iff₀' hW).mpr hmain
  unfold E at this
  exact (sub_le_iff_le_add.mp this).trans (le_of_eq (by ring))

lemma rich (hM : M.Balanced) : M.rate.Rich := by
  intro d
  let m := M.place hM d.pos
  choose p hp hp' using fun v => (m v).rate.attain_real (m v).rate_root d.t
  refine ⟨p, fun v => (hp v).logVal,
    fun v t ht => ((hp v).le_real t).trans (M.place_le hM d.pos ht), ?_⟩
  simp only [hp']
  exact M.place_sum hM d

end Market
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
