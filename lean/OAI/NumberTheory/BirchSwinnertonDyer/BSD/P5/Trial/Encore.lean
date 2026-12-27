module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Width

/-!
# One continuation for all lengths

A single stream for endpoints at or beyond the critical endpoint,
reproducing sections exactly with weight at all sensors (on short
input), preserving through width. Tariff paid at longer endpoints by
temporary use of a different reproducer. No change to the weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category* C] [Preadditive C] [Price C]

def PriceDivisible (C : Type*) [Category* C] [Preadditive C] [Price C] : Prop :=
  ∀ {X Y : C} {f : X ⟶ Y} {n : ℕ}, 0 < n → ∀ {a t}, Quote (n • f) a t → Quote f a t

namespace Kit
variable {K : Kit C}

def Encore (K : Kit C) (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 1 ≤ c ∧ ∃ T : Tariff,
      ∀ d : Dial, ∃ n : ℕ, 0 < n ∧ log n ≤ c * d.v * d.r ^ δ ∧
        ∀ s : K.Scene, s.Eligible β d.v →
          ∃ F : ∀ z, s.band ⟶ K.L s.x s.p z, K.Stream s.x s.y s.b s.a s.p F ∧
            ∀ z, s.z ≤ z →
              K.Reel s.x s.b s.a s.p z β n (K.crop s.x s.p z s.p s.z ≫ F z) ∧
              (∀ t, s.cost d ≤ t → z ≤ exp t → Quote (F z) (T.cap t) t) ∧
              (∀ M, 1 ≤ M → T.bar M ≤ d.r → z ≤ exp (M*d.v) →
                Quote (F z) (T.fee M * s.cost d) (M*d.v))

end Kit

namespace Dial
variable (d : Dial)

def larger (t) (h : d.v ≤ t) : Dial := ⟨t,d.r,d.one,d.rv.trans h⟩

lemma larger_reward (N) (h : d.v ≤ N*d.v) :
    (d.larger (N*d.v) h).reward = N^2 * d.reward := by
  unfold larger reward
  change (N*d.v)^2 / (1 + log d.r) = _
  ring

end Dial

namespace Tariff

/-- Combine the tariff `S` paid at critical with the tariff `T` paid
at the requested length (including padding). -/
def joint (S T : Tariff) : Tariff where
  cap :=
    let x := Growth.id + Growth.const 1
    S.cap.comp x + T.cap.comp (x*x + Growth.id)
  fee M := S.fee (M+1) + T.fee 1 * (M+1)^2
  nn _ := add_nonneg (S.nn _) (mul_nonneg (T.nn _) (sq_nonneg _))
  bar M := max (S.bar (M+1)) (T.bar 1)

variable {X Y Z : C} {f : X ⟶ Y} {j : X ⟶ Z} {S T : Tariff} {d : Dial}

lemma quote (div : PriceDivisible C) {b z : ℝ} (nn : 0 ≤ b)
    (base : S.For d (d.reward + b) f)
    (pay : ∀ t (le : d.v ≤ t), z ≤ exp t →
      ∃ n : ℕ, 0 < n ∧ ∃ g : Y ⟶ Z, n • j = f ≫ g ∧
        T.For (d.larger t le) ((d.larger t le).reward + b) g) :
    (∀ t, d.reward + b ≤ t → z ≤ exp t → Quote j ((S.joint T).cap t) t) ∧
    (∀ M, 1 ≤ M → (S.joint T).bar M ≤ d.r → z ≤ exp (M*d.v) →
      Quote j ((S.joint T).fee M * (d.reward + b)) (M*d.v)) := by
  constructor
  · intro t ht hz
    have le : d.v ≤ t+1 := by linarith [d.earns]
    obtain ⟨n,hn,g,hg,p⟩ := pay _ le (hz.trans (exp_le_exp.mpr (by linarith)))
    let r := d.larger (t+1) le
    have gpay := (p.high _ le_rfl).mono le_rfl
      (r.earns.trans (le_add_of_nonneg_right nn))
    apply div hn; rw [hg]
    refine ((base.high (t+1) (by linarith)).comp gpay).mono ?_ (by linarith)
    simp [joint, max_eq_right (zero_le_one.trans (base.base.trans ht))]
    apply T.cap.mono
    rw [← sq]
    exact add_le_add r.upper (by linarith [d.enough])
  · intro M hm bar hz
    rw [joint] at bar
    obtain ⟨b₁,b₂⟩ := max_le_iff.mp bar
    have vp := d.pos
    have le : d.v ≤ (M+1)*d.v := by nlinarith
    obtain ⟨n,hn,g,hg,p⟩ := pay _ le (hz.trans (exp_le_exp.mpr (by linarith)))
    apply div hn; rw [hg]
    have gpay := p.ray _ le_rfl b₂
    rw [one_mul] at gpay
    refine ((base.ray (M+1) (by linarith) b₁).comp gpay).mono ?_ (by linarith [d.size])
    simp only [joint,d.larger_reward]
    rw [add_mul,mul_assoc (T.fee _),mul_add ((M+1)^2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_mul_of_one_le_left nn (by nlinarith))) (T.nn _))

end Tariff

namespace Kit
variable {K : Kit C} {β : ℝ}

theorem AllWidths.encore (all : K.AllWidths β) (div : PriceDivisible C) (one : 1 ≤ β)
    (law : K.Laws) (sep : K.Separates) (always : K.Always β)
    (crop : K.CheapCrop) :
    K.Encore β := by
  intro δ pos
  obtain ⟨c,hc,T,h⟩ := all δ pos
  obtain ⟨R,cp⟩ := crop
  obtain ⟨S,cpay⟩ := R.tariff (C := C)
  refine ⟨c,hc,T.joint (S.merge T),fun d => ?_⟩
  obtain ⟨n,hn,hlog,use⟩ := h d
  refine ⟨n,hn,hlog,fun s e => ?_⟩
  obtain ⟨f,hf,pf⟩ := use _ e
  have through := (s.critical_ge one).trans e.long
  have start := e.wide.trans through
  obtain ⟨F,hF,rfl⟩ := spread law sep always s.pair s.pos e.wide start e.long hf.2 hf.1.send
  refine ⟨F,hF,fun z ge => ⟨hF.reel law sep always s.pair s.pos e.wide through e.long hf.1 ge,
    Tariff.quote div (div_nonneg (sub_nonneg.mpr e.wide) s.pos.le) pf ?_⟩⟩
  intro t le hz
  let w := {s with z}
  have q := e.fit.mono le
  have b : |z| ≤ exp t := abs_le.mpr ⟨(abs_le.mp q.right).1.trans ge,hz⟩
  have ew : w.Eligible β (d.larger t le).v :=
    ⟨e.wide,e.long.trans ge,{q with right := b},e.room.trans (exp_le_exp.mpr le)⟩
  obtain ⟨m,hm,-,get⟩ := h (d.larger t le)
  obtain ⟨g,hg,pg⟩ := get _ ew
  refine ⟨m,hm,_,hF.via sep hg.1 start e.long ge,Tariff.For.comp ?_ pg⟩
  exact (cpay le_rfl (cp (d.size.trans le) _ q.left q.right q.left b)).mono
    ((d.larger t le).earns.trans ew.enough)

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
