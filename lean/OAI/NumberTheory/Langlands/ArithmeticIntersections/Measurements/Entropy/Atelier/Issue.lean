module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Glaze

/-!
# Emit side plans for resolutions

All boxes at once. Constants not optimized.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false

variable {O : Type} [CommRing O] {P : Params O}

structure Subject (P : Params O) (X : Type) where
  s : Finset ℕ
  x : ℕ → Pic P X
  z : Pic P X

variable {X : Type}

def Subject.Input (p : Subject P X) (x : Pic P X) : Prop :=
  x = p.z ∨ ∃ i ∈ p.s, x = p.x i

def Subject.start (p : Subject P X) (j : Job P) (keys : Finset Key) : State j X where
  keys := keys
  sees t := (∀ x, p.Input x → x ∈ t.quiet) ∧ ∀ i ∈ p.s, High t.tube (t.ev (p.x i))

abbrev Cellar (s : Finset ℕ) (H : ℕ) := s → Fin (H+1)

def lab {s H} (b : Cellar s H) := vary (fun _ => 0) s b

variable {N H d : ℕ} {j : Job P}

/-- Resolution, at a test. -/
def desired (K : Device H) (p : Subject P X) (b : Kaleid.Label H) : Target j X :=
  fun t k => K t.tube k p.s b (fun i => t.ev (p.x i)) (t.ev p.z)

/-- Polynomial in H, B, 1/δ. -/
def base (N H : ℕ) (B δ : ℝ) :=
  exp 100 * B * δ⁻¹ * ((N+1)+(H+1:ℝ)^N) * (2*(H:ℝ)^5)

def limit (N H d : ℕ) (B δ : ℝ) :=
  base N H B δ ^ ((4000:ℕ)^(d+1) * 10)


variable {B δ : ℝ}

lemma cost {j : Job keying} (N H d : ℕ) (pos : 0 < H) (μ : j.μ = h H^5) (b : 1 ≤ B)
    (l : 0 < δ) (u : δ ≤ 1) :
    ∃ g, GoodSize j g ∧ B ≤ exp g ∧
      ((N+1)+(H+1:ℝ)^N)*exp (-g) ≤ δ ∧
      exp (fuel (d+1)*(10*g)) = limit N H d B δ := by
  let A := (N+1)+(H+1:ℝ)^N
  have a : 1 ≤ A := by
    unfold A; linarith [show (0:ℝ) ≤ N by positivity, show 0 ≤ (H+1:ℝ)^N by positivity]
  have w : 1 ≤ 2*(H:ℝ)^5 := by
    linarith [one_le_pow₀ (n := 5) (show 1 ≤ (H:ℝ) by exact_mod_cast pos)]
  have t : 1 ≤ δ⁻¹ := (one_le_inv₀ l).mpr u
  have e : 1 ≤ exp 100 := Real.one_le_exp (by norm_num)
  let g := log (base N H B δ)
  have eq : exp g = exp 100 * B * δ⁻¹ * A * (2*(H:ℝ)^5) :=
    Real.exp_log (by unfold base; positivity)
  have large : exp 100 ≤ exp g := by
    rw [eq]
    calc
      _ = exp 100 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr

  have four : keying.box.factor = 4 := by
    unfold Frame.factor Frame.size Frame.unit keying frame
    norm_num
  refine ⟨g,⟨Real.exp_le_exp.mp large,by rw [four]; linarith [Real.add_one_le_exp 100],?_⟩,?_,?_,?_⟩
  · rw [Real.exp_neg,μ,h,show (1/(H:ℝ))^5/2 = (2*(H:ℝ)^5)⁻¹ by simp [div_eq_mul_inv]]
    apply inv_anti₀ (by positivity)
    rw [eq]
    calc
      _ = 1 * 1 * 1 * 1 * (2*(H:ℝ)^5) := by ring
      _ ≤ _ := by gcongr
  · rw [eq]
    calc
      _ = 1 * B * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
       ← div_le_iff₀' l,eq]
    calc
      A / δ = 1 * 1 * δ⁻¹ * A * 1 := by ring
      _ ≤ _ := by gcongr
  · rw [limit, ← show exp g = base N H B δ from eq, ← Real.exp_nat_mul]
    unfold fuel
    push_cast
    ring_nf

lemma start (p : Subject P X) (j : Job P) {g : ℝ} (keys : Finset Key) (l : GoodSize j g)
    (h : ∀ x, p.Input x → P.box.Bound x (exp g)) :
    ∃ T, Run (p.start j keys) T ((p.s.card+1)*exp (-g)) (10*g) ∧
      ∀ x, p.Input x → Cable T (exp (10*g)) x := by
  obtain ⟨S,r,e⟩ := clip (S := p.start j keys) l (h p.z (.inl rfl)) (fun _ m => m.1 _ (.inl rfl))
  obtain ⟨T,w,k⟩ := batch (s := p.s) (S := S) (c := exp (-g)) (g := 10*g)
    (p := fun i T => Cable T (exp (10*g)) (p.x i)) (fun i hi U hu => by
      have m : p.Input (p.x i) := .inr ⟨i,hi,rfl⟩
      obtain ⟨W,w,k⟩ := clip l (h _ m) (fun _ v => (r.grow.2 _ (hu.2 _ v)).1 _ m)
      exact ⟨W,w, fun _ => k.grow⟩)
  refine ⟨T,(r.seq w).paid (by linarith),?_⟩
  rintro _ (rfl|⟨i,m,rfl⟩)
  · exact e.grow w.grow
  · exact k T le_rfl i m


lemma hang {K : Device H} {C} (im : Image N C d K) (μ : j.μ = h H^5)
    (p : Subject P X) (m : Stripe) (size : p.s.card ≤ N) (b : Kaleid.Label H)
    {U : State j X} {keys} (s : p.start j keys ≤ U)
    {g} (large : GoodSize j g) (input : ∀ x, p.Input x → Cable U (exp g) x) :
    ∃ T, Run U T (exp (-g)) (fuel (d+1)*g) ∧
      ∀ W ≥ T, Hit m (desired K p b) (fuel (d+1)*g) W := by
  apply finish large _ m
  have showable := im.render size b
  rw [← μ] at showable
  exact showable (x := fun i => lit j (p.x i)) (z := lit j p.z) (workshop U large)
    (fun i hi => ⟨⟨_,input _ (.inr ⟨i,hi,rfl⟩),rfl⟩, fun _ ht => (s.2 _ ht).2 i hi⟩)
    (good_any ⟨_,input _ (.inl rfl),rfl⟩)

structure Issued (K : Device H) (p : Subject P X) (m : Stripe) (δ R : ℝ) (T : State j X)
    (l : Multiset (Request P X)) (y : Cellar p.s H → Pic P X) : Prop where
  cost : (l.map (Side.fee j.M)).sum ≤ credit P T.keys + δ*j.cone.arch
  accept t : (p.start j ∅).sees t → (∀ s ∈ l, Pass t s) → T.sees t
  inputs x : p.Input x → Cable T R x
  pads : ∀ k ∈ T.keys, Cable T R (pad k)
  sides : ∀ s ∈ l, |s.cut.r| ≤ R ∧ Cable T R s.x
  outputs b : Cable T R (y b)
  colors b : Duo m T (y b)
  works : ∀ᶠ k in atTop, ∀ b t, T.sees t → Glaze m (desired K p (lab b) t k) (t.ev (y b))

lemma issue {K : Device H} {C} (im : Image N C d K)
    (j : Job keying) (pos : 0 < H) (μ : j.μ = h H^5)
    (p : Subject keying X) (m : Stripe) (size : p.s.card ≤ N)
    (b : 1 ≤ B) (h : ∀ x, p.Input x → frame.Bound x B)
    (l : 0 < δ) (u : δ ≤ 1) :
    ∃ T : State j X, ∃ l y, Issued K p m δ (limit N H d B δ) T l y := by
  obtain ⟨g,g₀,b₀,cost,eq⟩ := cost N H d pos μ b l u
  obtain ⟨S,r,in₀⟩ := start p j ∅ g₀ (fun x m => (h x m).mono b₀)
  have l₀ : g ≤ 10*g := by linarith [g₀.large]
  let q := fuel (d+1)*(10*g)

  have l₁ : 10*g ≤ q := le_mul_of_one_le_left (by linarith [g₀.large]) (fuel_large _)
  classical
  obtain ⟨T,w,e⟩ := batch (s := Finset.univ) (S := S) (g := q) (c := exp (-(10*g)))
    (p := fun b => Hit m (desired K p (lab b)) q) (fun b _ U v =>
      hang im μ p m size _ (r.grow.trans v) (g₀.up l₀) (fun x hx => (in₀ x hx).grow v))
  have run : Run (p.start j ∅) T δ q := by
    refine ((r.up l₁).seq w).paid (le_trans ?_ cost)
    simp only [Finset.card_univ,Cellar,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [add_mul (_+1) (_^N)]
    gcongr
    simp
  obtain ⟨sides,f,a,v⟩ := run.sides
  have hits b := e T le_rfl b (Finset.mem_univ _)
  choose y c colors p' using hits
  rw [← eq]

  exact ⟨T,sides,y,by simpa [Subject.start,credit] using f, a,
    fun x h => ((in₀ x h).grow w.grow).more (Real.exp_le_exp.mpr l₁),
    fun k h => run.pads k h (Finset.notMem_empty _),v,c,colors,
    eventually_all.mpr p'⟩

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
