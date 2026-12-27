module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wiring.Boutique
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.TokenGate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PrefixGate

@[expose] public section
noncomputable section

/-!
The token gate and prefix gate operated directly on stocks.
A purchase is a budgeted Upgrade; all recovery implications
hold also on descendants.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Stock
open NumberField Gates Packet Packet.Wiring

variable {F K A L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {X : Stock F A} {e : Axis}
  {g : K →ₐ[ℚ] F} {m : ℕ}

section Token
open Gates.Token

variable {D : ℕ} {Q : ℝ} {b : A → ℤ} {z : ℕ → A → ℤ}

variable (K) in
private lemma token_raw (r : X.Ready e) (hm : 0 < m)
    (hq : 10000 ≤ Q) (hc : tokenCost ≤ Q) (hd : Q^tokenCost ≤ (D : ℝ))
    (hb : ∀ a ∈ X.values, b a = 0 ∨ b a = 1)
    (hz : ∀ s, Paid s → ∀ a ∈ X.values, |z s a| ≤ 1) :
    ∃ (B : Type) (Y : Stock F B) (p : B → A) (t : B → ℤ),
      X.Upgrade e Y p (1/Q) ∧
      (∀ a ∈ Y.values, |(t a : ℝ) - D^root m * b (p a)| ≤ D^root m / Q) ∧
      ∀ {C : Type} {Z : Stock F C} {q : C → B} (k : Y.Yields e Z q) (v),
        Valid m D
          (k.ready.read v (fun a => (b (p (q a)) : 𝓞 K)))
          (fun s => k.ready.read v (fun a => z s (p (q a))))
          (k.ready.read v (fun a => t (q a))) := by
  let := markerShop K X e
  have hb' : ∀ i, seed X b i = 0 ∨ seed X b i = 1 :=
    seed_bound (P := fun t : ℤ => t = 0 ∨ t = 1) (.inl rfl) hb
  have idemp : seed X b ^ 2 = seed X b := by
    ext1 i
    rcases hb' i with h|h <;> simp [h]
  have one : Small (1 : Wire A ℤ) 1 := by intro; simp
  have b' : Small (seed X b) 1 := by intro i; rcases hb' i with h|h <;> simp [h]
  have z' : ∀ s, Paid s → Small (seed X (z s)) 1 := by
    intro s hs i
    exact_mod_cast seed_bound (P := fun t : ℤ => |t| ≤ 1) (by simp) (hz s hs) i
  let ν := Int.castRingHom (𝓞 K)
  obtain ⟨B,Y,p,ρ,h,u,⟨t,w,V⟩,promise⟩ :=
    sell (ν := ν) r (tokenGate one b' z' hm hq hc hd)
  refine ⟨B,Y,p,fun a => t (p a,ρ a),h,?_,?_⟩
  · intro a ha
    simpa [seed_mk b (h.toYields.mem ha)] using w (p a,ρ a)
  · intro C Z q k v
    have val := V _ (promise k v) (by rw [← map_pow,idemp])
    simp only [test_seed ν h.toYields ρ k] at val
    exact val

/-- Integer token with face value M for a bit signal. -/
theorem token (r : X.Ready e) (hm : 0 < m)
    (hq : 10000 ≤ Q) (hc : tokenCost ≤ Q) (hd : Q^tokenCost ≤ (D : ℝ))
    {M : ℕ} (hmul : D^root m ∣ M)
    (hb : ∀ a ∈ X.values, b a = 0 ∨ b a = 1)
    (hz : ∀ s, Paid s → ∀ a ∈ X.values, |z s a| ≤ 1)
    {J : Band} (I) (cover : J.sub (window (root m) I))
    (paid : ∀ s, Paid s → ∃ k, (window s I).Inside k ∧
      X.Tagged e g k 1 (fun a => ↑(D * b a + z s a : ℤ))) :
    ∃ (B : Type) (Y : Stock F B) (p : B → A) (t : B → ℤ),
      X.Upgrade e Y p (1/Q) ∧
      (∀ a ∈ Y.values, |(t a : ℝ) - M * b (p a)| ≤ M / Q) ∧
      Y.Tagged e g J m (fun a => t a) ∧
      ∀ {C : Type} {Z : Stock F C} {q : C → B} {v}, Y.Yields e Z q →
        (∀ s, Paid s → Z.Agree e v (z s ∘ p ∘ q)) →
        Z.Agree e v (fun a => t (q a) - M * b (p (q a))) := by
  obtain ⟨B,Y,p,t,h,w,v⟩ := token_raw K r hm hq hc hd hb hz
  obtain ⟨c,eq⟩ := hmul
  rw [mul_comm] at eq
  rw [eq]
  refine ⟨B,Y,p,fun a => c * t a,h,?_,?_,?_⟩
  · intro a ha
    push_cast
    rw [mul_assoc,← mul_sub,abs_mul, abs_of_nonneg (Nat.cast_nonneg c), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (w a ha) (Nat.cast_nonneg _)
  · have tag : Y.Tagged e g J m (fun a => t a) := by
      refine h.ready.token_tag (v h.ready.self) I cover ?_
      intro s hs
      obtain ⟨k,wk,tk⟩ := paid s hs
      exact ⟨k,wk,(tk.yields h.toYields).congr (by intro; simp)⟩
    exact (tag.smul (c : 𝓞 K)).congr (by intro; simp)
  · intro C Z q l k hs u
    have a := k.ready.token_quiet l (v k l) (fun s g =>
      (hs s g).map (Int.cast (R := 𝓞 K))) u
    apply Int.cast_injective (α := 𝓞 K)
    push_cast
    rw [mul_assoc,mul_assoc,← mul_sub,← mul_sub]
    exact congrArg _ a

end Token

section Prefix
open PrefixGate

variable [Fintype L] {p : ℕ} {R N : ℝ} {b : Basis K}
  {x : L → Fin m → A → 𝓞 K}

private lemma prefix_raw (r : X.Ready e) (gr : Grain b R)
    (hp : PrimeChoice p) (hm : ∃ k : ℕ, m = p^k)
    (hn : 10000 * Real.exp R ≤ N) (hc : prefixCost ≤ N)
    {c : 𝓞 K} (pin : House c N)
    {W : ℝ} (hw : 1 ≤ W) (hl : p = 3 → Real.log W ≤ N)
    (hx : ∀ l i, ∀ a ∈ X.values, House (x l i a) W) :
    ∃ (B : Type) (Y : Stock F B) (f : B → A) (y : L → B → 𝓞 K),
      X.Upgrade e Y f (Fintype.card L * (m/N)) ∧
      (∀ l a, House (y l a) ((W*N^prefixCost)^m)) ∧
      ∀ {C : Type} {Z : Stock F C} {q : C → B} (k : Y.Yields e Z q) (l v),
        Valid p N
          (k.ready.read v (fun _ => c))
          (fun i => k.ready.read v (x l i ∘ f ∘ q))
          (k.ready.read v (y l ∘ q)) := by
  let := fullShop X e gr
  let := digits X e gr
  have sm (l i) : Small (seed X (x l i)) W :=
    seed_bound (P := fun t => House t W) (House.zero.mono (by linarith)) (hx l i)
  have pin' : Small (fun _ : A × ℕ => c) N := fun _ => pin
  let ν := RingHom.id (𝓞 K)
  have buy := Ticket.Buys.several (fun l => prefixGate hp hm hn hc pin' hw hl (sm l))
  obtain ⟨B,Y,f,ρ,h,u,g,promise⟩ := sell (ν := ν) r buy
  choose set sub t w val using g
  refine ⟨B,Y,f,fun l a => t l (f a,ρ a),h,fun l _ => w l _,?_⟩
  intro C Z q k l v
  have valid := val l _ (sub l (promise k v))
  simp only [test_seed ν h.toYields ρ k] at valid
  exact valid

/-- Prefix every lane independently, taking m input slots at each. -/
theorem unlock (r : X.Ready e) (gr : Grain b R)
    (hp : PrimeChoice p) (hm : ∃ k : ℕ, m = p^k)
    {v : FPlace F} (hv : v.p.val = p)
    (hn : 10000 * Real.exp R ≤ N) (hc : prefixCost ≤ N)
    {w : ℕ} (hl : p = 3 → w * Real.log p + R ≤ N)
    (hx : ∀ l i, ∀ a ∈ X.values, InCube b (p^w) (x l i a))
    {s : ℕ} {I J slot : Band}
    (cover : J.sub (band N m I)) (hi : (band N 1 I).Inside slot)
    (tag : ∀ l i, X.Tagged e g slot s (x l i)) :
    ∃ (B : Type) (Y : Stock F B) (f : B → A) (y : L → B → 𝓞 K),
      X.Upgrade e Y f (Fintype.card L * (m/N)) ∧
      (∀ l a, Box b (y l a) (p^(m*w) * N^(m*(prefixCost+2)))) ∧
      (∀ l, Y.Tagged e g J (m*s) (y l)) ∧
      ∀ {C : Type} {Z : Stock F C} {q : C → B}, Y.Yields e Z q → ∀ l,
        (∀ u : Z.QuietPair e v, (p : 𝓞 K)^(m*w) ∣ y l (q u.a) - y l (q u.b)) →
        ∀ i, Z.Agree e v (x l i ∘ f ∘ q) := by
  obtain ⟨inst⟩ := Places.nonempty K
  obtain ⟨c,hc',cp⟩ := exists_pin v.p b
  rw [hv] at cp
  have mp : 0 < m := by obtain ⟨k,rfl⟩ := hm; exact pow_pos hp.prime.pos _
  have po : (1 : ℝ) ≤ p := by linarith [hp.two]
  have pp : (0 : ℝ) < p := zero_lt_one.trans_le po
  have pin : House c N := by
    refine (gr.cube cp).mono (le_trans ?_ hn)
    rw [Nat.cast_pow]
    gcongr
    nlinarith [hp.three]
  have one := Real.one_le_exp gr.pos.le
  have en : Real.exp R ≤ N := by linarith
  have np := (Real.exp_pos _).trans_le en
  let W : ℝ := p^w * Real.exp R
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ po) one
  have log (h : p = 3) : Real.log W ≤ N := by
    unfold W
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
    exact hl h
  obtain ⟨B,Y,f,y,step,house,val⟩ := prefix_raw (x := x) r gr hp hm hn hc pin hw log
    (fun l i a ha => by simpa [W] using gr.cube (hx l i a ha))
  refine ⟨B,Y,f,y,step,?_,?_,?_⟩
  · intro l a
    apply (gr.box (house l a)).mono
    unfold W
    calc
      _ ≤ (p^w * N * N^prefixCost)^m * N^m := by
        gcongr
        exact en.trans (le_self_pow₀ (one.trans en) mp.ne')
      _ = _ := by
        rw [mul_comm m, mul_comm m, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        ring
  · intro l
    exact step.ready.prefix_tag (val step.ready.self l) I slot cover hi
      (fun i => (tag l i).yields step.toYields)
  · intro C Z q k l con
    exact k.ready.prefix_agree v hp hv hc' (val k l v)
      (fun _ ha i => hx l i _ (step.toYields.mem (k.mem ha))) con

end Prefix
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock
