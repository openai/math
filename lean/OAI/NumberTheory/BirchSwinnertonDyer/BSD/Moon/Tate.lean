module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorRoots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.OmegaExp

/-!
# Tate twists

`Box.Tate v k` has stalks PMod p, with sections defined via
étale-local coordinates in Tate frames (primitive p-power roots of unity).
`v : X.Inv p` ensures p invertible. We use fixed exponential coordinates
at all geometric points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Modular.Auto Land CategoryTheory

variable {X Y : Land} {p : Nat.Primes} {n m : ℕ}

theorem Land.Inv.cast_pow_ne_zero (v : X.Inv p) (x : X.Pt) (n : ℕ) :
    ((p.val ^ n : ℕ) : Ω x.color) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ (Ω.prime_nonzero (v x))

/-- Tate frame of level n: at each point a p-adic unit whose action on the
standard generator, in exponential coordinates, is given by a global root of unity.
Only its class mod p^n matters. -/
def TFrame (p : Nat.Primes) (n : ℕ) (ρ : X.Pt → ℤ_[p]ˣ) : Prop :=
  ∃ a : X.Sec, a ^ (p.val ^ n) = 1 ∧
    ∀ x, x.eval a = Ω.exp x.color (ρ x • (PMod.gen n : PMod p))

namespace TFrame

variable {ρ σ : X.Pt → ℤ_[p]ˣ}

theorem res (h : TFrame p n ρ) (f : Y ⟶ X) : TFrame p n (fun y => ρ (f y)) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨f.res a, by rw [← map_pow, ha, map_one], fun y =>
    (eval_apply ..).symm.trans (e (f y))⟩

theorem zero : TFrame p 0 ρ :=
  ⟨1, by simp, fun _ => by simp⟩

theorem lower (h : TFrame p n ρ) (hle : m ≤ n) : TFrame p m ρ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a ^ (p.val ^ l), by rw [← pow_mul, mul_comm, ← pow_add, ha], fun x => by
    rw [map_pow, e x, ← Ω.exp_nsmul, smul_comm, gen_nsmul]⟩

/-- Action on any t, not just the standard generator. -/
theorem acts (h : TFrame p n ρ) {t : PMod p} (ht : Killed p n t) :
    ∃ a : X.Sec, a ^ (p.val ^ n) = 1 ∧
      ∀ x, x.eval a = Ω.exp x.color (ρ x • t) := by
  obtain ⟨k,rfl⟩ := ht.multiple
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a ^ k, by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow], fun x => by
    rw [map_pow, e x, ← Ω.exp_nsmul, smul_comm]⟩

theorem mul_const (h : TFrame p n ρ) (r : ℤ_[p]ˣ) :
    TFrame p n (fun x => ρ x * r) := by
  simpa only [TFrame, mul_smul] using h.acts (killed_gen.smul r)

theorem agree (v : X.Inv p) (hρ : TFrame p n ρ) (hσ : TFrame p n σ)
    (x : X.Pt) (e : ρ x = σ x) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      ∀ z, ρ (f z) • (PMod.gen n : PMod p) = σ (f z) • PMod.gen n := by
  obtain ⟨a,ha,ea⟩ := hρ
  obtain ⟨b,hb,eb⟩ := hσ
  obtain ⟨Y,f,y,hf,hy,hab⟩ := eq_root (v.cast_pow_ne_zero x n)
    (ha.trans hb.symm) (by simp [ea]) (by rw [ea,eb,e])
  refine ⟨Y,f,y,hf,hy,fun z => Ω.exp_injective (v (f z)) ?_⟩
  rw [← ea, ← eb, eval_apply, eval_apply, hab]

/-- Two frames locally differ by a constant, modulo p^n. -/
theorem reframe (v : X.Inv p) (hρ : TFrame p n ρ) (hσ : TFrame p n σ)
    (k : ℤ) {t : PMod p} (ht : Killed p n t) :
    Loc X (fun _ e => ∃ u, Killed p n u ∧
      ∀ y, ρ (e y) ^ k • t = σ (e y) ^ k • u) := by
  constructor
  intro Y f R hr y
  let r := (σ (f y))⁻¹ * ρ (f y)
  obtain ⟨Z,g,z,hg,hz,h⟩ := agree (v.pull f) (hρ.res f) ((hσ.res f).mul_const r)
    y (by simp [r])
  refine hz ▸ hr g hg ⟨r ^ k • t, ht.smul _, fun z => ?_⟩ z
  simpa only [comp_apply, mul_zpow, mul_smul] using ht.zpow_smul_eq (h z) k

theorem exists_at (v : X.Inv p) (n : ℕ) (x : X.Pt) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      ∃ ρ : Y.Pt → ℤ_[p]ˣ, TFrame p n ρ := by
  cases n with
  | zero => exact ⟨_,𝟙 X,x,.id _,rfl,1,zero⟩
  | succ n =>
    have hp := Ω.primitive (v x) (n+1)
    obtain ⟨Y,f,y,a,hf,hy,_,ha,h⟩ := lift_root (Ω.exp_ne_zero _ _)
      (v.cast_pow_ne_zero x (n+1)) (hp.pow_eq_one.trans (map_one _).symm)
    rw [map_one] at ha
    let y' : Y.Pt := ⟨x.color,y⟩
    have hn : y'.eval (a^(p.val^n) - 1) ≠ 0 := by
      change y.eval _ ≠ 0
      rw [map_sub, map_pow, map_one, h, sub_ne_zero]
      exact fun e => (pow_lt_pow_right₀ p.prop.one_lt (Nat.lt_succ_self n)).not_ge
        (Nat.le_of_dvd (pow_pos p.prop.pos _) (hp.dvd_of_pow_eq_one _ e))
    obtain ⟨Z,g,z,hg,hz,hu⟩ := invert_section hn
    refine ⟨Z,g ≫ f,z,hg.comp hf,?_,?_⟩
    · rw [comp_apply, hz]
      exact congrArg (Pt.mk x.color) hy
    have hb : (g.res a) ^ (p.val ^ (n+1)) = 1 := by rw [← map_pow,ha,map_one]
    have hb' (z : Z.Pt) : IsPrimitiveRoot (z.eval (g.res a)) (p.val ^ (n+1)) := by
      apply IsPrimitiveRoot.iff_orderOf.mpr
      apply orderOf_eq_prime_pow ?_ (by rw [← map_pow,hb,map_one])
      simpa [sub_eq_zero] using (hu.map z.eval).ne_zero
    choose ρ hρ using fun z => Ω.exists_exp_unit (v (f (g z))) (hb' z)
    exact ⟨ρ,g.res a,hb,fun z => (hρ z).symm⟩

theorem locally (v : X.Inv p) (n : ℕ) :
    Loc X (fun Y _ => ∃ ρ : Y.Pt → ℤ_[p]ˣ, TFrame p n ρ) := by
  constructor
  intro Y f R hr y
  obtain ⟨Z,g,z,hg,rfl,h⟩ := exists_at (v.pull f) n y
  exact hr g hg h z

end TFrame

/-- Sections of the k-th Tate twist: locally framed. -/
def TGl (p : Nat.Primes) (k : ℤ) (s : X.Pt → PMod p) : Prop :=
  Loc X (fun Y f => ∃ (n : ℕ) (ρ : Y.Pt → ℤ_[p]ˣ), TFrame p n ρ ∧
    ∃ t, Killed p n t ∧ ∀ y, s (f y) = ρ y ^ k • t)

namespace TGl

variable {k l : ℤ} {s t : X.Pt → PMod p}

theorem loc (h : TGl p k s) :
    Loc X (fun Y f => ∃ (n : ℕ) (ρ : Y.Pt → ℤ_[p]ˣ), TFrame p n ρ ∧
      ∃ a, Killed p n a ∧ ∀ y, s (f y) = ρ y ^ k • a) := h

theorem res (h : TGl p k s) (f : Y ⟶ X) : TGl p k (fun y => s (f y)) := h.loc.res f

theorem descent (h : Loc X (fun _ f => TGl p k (fun y => s (f y)))) : TGl p k s :=
  Loc.join h

theorem mk {ρ : X.Pt → ℤ_[p]ˣ} (hρ : TFrame p n ρ)
    {a : PMod p} (ha : Killed p n a) (e : ∀ x, s x = ρ x ^ k • a) :
    TGl p k s :=
  Loc.pure (fun _ f => ⟨_, _, hρ.res f, _, ha, fun _ => e _⟩)

theorem zero : TGl p k (fun _ : X.Pt => 0) :=
  mk (ρ := 1) .zero killed_zero (fun _ => (smul_zero _).symm)

theorem joint (v : X.Inv p) (hs : TGl p k s) (ht : TGl p l t) :
    Loc X (fun Y f => ∃ (n : ℕ) (ρ : Y.Pt → ℤ_[p]ˣ), TFrame p n ρ ∧
      (∃ a, Killed p n a ∧ ∀ y, s (f y) = ρ y ^ k • a) ∧
      (∃ b, Killed p n b ∧ ∀ y, t (f y) = ρ y ^ l • b)) := by
  refine hs.loc.bind ?_
  rintro Y f ⟨n,ρ,hρ,a,ha,ea⟩
  refine (ht.loc.res f).bind ?_
  rintro Z g ⟨m,σ,hσ,b,hb,eb⟩
  have w := v.pull (g ≫ f)
  rcases le_total n m with h|h
  · refine (TFrame.reframe w (hρ.res g) (hσ.lower h) k ha).mono ?_
    rintro W i ⟨a',ha',e⟩
    exact ⟨_,_,hσ.res i,⟨a',ha'.mono h,fun _ => (ea _).trans (e _)⟩,
      b,hb,fun z => eb (i z)⟩
  · refine (TFrame.reframe w hσ ((hρ.res g).lower h) l hb).mono ?_
    rintro W i ⟨b',hb',e⟩
    exact ⟨_,_,hρ.res (i ≫ g),⟨a,ha,fun z => ea (g (i z))⟩,
      b',hb'.mono h,fun _ => (eb _).trans (e _)⟩

theorem add (v : X.Inv p) (hs : TGl p k s) (ht : TGl p k t) :
    TGl p k (fun x => s x + t x) := by
  refine (joint v hs ht).mono ?_
  rintro Y f ⟨n,ρ,hρ,⟨a,ha,ea⟩,b,hb,eb⟩
  exact ⟨n,ρ,hρ,a+b,ha.add hb,fun y => by beta_reduce; rw [ea,eb,smul_add]⟩

theorem neg (hs : TGl p k s) : TGl p k (fun x => -s x) := by
  refine hs.loc.mono ?_
  rintro Y f ⟨n,ρ,hρ,a,ha,e⟩
  exact ⟨n,ρ,hρ,-a,ha.neg,fun y => by beta_reduce; rw [e,smul_neg]⟩

theorem smul (hs : TGl p k s) (r : ℤ_[p]) : TGl p k (fun x => r • s x) := by
  refine hs.loc.mono ?_
  rintro Y f ⟨n,ρ,hρ,a,ha,e⟩
  exact ⟨n,ρ,hρ,r • a,ha.smul _,fun y => by beta_reduce; rw [e,smul_comm]⟩

theorem realize (v : X.Inv p) (k : ℤ) (x : X.Pt) (a : PMod p) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      ∃ s, TGl p k s ∧ s y = a := by
  obtain ⟨n,ha⟩ := primary_pmod a
  obtain ⟨Y,f,y,hf,hy,ρ,hρ⟩ := TFrame.exists_at v n x
  exact ⟨Y,f,y,hf,hy,_,mk hρ (ha.smul (ρ y ^ k)⁻¹) (fun _ => rfl),smul_inv_smul _ _⟩

theorem sep (hs : TGl p k s) (P : X.Pt → Prop)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → (∀ y, s (f y) = 0) → ∀ y, P (f y)) :
    ∀ x, s x = 0 → P x := by
  refine hs.loc.here (fun x => s x = 0 → P x) ?_
  rintro Y f hf ⟨n,ρ,hρ,a,ha,e⟩ y hy
  have : a = 0 := smul_left_cancel (ρ y ^ k) (by rw [← e,hy,smul_zero])
  exact h f hf (fun _ => by rw [e,this,smul_zero]) y

/-- Weight zero: locally constant. -/
theorem weight_zero (v : X.Inv p) :
    TGl p 0 s ↔ Loc X (fun _ f => ∃ a, ∀ y, s (f y) = a) := by
  constructor
  · intro h
    refine h.loc.mono ?_
    rintro Y f ⟨n,ρ,hρ,a,_,e⟩
    exact ⟨a, by simpa using e⟩
  · intro h
    refine h.bind ?_
    rintro Y f ⟨a,e⟩
    obtain ⟨n,ha⟩ := primary_pmod a
    refine (TFrame.locally (v.pull f) n).mono ?_
    rintro Z g ⟨ρ,hρ⟩
    exact ⟨n,ρ,hρ,a,ha,fun z => by simp [e]⟩

theorem of_root (v : X.Inv p) {a : X.Sec} (ha : a ^ (p.val ^ n) = 1)
    (e : ∀ x, x.eval a = Ω.exp x.color (s x)) : TGl p 1 s := by
  refine (TFrame.locally v n).bind ?_
  rintro Y f ⟨ρ,hρ⟩
  constructor
  intro Z g R h z
  let t := (ρ (g z))⁻¹ • s (f (g z))
  have ks (x : X.Pt) : Killed p n (s x) := by
    apply Ω.exp_injective (v x)
    rw [Ω.exp_nsmul, Ω.exp_zero, ← e, ← map_pow, ha, map_one]
  have kt : Killed p n t := (ks _).smul _
  obtain ⟨b,hb,eb⟩ := (hρ.res g).acts kt
  have eq : z.eval b = z.eval ((g ≫ f).res a) := by
    rw [eb, ← eval_apply, e]
    simp [t]
  obtain ⟨W,i,w,hi,hw,hab⟩ := eq_root ((v.pull (g ≫ f)).cast_pow_ne_zero z n)
    (by rw [hb, ← map_pow, ha, map_one]) (by simp [eb]) eq
  rw [← hw]
  refine h i hi ⟨n,_, hρ.res (i ≫ g), t, kt, fun u => ?_⟩ w
  rw [zpow_one]
  apply Ω.exp_injective (v _)
  rw [← e]
  change ((g ≫ f) (i u)).eval a = Ω.exp (i u).color (ρ (g (i u)) • t)
  rw [← eb, eval_apply, eval_apply, eval_apply, hab]

/-- Weight one: locally actual roots of unity. -/
theorem weight_one (v : X.Inv p) :
    TGl p 1 s ↔ Loc X (fun Y f => ∃ (n : ℕ) (a : Y.Sec),
      a ^ (p.val ^ n) = 1 ∧ ∀ y, y.eval a = Ω.exp y.color (s (f y))) := by
  constructor
  · intro h
    refine h.loc.mono ?_
    rintro Y f ⟨n,ρ,hρ,t,ht,e⟩
    obtain ⟨a,ha,ea⟩ := hρ.acts ht
    exact ⟨n,a,ha,fun y => by rw [ea,e,zpow_one]⟩
  · intro h
    refine descent (h.mono ?_)
    rintro Y f ⟨n,a,ha,e⟩
    exact of_root (v.pull f) ha e

end TGl

namespace Box

open Plate

variable (v : X.Inv p) (k : ℤ)

/-- Weight k Tate box. -/
@[instance_reducible]
def Tate : Box X where
  stalk _ := DG.single (PMod p)
  Gl _ _ := TGl p k
  law := {
    bdd := ⟨0,fun _ => (DG.single_single _ _).ge⟩
    gl_zero _ _ := TGl.zero
    gl_add _ f _ _ := TGl.add (v.pull f)
    gl_neg _ _ _ := TGl.neg
    gl_d _ _ _ _ := TGl.zero
    gl_part _ _ _ hs i := by
      simp only [DG.single_part]
      by_cases h : i = 0
      · simpa only [_root_.ite_eq_left h] using hs
      · simp only [_root_.ite_eq_right h]
        exact TGl.zero
    gl_res _ _ _ hs _ := TGl.res hs
    descent _ _ _ := TGl.descent
    realize _ f P h y a := by
      obtain ⟨Z,g,z,hg,rfl,s,hs,rfl⟩ := TGl.realize (v.pull f) k y a
      exact h g hg s hs z
    sep _ _ _ := TGl.sep
  }

theorem pull_Tate (f : Y ⟶ X) : pull f (Tate v k) = Tate (v.pull f) k := rfl

theorem stalk_Tate (x : X.Pt) : (Tate v k).stalk x = DG.single (PMod p) := rfl

theorem gl_Tate (f : Y ⟶ X) (s : Y.Pt → PMod p) :
    (Tate v k).Gl f s ↔ TGl p k s := Iff.rfl

theorem Gl.tgl {v k} {f : Y ⟶ X} {s : Y.Pt → PMod p}
    (hs : (Tate v k).Gl f s) : TGl p k s := hs

@[simp] theorem rawSingle_Tate : (Tate v k).RawSingle 0 :=
  fun _ => DG.single_single _ _

@[simp] theorem rawPrimary_Tate : RawPrimary p (Tate v k) :=
  fun _ => primary_pmod

@[simp] theorem primary_Tate : Primary p (Tate v k) :=
  (rawPrimary_Tate v k).primary

@[simp] theorem isDivisible_Tate : IsDivisible (Tate v k) :=
  fun _ => divisible_pmod

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
