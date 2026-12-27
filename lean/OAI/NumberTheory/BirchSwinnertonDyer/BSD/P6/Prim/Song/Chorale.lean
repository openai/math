module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Harmony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.GER

/-! First trace in the étale direction, then apply connected explicit reciprocity. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "O" => Gauss ℤ_[p]
local notation "G" => GalAbs K
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

local notation "Pts" => refE.pts Ka

/-- Theta-like system. Only required to satisfy the laws on points clear of
the excluded reduction locus. -/
structure Score (B : Rod p e) where
  modulus : ℕ
  val : Pts → Ka
  gal_eq (g : G) {x : Pts} (hx : modulus • x ∉ B.H) : g (val x) = val (gal g • x)
  unit {x : Pts} (hx : modulus • x ∉ B.H) : ‖val x‖ = 1
  dist (k : ℕ) {x : Pts} (hx : modulus • x ∉ B.H) :
    ∏ᶠ r : {y // (p.val ^ k) • y = x}, val r.val = val x

namespace Score

variable {B : Rod p e} (U : Score B)

def Quiet (a : Beat B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ x : Pts, U.modulus • x ∉ B.H →
    ‖U.val (x + a.move j) / U.val x - 1‖ < ε

def HasRate (y : Pts) (a : Beat B) (D : K) : Prop :=
  Tendsto (fun j =>
    (U.val (y + a.move j) / U.val y - 1) / (p.val : Ka)^j)
    atTop (𝓝 (algebraMap K Ka D))

structure Split where
  s : Pts
  front : s ∈ B.H
  holds (g : G) : gal g • s = s
  b : Pts
  rear : b ∈ B.rear
  stays (g : G) : gal g • b = b
  far : U.modulus • b ∉ B.H

lemma split {y : Pts} (hy : U.modulus • y ∉ B.H) (hf : ∀ g : G, gal g • y = y)
    {d : ℕ} (hd : 0 < d) (hy' : d • y = 0) :
    ∃ R : U.Split, R.s + R.b = y := by
  obtain ⟨s,hs,b,hb,rfl⟩ := B.separate hd hy'
  have both (g : G) : gal g • s = s ∧ gal g • b = b :=
    B.unique (B.gal_mem hs g) (B.rear_gal hb g) hs hb (by rw [← smul_add, hf])
  refine ⟨⟨s,hs,fun g => (both g).1,b,hb,fun g => (both g).2,?_⟩, rfl⟩
  intro he; exact hy (by rw [smul_add]; exact B.H.add_mem (B.H.nsmul_mem hs _) he)

lemma dist_pair {x b : Pts} (hx : x ∈ B.H) (hb : b ∈ B.rear)
    (hfar : U.modulus • (x+b) ∉ B.H) (n : ℕ) :
    ∏ᶠ i : B.hall.Row n x, ∏ᶠ j : B.rearHall.Row n b, U.val (i.val + j.val) =
      U.val (x+b) := by
  let := Fintype.ofFinite (B.hall.Row n x)
  let := Fintype.ofFinite (B.rearHall.Row n b)
  rw [← U.dist n hfar, ← finprod_comp_equiv (B.merge hx hb rfl n)
    (f := fun r => U.val r.val)]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_prod_type]
  rfl

namespace Split
variable {U} (R : U.Split)

abbrev J (k : ℕ) := B.rearHall.Row k R.b

abbrev τ (k : ℕ) (g : G) : Equiv.Perm (R.J k) := B.rearHall.echo k g (R.stays g)

lemma far_add {x} (hx : x ∈ B.H) {k : ℕ} (j : R.J k) :
    U.modulus • (x+j.val) ∉ B.H := by
  intro h
  rw [smul_add] at h
  have hv := B.H.sub_mem h (B.H.nsmul_mem hx U.modulus)
  rw [add_sub_cancel_left] at hv
  exact R.far (by rw [← j.property.2, smul_comm]; exact B.H.nsmul_mem hv _)

def voice : Voice B where
  s := R.s
  mem := R.front
  fixed := R.holds
  val k x := ∏ᶠ j : R.J k, U.val (x + j.val)
  gal_eq g k x hx := by
    let := Fintype.ofFinite (R.J k)
    simp only [finprod_eq_prod_of_fintype]
    rw [map_prod, ← Equiv.prod_comp (R.τ k g)]
    exact Finset.prod_congr rfl (fun j _ => by
      rw [U.gal_eq g (R.far_add hx _), smul_add, B.rearHall.gal_echo (R.stays g)])
  unit k x hx := by
    let := Fintype.ofFinite (R.J k)
    rw [finprod_eq_prod_of_fintype, norm_prod]
    exact Finset.prod_eq_one (fun j _ => U.unit (R.far_add hx _))
  dist k n x hx := by
    change (∏ᶠ i : B.hall.Row n x, ∏ᶠ j : B.rearHall.Row (k+n) R.b, U.val (i.val+j.val)) = _
    simp_rw [fun y => B.rearHall.prod_combine k n R.b (fun r => U.val (y+r))]

    let := Fintype.ofFinite (B.hall.Row n x)
    let := Fintype.ofFinite (B.rearHall.Row k R.b)
    simp only [finprod_eq_prod_of_fintype]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← finprod_eq_prod_of_fintype]
    exact U.dist_pair hx j.property.1 (R.far_add hx j) n

lemma val_zero (x) : R.voice.val 0 x = U.val (x+R.b) :=
  B.rearHall.prod_zero R.rear (fun y => U.val (x+y))

omit [Palette] in
private lemma prod_close {ε : ℝ} (he : 0 < ε) {I : Type} (z : I → Ka)
    (hz : ∀ i, ‖z i‖ = 1) (hc : ∀ i, ‖z i - 1‖ < ε) (s : Finset I) :
    ‖(∏ i ∈ s, z i) - 1‖ < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, show ∀ a b : Ka, a*b-1 = a*(b-1)+(a-1) by intros; ring]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ (hc _))
    rwa [norm_mul, hz, one_mul]

lemma quiet (a : Beat B) (h : U.Quiet a) : R.voice.Quiet a := by
  intro ε he
  filter_upwards [h ε he] with j hj k x hx
  let := Fintype.ofFinite (R.J k)
  simp only [voice, finprod_eq_prod_of_fintype, ← Finset.prod_div_distrib, add_right_comm x (a.move j)]
  apply prod_close he
  · intro i
    rw [norm_div, U.unit (R.far_add hx i), add_right_comm, U.unit
      (R.far_add (B.H.add_mem hx (a.move_mem j)) i), div_one]
  · exact fun i => hj _ (R.far_add hx i)

end Split

/-- Explicit reciprocity on all lifts of a single torsion point.
Independent of ordering, coordinate lifts, and Kummer roots. -/
theorem recital [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (a : Beat B) (hq : U.Quiet a)
    {y : Pts} (hy : U.modulus • y ∉ B.H) (hf : ∀ g : G, gal g • y = y)
    {d : ℕ} (hd : 0 < d) (hy' : d • y = 0)
    {D : K} (hD : U.HasRate y a D) (t h m : ℕ) :
    ∀ᶠ n in atTop, ∀ {I : Type} [Finite I]
        (x : I ≃ {z : Pts // (p.val ^ (n-m)) • z = y})
        (τ : G → Equiv.Perm I)
        (_ : ∀ g i, gal g • (x (τ g i)).val = (x i).val)
        (v : I → Oˣ)
        (_ : ∀ i, t • (x i).val = note p e n (v i).val),
      Echoes e τ (fun i => U.val (x i).val) (fun g i => a.key t h g (v i))
        (QModZ.ofPadic (-(Algebra.trace ℚ_[p] K D) / (p.val : ℚ_[p])^m / (p.val : ℚ_[p])^h)) := by
  obtain ⟨R,rfl⟩ := U.split hy hf hd hy'
  have ger := R.voice.ger a (R.quiet a hq) (D := D) (by
    simp only [R.val_zero, add_right_comm _ _ R.b]
    exact hD) t h m
  filter_upwards [ger, eventually_ge_atTop h] with n ans hn
  intro I _ x τ hx v hv

  let k := n-m
  let π : R.voice.S k × R.J k ≃ I := (B.merge R.front R.rear rfl k).trans x.symm
  have hπ (i j) : (x (π (i,j))).val = i.val + j.val :=
    congrArg Subtype.val (x.apply_symm_apply _)
  have hi (i : R.voice.S k) (j : R.J k) : t • i.val = note p e n (B.idm * (v (π (i,j))).val) :=
    B.front_eq (B.H.nsmul_mem i.property.1 t) (B.rear.nsmul_mem j.property.1 t)
      (by rw [← smul_add, ← hπ, hv])
  let j₀ : R.J k := Classical.choice (B.rearHall.nonempty_row k R.rear)
  let w i := v (π (i,j₀))
  refine echoes_trace (R.voice.τ k) (R.τ k) π ?_ (fun g i => a.key t h g (w i)) ?_ ?_
  · intro g i j
    apply x.injective
    apply Subtype.ext
    apply (MulAction.injective (gal g))
    dsimp only
    rw [hx, hπ, hπ, smul_add, B.hall.gal_echo (R.voice.fixed g), B.rearHall.gal_echo (R.stays g)]
  · intro g i j
    exact a.key_congr t h (drop_lower hn ((note_inj ..).mp ((hi i j).symm.trans (hi i j₀)))) g
  · simp only [hπ]
    exact ans w (fun i => hi i j₀)

end Score
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
