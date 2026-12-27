module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Locate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.PrimeDiag

/-!
# Boundary symbols and non-Eisenstein localization

A symbol is a boundary if its periods on cusp pairs related by the level
group vanish, for some sufficiently small level. This subspace misses
localization altogether: at primes equal to one modulo the level, Hecke
acts as the degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Raw

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {x y : Raw A} {K L : Level}

lemma right_eq {g h : G} (hx : Fixed K x) (he : g⁻¹ * h ∈ K.sub) (a b) :
    x h a b = x g a b := by
  simpa using shift hx g he a b

lemma move {r : GQ} {g h : G} (hx : Fixed K x)
    (he : (ratG r * g)⁻¹ * h ∈ K.sub) (a b) :
    x h (r • a) (r • b) = x g a b :=
  (right_eq hx he _ _).trans (x.covariant ..)

lemma invariant {g : G} {r : GQ} (hx : Fixed K x)
    (he : g⁻¹ * ratG r * g ∈ K.sub) (a b) :
    x g (r • a) (r • b) = x g a b :=
  move hx (coset_symm (by rwa [← mul_assoc])) a b

lemma period_eq {g : G} {r : GQ} (hx : Fixed K x)
    (he : g⁻¹ * ratG r * g ∈ K.sub) (a b) :
    x g a (r • a) = x g b (r • b) := by
  apply add_right_cancel (b := x g a b)
  rw [add_comm (x g b _), cocycle]
  rw [← invariant hx he a b, cocycle]

lemma period_mul {g : G} {r : GQ} (hx : Fixed K x)
    (he : g⁻¹ * ratG r * g ∈ K.sub) (s : GQ) (a) :
    x g a ((r*s) • a) = x g a (r • a) + x g a (s • a) := by
  rw [← invariant hx he a (s • a), cocycle, mul_smul]

/-- Vanishing of level periods. Does not include fixedness. -/
def BoundaryAt (K : Level) (x : Raw A) : Prop :=
  ∀ g (r : GQ), g⁻¹ * ratG r * g ∈ K.sub → ∀ a, x g a (r • a) = 0

def Boundary (x : Raw A) : Prop := ∃ K, BoundaryAt K x

namespace BoundaryAt

lemma mono (hb : BoundaryAt K x) (h : L ≤ K) : BoundaryAt L x :=
  fun _ _ he => hb _ _ (Level.sub_mono h he)

lemma boundary (hb : BoundaryAt K x) : Boundary x := ⟨K,hb⟩

lemma of_exists (hx : Fixed K x)
    (h : ∀ g (r : GQ), g⁻¹ * ratG r * g ∈ K.sub → ∃ a, x g a (r • a) = 0) :
    BoundaryAt K x := by
  intro g r he a
  obtain ⟨b,hb⟩ := h g r he
  rwa [period_eq hx he a b]

@[simp] lemma zero : BoundaryAt K (0 : Raw A) := by simp [BoundaryAt]

lemma add (hx : BoundaryAt K x) (hy : BoundaryAt K y) : BoundaryAt K (x+y) := by
  intro g r he a; simp [hx g r he, hy g r he]

lemma neg (hx : BoundaryAt K x) : BoundaryAt K (-x) := by
  intro g r he a; simp [hx g r he]

lemma sub (hx : BoundaryAt K x) (hy : BoundaryAt K y) : BoundaryAt K (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma smul {R : Type*} [Semiring R] [Module R A]
    (hx : BoundaryAt K x) (c : R) : BoundaryAt K (c • x) := by
  intro g r he a; simp [hx g r he]

lemma map (hx : BoundaryAt K x) (f : A →+ B) : BoundaryAt K (Raw.map f x) := by
  intro g r he a; simp [hx g r he]

lemma translate (hx : BoundaryAt K x) {t : G}
    (h : ∀ k ∈ L.sub, t⁻¹ * k * t ∈ K.sub) :
    BoundaryAt L (t • x) :=
  fun g r he a => hx (g*t) r (by simpa [mul_assoc] using h _ he) a

/-- For an edge between tags over the same coset, the two endpoints
may be moved by different rational elements. -/
lemma move_pair (hb : BoundaryAt K x) (hx : Fixed K x)
    {g h : G} {r s : GQ}
    (hr : (ratG r * g)⁻¹ * h ∈ K.sub)
    (hs : (ratG s * g)⁻¹ * h ∈ K.sub) (a b) :
    x h (r • a) (s • b) = x g a b := by
  have he : g⁻¹ * ratG (r⁻¹*s) * g ∈ K.sub := by
    simpa [mul_assoc] using coset_trans hr (coset_symm hs)
  rw [← smul_inv_smul r (s • b), move hx hr, ← mul_smul, ← cocycle _ _ _ b,
      hb g (r⁻¹*s) he, add_zero]

private lemma split_neighbor {N : ℕ} [NeZero N]
    (hb : BoundaryAt (Level.principal N) x) (hx : Fixed (Level.principal N) x)
    {q : Nat.Primes} (h : (q : ℕ) ≡ 1 [MOD N]) (i : Option (ZMod q)) :
    neighbor q i • x = x := by
  ext g a b
  obtain ⟨r,hra,_,hr⟩ := neighbor_compare_cusp h g a i
  obtain ⟨s,hsb,_,hs⟩ := neighbor_compare_cusp h g b i
  simpa only [translate_apply, hra, hsb] using hb.move_pair hx hr hs a b

lemma hecke_split {N : ℕ} [NeZero N]
    (hb : BoundaryAt (Level.principal N) x) (hx : Fixed (Level.principal N) x)
    {q : Nat.Primes} (h : (q : ℕ) ≡ 1 [MOD N]) :
    hecke q x = ((q : ℕ)+1) • x := by
  simp [hecke_eq_sum, split_neighbor hb hx h]

end BoundaryAt

namespace Boundary

@[simp] lemma zero_is_boundary : Boundary (0 : Raw A) := ⟨⊤, .zero⟩

lemma add (hx : Boundary x) (hy : Boundary y) : Boundary (x+y) := by
  obtain ⟨K,hx⟩ := hx
  obtain ⟨L,hy⟩ := hy
  exact ⟨K ⊓ L, (hx.mono inf_le_left).add (hy.mono inf_le_right)⟩

lemma neg (hx : Boundary x) : Boundary (-x) :=
  Exists.imp (fun _ => BoundaryAt.neg) hx

lemma sub (hx : Boundary x) (hy : Boundary y) : Boundary (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma smul {R : Type*} [Semiring R] [Module R A]
    (hx : Boundary x) (c : R) : Boundary (c • x) :=
  Exists.imp (fun _ h => BoundaryAt.smul h c) hx

lemma map (hx : Boundary x) (f : A →+ B) : Boundary (Raw.map f x) :=
  Exists.imp (fun _ h => BoundaryAt.map h f) hx

lemma translate (hx : Boundary x) (t : G) : Boundary (t • x) := by
  obtain ⟨K,hx⟩ := hx
  obtain ⟨L,h⟩ := K.shrink t
  exact ⟨L,hx.translate h⟩

lemma apply_hecke (hx : Boundary x) (q : Nat.Primes) :
    Boundary (hecke q x) :=
  (localOp_hecke q).induction_apply zero_is_boundary (fun ha hb => ha.add hb)
    (fun ha => ha.neg) (fun _ => hx.translate _)

lemma principal (hb : Boundary x) :
    ∃ N : ℕ, N ≠ 0 ∧ Fixed (Level.principal N) x ∧ BoundaryAt (Level.principal N) x := by
  obtain ⟨K,hb⟩ := hb
  obtain ⟨L,hx⟩ := x.smooth
  obtain ⟨N,hN,h⟩ := (K ⊓ L).exists_principal_le
  exact ⟨N,hN, hx.mono (h.trans inf_le_right), hb.mono (h.trans inf_le_left)⟩

variable {p : Nat.Primes} {t : Packet p}

lemma projected (hb : Boundary x) (hp : Projects t hecke x y) :
    Boundary y :=
  hp.preserve (P := Boundary) (fun ha hb => ha.sub hb)
    (Filter.Eventually.of_forall fun _ _ ha => ha.apply_hecke _) hb

theorem zero [Module ℤ_[p] A] (hb : Boundary x) (hx : Localized t x) :
    x = 0 := by
  obtain ⟨N,hN,hfix,hb⟩ := hb.principal
  have : NeZero N := ⟨hN⟩
  exact hx.zero_of_eis hN (Filter.Eventually.of_forall fun _ => hb.hecke_split hfix)

theorem loc_zero (t : Packet p) {z : Raw (PMod p)} (hb : Boundary z) :
    loc t z = 0 :=
  (hb.projected (projects_loc t z)).zero (localized_loc ..)

end Boundary

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Raw
