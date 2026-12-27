module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Runs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Drawing

/-!
# Frobenius pairing by palette pairing

Transport around a pair of edges meeting at a pin over p. Both
palettes respect contacts by the inertia hypothesis; cross contacts
read the desired Frobenius class with **positive** degree.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 SharedCat
open scoped SharedCat.Cut
open scoped Kronecker _root_.Matrix


/-! ## The contact calculation -/

section

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
variable {p : Nat.Primes} {H : OpenSubgroup (GalAbs ℚ)} {K : Set GQ} {h : GalAbs ℚ}

structure Invariant (p : Nat.Primes) (H : OpenSubgroup GQ) (K : Set GQ) (h : GalAbs ℚ)
    (ρ : GQ →* Matrix ι ι R) (τ : GQ →* Matrix ι ι R)
    (L : Matrix ι Unit R) (N : Matrix Unit ι R) : Prop where
  small : K ⊆ H
  fixed : ∀ k ∈ K, τ k * L = L
  cofixed : ∀ k ∈ K, N * τ k = N
  mix : ∀ k g, ρ (k * g * k⁻¹) * τ k = τ k * ρ g
  unram : ∀ i : WeilGroup p, i.deg = 0 → path h i ∈ H →
    ρ (path h i) * L = L ∧ N * ρ (path h i) = N

namespace Invariant

variable {ρ τ : GQ →* Matrix ι ι R}
variable {L : Matrix ι Unit R} {N : Matrix Unit ι R}
variable (r : Invariant p H K h ρ τ L N)
variable {U : Tile p} {A B : Cut Seam} {u v : TimeAxis}

include r

lemma equal (w i : WeilGroup p) (sw : path h w ∈ H) (si : path h i ∈ H)
    (d : i.deg = w.deg) :
    ρ (path h i) * L = ρ (path h w) * L := by
  have pathEq : path h (w⁻¹ * i) = (path h w)⁻¹ * path h i := by
    simp [path,mul_assoc]
  have mem : path h (w⁻¹ * i) ∈ H := pathEq ▸ H.mul_mem (H.inv_mem sw) si
  calc
    _ = ρ (path h w) * (ρ (path h (w⁻¹ * i)) * L) := by
      rw [← Matrix.mul_assoc,← map_mul,pathEq,mul_inv_cancel_left]
    _ = _ := by rw [(r.unram _ (by simp [d]) mem).1]

lemma left (k) (hk : k ∈ K) (g) :
    ρ (k * g * k⁻¹) * L = τ k * (ρ g * L) := by
  rw [← Matrix.mul_assoc,← r.mix,Matrix.mul_assoc,r.fixed _ hk]

lemma mem (su : u.g ∈ H) (sv : v.g ∈ H) (k) (hk : k ∈ K) (g)
    (q : v.g⁻¹ * u.g = k * g * k⁻¹) : g ∈ H := by
  have a : g = k⁻¹ * (v.g⁻¹ * u.g) * k := by rw [q]; group
  rw [a]
  exact H.mul_mem (H.mul_mem (H.inv_mem (r.small hk)) (H.mul_mem (H.inv_mem sv) su)) (r.small hk)

lemma same (s : Stamp K h U A A 0)
    (hu : 0 < A.val u) (hv : 0 < A.val v) (c : U.Contact u v)
    (su : u.g ∈ H) (sv : v.g ∈ H) :
    ρ u.g * L = ρ v.g * L ∧ N * ρ u.g⁻¹ = N * ρ v.g⁻¹ := by
  obtain ⟨k,i,hk,d,q⟩ := s u v hu hv c
  have z := r.unram i d (r.mem su sv k hk _ q)
  constructor
  · calc
      _ = ρ v.g * (ρ (v.g⁻¹ * u.g) * L) := by
        rw [← Matrix.mul_assoc,← map_mul,mul_inv_cancel_left]
      _ = _ := by rw [q,r.left k hk,z.1,r.fixed k hk]
  · have b : N * ρ (v.g⁻¹ * u.g) * τ k = N * τ k := by
      rw [q,Matrix.mul_assoc,r.mix,← Matrix.mul_assoc,r.cofixed k hk,z.2]
    have e := congrArg (· * τ k⁻¹) b
    rw [Matrix.mul_assoc, Matrix.mul_assoc N (τ k), ← map_mul, mul_inv_cancel, map_one,
      Matrix.mul_one, Matrix.mul_one] at e
    conv_lhs => rw [← e, Matrix.mul_assoc, ← map_mul, mul_inv_cancel_right]

lemma cross {w : WeilGroup p} (sw : path h w ∈ H)
    (s : Stamp K h U A B w.deg)
    (hu : 0 < A.val u) (hv : 0 < B.val v) (c : U.Contact u v)
    (su : u.g ∈ H) (sv : v.g ∈ H) :
    N * ρ v.g⁻¹ * (ρ u.g * L) = N * (ρ (path h w) * L) := by
  obtain ⟨k,i,hk,d,q⟩ := s u v hu hv c
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ρ v.g⁻¹), ← map_mul, q,
    r.left k hk, ← Matrix.mul_assoc, r.cofixed k hk, r.equal w i sw (r.mem su sv k hk _ q) d]

end Invariant

end

variable {W Y : WW Unit}

abbrev col (W Y : WW Unit) := Coeff.GeoMap (1 : WW Unit).coeff (W * Y).coeff
abbrev row (W Y : WW Unit) := Coeff.GeoMap (W * Y).coeff (1 : WW Unit).coeff

/-- Word over the pair of axes. -/
abbrev bridge (W Y : WW Unit) (a : ℝ) : Wrd I :=
  W.focus y a * Y.focus x a

def wire (W Y : WW Unit) (ℓ : Nat.Primes) :
    GQ →* Matrix (W.ι × Y.ι) (W.ι × Y.ι) ℤ_[ℓ] where
  toFun g := W.coeff.act ℓ g ⊗ₖ 1
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, ← Matrix.mul_kronecker_mul, one_mul]

lemma wire_mix (W Y : WW Unit) (ℓ k g) :
    wire W Y ℓ (k*g*k⁻¹) * (W * Y).coeff.act ℓ k =
      (W * Y).coeff.act ℓ k * wire W Y ℓ g := by
  change (W.coeff.act ℓ _ ⊗ₖ 1) * (W.coeff.act ℓ _ ⊗ₖ Y.coeff.act ℓ _) =
    (W.coeff.act ℓ _ ⊗ₖ Y.coeff.act ℓ _) * (W.coeff.act ℓ _ ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, ← map_mul, inv_mul_cancel_right, map_mul]

def out (L : col W Y) (a : ℝ) : Label 1 (bridge W Y a) :=
  fun ℓ g => wire W Y ℓ g * L.matrix.castInt _

def back (N : row W Y) (a : ℝ) : Label (bridge W Y a) 1 :=
  fun ℓ g => N.matrix.castInt _ * wire W Y ℓ g⁻¹

lemma continuous_wire (W Y : WW Unit) (ℓ) : Continuous (wire W Y ℓ) :=
  continuous_matrix fun i j =>
    ((W.coeff.continuous_act ℓ).matrix_elem i.1 j.1).mul continuous_const

lemma continuous_out (L : col W Y) (a : ℝ) (ℓ) : Continuous (out L a ℓ) :=
  (continuous_wire W Y ℓ).matrix_mul continuous_const

lemma continuous_back (N : row W Y) (a : ℝ) (ℓ) : Continuous (back N a ℓ) :=
  continuous_const.matrix_mul ((continuous_wire W Y ℓ).comp continuous_inv)

variable {p : Nat.Primes} {H : OpenSubgroup (GalAbs ℚ)} {h : GalAbs ℚ}

lemma promote (Z : Picture p) (L : col W Y) (N : row W Y)
    (pos : W.All (fun l _ => l.neg = false)) :
    ∃ a, Publicity p Z.E (out L a) ∧ Publicity p Z.G (back N a) := by
  obtain ⟨a,he,hg⟩ := Runs.moves Z W pos
  let D := Y.focus x a
  refine ⟨a,Runs.publicity ?_ Z.e_compact,Runs.publicity ?_ Z.g_compact⟩
  · exact ((Runs.geo 1 (W*Y) Z.e_compact a L).comp
      (he.tensor (Runs.id D Z.e_compact)) :)
  · exact ((hg.tensor (Runs.id D Z.g_compact)).comp
      (Runs.geo (W*Y) 1 Z.g_compact a N) :)

public theorem pair_frob
    (W Y : WW Unit) (pos : W.All (fun a _ => a.neg = false))
    (p : Nat.Primes) (H : OpenSubgroup (GalAbs ℚ))
    (h : GalAbs ℚ) (w : WeilGroup p) (deg : 0 < w.deg)
    (σ : GalAbs ℚ) (route : σ = h * (ratPlace p).loc (WeilGroup.gal w) * h⁻¹)
    (mem : σ ∈ H)
    (L : Coeff.GeoMap (1 : WW Unit).coeff (W * Y).coeff)
    (N : Coeff.GeoMap (W * Y).coeff (1 : WW Unit).coeff)
    (unram : ∀ ℓ ≠ p, ∀ i : WeilGroup p, i.deg = 0 →
      ∀ g ∈ H, g = h * (ratPlace p).loc (WeilGroup.gal i) * h⁻¹ →
        (W.coeff.act ℓ g ⊗ₖ 1) * L.matrix.castInt _ = L.matrix.castInt _ ∧
        N.matrix.castInt _ * (W.coeff.act ℓ g ⊗ₖ 1) = N.matrix.castInt _) :
    ∃ z : ℤ, ∀ ℓ ≠ p,
      (N.matrix.castInt ℤ_[ℓ] *
        ((W.coeff.act ℓ σ ⊗ₖ (1 : Matrix Y.ι Y.ι ℤ_[ℓ])) * L.matrix.castInt ℤ_[ℓ])) () () =
        (z : ℤ_[ℓ]) := by
  subst σ
  change path h w ∈ H at mem
  let K : Set GQ := {k | k ∈ H ∧ L.conj k = L.matrix ∧ N.conj k = N.matrix}
  have small : K ⊆ H := fun _ a => a.1
  have near : K ∈ nhds 1 := by
    have hc := L.isLocallyConstant.eventually_eq 1
    have hr := N.isLocallyConstant.eventually_eq 1
    rw [L.conj_one] at hc
    rw [N.conj_one] at hr
    exact Filter.inter_mem (H.isOpen.mem_nhds H.one_mem) (hc.and hr)
  have r ℓ (ne : ℓ ≠ p) :
      Invariant p H K h (wire W Y ℓ) ((W * Y).coeff.act ℓ)
        (L.matrix.castInt _) (N.matrix.castInt _) := by
    refine ⟨small, ?_, ?_, wire_mix W Y ℓ, fun i d s => unram ℓ ne i d _ s rfl⟩
    · intro k a
      have t := L.spec ℓ k
      rw [a.2.1] at t
      exact t.trans (Matrix.mul_one _)
    · intro k a
      have t := (N.spec ℓ k).symm
      rw [a.2.2] at t
      exact t.trans (Matrix.one_mul _)
  obtain ⟨Z,z⟩ := draw w deg mem K near small
  obtain ⟨a,E,G⟩ := promote Z L N pos
  let scalar (ℓ : Nat.Primes) :=
    (N.matrix.castInt ℤ_[ℓ] * (wire W Y ℓ (path h w) * L.matrix.castInt ℤ_[ℓ])) () ()
  refine pairing (Z := Z) (r := scalar)
    ⟨Z.e_compact,fun ℓ _ => continuous_out L a ℓ,?_⟩
    ⟨Z.g_compact,fun ℓ _ => continuous_back N a ℓ,?_⟩ ?_ E G
  · intro ℓ ne u v hu hv c
    exact ((r ℓ ne).same z.stampE hu hv c (z.colorE _ hu) (z.colorE _ hv)).1
  · intro ℓ ne u v hu hv c
    exact ((r ℓ ne).same z.stampG hu hv c (z.colorG _ hu) (z.colorG _ hv)).2
  · intro ℓ ne u v hu hv c
    rw [back,out,(r ℓ ne).cross mem z.cross hu hv c (z.colorE _ hu) (z.colorG _ hv)]
    ext ⟨⟩ ⟨⟩
    simp [scalar]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
