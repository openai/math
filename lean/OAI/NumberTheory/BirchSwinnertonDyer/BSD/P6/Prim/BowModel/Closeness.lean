module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.Window

/-!
# Uniform relative continuity over the stable tube
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace BowModel
open CategoryTheory IsLocalRing
open scoped LocalNorm LocalIntAlgebra

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
local notation "L" => AlgebraicClosure K
local notation "R" => LocalInt K
local notation "O" => LocalInt L
local notation "a" => algebraMap R O
local notation "b" => algebraMap K L

open Cubic
variable {V : WeierstrassCurve ℚ} [V.IsElliptic]
    (h : ((ec V).toAV.bc (algebraMap ℚ K)).Good)
local notation "A" => AV.bc (EC.toAV (ec V)) (algebraMap ℚ K)
variable {n : ℕ} {Q : (ec V).pts K}
    (hq : Q ≠ 0) (hn : n • Q = 0)
local notation "G" => GroupModel.scheme (AV.localNeron A)

local notation "W" => fun x : GS.pts (AV.toGS A) L => Star.x x - b (Star.x Q)

include hq hn h in
private lemma scaled :
    ∃ c : Kˣ, ∀ {T : Type} [CommRing T] [IsLocalRing T] (i : O →+* T) [IsLocalHom i]
      (x y : (A).pts L), n • x ∉ fog h →
      ((G).map i rfl (cast h x) = (G).map i rfl (cast h y)) →
      ∃ u v : Oˣ, (W) x = algebraMap O L u * b c ∧ (W) y = algebraMap O L v * b c ∧ i u = i v := by
  have : ((G).bc (residue R)).IsAV := h.isAV
  have := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton
    ((G).bc (residue R)).scheme.hom
  have : IrreducibleSpace ((G).space.bc (residue R)).scheme.left :=
    inferInstanceAs (IrreducibleSpace ((G).bc (residue R)).scheme.left)
  let m := asIso (A).localNeron.generic
  obtain ⟨c,hc⟩ := (window m hq hn).uniform a
  refine ⟨c, ?_⟩
  intro T _ _ i _ x y hx hxy
  rw [mem_fog,map_nsmul,map_nsmul] at hx
  obtain ⟨u,v,hu,hv,e⟩ := hc i _ _ hx hxy
  refine ⟨u,v,?_,?_,e⟩
  · obtain ⟨_,eq⟩ := hu
    have e := eq b _ (coe_square K)
    rw [window_field] at e
    rw [← shed_cast h x]
    exact e
  · obtain ⟨_,eq⟩ := hv
    have e := eq b _ (coe_square K)
    rw [window_field] at e
    rw [← shed_cast h y]
    exact e

include h hq hn in
theorem stable_size : ∃ d : ℝ, 0 < d ∧ ∀ x, n • x ∉ fog h → ‖(W) x‖ = d := by
  obtain ⟨c,hc⟩ := scaled h hq hn
  refine ⟨‖(c:K)‖, norm_pos_iff.mpr c.ne_zero, fun x hx => ?_⟩
  obtain ⟨u,-,hu,-⟩ := hc (.id O) x x hx rfl
  rw [hu,norm_mul,norm_algebraMap']
  rw [show ‖algebraMap O L u‖ = 1 from LocalInt.isUnit_iff.mp u.isUnit,one_mul]

variable (p : Primes) [NormedAlgebra ℚ_[p] K]

include h hq hn in
theorem stable_close (X : (A).pts K) (hX : (A).extend K L X ∈ fog h)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : (A).pts L, n • x ∉ fog h →
      ‖(W) (x + (p.val ^ k) • (A).extend K L X) / (W) x - 1‖ < ε := by
  obtain ⟨c,hc⟩ := scaled h hq hn
  obtain ⟨w,w0,w1⟩ := NormedField.exists_norm_lt K (r := min ε 1) (lt_min hε one_pos)
  let z : R := ⟨w,(lt_min_iff.mp w1).2.le⟩
  let I := Ideal.span {(a) z}
  have az : ‖(a) z‖ = ‖w‖ := norm_algebraMap' L w

  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [show I = _ from rfl, Ne, Ideal.span_singleton_eq_top, LocalInt.isUnit_iff, az]
    exact (lt_min_iff.mp w1).2.ne)
  have : IsLocalRing (O ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let i := Ideal.Quotient.mk I
  have : IsLocalHom i := .of_surjective i Ideal.Quotient.mk_surjective
  have hi : RingHom.ker (i.comp a) ≠ ⊥ := by
    intro e
    have hz : z = 0 := e.le (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    exact w0.ne' (show ‖z‖ = 0 by simp [hz])
  filter_upwards [eventually_zero h p i hi X hX] with k hk x hx
  obtain ⟨u,v,hu,hv,e⟩ := hc i x (x + (p.val ^ k) • (A).extend K L X) hx
    (by rw [map_add,map_add,hk,add_zero])
  have hu' : ‖algebraMap O L u‖ = 1 := LocalInt.isUnit_iff.mp u.isUnit
  have huv := Ideal.Quotient.eq_zero_iff_mem.mp (show i ((v:O)-u) = 0 by rw [map_sub,e,sub_self])
  dsimp only at hu hv
  rw [hv,hu,mul_div_mul_right _ _ ((map_ne_zero b).mpr c.ne_zero),
    div_sub_one (norm_ne_zero_iff.mp (ne_zero_of_eq_one hu')),norm_div,hu',div_one,← map_sub]
  change ‖(v:O)-u‖ < ε
  exact (LocalInt.dvd_iff.mp (Ideal.mem_span_singleton.mp huv)).trans_lt
    (az.trans_lt (lt_min_iff.mp w1).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel
