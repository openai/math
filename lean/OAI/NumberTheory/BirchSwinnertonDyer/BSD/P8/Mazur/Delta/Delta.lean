module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Series

/-!
# A cyclotomic δ-operator

Solve an inhomogeneous Frobenius equation on the power series points and specialize.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
open Nat (Primes)
open Common P6.Patch Function CategoryTheory
open PowerSeries
open scoped PowerSeries.WithPiTopology

open Neron.Congruence

variable {p : Primes} {G : GS ℤ_[p]} {a : ℤ}

def Recurs (G : GS ℤ_[p]) (a : ℤ) : Prop :=
  let H := G.bc PadicInt.toZMod
  let F : End H := H.frob
  F^2 - (a : End H) * F + p.val = 0

lemma recurrence (h : Recurs G a) {A : Type} [CommRing A]
    (k : ZMod p →+* A) (i : ℤ_[p] →+* A) (e : k.comp PadicInt.toZMod = i)
    (z : G.pt i) (u : (qfrob k).comp i = i) :
    let F := G.map (qfrob k) u
    p.val • z - a • F z + F (F z) = 0 := by
  subst i
  let H := G.bc PadicInt.toZMod
  have := congrArg (fun f : End H => f.app k z) h
  rw [pow_two, ← zsmul_eq_mul, ← nsmul_one] at this
  intro F
  rw [show p.val • z - a • F z + F (F z) = F (F z) - a • F z + p.val • z by abel]
  exact this

def M {Y : Type} [AddCommGroup Y] (p : Primes) (a : ℤ) (F : Y →+ Y) : Y →+ Y :=
  p.val • AddMonoidHom.id Y - a • F + F.comp F

lemma M_apply {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (y : Y) :
    M p a F y = p.val • y - a • F y + F (F y) := rfl

lemma M_map {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    {F : Y →+ Y} {F' : Z →+ Z} (r : Y →+ Z) (hr : ∀ y, r (F y) = F' (r y)) (y) :
    r (M p a F y) = M p a F' (r y) := by
  simp only [M_apply, map_add, map_sub, map_nsmul, map_zsmul, hr]

lemma M_red (h : Recurs G a) (y : G.pts (R p)) :
    red (over G (R p)) (p.val : R p) 1 (M p a (G.mapPts (phi p)) y) = 0 := by
  let q := mk (p.val : R p) 1
  let i := q.comp (algebraMap ℤ_[p] (R p))
  obtain ⟨k,(hk : _ = i),hk'⟩ := exists_residual p
  have u : (qfrob k).comp i = i := by rw [← hk, ← RingHom.comp_assoc, qfrob_comp]
  let r := G.map (f := algebraMap ℤ_[p] (R p)) (g := i) q rfl
  have hr z : r (G.mapPts (phi p) z) = G.map (qfrob k) u (r z) := by
    unfold r GS.mapPts
    rw [GS.map_map, GS.map_map]
    exact G.map_congr hk'.symm z
  exact (M_map r hr y).trans (recurrence h k i hk _ u)

variable [G.IsSmooth] {b : Axis G} {δ : G.pts (R p) →+ R p}

/-- A divided Frobenius operator, defined on all points, not just the formal neighborhood. -/
def Operator (a : ℤ) (b : Axis G) (δ : G.pts (R p) →+ R p) : Prop :=
  ∀ y, E b (δ y) = p.val • M p a (G.mapPts (phi p)) y

lemma exists_operator (h : Recurs G a) (b : Axis G) : ∃ δ, Operator a b δ := by
  let m := M p a (G.mapPts (phi p))
  have hall (y) : ∃ x, E b x = p.val • m y :=
    (E_red b _).mpr (push p _ (G.lieBasisOver _ b) (M_red h y))
  choose f hf using hall
  exact ⟨⟨⟨f,E_inj b (by simp [hf])⟩,
    fun x y => show f _ = _ from E_inj b (by rw [map_add, hf, hf, hf, map_add, smul_add])⟩, hf⟩

namespace Operator

variable (h : Operator a b δ)
include h

lemma at_level {j : ℕ} [FormalBase p (Level p j)] (y : G.pts (R p)) :
    E b (qt p j (δ y)) =
      p.val • M p a (G.mapPts (levelPhi p j)) (G.mapPts (qt p j) y) := by
  rw [← map_E, h, map_nsmul]
  congr 1
  refine M_map _ (fun z => ?_) _
  rw [GS.mapPts_mapPts, GS.mapPts_mapPts]
  rfl

lemma congr {j : ℕ} (hj : 0 < j) (x y : G.pts (R p))
    (e : red (over G (R p)) X j x = red (over G (R p)) X j y) :
    qt p j (δ x) = qt p j (δ y) := by
  have := formal_level p hj
  change G.mapPts (qt p j) x = G.mapPts (qt p j) y at e
  exact E_inj b (by rw [h.at_level, h.at_level, e])

lemma top {j : ℕ} [FormalBase p (Level p (j+1))] (hj : 0 < j) (c : ℤ_[p])
    (y : G.pts (R p)) (hy : p.val^2 • G.mapPts (qt p (j+1)) y = E b (edge p j c)) :
    qt p (j+1) (δ y) = edge p j (weight p a j * c) := by
  apply (FormalBase.regular (p := p)).left
  beta_reduce
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, edge_weight p _ hj]
  apply E_inj b
  rw [map_nsmul, h.at_level, ← mul_smul, ← pow_two, ← map_nsmul, hy]
  simp only [M_apply, map_add, map_sub, map_nsmul, map_zsmul, map_E]

lemma adjust {j : ℕ} (hj : 0 < j) (c : ℤ_[p]) :
    ∃ y, red (over G (R p)) X j y = 0 ∧ qt p (j+1) (δ y) = edge p j (weight p a j * c) := by
  have h' : 0 < j+1 := by omega
  have := formal_level p h'
  let v := G.lieExtend (Level p (j+1)) (b 0)
  obtain ⟨z,hz,hz'⟩ := tangent p (over G _) _ _ (edge_sq p hj c) (edge_pi p j c) v
  obtain ⟨y,hy⟩ := red_surjective (over G (R p)) X h' z
  refine ⟨y, ?_, h.top hj c y ?_⟩
  · rw [← proj_red _ _ j.le_succ, hy]
    exact hz
  · rw [E_apply, show G.mapPts (qt p (j+1)) y = z from hy]
    exact hz'

lemma solve (g : R p) (hg : ∃ c, qt p 2 g = edge p 1 (weight p a 1 * c)) :
    ∃ y, G.mapPts (qt p 1) y = 0 ∧ δ y = g := by
  let H := over G (R p)
  let P j z := ∃ x, red H X j x = z ∧ qt p j (δ x) = qt p j g
  have step (j : ℕ) (hj : 2 ≤ j) (z) (hz : P j z) :
      ∃ w, P (j+1) w ∧ proj H X j.le_succ w = z := by
    obtain ⟨x,rfl,e⟩ := hz
    obtain ⟨s,hs⟩ := (qt_zero p (j := j) (x := g - δ x)).mp (by rw [map_sub, e, sub_self])
    obtain ⟨c,hc⟩ : weight p a j ∣ constantCoeff s := (weight_unit p a hj).dvd
    obtain ⟨y,hy,hy'⟩ := h.adjust (show 0 < j by omega) c
    refine ⟨red H X (j+1) (y+x), ⟨y+x, rfl, ?_⟩, by rw [proj_red, map_add, hy, zero_add]⟩
    rw [map_add, map_add, hy', ← hc, ← edge_of, ← hs, map_sub, sub_add_cancel]
  obtain ⟨c,hc⟩ := hg
  obtain ⟨x,hx,hx'⟩ := h.adjust Nat.zero_lt_one c
  obtain ⟨y,hy,hy'⟩ := red_exists H X (by decide : 0 < 2) P step (red H X 2 x)
    ⟨x,rfl,hx'.trans hc.symm⟩
  refine ⟨y, ?_, separate p _ _ (fun k => ?_)⟩
  · change red H X 1 y = 0
    rw [← proj_red H X (Nat.le_succ 1), hy, proj_red]
    exact hx
  · obtain ⟨z,hz,hz'⟩ := hy' k
    exact (h.congr (by omega) y z hz.symm).trans hz'

end Operator

variable (S : Type) [CommRing S] [TopologicalSpace S] [Tight S] [Algebra ℤ_[p] S]

omit [G.IsSmooth] in
private lemma sample (y : G.pts (R p)) :
    ∃ x : S → G.pts S, ∀ f : R p →ₐ[ℤ_[p]] S, x (f (t p)) = G.mapPts f y := by
  have hi : Injective (fun f : R p →ₐ[ℤ_[p]] S => f (t p)) :=
    fun f g e => AlgHom.coe_ringHom_injective (ring_ext p _ _ e)
  exact ⟨Function.extend _ (fun f => G.mapPts f y) (fun _ => 0), fun _ => hi.extend_apply ..⟩

variable [FormalBase p S]

open IsLocalRing

theorem pull (h : Recurs G a) (b : Axis G)
    (i : ℕ) (c d : ℤ_[p]) (hc : (p.val + 1 - a : ℤ_[p]) ∣ i - c) :
    ∃ x : S → G.pts S, x 1 = 0 ∧ ∀ s : S, s - 1 ∈ maximalIdeal S →
      p.val • (p.val • x s - a • x (s ^ p.val) + x ((s ^ p.val)^p.val)) =
        E b (pulse i (algebraMap ℤ_[p] S c) s -
          algebraMap ℤ_[p] S d * pulse i (algebraMap ℤ_[p] S c) (s ^ p.val)) := by
  obtain ⟨δ,hδ⟩ := exists_operator h b
  obtain ⟨y,hy,hy'⟩ := hδ.solve _ (target p a i c d hc)
  obtain ⟨x,hx⟩ := sample S y
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨f,hf⟩ := exists_ev p (1 : S) (by simp)
    obtain ⟨g,hg⟩ := eval_one p f hf
    rw [← hf, hx, hg, ← GS.mapPts_mapPts, hy, map_zero]
  · intro s hs
    obtain ⟨f,rfl⟩ := exists_ev p s hs
    have hC (z) : f (C z) = algebraMap ℤ_[p] S z := f.commutes z
    simpa only [M_apply, map_nsmul, map_add, map_sub, map_zsmul, GS.mapPts_mapPts,
      ← hx, AlgHom.comp_apply, phi_t, map_E, hy', pulse_map, map_mul, map_pow, hC] using
      congrArg (G.mapPts f) (hδ y).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
