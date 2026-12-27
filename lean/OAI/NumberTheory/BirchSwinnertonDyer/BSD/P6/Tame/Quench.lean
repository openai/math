module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Residue

/-!
# Toric testing of a tame edge

Approximate the symbols on a torus by rational functions. The
projection is read to finite level from their disk residue. But that
residue has valuation zero by vertical tameness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open Filter Common
open scoped Bay LocalNorm

variable {E : EC ℚ} {p q : Nat.Primes} {σ : Letters (FF E)} {y : Seas E p q}

def clip (σ : Letters (FF E)) (r : (FF E)ˣ → Bud q) : Bud.Samples q :=
  σ.map fun z => (r z.1, r z.2)

/-- Reciprocity step. For sufficiently accurate split rational
approximations, the disk residue (squared tame product)
recovers twice the Kummer projection. Up to one uniform denominator
as we work up to fixed multiples of the input.
-/
theorem PointLaw.seal (h : PointLaw E p q σ y) (hy : Flood E p q y)
    (T : Torch E p q) (K : Bay q) [K.Small]
    (l : Nat.Primes) (hl : l ≠ p) (w : K.μ l.val) :
    ∃ d : ℕ, 0 < d ∧ ∀ n a, Spark y T.x n a →
      ∀ r : (FF E)ˣ → Bud q,
        (∀ z ∈ σ, ∀ f ∈ ({z.1, z.2} : Set _), (r f).Over K ∧
          T.Fits (‖((p.val^n : ℕ) : Ω q)‖ / 2) f (r f)) →
        ∃ b ∈ K, b^(p.val^n) = (Bud.stamp (clip σ r) / (algebraMap _ _ a)^2)^d := by
  obtain ⟨c,hc,e⟩ := h.torch hy T
  obtain ⟨d,hd,k⟩ := Bud.residue K p l hl w
  refine ⟨d*c,Nat.mul_pos hd hc,fun n a ha r good => ?_⟩
  apply k c n _ ⟨K.algebraMap_mem _, (map_ne_zero _).mpr ha.1⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact ⟨(good _ hv _ (by simp)).1,(good _ hv _ (by simp)).1⟩
  let ok (z : (FF E)ˣ × (FF E)ˣ) (x : Ω q) :=
    ∀ (i : FF E →+* Ω q), visit E q i = T.t x →
    ∀ (M : Bay q) (_ : M.μ (p.val ^ n)), K ≤ M → x ∈ M →
      M.hail (p.val ^ n) ((r z.1).run x) ((r z.2).run x) =
        M.hail (p.val ^ n) (i z.1) (i z.2)
  have ev : ∀ᶠ x in Ev q, ∀ z ∈ σ, ok z x := by
    refine (eventually_all_finite (List.finite_toSet σ)).mpr ?_
    intro z hz
    obtain ⟨o,f⟩ := good z hz z.1 (by simp)
    obtain ⟨o',f'⟩ := good z hz z.2 (by simp)
    filter_upwards [ev_ne_zero,f.ev,f'.ev,(r z.1).ev_nz,(r z.2).ev_nz]
      with x nx g g' nz nz' i hi M v le hx
    have t := spec_has i (T.mem nx hx hi)
    exact v.close ⟨(o.mono le).run_mem hx,nz⟩ (t z.1)
      ⟨(o'.mono le).run_mem hx,nz'⟩ (t z.2) (g i hi) (g' i hi)
  refine ⟨_, (ev.and (ev_ne_zero.and T.visited)),?_⟩
  rintro M _ le v x ⟨fx,nx,i,hi⟩ hx z ⟨fz,nz,j,hj⟩ hz
  have blip u (fu : ∀ s ∈ σ, ok s u) (hu : u ∈ M) (g) (hg : visit E q g = T.t u) :
      Bud.blip (clip σ r) M (p.val ^ n) u = ringOut σ M (p.val ^ n) g := by
    rw [Bud.blip,clip,ringOut,List.map_map]
    exact congrArg _ (List.map_congr_left (fun s hs => fu s hs g hg M v le hu))
  rw [blip x fx hx i hi, blip z fz hz j hj]
  exact e n a ha M v x z nx hx nz hz i j hi hj


namespace Bud

def bank (s : Samples q) := (s.map fun z => silt z.1 z.2).sum

lemma stamp_ne_zero (s : Samples q) : stamp s ≠ 0 := by
  induction s with
  | nil => simp [stamp]
  | cons z s ih => exact mul_ne_zero (disk_ne_zero z.1 z.2) ih

/-- Two-step residue identity. -/
lemma ν_stamp (s : Samples q) :
    ν (stamp s) = 2 * bank s ⟨0,by simp⟩ := by
  induction s with
  | nil => simp [stamp,bank,ν_one]
  | cons z s ih =>
    let o : {x : Ω q // ‖x‖ ≤ 1} := ⟨0, by simp⟩
    change ν (disk z.1 z.2 * stamp s) = 2 * (silt z.1 z.2 o + bank s o)
    rw [ν_mul (disk_ne_zero z.1 z.2) (stamp_ne_zero _), ν_disk, ih, mul_add]
    simp [silt,o,shift_zero]

end Bud

lemma bank_clip (T : Torch E p q) (h : Dry q σ)
    (r : (FF E)ˣ → Bud q) (fit : ∀ f, T.Fits 1 f (r f)) :
    Bud.bank (clip σ r) = 0 := by
  rw [Bud.bank, clip, List.map_map]
  exact T.vertical h r fit

open IntermediateField in
private lemma larger (l : Nat.Primes) (F : (FF E)ˣ → Bay q)
    (h : ∀ f, (F f).Small) (σ : Letters (FF E)) :
    ∃ K : Bay q, K.Small ∧ K.μ l.val ∧ ∀ z ∈ σ, F z.1 ≤ K ∧ F z.2 ≤ K := by
  induction σ with
  | nil =>
    refine ⟨ℚ_[q]⟮zeta q l.val⟯,adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _),
      mem_adjoin_simple_self _ _,by simp⟩
  | cons z σ ih =>
    obtain ⟨K,sm,w,t⟩ := ih
    refine ⟨K ⊔ (F z.1 ⊔ F z.2), ?_,w.mono le_sup_left,?_⟩
    · unfold Bay.Small; infer_instance
    rw [List.forall_mem_cons]
    exact ⟨⟨le_sup_of_le_right le_sup_left,le_sup_of_le_right le_sup_right⟩,
      fun x hx => ⟨le_sup_of_le_left (t x hx).1,le_sup_of_le_left (t x hx).2⟩⟩


lemma Torch.Fits.mono {T : Torch E p q} {ε δ f b} (h : T.Fits ε f b) (le : ε ≤ δ) :
    T.Fits δ f b := by
  obtain ⟨s,p₀,lt,e⟩ := h
  exact ⟨s,p₀,lt,fun _ x y _ i =>
    (e _ x y _ i).trans_le (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

/-- The point-pairing and tame conditions force the valuation criterion
on an approximable torus. Uniform denominator, independent of depth. -/
theorem Edge.quench (h : Edge E p q σ y)
    (T : Torch E p q) (ht : T.Able) :
    ∃ d : ℕ, 0 < d ∧ ∀ n a, Spark y T.x n a →
      (p.val:ℤ)^n ∣ (d : ℤ) * Padic.valuation a := by
  choose F small rows using ht
  obtain ⟨l,hl⟩ := exists_ne p
  obtain ⟨K,hK,w,le⟩ := larger l F small σ
  obtain ⟨d,pos,eq⟩ := h.point.seal h.toFlood T K l hl w
  let D := Module.finrank ℚ_[q] K
  have dpos : 0 < D := Module.finrank_pos
  refine ⟨2*d*D, by positivity, fun n a ha => ?_⟩
  have npos : (((p.val ^ n : ℕ)) : Ω q) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  choose r over fit using fun f => rows f (min 1 (‖((p.val ^ n : ℕ) : Ω q)‖ / 2)) (by positivity)

  obtain ⟨b,hb,b_eq⟩ := eq n a ha r (by
    intro z hz f hf
    refine ⟨(over f).mono ?_,(fit f).mono (min_le_right ..)⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl; exact (le z hz).1; exact (le z hz).2)

  obtain ⟨z,vz⟩ := ν_scale K hb
  have nz := Bud.stamp_ne_zero (clip σ r)
  have val := Bud.ν_stamp (clip σ r)
  rw [bank_clip T h.dry r (fun f => (fit f).mono (min_le_left ..)),Pi.zero_apply,mul_zero] at val
  have e := congrArg ν b_eq
  rw [ν_pow,ν_pow,div_eq_mul_inv,ν_mul nz (inv_ne_zero (pow_ne_zero _
    ((map_ne_zero _).mpr ha.1))),val,ν_inv,ν_pow,ν_base] at e

  have rr : (2:ℝ)*d*D*a.valuation = (p.val^n:ℕ) * (-(z:ℝ)) := by
    rw [← vz, mul_neg, mul_left_comm (↑(p.val^n:ℕ):ℝ) _ (ν b),e]
    change _ = -((D:ℝ) * _)
    push_cast
    ring
  exact ⟨-z,by exact_mod_cast rr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
