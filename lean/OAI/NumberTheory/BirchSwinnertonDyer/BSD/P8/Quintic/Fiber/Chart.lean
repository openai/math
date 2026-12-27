module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Tuple coordinates for the two cocycles

The tuples are in `F.pts K`. Over a field containing H and
a choice of √11, we call the pair of choices a chart. On
an algebraic closure, the two cocycles are given in quintic
tuple coordinates, with triviality condition `Solves`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

@[ext]
structure Chart (K : Type) [Field K] [CharZero K] where
  emb : H →ₐ[ℚ] K
  u : K
  sq : u ^ 2 = 11

abbrev Tuple (F : EC ℚ) (K : Type) [Field K] [CharZero K] := Five → F.pts K

lemma rot_add (i j) : rot (i+j) = rot i * rot j := (orbit.mul i j).symm

@[simp] lemma rot_zero : rot 0 = 1 := by
  have h := rot_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

variable {F : EC ℚ}

namespace Chart

instance [IsAlgClosed K] : Nonempty (Chart K) := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (11 : K) (by decide : 0 < 2)
  exact ⟨IsAlgClosed.lift, u, hu⟩

variable (c : Chart K) (d : Chart L)

def map (g : K →ₐ[ℚ] L) : Chart L where
  emb := g.comp c.emb
  u := g c.u
  sq := by rw [← map_pow, c.sq, map_ofNat]

def orbitMap : Five ≃ (H →ₐ[ℚ] K) := Equiv.ofBijective
  (fun i => c.emb.comp (rot i).toAlgHom) (by
    classical
    let := Fintype.ofFinite (H →ₐ[ℚ] K)
    rw [Fintype.bijective_iff_injective_and_card]
    refine and_iff_left_of_imp ?_ |>.mpr ?_
    swap
    · intro i j h
      exact rot.injective <| AlgEquiv.ext fun x => c.emb.injective (DFunLike.congr_fun h x)
    · intro h
      apply le_antisymm (Fintype.card_le_of_injective _ h)
      rw [show Fintype.card Five = 5 from ZMod.card _, ← finrank_H, ← Nat.card_eq_fintype_card]
      exact card_algHom_le_finrank _ _ _)

/-- Amount by which g shifts the cyclic coordinates. -/
def idx (g : K →ₐ[ℚ] L) : Five := d.orbitMap.symm (g.comp c.emb)

lemma emb_idx (g : K →ₐ[ℚ] L) (x) : d.emb (rot (c.idx d g) x) = g (c.emb x) :=
  DFunLike.congr_fun (d.orbitMap.apply_symm_apply _) x

lemma idx_eq (g : K →ₐ[ℚ] L) {a : Five}
    (h : ∀ x, d.emb (rot a x) = g (c.emb x)) : c.idx d g = a :=
  rot.injective <| AlgEquiv.ext fun x =>
    d.emb.injective ((emb_idx c d g x).trans (h x).symm)

variable {M : Type} [Field M] [CharZero M] (e : Chart M)

lemma idx_comp (g : K →ₐ[ℚ] L) (h : L →ₐ[ℚ] M) :
    c.idx e (h.comp g) = c.idx d g + d.idx e h := by
  refine c.idx_eq _ _ fun x => ?_
  rw [add_comm, rot_add, AlgEquiv.mul_apply, emb_idx, emb_idx]
  rfl

@[simp] lemma idx_map (g : K →ₐ[ℚ] L) : c.idx (c.map g) g = 0 :=
  c.idx_eq _ _ fun _ => by rw [rot_zero]; rfl

lemma sign (g : K →ₐ[ℚ] L) : g c.u = d.u ∨ g c.u = -d.u :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, c.sq, d.sq, map_ofNat])

lemma u_ne : c.u ≠ -c.u := by
  have h : c.u ≠ 0 := fun hu => by simpa [hu] using c.sq
  exact Ne.symm (mt neg_eq_self.mp h)

/-- Semilinear action in tuple coordinates. -/
def act (g : K →ₐ[ℚ] L) : Tuple F K →+ Tuple F L where
  toFun x i := F.mapPts g (x (i - c.idx d g))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma act_apply (g : K →ₐ[ℚ] L) (x : Tuple F K) (i : Five) :
    c.act d g x i = F.mapPts g (x (i - c.idx d g)) := rfl

lemma sum_act (g : K →ₐ[ℚ] L) (x : Tuple F K) :
    ∑ i, c.act d g x i = F.mapPts g (∑ i, x i) := by
  simp_rw [act_apply, ← map_sum]
  exact congrArg _ (Equiv.sum_comp (Equiv.subRight (c.idx d g)) x)

lemma act_act (g : K →ₐ[ℚ] L) (h : L →ₐ[ℚ] M) (x : Tuple F K) :
    d.act e h (c.act d g x) = c.act e (h.comp g) x := by
  funext i
  rw [act_apply,act_apply,act_apply,GS.mapPts_mapPts,idx_comp c d,add_comm,sub_add_eq_sub_sub]

end Chart

abbrev Ω (K : Type) [Field K] := AlgebraicClosure K

abbrev onQ (g : GalAbs K) : Ω K →ₐ[ℚ] Ω K :=
  g.toAlgHom.restrictScalars ℚ

def Solves (c : Chart (Ω K)) (z : GalAbs K → Tuple F (Ω K)) : Prop :=
  ∃ x : Tuple F (Ω K), (∑ i, x i) = 0 ∧ ∀ g, c.act c (onQ g) x - x = z g

def single (K : Type) [Field K] [CharZero K] (P : F.pts ℚ) : Tuple F K :=
  Pi.single 0 (F.extend ℚ K P)

def quintic (P : F.pts ℚ) (c : Chart (Ω K)) (g : GalAbs K) : Tuple F (Ω K) :=
  c.act c (onQ g) (single _ P) - single _ P

open scoped Classical

/-- A tuple of points S transforming (as the coordinates shift) by
the sign. -/
structure Signed (F : EC ℚ) where
  S {K : Type} [Field K] [CharZero K] : Chart K → Tuple F K
  natural {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (c : Chart K) (d : Chart L) (g : K →ₐ[ℚ] L) :
    c.act d g (S c) = if g c.u = d.u then S d else -(S d)

variable (s : Signed F)

def Signed.R (c : Chart K) : Tuple F K := fun i => s.S c i - s.S c (i+1)

lemma Signed.sum_R (c : Chart K) : ∑ i, s.R c i = 0 := by
  unfold R
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight 1) (s.S c)).symm

lemma Signed.act_R (c : Chart K) (d : Chart L) (g : K →ₐ[ℚ] L) :
    c.act d g (s.R c) = if g c.u = d.u then s.R d else -(s.R d) := by
  funext i
  rw [Chart.act_apply, R, map_sub, show i - c.idx d g + 1 = i + 1 - c.idx d g by abel,
    ← Chart.act_apply, ← Chart.act_apply, s.natural]
  split
  · rfl
  · simp only [R, Pi.neg_apply]
    abel

def quadratic (c : Chart (Ω K)) (g : GalAbs K) : Tuple F (Ω K) :=
  if g c.u = c.u then 0 else s.R c

def Signed.Test : Prop :=
  ∃ c : Chart ℝ, ∃ i : Five, ∀ x : F.pts ℝ, x + x ≠ s.R c i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
