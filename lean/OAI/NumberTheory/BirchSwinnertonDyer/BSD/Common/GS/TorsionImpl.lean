module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ReducedComponent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GeoDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints

/-!
# Multiplication by n on abelian varieties
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace GS

variable {K L M : Type} [Field K] [Field L] [Field M] {n : ℕ}

lemma IsAV.of_proper {G H : GS K} [G.IsSmooth] [G.GeomConnected] [H.IsAV]
    (u : G ⟶ H) (hu : IsProper u.scheme.left) : G.IsAV :=
  have : IsProper G.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  G.isAV_of_proper

private lemma finiteHeight_aux (A : GS K) [A.IsAV] [PerfectField K] :
    A.FiniteHeight := by
  refine FiniteHeight.iff.mpr fun n hn ↦ .of_ker ?_ le_rfl
  apply finiteFree_ker_of_no_subgroup
  intro X _ _ _ i hi e
  have := IsAV.of_proper i inferInstance
  rw [Preadditive.comp_nsmul, Category.comp_id] at e
  exact (smul_eq_zero.mp e).resolve_left hn.ne'

lemma IsAV.finiteHeight (A : GS K) [A.IsAV] : A.FiniteHeight :=
  FiniteHeight.of_bc (a := algebraMap K (AlgebraicClosure K)) (finiteHeight_aux _)

lemma IsSemiAV.finiteHeight (G : GS K) [h : G.IsSemiAV] : G.FiniteHeight := by
  obtain ⟨X,Y,i,p,_,e⟩ := h.exists_extension
  exact e.fpqc.finiteHeight (IsTorus.finiteHeight X) (IsAV.finiteHeight Y.toGS)


section Semi

variable (G H : GS K) [G.IsSemiAV] [H.IsSemiAV]

lemma finiteHeight : G.FiniteHeight := IsSemiAV.finiteHeight G

lemma tors_finiteFree (hn : 0 < n) : (G.tors n).FiniteFree :=
  G.finiteHeight.finiteFree hn

variable {G H}

lemma NatHom.IsIsogeny.isFiniteIsogeny {u : G ⟶ H} (h : u.IsIsogeny) :
    u.IsFiniteIsogeny :=
  h.finiteIsogeny G.finiteHeight H.finiteHeight

lemma isIsogeny_iff (u : G ⟶ H) :
    u.IsIsogeny ↔ IsFinite u.scheme.left ∧ Surjective u.scheme.left :=
  ⟨fun h ↦ ⟨h.isFiniteIsogeny.finite,h.isFiniteIsogeny.surjective⟩, fun ⟨hf,_⟩ ↦
    (NatHom.IsFiniteIsogeny.of_dom hf inferInstance).isIsogeny⟩

lemma Isogenous.dim_eq (h : G.Isogenous H) : G.dim = H.dim :=
  have := G.integral_of_smooth_conn
  have := H.integral_of_smooth_conn
  h.elim fun _ hu ↦ hu.isFiniteIsogeny.dim_eq

end Semi

lemma finOrder_tors (A : GS K) [A.IsAV] (hn : 0 < n) :
    (A.tors n).finOrder = n ^ (2 * A.dim) :=
  have := A.integral_of_smooth_conn
  have h := A.finiteHeight.finiteIsogeny hn
  have := h.dominant
  h.genericDegree.symm.trans (genericDegree_nsmul A n)


namespace TorsionImpl

private lemma cast_ne (f : K →+* L) (n : ℕ) [NeZero (n:L)] : (n:K) ≠ 0 :=
  fun e ↦ NeZero.ne (n:L) (by rw [← map_natCast f, e, map_zero])

theorem finite_pt (G : GS K) [G.FiniteType] (f : K →+* L) [Finite L] :
    Finite (G.pt f) := by
  infer_instance

theorem finite_ntors (G : GS K) [G.FiniteType] [G.IsSmooth]
    (f : K →+* L) (n : ℕ) [NeZero (n : L)] :
    Finite (ntors (G.pt f) n) := by
  have := G.finiteFree_tors (cast_ne f n)
  exact (G.tors n).pt_finite f

theorem surjective_nsmul (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (f : K →+* L) [IsAlgClosed L] (n : ℕ) [NeZero (n : L)] :
    Function.Surjective (fun x : G.pt f => n • x) := by
  exact (G.nsmul_finiteIsogeny (cast_ne f n)).surjective_app f


theorem bijective_ntors_map (G : GS K) [G.FiniteType] [G.IsSmooth]
    [IsAlgClosed L] {f : K →+* L} {g : K →+* M}
    (i : L →+* M) (h : i.comp f = g) (n : ℕ) [NeZero (n : L)] :
    Function.Bijective (ntors.map n (G.map i h)) := by
  have := G.finiteFree_tors (cast_ne f n)
  exact (G.tors n).map_bijective_ac i h

theorem card_ntors (G : GS K) [G.IsAV]
    (f : K →+* L) [IsAlgClosed L] (n : ℕ) [NeZero (n : L)] :
    Nat.card (ntors (G.pt f) n) = n ^ (2 * G.dim) := by
  have hn := cast_ne f n
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun e ↦ hn (by rw [e, Nat.cast_zero]))
  have := G.integral_of_smooth_conn
  have := G.nsmul_etale n (isUnit_iff_ne_zero.mpr hn)
  exact ((G.nsmul_finiteIsogeny hn).card_ker_eq f).trans (G.finOrder_tors hn')

end TorsionImpl


lemma isIso_of_mono_tors [IsAlgClosed L] {X A : GS K} [X.IsAV] [A.IsAV]
    (i : X ⟶ A) [Mono i] (a : K →+* L)
    (hm : 1 < n) (hn : (n:L) ≠ 0)
    (h : ∀ x : A.pt a, n • x = 0 → x ∈ Set.range (i.app a)) : IsIso i := by
  have : NeZero (n:L) := ⟨hn⟩
  have hs : Function.Surjective ((torsMap n i).app a) := by
    intro x
    obtain ⟨y,hy⟩ := h x.val x.property
    have ey : n • y = 0 :=
      (mono_iff_app i).mp inferInstance a (by rw [map_nsmul, hy, map_zero]; exact x.property)
    exact ⟨⟨y,ey⟩,Subtype.ext hy⟩
  have he : n ^ (2 * X.dim) = n ^ (2 * A.dim) := by
    rw [← TorsionImpl.card_ntors X a, ← TorsionImpl.card_ntors A a]
    exact Nat.card_congr (Equiv.ofBijective _ ⟨(mono_iff_app _).mp inferInstance a,hs⟩)
  have := closedImmersion_of_mono i
  have hd := (Nat.pow_le_pow_iff_right hm).mp he.ge
  have h' : i.IsFiniteIsogeny := .of_finite inferInstance (by omega)
  exact FpqcEpi.isIso_of_mono i h'.exact.fpqcEpi


private lemma smul_pow_larger {M : Type} [AddCommGroup M] {p a b : ℕ} {x : M}
    (hab : a ≤ b) (h : p ^ a • x = 0) : p ^ b • x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, pow_add, mul_smul, h, smul_zero]

lemma dense_torsion [IsAlgClosed K] (A : GS K) [A.IsAV]
    (p : ℕ) (hp : p.Prime) (hp' : (p:K) ≠ 0) :
    Dense (A.space.support '' {x : A.pts K | ∃ n : ℕ, p ^ n • x = 0}) := by
  let P : AddSubgroup (A.pts K) :=
    { carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
      add_mem' := fun ⟨a,ha⟩ ⟨b,hb⟩ ↦ ⟨max a b, by
        rw [smul_add, smul_pow_larger (le_max_left _ _) ha,
          smul_pow_larger (le_max_right _ _) hb, add_zero]⟩
      zero_mem' := ⟨0, smul_zero _⟩
      neg_mem' := fun ⟨a,ha⟩ ↦ ⟨a, by rw [smul_neg,ha,neg_zero]⟩ }
  obtain ⟨X,i,_,_,_,_,hr,-,m,hm,hi⟩ := exists_connected_closure P
  have := IsAV.of_proper i inferInstance
  have : Mono i := (mono_scheme_iff _).mp inferInstance
  suffices IsIso i by
    have := (isIso_scheme_iff _).mpr this
    exact fun z ↦ hr (i.scheme.left.surjective z)
  apply isIso_of_mono_tors i (algebraMap K K) hp.one_lt hp'

  intro x hx
  obtain ⟨e,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  obtain ⟨y,hy⟩ := (A.finiteHeight.finiteIsogeny (pow_pos hp.pos e)).surjective_app _ x
  change p ^ e • y = x at hy
  obtain ⟨z,hz⟩ := hi y ⟨e+1,by rw [pow_succ', mul_smul, hy, hx]⟩
  rw [Nat.mul_comm, mul_smul, hy] at hz
  obtain ⟨a,b,hab⟩ := (hp.coprime_iff_not_dvd.mpr hr).isCoprime
  refine ⟨b • z, ?_⟩
  change (i.onPts K) (b • z) = _
  rw [map_zsmul, hz]
  simpa [add_smul, mul_smul, hx] using congrArg (fun c : ℤ ↦ c • x) hab

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
