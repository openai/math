module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DenseSums

/-!
# Étale covers by sums
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace Sch

variable {X : Sch R}

abbrev powTuple (X : Sch R) (n : ℕ) := pi (fun _ : Fin n => X)

private def split (X : Sch R) (n : ℕ) :
    X.powTuple (n+1) ⟶ X.prod (X.powTuple n) where
  app _ x := (x 0, fun i => x i.succ)
  naturality _ _ _ := rfl

private instance (n : ℕ) : IsIso (split X n) := by
  refine (isIso_iff_app _).mpr ?_
  intro S _ a
  exact (Fin.consEquiv _).symm.bijective


private lemma fp_iso {Y : Sch R} (u : X ⟶ Y) [IsIso u] (h : Y.FP) : X.FP := by
  have := (isIso_scheme_iff u).mpr inferInstance
  obtain ⟨_, _, _⟩ := h
  constructor <;> rw [← Over.w u.scheme] <;> infer_instance

lemma FP.powTuple (h : X.FP) (n : ℕ) : (X.powTuple n).FP := by
  induction n with
  | zero =>
    let u : X.powTuple 0 ⟶ trivial R := ⟨fun _ _ => ⟨⟩, by intros; rfl⟩
    have : IsIso u := (isIso_iff_app _).mpr fun _ =>
      ⟨fun _ _ _ => funext (fun i => Fin.elim0 i), fun _ => ⟨fun i => Fin.elim0 i, rfl⟩⟩
    exact fp_iso u (fp_trivial _)
  | succ n ih => exact fp_iso (split X n) (h.prod ih)

def powAppend (X : Sch R) (m n : ℕ) :
    (X.powTuple m).prod (X.powTuple n) ⟶ X.powTuple (m+n) where
  app _ x := Fin.append x.1 x.2
  naturality i h x := by
    change Fin.append (fun j => X.map i h (x.1 j)) (fun j => X.map i h (x.2 j)) =
      fun j => X.map i h (Fin.append x.1 x.2 j)
    funext j
    induction j using Fin.addCases <;> simp


local instance {G : GS R} {a : R →+* S} : AddCommGroup (G.space.pt a) :=
  inferInstanceAs (AddCommGroup (G.pt a))

def powSum {G : GS R} (u : X ⟶ G.space) (n : ℕ) : X.powTuple n ⟶ G.space where
  app a x := ∑ i, u.app a (x i)
  naturality i h x := by
    change ∑ j, u.app _ (X.map i h (x j)) = _
    simp_rw [u.naturality]
    exact (map_sum (G.map _ h) _ _).symm

variable {K : Type} [Field K] {Z : Sch K} {G : GS K}

lemma append_powSum (u : Z ⟶ G.space) (n : ℕ) :
    powAppend Z n n ≫ powSum u (n+n) = pairAdd (powSum u n) := by
  ext S _ a x
  change ∑ j, u.app _ (Fin.append x.1 x.2 j) =
    (powSum u n).app _ x.1 + (powSum u n).app _ x.2
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem exists_powSum [IsAlgClosed K] [CharZero K]
    [AlgebraicGeometry.IsIntegral G.space.scheme.left] [IsSeparated G.space.scheme.hom]
    (hZ : Z.FP) (hG : G.space.FP)
    (u : Z ⟶ G.space) (h : G.Thin)
    (hinf : (Set.range (u.app (.id K))).Infinite) :
    ∃ n : ℕ, 0 < n ∧ HasEtaleCover (powSum u n) := by
  have := GS.finiteType_of_space_fp G hG
  obtain ⟨n, hn, d⟩ := G.dense_sums _ h hinf

  refine ⟨n+n, Nat.add_pos_left hn _, HasEtaleCover.of_factor (powAppend Z n n) ?_⟩
  rw [append_powSum]
  apply hasEtaleCover_pairAdd (hZ.powTuple _) hG
  constructor
  refine d.mono ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨_, (support_app (powSum u n) (f := .id K) z).symm⟩

lemma finite_constant [IsAlgClosed K] {Y : Sch K}
    (u : Z ⟶ Y) (hZ : Z.FP) (hY : Y.FP)
    (h : (Set.range (u.app (.id K))).Finite)
    {L : Type} [Field L] [IsAlgClosed L] {f : K →+* L} (z : Z.pt f) :
    ∃ y : Y.pt (.id K), Y.map f rfl y = u.app f z := by
  have := hZ.lfp
  have := hY.lfp
  have hc (y : Y.pt (.id K)) : IsClosed {Y.support y} := by
    change Y.support y ∈ closedPoints _
    rw [← range_support (X := Y)]; exact ⟨y, rfl⟩

  have : Y.support (u.app f z) ∈ ⋃ y ∈ Set.range (u.app (.id K)), {Y.support y} := by
    rw [support_app]
    refine closure_minimal ?_
      ((h.isClosed_biUnion (fun y _ => hc y)).preimage u.scheme.left.continuous)
      (dense_support (Z.support z))
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, ← support_app]
    exact Set.mem_iUnion₂.mpr ⟨_, Set.mem_range_self _, rfl⟩
  obtain ⟨y, _, he⟩ := Set.mem_iUnion₂.mp this
  let v : trivial K ⟶ Y := ⟨fun a _ => Y.map a rfl y,
    fun _ e _ => (Y.map_map_eq e y).symm⟩
  have := ((fp_trivial K).map_fp hY v).1
  have hh := support_app v (f := RingHom.id K) ⟨⟩
  change Y.support (Y.map _ _ y) = _ at hh
  rw [Y.map_id] at hh
  obtain ⟨_, e⟩ := (range_app_ac v (u.app f z)).mpr
    ⟨_, hh.symm.trans (Eq.symm he)⟩
  exact ⟨y, e⟩

end Sch


lemma GS.Thin.of_iso {K : Type} [Field K] {G H : GS K} (h : H.Thin) (e : G ≅ H) :
    G.Thin := by
  intro A hA
  have hv := A.equivMapOfInjective (e.hom.app _) ((GS.isIso_iff_app _).mp inferInstance _).injective
  have := (GS.isIso_scheme_iff e.inv).mpr inferInstance
  refine (e.inv.scheme.left.surjective.denseRange.dense_image e.inv.scheme.left.continuous
    (h _ (Infinite.of_injective hv hv.injective))).mono ?_
  rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  refine ⟨x, hx, ?_⟩
  have he : e.inv.space.app _ (e.hom.app _ x) = x := congr(($(e.hom_inv_id)).app _ x)
  exact (congrArg G.space.support he).symm.trans (Sch.support_app _ _)

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
