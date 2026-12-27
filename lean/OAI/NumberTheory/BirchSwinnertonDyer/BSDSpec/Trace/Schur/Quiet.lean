module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Word
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MonodromyImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous

/-!
Small subgroups with unipotent inertia action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian
open BSD BSD.Common

variable {ι F : Type} [NontriviallyNormedField F] [LocalFld F]

abbrev geo (F : Type) [NontriviallyNormedField F] [LocalFld F] := (localFrob F)⁻¹

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

abbrev letter (χ : GalAbs F →* ℂ) (A : AV F) := (localTate A ℓ).twist χ

structure Scene (A : ι → AV F) (r : Recipe ι) (d : ℕ)
    (χ : GalAbs F →* ℂ) (W : Rho (GalAbs F)) : Prop where
  res : (ℓ.val : LocalRes F) ≠ 0
  unram : localInertia F ≤ χ.ker
  value : χ (geo F) = qsize F
  polar (i : ι) : (letter ℓ χ (A i)).Iso (localTate (A i) ℓ).dual
  soft (i : ι) : Soft ℓ (letter ℓ χ (A i))
  model : Model (fun i => letter ℓ χ (A i)) r d W

def Quiet (A : ι → AV F) (χ : GalAbs F →* ℂ) (J : Subgroup (GalAbs F)) : Prop :=
  ∀ i, (∀ g ∈ J, IsNilpotent ((letter ℓ χ (A i)).ρ g - 1)) ∧
    J ⊓ localWild F ≤ (letter ℓ χ (A i)).ρ.ker


variable {ℓ} {A : ι → AV F} {χ : GalAbs F →* ℂ}
  {r : Recipe ι} {d : ℕ} {W : Rho (GalAbs F)}

lemma Scene.quiet [Finite ι] (s : Scene ℓ A r d χ W) :
    ∃ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) ∧ S.Normal ∧
      ∀ J, J ≤ S ⊓ localInertia F → Quiet ℓ A χ J := by
  choose T _ ho hn ht using (fun i =>
    (small_action ((A i).VpRep ℓ) s.res ⊤ isOpen_univ).2)
  refine ⟨⨅ i, T i, ?_, Subgroup.normal_iInf_normal hn, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite ho
  intro J hJ i
  have nil (g) (hg : g ∈ J) : IsNilpotent ((A i).ρV ℓ g - 1) :=
    ht i g ⟨(iInf_le T i) (hJ hg).1, (hJ hg).2⟩
  let bc := Module.End.baseChangeHom ℚ_[ℓ] ℂ ((A i).Vp ℓ)
  have act (g) (hg : g ∈ J) : (letter ℓ χ (A i)).ρ g = bc ((A i).ρV ℓ g) := by
    unfold letter
    rw [Rho.rho_twist, MonoidHom.mem_ker.mp (s.unram (hJ hg).2), one_smul]
    rfl
  constructor
  · intro g hg
    rw [act g hg, ← map_one bc, ← map_sub]
    exact (nil g hg).map _
  · rintro g ⟨hg,hw⟩
    have : (A i).ρV ℓ g = 1 := wild_nil ((A i).VpRep ℓ) s.res _ hw (nil g hg)
    rw [MonoidHom.mem_ker, act g hg, this, map_one]

omit [LocalFld F] in
private lemma same_action (V : Rho (GalAbs F)) {a b : GalAbs F}
    (h : a⁻¹ * b ∈ V.ρ.ker) : V.ρ b = V.ρ a := by
  conv => lhs; rw [← mul_inv_cancel_left a b, map_mul, MonoidHom.mem_ker.mp h, mul_one]

lemma tame_relation (J : Subgroup (GalAbs F)) [hn : J.Normal]
    (hj : J ≤ localInertia F) (V : Rho (GalAbs F))
    (hv : J ⊓ localWild F ≤ V.ρ.ker)
    (j : ℕ) (i : GalAbs F) (hi : i ∈ localInertia F)
    (t : GalAbs F) (ht : t ∈ J) :
    V.ρ (t * ((geo F)^j * i)) = V.ρ ((geo F)^j * i * t^(qsize F^j)) := by
  have shift (t) (ht : t ∈ J) : V.ρ (t * geo F) = V.ρ (geo F * t^(qsize F)) := by
    have e : V.ρ (localFrob F * t * (localFrob F)⁻¹) = V.ρ (t^(qsize F)) :=
      same_action _ (hv ⟨J.mul_mem (J.inv_mem (J.pow_mem ht _)) (hn.conj_mem _ ht _),
        frob_mul_mod_wild (hj ht)⟩)
    rw [map_mul _ (geo F), ← e, ← map_mul]
    simp [geo, ← mul_assoc]
  induction j generalizing t with
  | zero =>
    rw [pow_zero, pow_zero, pow_one, one_mul]
    apply same_action
    apply hv
    exact ⟨by simpa [mul_assoc] using J.mul_mem (J.inv_mem ht) (hn.conj_mem' _ ht i),
      commute_mod_wild hi (hj ht)⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', pow_mul, mul_assoc (geo F), ← mul_assoc,
      map_mul, shift t ht, ← map_mul, mul_assoc, map_mul,
      ih _ (J.pow_mem ht _), ← map_mul, ← mul_assoc]

def Generator (J : Subgroup (GalAbs F)) (t : GalAbs F) : Prop :=
  t ∈ J ∧ ∀ S : Subgroup (GalAbs F), IsClosed (S : Set (GalAbs F)) →
    t ∈ S → J ⊓ localWild F ≤ S → J ≤ S

lemma Generator.inv {J : Subgroup (GalAbs F)} {t : GalAbs F} (ht : Generator J t)
    (V : Rho (GalAbs F)) (hs : Soft ℓ V)
    (hk : J ⊓ localWild F ≤ V.ρ.ker) (x : V) :
    x ∈ inertiaSpace V.ρ J ↔ V.ρ t x = x := by
  rw [mem_fixed]
  refine ⟨fun h => h t ht.1, fun hx g hg => ?_⟩
  let := MulAction.compHom (V : Type) V.ρ
  exact ht.2 (MulAction.stabilizer _ x) (hs.isClosed_fixed x)
    hx (fun _ h => trivial_action (hk h) x) hg

lemma shrink (S : Subgroup (GalAbs F)) [S.Normal] (hs : IsOpen (S : Set (GalAbs F)))
    (τ τ' : Rho (GalAbs F))
    [Finite ((GalAbs F) ⧸ τ.ρ.ker)] [Finite ((GalAbs F) ⧸ τ'.ρ.ker)] :
    ∃ J : Subgroup (GalAbs F), J.Normal ∧ J.relIndex (localInertia F) ≠ 0 ∧
      J ≤ τ.ρ.ker ∧ J ≤ τ'.ρ.ker ∧
      J.topologicalClosure ≤ S ∧ J.topologicalClosure ≤ localInertia F ∧
      J.topologicalClosure.relIndex (localInertia F) ≠ 0 := by
  let J := localInertia F ⊓ (S ⊓ (τ.ρ.ker ⊓ τ'.ρ.ker))
  have : Finite ((GalAbs F) ⧸ S) := S.quotient_finite_of_isOpen hs
  have idx (N : Subgroup (GalAbs F)) [Finite ((GalAbs F) ⧸ N)] :
      N.relIndex (localInertia F) ≠ 0 := by
    apply mt (Subgroup.relIndex_eq_zero_of_le_right le_top)
    rw [Subgroup.relIndex_top_right]
    exact (Nat.card_pos (α := (GalAbs F) ⧸ N)).ne'
  have hi : J.relIndex (localInertia F) ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (by simp)
      (Subgroup.relIndex_inf_ne_zero (idx _) (Subgroup.relIndex_inf_ne_zero (idx _) (idx _)))
  exact ⟨J, inferInstance, hi, fun _ h => h.2.2.1, fun _ h => h.2.2.2,
    J.topologicalClosure_minimal (fun _ h => h.2.1) (S.isClosed_of_isOpen hs),
    J.topologicalClosure_minimal inf_le_left (isClosed_localInertia _),
    mt (Subgroup.relIndex_eq_zero_of_le_left J.le_topologicalClosure) hi⟩

lemma Scene.closed_iso (s : Scene ℓ A r d χ W)
    (J : Subgroup (GalAbs F)) [J.Normal] [J.topologicalClosure.Normal] :
    (fixed J W).Iso (fixed J.topologicalClosure W) := by
  apply fixed_grow _ _ _ J.le_topologicalClosure
  intro x hx
  exact fun _ hg => closure_minimal (fun g => hx g)
    ((s.model.word.soft s.soft).isClosed_fixed x) hg

lemma Scene.letter_roots (s : Scene ℓ A r d χ W)
    (j : ℕ) (g : GalAbs F) (hg : g ∈ localInertia F)
    (J : Subgroup (GalAbs F)) [J.Normal] (hj : J ≤ localInertia F) (i : ι) :
    let X := letter ℓ χ (A i)
    let w := (geo F)^j * g
    let Q : ℂ := (qsize F ^ j : ℕ)
    (X.roots w).map (fun z => Q / z) = X.roots w ∧
    (fixed J X).roots w =
      ((fixed J (localTate (A i) ℓ)).roots w).map (Q * ·) := by
  intro X w Q
  have e : χ w = Q := by
    rw [show w = (geo F)^j * g from rfl, map_mul, map_pow, s.value,
      MonoidHom.mem_ker.mp (s.unram hg), mul_one]
    exact (Nat.cast_pow ..).symm
  constructor
  · conv => lhs; rw [(s.polar i).roots_eq, Rho.roots_dual]
    unfold X letter
    rw [Rho.roots_twist, e, Multiset.map_map]
    congr 1
    ext
    simp [div_eq_mul_inv]
  · rw [(fixed_twist J (localTate (A i) ℓ) χ (hj.trans s.unram)).roots_eq,
      Rho.roots_twist, e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
