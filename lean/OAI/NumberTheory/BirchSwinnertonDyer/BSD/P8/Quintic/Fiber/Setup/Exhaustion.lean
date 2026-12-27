module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.CaseField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Layer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Beam


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CRep
namespace Setup

variable {F : EC ℚ} (d : Setup F)

abbrev inc (F : EC ℚ) := (F.traceKernelι H).onGalPts

abbrev full : (X F).galPts ≃+ Tuple F (Ω ℚ) :=
  coords F d.c.emb

lemma full_ρ (g : GalAbs ℚ) (x) :
    d.full ((X F).galPts.ρ g x) = d.c.act d.c (onQ g) (d.full x) :=
  coords_act F _ d.c d.c _

lemma full_inc (x) : d.full (inc F x) = d.layout x := rfl

lemma layout_first (n : ℤ) (g) :
    d.layout (d.z (n,0) g) =
      d.c.act d.c (onQ g) (n • single (Ω ℚ) d.p) - n • single (Ω ℚ) d.p := by
  rw [layout_z,map_zsmul,←smul_sub]
  change (n • quintic d.p d.c + combo d.c d.s 0) g = _
  rw [map_zero, add_zero]
  rfl

lemma exactTrace (F : EC ℚ) : GS.SmoothExact (F.traceKernelι H) (F.resTrace H) :=
  (Wheel.res _ Opening.labeling IsAlgClosed.lift).absolute.tr_exact

def carrier (n : ℤ) := d.full.symm (n • single _ d.p)

lemma full_carrier (n) : d.full (d.carrier n) = n • single _ d.p :=
  d.full.apply_symm_apply _

lemma carrier_trace (n) :
    (F.resTrace H).onGalPts (d.carrier n) = F.galPoint (n • d.p) := by
  refine (sum_coords F d.c.emb _).symm.trans ?_
  change ∑ i, d.full (d.carrier n) i = _
  rw [full_carrier]
  simp [← Finset.smul_sum, single]
  rfl

lemma carrier_delta (n) (g) :
    inc F (d.z (n,0) g) = (X F).galPts.ρ g (d.carrier n) - d.carrier n := by
  apply d.full.injective
  rw [full_inc,layout_first,map_sub,full_ρ,full_carrier]

lemma boundary_first (n : ℤ) :
    (exactTrace F).boundary (n • d.p) = d.cls (n,0) :=
  ((exactTrace F).boundary_eq_mk_iff ..).mpr
    ⟨d.carrier n, d.carrier_trace n,d.carrier_delta n⟩

lemma globalTrace (n : ℤ) :
    (∃ x, (F.resTrace H).onPts ℚ x = n • d.p) ↔ 5 ∣ n := by
  refine ((exactTrace F).exact_boundary_left _).symm.trans ?_
  rw [boundary_first,d.cls_zero]
  exact and_iff_left (fun _ => by simp)

variable [Places ℚ]

abbrev across (F : EC ℚ) : (A F).Sha →+ (X F).Sha :=
  (F.traceKernelι H).onSha

lemma across_surjective (F : EC ℚ)
    (hs : ∀ v : Place ℚ, Function.Surjective ((F.resTrace H).onPts v.Completion))
    (h : Subsingleton F.Sha) :
    Function.Surjective (across F) := by
  intro x
  have hz := h.allEq ((F.resTrace H).onSha x) 0
  obtain ⟨a,e⟩ := ((exactTrace F).boundarySES.H1_exact x.val).mp (congrArg Subtype.val hz)
  refine ⟨⟨a,(exactTrace F).is_sha (fun v => ?_) ?_⟩,Subtype.ext e⟩
  · change Function.Surjective ((F.resTrace H).app _)
    exact (congrArg (fun f : ℚ →+* v.Completion => Function.Surjective
      ((F.resTrace H).app f)) (Subsingleton.elim _ _)).mp (hs v)
  rw [e]
  exact x.property

def small : Five →+ (A F).Sha :=
  d.showClass.comp (AddMonoidHom.inl _ _)

variable (gen : Function.Surjective (fun n : ℤ => n • d.p))
include gen

lemma across_zero : Function.Exact d.small (across F) := by
  intro x
  constructor
  · intro h
    obtain ⟨y,hy⟩ := ((exactTrace F).exact_boundary_right x.1).mp (congrArg Subtype.val h)
    obtain ⟨n,rfl⟩ := gen y
    rw [d.boundary_first] at hy
    have e : d.visible (n,0) = x := Subtype.ext hy
    refine ⟨n,?_⟩
    simpa [small,label] using
      (show d.showClass (label (n,0)) = x from (d.showClass_label _).trans e)
  · rintro ⟨a,rfl⟩
    change across F (d.showClass (a,0)) = _
    rw [← show label (a.val,0) = (a,0) by simp [label], d.showClass_label]
    apply Subtype.ext
    exact ((exactTrace F).exact_boundary_right _).mpr ⟨_, d.boundary_first _⟩

lemma across_ker_card : Nat.card (across F).ker = 5 := by
  let s := d.across_zero gen
  let f (a) : (across F).ker := ⟨d.small a, s.apply_apply_eq_zero a⟩
  have h : Function.Bijective f := by
    constructor
    · intro a b e
      exact (Prod.mk.inj (d.showClass_injective (congrArg Subtype.val e))).1
    · intro x
      obtain ⟨a,e⟩ := (s x.1).mp x.2
      exact ⟨a,Subtype.ext e⟩
  rw [←Nat.card_congr (Equiv.ofBijective f h), Nat.card_eq_fintype_card]
  exact ZMod.card _

variable [NumberField H] [Places H]

def column : Code →+ (FH F).Sha :=
  ((FH F).resSha ℚ).toAddMonoidHom.comp ((across F).comp d.visible)

lemma column_zero (b) : d.column b = 0 ↔ Binary.level b.2 := by
  change ((FH F).resSha ℚ) (across F (d.visible _)) = _ ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, ← d.showClass_label, d.across_zero gen,
    Set.mem_range, ←Binary.reduce_zero]
  change (∃ a, d.showClass (a,0) = d.showClass (_,Binary.reduce b.2)) ↔ _
  simp [d.showClass_injective.eq_iff, eq_comm]

lemma exhausted
    (hs : ∀ v : Place ℚ, Function.Surjective ((F.resTrace H).onPts v.Completion))
    (h : Subsingleton F.Sha)
    (card : Nat.card (FH F).Sha = 16) :
    Nat.card (A F).Sha = 80 ∧ Function.Surjective d.visible ∧ Function.Surjective d.column := by
  have hu := across_surjective F hs h
  have m : Nat.card (A F).Sha = 80 := by
    rw [(across F).ker.card_eq_card_quotient_mul_card_addSubgroup, d.across_ker_card gen,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hu).toEquiv,
      show Nat.card (X F).Sha = 16 from (Nat.card_congr ((FH F).resSha ℚ).toEquiv).trans card]
  have : Finite (A F).Sha := Nat.finite_of_card_ne_zero (by omega)
  have b : Function.Bijective d.showClass :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨d.showClass_injective, card_label.trans m.symm⟩
  have u : Function.Surjective d.visible := by
    intro x
    obtain ⟨l,rfl⟩ := b.2 x
    exact ⟨reprCode l,rfl⟩
  exact ⟨m,u, ((FH F).resSha ℚ).surjective.comp (hu.comp u)⟩

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
