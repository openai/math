module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Feeder
public import OAI.NumberTheory.BirchSwinnertonDyer.ModLev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Boundary

/-!
# Smooth exact sequences on primary cohomology

And local defect correction in the presence of a section up to n.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Function Function

namespace BSD.Common
namespace GS
open CRep

variable {K : Type} [Field K] [NumberField K] [Places K]
  {A X Y : GS K} [A.FiniteType] [X.FiniteType] [Y.FiniteType]

variable {p : Nat.Primes} {n : ℕ} [NeZero n] (hn : Slice.lev n ≤ .pri p)

namespace SmoothExact
variable {i : A ⟶ X} {j : X ⟶ Y} (s : SmoothExact i j)
include s

lemma comp_onSel (p : Nat.Primes) (x : A.SelPri p) :
    j.onSel (.pri p) (i.onSel (.pri p) x) = 0 := by
  rw [← AddMonoidHom.comp_apply, ← onSel_comp, s.comp, onSel_zero]
  rfl

section
variable [A.IsSmooth] [A.GeomConnected]

omit [Places K] in
lemma pri_SES (p : Nat.Primes) :
    LeftStrictSES ((Slice.pri p).repMap i.onGalPts)
      ((Slice.pri p).repMap j.onGalPts) := by
  let f := (Slice.pri p).repMap i.onGalPts
  have hf : Injective f := fun _ _ h => Subtype.ext (s.boundarySES.injective (Subtype.ext_iff.mp h))
  refine ⟨hf,
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.cont hf
      (fun _ _ => isOpen_discrete _)).isEmbedding.isInducing,
    ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,r⟩ := (s.boundarySES.exact x.val).mp (Subtype.ext_iff.mp hx)
      obtain ⟨k,hk⟩ := x.property
      exact ⟨⟨a,k,s.boundarySES.injective (by rw [map_nsmul,r,hk,map_zero])⟩,Subtype.ext r⟩
    · rintro ⟨a,rfl⟩
      exact Subtype.ext (s.boundarySES.exact.apply_apply_eq_zero _)
  · intro y
    obtain ⟨k,hk⟩ := y.property
    obtain ⟨x,hx⟩ := s.boundarySES.surjective y.val
    obtain ⟨a,ha⟩ := (s.boundarySES.exact (p.val^k • x)).mp (by rw [map_nsmul,hx,hk])
    obtain ⟨b,hb⟩ := (A.kummerSES (p.val ^ k)).surjective a
    change p.val^k • b = a at hb
    refine ⟨⟨x - i.onGalPts b, k, by rw [smul_sub, ← map_nsmul, hb, ha, sub_self]⟩, ?_⟩
    apply Subtype.ext
    change j.onGalPts (x - i.onGalPts b) = y.val
    rw [map_sub, hx, s.boundarySES.exact.apply_apply_eq_zero, sub_zero]

omit [Places K] in
lemma exact_hPri (p : Nat.Primes) : Exact (i.s1 (.pri p)) (j.s1 (.pri p)) :=
  (s.pri_SES p).H1_exact

omit [Places K] in
lemma injective_hPri (ht : NoP (Y.pts K) p) : Injective (i.s1 (.pri p)) :=
  (s.pri_SES p).H1_injective (Y.pri_invariants ht)

lemma injective_onSel (ht : NoP (Y.pts K) p) : Injective (i.onSel (.pri p)) :=
  fun _ _ h => Subtype.ext (s.injective_hPri ht (Subtype.ext_iff.mp h))
end

omit s in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.galLocH1_natural (v : Place K) (i : A ⟶ X) (a : A.galPts.H1) :
    X.galLocH1 v (i.onGalPts.H1 a) =
      (i.bc (algebraMap K v.Completion)).onGalPts.H1 (A.galLocH1 v a) :=
  A.galResH1_natural v.prolong i a

lemma galLocH1_boundary (v : Place K) (y : Y.pts K) :
    A.galLocH1 v (s.boundary y) =
      (s.bc (algebraMap K v.Completion)).boundary (Y.extend K v.Completion y) :=
  s.galResH1_boundary v.prolong y

lemma exists_local_boundary {a : A.galPts.H1} (ha : i.onGalPts.H1 a ∈ X.sha)
    (v : Place K) :
    ∃ y : Y.pts v.Completion,
      (s.bc (algebraMap K v.Completion)).boundary y = A.galLocH1 v a :=
  ((s.bc (algebraMap K v.Completion)).exact_boundary_right _).mp (by
    rw [← galLocH1_natural]
    exact (X.mem_sha_iff _).mp ha v)

lemma is_sha (hs : ∀ v : Place K, Surjective (j.onPts v.Completion))
    {a : A.galPts.H1} (ha : i.onGalPts.H1 a ∈ X.sha) :
    a ∈ A.sha := by
  rw [A.mem_sha_iff]
  intro v
  obtain ⟨y,e⟩ := s.exists_local_boundary ha v
  rw [← e,(s.bc _).exact_boundary_left]
  exact hs v y

/-- Surjectivity from global points onto the product of local cokernels. -/
def Cover (j : X ⟶ Y) :=
  ∀ y : (v : Place K) → Y.pts v.Completion, ∃ z : Y.pts K,
    ∀ v, y v - Y.extend K _ z ∈ (j.onPts _).range

lemma correct_sha (hc : Cover j)
    {a : A.galPts.H1} (ha : i.onGalPts.H1 a ∈ X.sha) :
    ∃ z, a - s.boundary z ∈ A.sha := by
  choose y hy using s.exists_local_boundary ha
  obtain ⟨z,hz⟩ := hc y
  refine ⟨z,(A.mem_sha_iff _).mpr fun v => ?_⟩
  rw [map_sub, s.galLocH1_boundary, ← hy, ← map_sub, (s.bc _).exact_boundary_left]
  exact hz v

section
variable [A.IsSmooth] [A.GeomConnected]

lemma exact_onSel
    (hok : ∀ a, i.onGalPts.H1 a ∈ X.sha → a ∈ A.sha)
    (p : Nat.Primes) :
    Exact (i.onSel (.pri p)) (j.onSel (.pri p)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (s.exact_hPri p x.val).mp (Subtype.ext_iff.mp hx)
    refine ⟨⟨a,(A.sel_coast _ _).mpr (hok _ ?_)⟩,Subtype.ext ha⟩
    rw [← coast_s1, ha]
    exact x.property
  · rintro ⟨a,rfl⟩
    exact s.comp_onSel p a

end

lemma exact_onSha (hc : Cover j) :
    Exact i.onSha j.onSha := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (s.boundarySES.H1_exact x.val).mp (Subtype.ext_iff.mp hx)
    obtain ⟨z,hz⟩ := s.correct_sha hc (a := a) (by rw [ha]; exact x.property)
    refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
    change i.onGalPts.H1 (a - s.boundary z) = _
    rw [map_sub,s.exact_boundary_right.apply_apply_eq_zero,ha,sub_zero]
  · rintro ⟨a,rfl⟩
    exact Subtype.ext (s.boundarySES.H1_exact.apply_apply_eq_zero a.val)

variable {δ : Y ⟶ X} (e : δ ≫ j = n • 𝟙 _)
include e

omit [NeZero n] in
lemma comp_nsmul_of_i_zero {a : A.Sha} (h : i.onSha a = 0) :
    n • a = 0 := by
  obtain ⟨y,hy⟩ := (s.exact_boundary_right a.val).mp (Subtype.ext_iff.mp h)
  apply Subtype.ext
  change n • a.val = 0
  rw [← hy, ← map_nsmul, s.exact_boundary_left]
  exact ⟨δ.onPts K y,congrArg (fun f : Y ⟶ Y => f.onPts K y) e⟩

include hn

omit [NeZero n] in
lemma exact_shaPri (hc : Cover j) :
    Exact (PPrimary.map p i.onSha) (PPrimary.map p j.onSha) := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (s.exact_onSha hc x.val).mp (Subtype.ext_iff.mp hx)
    obtain ⟨k,hk⟩ := x.property
    obtain ⟨m,hm⟩ := hn A.Sha (s.comp_nsmul_of_i_zero e
      (a := p.val ^ k • a) (by rw [map_nsmul,ha,hk]))
    exact ⟨⟨a,m+k, by rw [pow_add,mul_smul]; exact hm⟩,Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact Subtype.ext ((s.exact_onSha hc).apply_apply_eq_zero _)

omit [NeZero n] in
lemma surjective_shaPri (hc : Cover j) (hs : NoP Y.Sha p) :
    Surjective (PPrimary.map p i.onSha) :=
  fun x => (s.exact_shaPri hn e hc x).mp (hs.pri_subsingleton.allEq _ _)

omit hn

variable [A.IsSmooth] [A.GeomConnected] [X.IsSmooth] [X.GeomConnected]
  [Y.IsSmooth] [Y.GeomConnected]

omit [NeZero n] in
lemma span_pri (hn : ∃ l, n = p.val ^ l) (hc : Cover j) (hs : NoP Y.Sha p)
    (x : X.SelPri p) :
    ∃ a y, i.onSel (.pri p) a + δ.onSel (.pri p) y = x := by
  obtain ⟨l,rfl⟩ := hn
  obtain ⟨a,ha⟩ := s.surjective_shaPri (Slice.pow_le_pri p l) e hc hs (X.selObsPri p x)
  obtain ⟨b,rfl⟩ := A.surjective_selObsPri p a
  have q : X.selObsSlice (.pri p) (x - i.onSel (.pri p) b) = 0 := by
    rw [map_sub,selObs_onSel]
    exact sub_eq_zero.mpr (Subtype.ext_iff.mp ha.symm)
  obtain ⟨k,z,hz⟩ := (X.selObsPri_kernel p _).mp q
  let y := j.onPts K z
  have ej : j.onPts K (δ.onPts K y) = p.val ^ l • y :=
    congrArg (fun f : Y ⟶ Y => f.onPts K y) e
  obtain ⟨w,hw⟩ := (show Exact (i.onPts K) (j.onPts K) from s.exact _)
    (p.val ^ l • z - δ.onPts K y) |>.mp (by rw [map_sub, ej,map_nsmul]; exact sub_self _)
  let h := Slice.pow_le_pri p (l+k)
  refine ⟨b + A.kPri h w,Y.kPri h y,?_⟩
  rw [map_add,add_assoc,onSel_kPri,onSel_kPri,← map_add, hw, sub_add_cancel,map_nsmul,
    X.kPri_mul (Slice.pow_le_pri p k) h _ (pow_add ..).symm, hz, add_sub_cancel]

end SmoothExact
end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
