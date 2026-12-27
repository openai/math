module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCForm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.ExactRank

/-!
# Integral forms with finite Banach target

Adds finite Banach condition on targets, using that all underlying
maps of finite Banach objects are automatically linear. In
`FormAbelian` the closure properties proved here then give the abelian
category and exact functors.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


namespace Impl

variable [P.Saturated]
variable {X Y : P.RAb}

variable {Z : P.RAb} {i : X ⟶ Y} {q : Y ⟶ Z}

private theorem linear (hX : FiniteBan X) (hY : FiniteBan Y) (f : X ⟶ Y) :
    hX.banach.scalar.Inter hY.banach.scalar f :=
  Ban.linear (X := hX.ban) (Y := hY.ban) f

private theorem isLC (hY : FiniteBan Y) : hY.banach.IsLC :=
  hY.finite_ban.isLC

theorem finite_of_kernel (hY : FiniteBan Y) (hZ : FiniteBan Z)
    [Mono i] (h : ExactPair i q) : FiniteBan X := by
  have hz (r : ℝ) : (i ≫ hY.banach.scalar r) ≫ q = 0 := by
    rw [Category.assoc, (linear hY hZ q).comm, ← Category.assoc, h.zero, zero_comp]
  let s := hY.banach.scalar.ofMono i _ (fun r => h.lift_f _ (hz r))
  have hc := ((isLC hY).isClosed_iff _).mpr (hY.lc.closed_mk_of_exact hZ.lc h)
  exact ⟨hY.lc.of_exact hZ.lc h,
    ⟨hY.banach.induced i hc s (fun r => h.lift_f _ (hz r))⟩⟩

theorem finite_of_cokernel (hX : FiniteBan X) (hY : FiniteBan Y) (hZ : LC Z)
    [Epi q] (h : ExactPair i q) : FiniteBan Z := by
  have hz (r : ℝ) : i ≫ hY.banach.scalar r ≫ q = 0 := by
    rw [← Category.assoc, ← (linear hX hY i).comm, Category.assoc, h.zero, comp_zero]
  let s := hY.banach.scalar.ofEpi q _ (fun r => (h.g_desc _ (hz r)).symm)
  have hc := (isLC hY).isClosed_kernel hZ q
  exact ⟨hZ,⟨hY.banach.quotient q hc s (fun r => (h.g_desc _ (hz r)).symm)⟩⟩

private abbrev tgt : ComposableArrows P.RAb 1 ⥤ P.RAb :=
  (evaluation _ _).obj 1

private theorem formProp_eq :
    formProp P = lcFormProp P ⊓ FiniteBan.inverseImage tgt := by
  funext L
  exact propext (IsForm.iff_isLCForm (f := L.hom))

omit [P.Saturated] in
open scoped ZeroObject in
local instance : (FiniteBan (P := P)).ContainsZero :=
  ⟨0,isZero_zero _,.of_isZero (isZero_zero _)⟩

omit [P.Saturated] in
local instance : (FiniteBan (P := P)).IsClosedUnderIsomorphisms where
  of_iso e h := finite_iso h e

omit [P.Saturated] in
local instance : (FiniteBan (P := P)).IsClosedUnderBinaryProducts := by
  refine ObjectProperty.closed_of_biprod (FiniteBan (P := P)) (fun {X Y} hX hY => ?_)
  have p : FiniteBan (X.prod Y) :=
    ⟨hX.lc.prod hY.lc,⟨hX.banach.prod hY.banach⟩⟩
  exact finite_iso p
    ((prodIsLimit X Y).conePointUniqueUpToIso (BinaryBiproduct.isLimit X Y))

local instance : (formProp P).IsClosedUnderIsomorphisms := by
  rw [formProp_eq]
  infer_instance

variable {L M N : ComposableArrows P.RAb 1}

private theorem form_kernel (hm : formProp P M) (hn : formProp P N)
    {a : L ⟶ M} {b : M ⟶ N} [Mono a] (h : ExactPair a b) : formProp P L := by
  rw [formProp_eq] at hm hn ⊢
  exact ⟨LCForm.of_kernel hm.1 hn.1 h,
    finite_of_kernel hm.2 hn.2 (h.map tgt)⟩

private theorem form_cokernel (hl : formProp P L) (hm : formProp P M)
    {a : L ⟶ M} {b : M ⟶ N} [Epi b] (h : ExactPair a b) : formProp P N := by
  rw [formProp_eq] at hl hm ⊢
  have hn : IsLCForm N.hom := LCForm.of_cokernel hl.1 hm.1 h
  have hc : LC (tgt.obj N) := hn.tgt
  exact ⟨hn, finite_of_cokernel hl.2 hm.2 hc (h.map tgt)⟩

local instance : (formProp P).ContainsZero := by rw [formProp_eq]; infer_instance
local instance : (formProp P).IsClosedUnderBinaryProducts := by
  rw [formProp_eq]
  exact LCForm.limits_inf _ _

theorem form_closure :
    (formProp P).ContainsZero ∧
    (formProp P).IsClosedUnderFiniteProducts ∧
    (formProp P).IsClosedUnderKernels ∧
    (formProp P).IsClosedUnderCokernels ∧
    (formProp P).IsClosedUnderIsomorphisms := by
  refine ⟨inferInstance,.mk',⟨?_⟩,⟨?_⟩,inferInstance⟩
  · rintro _ ⟨f,_,h,hm,hn⟩
    have k := form_kernel hm hn (.kernel f)
    exact (formProp P).prop_of_iso ((limit.isLimit _).conePointUniqueUpToIso h) k
  · rintro _ ⟨f,_,h,hl,hm⟩
    have k := form_cokernel hl hm (.cokernel f)
    exact (formProp P).prop_of_iso ((colimit.isColimit _).coconePointUniqueUpToIso h) k

theorem finite_src_iff {f : X ⟶ Y} (hf : IsLCForm f) (hY : FiniteBan Y) :
    LCFinite X ↔ IsZero Y :=
  hf.finite_src_iff.trans ⟨hY.isZero_of_compact, LCCompact.of_isZero⟩

theorem form_finite_src_iff (L : Form P) : LCFinite L.src ↔ IsZero L.tgt :=
  finite_src_iff L.isForm.isLCForm L.isForm.tgt

theorem form_isZero_tgt {L : Form P} (h : IsZero L.src) : IsZero L.tgt :=
  (form_finite_src_iff L).mp (.of_isZero h)

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
