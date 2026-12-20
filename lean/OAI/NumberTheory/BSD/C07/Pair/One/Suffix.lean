module
public import OAI.NumberTheory.BSD.C07.Pair.One.Rich
public import OAI.NumberTheory.BSD.C04.Diagonal.Bound
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Diagonal bound transport

Criterion for the upper bound input to single-pair theory: the
strict finite C04 bound on subboxes, with comparison maps to the
whole box identifying the individual tiles. In particular, allows
comparison from the generic fibre to a point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Coupling

open HeckeWeil.AR ShaFiniteness Stage Obj Diagonal Filter
open scoped HeckeWeil.AR.DualLen Topology

variable {L : Type*} [RankLat L] {G : Type}
  {p : Coupling L G} {slot : Box → L} {B : Box}

/-- Upper gap test for each cap-band box. -/
def Suffix (slot : Box → L) (p : Coupling L G) (B : Box) : Prop :=
  ∀ u ∈ Set.Icc 0 B.h, ∀ T,
    gap (p.plainDiag slot B.band B.h T) (withAge slot B.band u) ≤
      len (slot B) * bound B p.v.width p.h.width T u

private theorem withAge_self (slot : Box → L) (B : Box) :
    withAge slot B.band B.h = slot B := dite_eq_left B.pos

private theorem rescale {H t : ℝ} (hH : 0 < H) (ht : 0 < t)
    (L m r a b c g : ℝ) :
    L * (t * m / r) * (g / (t * a * b) * c / 2) =
      L * (H * m / r) * g / (H * a * b) * (c / 2) := by
  have he (x : ℝ) (hx : 0 < x) :
      L * (x * m / r) * g / (x * a * b) = L * (m / r) * g / (a * b) := by
    rw [mul_assoc x a, mul_div_assoc x, mul_left_comm L x, mul_assoc x,
      mul_div_mul_left _ _ hx.ne']
  rw [mul_div_assoc _ c, ← mul_assoc, ← mul_div_assoc _ g, he t ht, he H hH]

theorem Suffix.globalUpper (h : ∀ c ≤ B, p.Suffix slot c)
    (hL : BoxLaw B slot) : p.GlobalUpper B slot := by
  intro I hI u t T hu hut ht _
  by_cases ht₀ : 0 < t
  · let c : Box := ⟨I, t, ht₀⟩
    have hc : c ≤ B := ⟨hI, ht⟩
    let d : Box := ⟨I, B.h, B.pos⟩
    have hd : d ≤ B := ⟨hI, le_rfl⟩
    rw [show withAge slot I B.h = slot d from withAge_self slot d]
    apply (h c hc u ⟨hu,hut⟩ T).trans
    apply le_of_eq
    rw [hL.law hc, hL.law hd]
    unfold Box.m bound
    simp only [c, d, posPart_def]
    exact rescale B.pos ht₀ ..
  · have he : u = t := hut.antisymm ((not_lt.mp ht₀).trans hu)
    subst t
    have : p.plainDiag slot I u T ≤ withAge slot I u := by
      unfold plainDiag
      refine iSup_le fun g => iSup_le fun t => iSup_le fun ht => iSup_le fun htu =>
        iSup_le fun b => iSup_le fun h₁ => iSup_le fun c => iSup_le fun h₂ =>
        iSup_le fun h₃ => inf_le_left.trans ?_
      rw [htu.antisymm ((not_lt.mp ht₀).trans ht)]
    rw [gap_of_le this, sub_self, zero_div, mul_zero]

variable {A : Stage} [A.Full] [A.Tensor] {X Y : A.Obj}

theorem suffix_of_bound
    {age : ℝ → X.DCut} {v : G → ℝ → X.DCut} {y : G → ℝ → Y.DCut}
    (h : Bound B p.v.width p.h.width age v y)
    (f : (X ⊗ₒ Y).DCut → L)
    (hgap : ∀ x x', gap (f x) (f x') ≤ gap x x')
    (hlen : X.vol * Y.vol = len (slot B))
    (hage : ∀ u ∈ Set.Icc 0 B.h,
      f (age u ⊗ᵈ (⊤ : Y.DCut)) = withAge slot B.band u)
    (htile : ∀ u ∈ Set.Icc 0 B.h, ∀ g d k,
      f ((age u ⊓ v g d) ⊗ᵈ y g k) = withAge slot B.band u ⊓ p.rect g d k) :
    p.Suffix slot B := by
  intro u hu T
  have hf : Monotone f := by
    intro x x' h
    exact gap_eq_zero.mp (((hgap x x').trans (gap_of_le h).le).antisymm (gap_nonneg ..))
  have hc : Continuous (fun t => len (slot B) * bound B p.v.width p.h.width t u) := by
    unfold bound
    fun_prop
  refine ge_of_tendsto ((hc.tendsto T).mono_left (nhdsWithin_le_nhds (s := Set.Ioi T))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  let Q := {q : Tile G // q.Ok B t}
  let x (q : Q) := q.val.cut age v y
  have hd : p.plainDiag slot B.band B.h T ≤ f (⨆ q, x q) := by
    unfold plainDiag
    refine iSup_le fun g => iSup_le fun a => iSup_le fun ha => iSup_le fun ha' =>
      iSup_le fun b => iSup_le fun hb => iSup_le fun k => iSup_le fun hk =>
      iSup_le fun hk' => ?_
    rw [← htile a ⟨ha,ha'⟩]
    exact hf (le_iSup x ⟨⟨g,a,b,k⟩, ⟨ha,ha'⟩, hb, hk, hk'.trans_lt ht⟩)
  rw [← hage u hu, ← hlen]
  apply (gap_mono_left hd _).trans
  apply (hgap ..).trans
  apply le_of_tendsto' ((tendsto_finset_sup_iSup x).gap tendsto_const_nhds)
  exact fun s => h t hu s Subtype.val (fun i _ => i.2)

end OAI.NumberTheory.BSD.C07.Coupling
