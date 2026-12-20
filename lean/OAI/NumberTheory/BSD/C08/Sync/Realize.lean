module

public import OAI.NumberTheory.BSD.C08.Split.SyncGap
import OAI.NumberTheory.BSD.C08.Sync.Layout
import OAI.NumberTheory.BSD.Prob.Label.Joint
import OAI.NumberTheory.BSD.C08.Slot.Label
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C06.Split.Edges
import Mathlib.MeasureTheory.Constructions.Projective

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split.Sync
open ShaFiniteness ShaFiniteness.Stage MeasureTheory Filter Plate

variable {C : Stage} [C.Tensor] [C.Full]
variable {V W A D Y : C.Obj} {K ι κ : Type} [MeasurableSpace K]

variable [Group K]

open Classical

variable (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K)

/-- Frame slots on index set ι (also using all pairs as test slot indices). -/
abbrev FrameOn (V W A : C.Obj) (ι : Type) := TestSlots V W A ι (ι × ι)

def cell (s : FrameOn V W A ι) (ij : ι × ι) : Label A.Cut K :=
  if h : ij.1 ≠ ij.2 then (s.edge ij.1 ij.2 ij h).label R else .const 1

def array (s : FrameOn V W A ι) : Label A.Cut (ι × ι → K) :=
  Label.joint (cell R s)

variable {R} (hR : IsEdgeTest R)

include hR

lemma compatible (hA : A.vol = 1) (s : FrameOn V W A ι) (x y) :
    (cell R s x).Comm (cell R s y) := by
  by_cases h : x = y
  · rw [h]
  unfold cell
  split
  · split
    · exact hR hA s _ _ _ _ _ _ _ _ h
    · exact Label.comm_const _ _
  · exact (Label.comm_const _ _).symm

section laws
variable [StandardBorelSpace K]

lemma eval (hA : A.vol = 1) (s : FrameOn V W A ι) (x : ι × ι) :
    (array R s).map (fun d => d x) = cell R s x :=
  Label.Compatible.eval (compatible hR hA s) x

lemma hit (hA : A.vol = 1) (s : FrameOn V W A ι) {i j} (h : i ≠ j) :
    (array R s).map (fun d => d (i,j)) = (s.edge i j (i,j) h).label R :=
  (eval hR hA s (i,j)).trans (dite_eq_left h)

lemma diag (hA : A.vol = 1) (s : Frame V W A) :
    ∀ᵐ ω ∂(array R s).law, ∀ i, ω (i,i) = 1 := by
  rw [Label.ae_law, ae_all_iff]
  intro i
  apply ((array R s).map_eq_iff (measurable_pi_apply (i,i))
    (measurable_const (a := (1:K)))).mp
  rw [eval hR hA, cell, dite_eq_right (not_not.mpr rfl), Label.map_const]

/-! For finite frames (on the same vertex set), `common` exhibits
one smaller frame contained in both via slots. The slot carries
the array label by compatibility on each coordinate. -/

section finite
variable [C.TensorVol]

lemma factor (hA : A.vol = 1) (hD : D.vol = 1)
    (s : FrameOn V W A ι) (t : FrameOn V W D ι) (p : Slot D A)
    (hp : ∀ i j k h, p.comp (t.edge i j k h) = s.edge i j k h) :
    (array R s).law = (array R t).law := by
  have lab : array R s = p.label (array R t) := by
    apply Label.ext_pi
    intro x
    rw [Slot.map_label _ _ (measurable_pi_apply _), eval hR hA, eval hR hD]
    unfold cell
    split
    · rw [← Slot.comp_label, hp]
    · have z := p.map_label (array R t) (measurable_const (a := (1:K)))
      rwa [Label.map_const, Label.map_const] at z
  rw [lab]
  exact p.law_label (by rw [hA]; exact zero_lt_one) _

lemma same_finite [Finite ι] (hV : V.vol = 1) (hW : W.vol = 1)
    (hA : A.vol = 1) (hD : D.vol = 1)
    (s : FrameOn V W A ι) (t : FrameOn V W D ι) :
    (array R s).law = (array R t).law := by
  obtain ⟨E, u, hE, fac⟩ := common hV hW ι (ι × ι)
  obtain ⟨p, hp⟩ := fac A s
  obtain ⟨q, hq⟩ := fac D t
  exact (factor hR hA hE s u p hp).trans (factor hR hD hE t u q hq).symm

end finite

omit hR
def subframe (s : FrameOn V W A ι) (f : κ ↪ ι) : FrameOn V W A κ :=
  restrictSlots s f (f.prodMap f)

def subarray (f : κ ↪ ι) (d : ι × ι → K) (x : κ × κ) := d (f x.1, f x.2)

omit [Group K] [StandardBorelSpace K] in
lemma meas_subarray (f : κ ↪ ι) : Measurable (subarray (K := K) f) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

variable [C.TensorVol]
include hR

/-- Reindexing along a subset of vertices, e.g. restricting to
a finite frame. -/
lemma law_sub (hA : A.vol = 1) (s : FrameOn V W A ι) (f : κ ↪ ι) :
    (array R (subframe s f)).law = (array R s).law.map (subarray f) := by
  have lab : array R (subframe s f) = (array R s).map (subarray f) := by
    apply Label.ext_pi
    intro x
    rw [eval hR hA, Label.map_map _ (measurable_pi_apply _) (meas_subarray f)]
    refine Eq.trans ?_ (eval hR hA s (f x.1, f x.2)).symm
    unfold cell
    split
    · rename_i h
      rw [subframe, edge_restrict, dite_eq_left (f.injective.ne h)]
      rfl
    · rename_i h
      rw [dite_eq_right (mt (fun ne eq => ne (congrArg f eq)) h)]
  rw [lab, Label.law_map _ (meas_subarray f)]

omit hR [StandardBorelSpace K] [C.TensorVol] in
lemma prob (hA : A.vol = 1) (s : Frame V W A) :
    IsProbabilityMeasure (array R s).law := by
  have tot : HeckeWeil.AR.total A.Cut = 1 := hA
  exact ⟨by rw [Label.law_apply, Label.mass_univ, tot, ENNReal.ofReal_one, div_one]⟩

section
variable (hV : V.vol = 1) (hW : W.vol = 1)
include hV hW

/-- Compare laws on finite coordinate sets by restricting to a finite frame
covering all the vertices involved. -/
lemma same_law (hA : A.vol = 1) (hD : D.vol = 1)
    (s : Frame V W A) (t : Frame V W D) :
    (array R s).law = (array R t).law := by
  let := prob (R := R) hD t
  refine IsProjectiveLimit.unique
    (P := fun I => (array R t).law.map I.restrict) ?_ (fun _ => rfl)
  intro I
  let J := I.image Prod.fst ∪ I.image Prod.snd
  let f : J ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let idx (i : I) : J × J :=
    (⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property)⟩,
     ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)⟩)
  let g (d : J × J → K) (i : I) := d (idx i)
  have mg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have cut : I.restrict = g ∘ subarray f := rfl
  dsimp only
  rw [cut, ← Measure.map_map mg (meas_subarray f), ← Measure.map_map mg (meas_subarray f),
      ← law_sub hR hA, ← law_sub hR hD, same_finite hR hV hW hA hD
        (subframe s f) (subframe t f)]

lemma exch (hA : A.vol = 1) (s : Frame V W A) :
    Exchangeable (array R s).law := by
  intro σ
  exact ⟨measurable_restrict σ,
    (law_sub hR hA s σ).symm.trans (same_law hR hV hW hA hA _ s)⟩

end

end laws

variable [C.TensorVol] [MetricSpace K] [BorelSpace K] [CompactSpace K]

omit hR

def trio {X : Type} {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Fin 3 ↪ X where
  toFun i := if i = 0 then x else if i = 1 then y else z
  inj' := by
    intro i j
    dsimp only
    split_ifs <;> grind

include hR

lemma read_sub (hA : A.vol = 1) (s : Frame V W A)
    (f : ι ↪ ℕ) (g : κ ↪ ℕ × ℕ) (i j k) (ne : i ≠ j)
    (eqn : g k = (f i, f j)) :
    (restrictSlots s f g).read R i j k ne =
      (array R s).map (fun ω => ω (f i, f j)) := by
  rw [TestSlots.read, edge_restrict, eqn, hit hR hA s (f.injective.ne ne)]
  rfl

lemma small [IsTopologicalGroup K] (hA : A.vol = 1) (s : Frame V W A)
    {d : ℝ} (hd : DefectLE R d) : SmallDefect (array R s).law d := by
  intro i j k ij ik jk
  let f := trio ij ik jk
  let g := trio (x := (i,j)) (y := (j,k)) (z := (i,k))
    (fun e => ij (congrArg Prod.fst e)) (fun e => jk (congrArg Prod.snd e))
    (fun e => ij (congrArg Prod.fst e.symm))
  let tri (ω : Arr K) := ((ω (i,j), ω (j,k)), ω (i,k))
  have m : Measurable tri := by unfold tri; fun_prop
  have lab : (restrictSlots s f g).triangle R = (array R s).map tri := by
    rw [TestSlots.triangle,
      read_sub hR hA s f g 0 1 0 (by decide) rfl,
      read_sub hR hA s f g 1 2 1 (by decide) rfl,
      read_sub hR hA s f g 0 2 2 (by decide) rfl,
      Label.triple, Label.pair_map _ (measurable_pi_apply _) (measurable_pi_apply _),
      Label.pair_map _ ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)]
    rfl
  have h := hd A hA (restrictSlots s f g)
  rw [lab, Label.law_map _ m, integral_map m.aemeasurable] at h
  · exact h
  · fun_prop

omit hR

def output (F : (Edge → K) → K) (f : Node ↪ ℕ) (ω : Arr K) :=
  F (feed f ω)

variable {F : (Edge → K) → K}

section
omit [Group K] [MetricSpace K] [BorelSpace K] [CompactSpace K]

lemma mfeed (f : Node ↪ ℕ) : Measurable (feed (K := K) f) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma mout (m : Measurable F) (f : Node ↪ ℕ) : Measurable (output F f) :=
  m.comp (mfeed f)

end

include hR

omit [C.TensorVol] in
lemma eval_feed (s : Frame V W A) (hA : A.vol = 1) (f : Node ↪ ℕ) (e : Edge) :
    ((array R s).map (feed f)).map (fun d => d e) = (edgeAt s f e).label R := by
  rw [Label.map_map _ (measurable_pi_apply _) (mfeed f)]
  exact hit hR hA s (f.injective.ne e.property.1)

variable {b : Bench V W Y} {s₀ : Frame V W (Y ⊗ₒ Y)} {f₀ : Node ↪ ℕ}
  (base : Fits b (.left _ _) (.right _ _) s₀ f₀)
  (vol : (Y ⊗ₒ Y).vol = 1)
include base vol

/-- If a readout uses the right slots, it gives the same label as
the baseline readout, carried via those slots. Compare the two
by checking equality already at the level of the plate input. -/
lemma contextual (hA : A.vol = 1) (m : Measurable F)
    {p q : Slot Y A} {s : Frame V W A} {f : Node ↪ ℕ}
    (d : p.Apart q) (fits : Fits b p q s f) :
    (p.pair q d).label ((array R s₀).map (output F f₀)) =
      (array R s).map (output F f) := by
  have plate : (p.pair q d).label ((array R s₀).map (feed f₀)) = (array R s).map (feed f) := by
    apply Label.ext_pi
    intro e
    rw [Slot.map_label _ _ (measurable_pi_apply _), eval_feed hR _ vol,
        eval_feed hR _ hA, ← Slot.comp_label, Fits.edge_slot base fits d]
  change (p.pair q d).label ((array R s₀).map (F ∘ feed f₀)) =
    (array R s).map (F ∘ feed f)
  rw [← Label.map_map _ m (mfeed f₀), ← Slot.map_label _ _ m, plate,
      Label.map_map _ m (mfeed f)]

variable (hV : V.vol = 1) (hW : W.vol = 1)
include hV hW

/-- Realize readouts simultaneously via one frame label. Record the
potential identity, with potentials depending only on vertex. -/
lemma realize {δ : ℝ} (read : Readout (array R s₀).law δ F)
    (hA : A.vol = 1) {p : Fin 3 → Slot Y A} (j : Slot.Joint p)
    (σ : Fin 3 → Fin 3) (free : ∀ i, i ≠ σ i) :
    ∃ (x : Label A.Cut (Arr K)) (g : Fin 3 → Arr K → K) (pot : Arr K → Fin 3 → K),
      (∀ i, Measurable (g i)) ∧
      (∀ i, (j.pair i (σ i) (free i)).label
        ((array R s₀).map (output F f₀)) = x.map (g i)) ∧
      (∀ᵐ ω ∂x.mass, ∀ i, g i ω = pot ω i * (pot ω (σ i))⁻¹) := by
  obtain ⟨s, f, fits, chain⟩ := layout b σ free j
  obtain ⟨B, pot⟩ := read.potentials
  refine ⟨array R s, fun i => output F (f i),
    fun ω i => B ω (f i ∘ candidate false), fun i => mout read.meas _,
    fun i => contextual hR base vol hA read.meas _ (fits i), ?_⟩
  rw [← Label.ae_law, same_law hR hV hW hA vol s s₀, ae_all_iff]
  intro i
  simpa only [output, chain] using pot (f i)

variable [IsTopologicalGroup K]

omit hR base vol hV hW [C.Tensor] [C.TensorVol] in
/-- The potential identities imply the triangle relation. Note that we
can use a different realization (and potentials!) for each cycle.
First use a 2-cycle to get reversal, then use a 3-cycle. -/
lemma of_realized (L : ∀ i j : Fin 3, i ≠ j → Label A.Cut K)
    (realized : ∀ (σ : Fin 3 → Fin 3) (free : ∀ i, i ≠ σ i),
      ∃ (x : Label A.Cut (Arr K)) (g : Fin 3 → Arr K → K) (pot : Arr K → Fin 3 → K),
        (∀ i, Measurable (g i)) ∧
        (∀ i, L i (σ i) (free i) = x.map (g i)) ∧
        (∀ᵐ ω ∂x.mass, ∀ i, g i ω = pot ω i * (pot ω (σ i))⁻¹)) :
    Label.MulRel (L 0 1 (by decide)) (L 1 2 (by decide)) (L 0 2 (by decide)) := by
  have rev : L 0 2 (by decide) = (L 2 0 (by decide)).map (·⁻¹) := by
    obtain ⟨x, g, p, m, lab, ae⟩ := realized
      (fun i => if i = 0 then 2 else 0) (by decide)
    have e0 : L 0 2 (by decide) = _ := lab 0
    have e2 : L 2 0 (by decide) = _ := lab 2
    rw [e0, e2, Label.map_map _ measurable_inv (m 2)]
    apply Label.map_congr _ (m 0).aemeasurable
    filter_upwards [ae] with ω h
    change g 0 ω = (g 2 ω)⁻¹
    rw [h, h, mul_inv_rev, inv_inv]
    rfl
  obtain ⟨x, g, p, m, lab, ae⟩ := realized (fun i => i + 1) (by decide)
  have e0 : L 0 1 (by decide) = _ := lab 0
  have e1 : L 1 2 (by decide) = _ := lab 1
  have e2 : L 2 0 (by decide) = _ := lab 2
  rw [rev, e0, e1, e2]
  constructor
  · exact x.comm_self.map (m _) (m _)
  · rw [Label.pair_map _ (m _) (m _), Label.map_map _ measurable_inv (m _),
        Label.map_map _ measurable_mul ((m _).prodMk (m _))]
    apply Label.map_congr _ (measurable_inv.comp (m _)).aemeasurable
    filter_upwards [ae] with ω h
    change (g 2 ω)⁻¹ = g 0 ω * g 1 ω
    rw [h, h, h, mul_inv_rev, inv_inv]
    change p ω 0 * (p ω 2)⁻¹ = _ * (p ω 1 * (p ω 2)⁻¹)
    rw [zero_add, mul_assoc, inv_mul_cancel_left]

omit base vol

lemma synchronize [HasTower C] (hK : IsUnitary K)
    (δ : ℝ) (hδ : 0 < δ) (herr : DefectLE R (δ ^ 2)) :
    ∃ (Y : C.Obj) (p : Slot V Y)
      (q : Slot ((V ⊗ₒ V) ⊗ₒ W) (Y ⊗ₒ Y)) (Z : Label (Y ⊗ₒ Y).Cut K),
      Y.vol = 1 ∧ q.comp (Slot.left _ _) = p.tens p ∧ Z.IsCocycle ∧
      Z.Comm (R.push q.cut) ∧
      ∫ t, dist t.1 t.2 ∂(Z.pair (R.push q.cut)).law ≤ 10000 * δ := by
  obtain ⟨Y, hY, ⟨b⟩⟩ := bench hV hW
  obtain ⟨s, f, base⟩ := base_layout b
  have vol : (Y ⊗ₒ Y).vol = 1 := by rw [TensorVol.vol_tens, hY, mul_one]
  have := prob (R := R) vol s
  obtain ⟨F, read⟩ := exists_readout hK (exch hR hV hW vol s)
    (diag hR vol s) hδ (small hR vol s herr)
  let Z := (array R s).map (output F f)
  have coc : Z.IsCocycle := by
    apply Label.isCocycle_of_joint _ hY
    intro A hA p j
    exact of_realized (fun i k h => (j.pair i k h).label Z)
      (realize hR base vol hV hW read hA j)
  let g (ω : Arr K) := feed f ω direct
  have mg : Measurable g := measurable_pi_apply _
  have m := mout read.meas f
  have lab : (array R s).map g = R.push (edgeAt s f direct).cut :=
    hit hR vol s (f.injective.ne direct.property.1)
  refine ⟨Y, b.v (false, 0), edgeAt s f direct, Z, hY, base.direct_slot, coc, ?_⟩
  rw [← lab]
  constructor
  · exact (array R s).comm_self.map m mg
  unfold Z
  rw [Label.pair_map _ m mg, Label.law_map _ (m.prodMk mg),
      integral_map (m.prodMk mg).aemeasurable (by fun_prop)]
  exact read.close f

end OAI.NumberTheory.BSD.C08.Split.Sync

namespace OAI.NumberTheory.BSD.C08.Split

public theorem syncGap : SyncGap where
  synchronize hK _ _ hV hW _ hR δ hδ herr :=
    Sync.synchronize hR hV hW hK δ hδ herr

end OAI.NumberTheory.BSD.C08.Split
