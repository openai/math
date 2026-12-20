module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet Filter Topology
universe u v w

variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
  (z : ∀ i, κ i → Ω)
  (W : Ω → Coh) {X : ι → Coh} {Y : Coh}
  (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i))
  (L : Limit U X Y) (M : Limit (fubiniOn U V z) W Y)


/-- Certificate for a flattening. See also `Flatten.BGlue`. -/
structure Flatten where
  inj : fubiniOn.Inj z

  /-- Composed generic links: inner, outer, flat. Sources matched a.e. -/
  Glue : (∀ i, (K i).g.UPLink) → L.g.UPLink → M.g.UPLink → Prop

  glue_mid {l m n} : Glue l m n → ∀ᶠ i in U, (l i).tgt = m.src i
  glue_src {l m n} : Glue l m n → ∀ᶠ i in U, ∀ᶠ j in V i, n.src (z i j) = (l i).src j
  glue_tgt {l m n} : Glue l m n → n.tgt = m.tgt
  glue_congr {l l' m n} : Glue l m n → (∀ᶠ i in U, l i = l' i) → Glue l' m n

  glue_cut {l m n} : Glue l m n →
    ∀ {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f},
      (∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i)) →
      (n.Cut d f ↔ m.Cut e f)

  glue_arr {l m n l' m' n'} : Glue l m n → Glue l' m' n' →
    ∀ {d : ∀ ω, (W ω).G.Arr} {e : ∀ i, (X i).G.Arr} {f},
      (∀ᶠ i in U, (l i).Arr (l' i) (fun j => d (z i j)) (e i)) →
      (n.Arr n' d f ↔ m.Arr m' e f)

  exists_flat_of (l : ∀ i, (K i).g.UPLink) (m : L.g.UPLink) :
    (∀ᶠ i in U, (l i).tgt = m.src i) →
    ∀ {A : ∀ ω, (W ω).G.Ob},
      (∀ᶠ i in U, ∀ᶠ j in V i, A (z i j) = (l i).src j) →
      ∃ n, Glue l m n ∧ n.src = A

  exists_outer_of (l : ∀ i, (K i).g.UPLink) (n : M.g.UPLink) :
    (∀ᶠ i in U, ∀ᶠ j in V i, n.src (z i j) = (l i).src j) →
    ∀ {B : ∀ i, (X i).G.Ob},
      (∀ᶠ i in U, (l i).tgt = B i) →
      ∃ m, Glue l m n ∧ m.src = B

  glue_zero : Glue 0 0 0
  glue_one : Glue 1 1 1
  glue_mul {l m n l' m' n'} : Glue l m n → Glue l' m' n' →
    Glue (l * l') (m * m') (n * n')
  glue_plus {l m n l' m' n'} : Glue l m n → Glue l' m' n' →
    Glue (fun i => (l i).plus (l' i)) (m.plus m') (n.plus n')

  /-- Composition criterion in the case of inner UI. -/
  glue_pass {l m n} : Glue l m n →
    ∀ {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob} {C},
      (∀ᶠ i in U, (K i).Pass (fun j => A (z i j)) (l i) (B i)) →
      (M.Pass A n C ↔ L.Pass B m C)

  /-- Composite bundle limit using inner links with possibly
  escaping slope tails. In this relation, the outer bundle source
  is obtained rowwise (a.e.) by a tight-interval construction. -/
  BMGlue : (∀ i, (K i).g.UPLink) → L.BLink → M.BLink → Prop
  bm_glue {l b c} : BMGlue l b c → Glue l b.g c.g
  bm_tgt {l b c} : BMGlue l b c → c.tgt = b.tgt

  bm_of_ui {l} {b : L.BLink} {c : M.BLink} :
    Glue l b.g c.g →
    (∀ᶠ i in U, (K i).Pass (fun j => c.src (z i j)) (l i) (b.src i)) →
    BMGlue l b c

  bm_congr {l b c} {l'} {b' : L.BLink} {c' : M.BLink} :
    BMGlue l b c →
    Glue l' b'.g c'.g →
    (∀ᶠ i in U, l i = l' i) →
    (∀ᶠ i in U, b.src i = b'.src i) →
    (∀ᶠ ω in fubiniOn U V z, c.src ω = c'.src ω) →
    BMGlue l' b' c'

  bm_mul {l b c l' b' c'} : BMGlue l b c → BMGlue l' b' c' →
    BMGlue (l * l') (b * b') (c * c')
  bm_plus {l b c l' b' c'} : BMGlue l b c → BMGlue l' b' c' →
    BMGlue (fun i => (l i).plus (l' i)) (b.plus b') (c.plus c')

  exists_bm_of {l m} (c : M.BLink) : Glue l m c.g →
    ∃ b, BMGlue l b c ∧ b.g = m

  /-- Lifting a price through inner limits, even without inner UI. -/
  bm_price {l b c} : BMGlue l b c →
    ∀ {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {t : ℝ},
      (∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i)) →
      (∀ᶠ ω in fubiniOn U V z, (W ω).Reg (c.src ω) (d ω)) →
      Tendsto (fun ω => (W ω).deg (c.src ω) (d ω)) (fubiniOn U V z) (𝓝 t) →
      (∀ᶠ i in U, (X i).Reg (b.src i) (e i)) ∧
      ∃ r, Tendsto (fun i => (X i).deg (b.src i) (e i)) U (𝓝 r) ∧ t ≤ r

variable {z W K L M}

/-- Composed bundle links in the ordinary situation of inner and
outer UI. -/
structure Flatten.BGlue (ν : Flatten z W K L M) (a : ∀ i, (K i).BLink)
    (b : L.BLink) (c : M.BLink) : Prop where
  glue : ν.Glue (fun i => (a i).g) b.g c.g
  mid : ∀ᶠ i in U, (a i).tgt = b.src i
  src : ∀ᶠ i in U, ∀ᶠ j in V i, c.src (z i j) = (a i).src j

class FlattenTheory : Prop where
  /-- Existence of a flattened unrestricted limit on the same final
  system as the composite limit. -/
  exists_flatten
    {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} [FreeUl U] [∀ i, FreeUl (V i)]
    {z : ∀ i, κ i → Ω} (hz : fubiniOn.Inj z)
    (W : Ω → Coh) [∀ ω, (W ω).Core]
    {X : ι → Coh} [∀ i, (X i).Core]
    {Y : Coh} [Y.Core]
    (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i))
    (L : Limit U X Y) :
    ∃ M, Nonempty (Flatten z W K L M)

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
