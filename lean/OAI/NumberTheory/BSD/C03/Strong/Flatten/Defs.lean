module
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Bind
public import OAI.NumberTheory.BSD.UltrafilterSum
public import OAI.NumberTheory.BSD.C03.Slope.Conv

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {B : ι → AC} {C : AC}
variable [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
variable (P : Transport u B C)
variable (Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i))
variable (R : Transport (uSum u v) A C)

structure Flatten where
  G : P.G.Composes Sigma.mk (fun i => (Q i).G) R.G
  monoidal : G.IsMonoidal
  pass {X : ∀ k, (A k).Bundle} {Y : ∀ i, (B i).Bundle} {x}
    (l : ∀ i, (Q i).Link (fun j => X ⟨i, j⟩) (Y i)) (b : P.Link Y x) :
    ∃ r : R.Link X x, r.fiber = G.link (fun i => (l i).fiber) b.fiber

namespace Flatten

variable {P Q R} (f : P.Flatten Q R)
variable {X : ∀ k, (A k).Bundle} {Y : ∀ i, (B i).Bundle} {x : C.Bundle}
variable (l : ∀ i, (Q i).Link (fun j => X ⟨i, j⟩) (Y i)) (b : P.Link Y x)

@[implicit_reducible] def link : R.Link X x :=
  let h := f.pass (X := X) l b
  let r := h.choose
  { r with
    fiber := f.G.link (fun i => (l i).fiber) b.fiber
    comm := h.choose_spec ▸ r.comm }

theorem link_fiber :
    (f.link (X := X) l b).fiber = f.G.link (fun i => (l i).fiber) b.fiber :=
  rfl

theorem link_cut (U : ∀ k, (X k).Cut) :
    (f.link (X := X) l b).fiber.cut U =
      b.fiber.cut (fun i => (l i).fiber.cut (fun j => U ⟨i, j⟩)) :=
  f.G.link_cut _ _ U

variable {l b} {U : ∀ k, (X k).Cut} {V : ∀ i, (Y i).Cut} {s : x.Cut}

theorem recover (hl : ∀ i, (l i).Recover (fun j => U ⟨i, j⟩) (V i)) (hb : b.Recover V s) :
    (f.link l b).Recover U s where
  all := fun ⟨i, j⟩ => (hl i).all j
  rel := f.G.relCut (fun i => (hl i).rel) hb.rel
  good := hb.good
  tendsto := tendsto_uSum (.of_forall fun i => (hl i).tendsto) hb.tendsto

theorem recover_outer_eventually
    (hl : ∀ i, (l i).fiber.relCut (fun j => U ⟨i, j⟩) (V i))
    (h : (f.link l b).Recover U s) :
    b.fiber.relCut V s ∧ x.Good s ∧
      (∀ᶠ i in (u : Filter ι), (Y i).Good (V i)) ∧
      Tendsto (fun i => (Y i).price (V i)) u (𝓝 (x.price s)) := by
  have e : b.fiber.cut V = s := by
    rw [← funext fun i => (hl i).eq, ← f.link_cut]
    exact h.rel
  have lower (a : ℝ) (ha : a < x.price s) :
      ∀ᶠ i in (u : Filter ι), (Y i).Good (V i) ∧ a < (Y i).price (V i) := by
    obtain ⟨r, har, hr⟩ := exists_between ha
    have t := h.tendsto.eventually (lt_mem_nhds hr)
    filter_upwards [eventually_uSum.mp t] with i hi
    rw [← (hl i).eq]
    obtain ⟨hg, he⟩ := (l i).upper (fun j => U ⟨i, j⟩) r (fun _ hd =>
      hi.mono fun j hj => ⟨h.all _, (hd.trans hj).le⟩)
    exact ⟨hg, har.trans_le he⟩
  obtain ⟨a, ha⟩ := exists_lt (x.price s)
  have hg := (lower a ha).mono fun _ hi => hi.1
  refine ⟨e, h.good, hg, tendsto_order.2 ⟨fun _ ha => (lower _ ha).mono fun _ hi => hi.2, ?_⟩⟩
  intro r hr
  rw [← e] at hr
  exact hg.mp (b.eventually_price_lt V (fun _ => hr))

theorem recover_iff (hl : ∀ i, (l i).Recover (fun j => U ⟨i, j⟩) (V i)) :
    (f.link l b).Recover U s ↔ b.Recover V s := by
  refine ⟨fun h => ?_, f.recover hl⟩
  obtain ⟨hr, hg, _, ht⟩ := f.recover_outer_eventually (fun i => (hl i).rel) h
  exact ⟨fun i => (hl i).good, hr, hg, ht⟩

end Flatten

class FlattenAPI : Prop where
  exists_flatten {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
    {B : ι → AC} {C : AC} [∀ i, (B i).Tensor] [C.Tensor]
    (P : Transport u B C) [P.IsLimit]
    (A : Sigma κ → AC) [∀ k, (A k).Tensor] [∀ k, (A k).Conv]
    (Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i))
    [∀ i, (Q i).IsLimit] :
    ∃ R : Transport (uSum u v) A C, R.IsLimit ∧ Nonempty (P.Flatten Q R)

export FlattenAPI (exists_flatten)

end OAI.NumberTheory.BSD.AC.Transport
