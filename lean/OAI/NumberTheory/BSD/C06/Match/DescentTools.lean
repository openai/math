module

public import OAI.NumberTheory.BSD.C06.Match.WireFun
public import OAI.NumberTheory.BSD.C06.Match.Cost
public import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
public import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import Mathlib.Topology.Sequences

/-!
# Compactness for quantitative descent
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.C06.Match Filter
open scoped Topology

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

variable {ι : Type*} {C : ι → Stage} {D E : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor]
variable {P : Transport C D} [P.Exact] [P.Monoidal] {u : Ultrafilter ι}

namespace Link.relCut

variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z}
variable {W : ∀ i, (X i ⊗ₒ Y i).Cut} {w : (x ⊗ₒ y).Cut}

section
variable (h : (l.tens m).relCut W w) (n)
include h

@[xfer] theorem edge12 : ((l.tens m).tens n).relCut
    (fun i => (W i).edge12 (Z i)) (w.edge12 z) :=
  h.tens n.rel_top

@[xfer] theorem edge23 : ((n.tens l).tens m).relCut
    (fun i => (W i).edge23 (Z i)) (w.edge23 z) :=
  (n.rel_assoc l m).symm.hom.map (n.rel_top.tens h)

@[xfer] theorem edge13 : ((l.tens n).tens m).relCut
    (fun i => (W i).edge13 (Z i)) (w.edge13 z) :=
  ((n.rel_braid l).tens m.rel_refl).hom.map (edge23 n h)

end

variable [∀ i, (C i).Full] [D.Full]

omit [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal] in
private theorem dLim {U V : ∀ i, (X i).Cut} {a b : x.Cut}
    (ha : l.relCut U a) (hb : l.relCut V b) (p : P.Limit u) :
    Tendsto (fun i => dist (U i) (V i)) u (𝓝 (dist a b)) := by
  simpa only [dist_eq_d1, Pi.one_apply, one_mul] using p.tendsto_d1 ha hb

theorem tendsto_scatter (h : (l.tens m).relCut W w) (p : P.Limit u) :
    Tendsto (fun i => (W i).scatter) u (𝓝 w.scatter) :=
  dLim (h.edge12 m) (h.edge13 m) p

theorem tendsto_cost {V : ∀ i, (Z i ⊗ₒ X i).Cut} {v : (z ⊗ₒ x).Cut}
    (h : (l.tens m).relCut W w) (k : (n.tens l).relCut V v) (p : P.Limit u) :
    Tendsto (fun i => cost (W i) (V i)) u (𝓝 (cost w v)) :=
  dLim (k.edge12 m) (h.edge23 n) p

theorem hasDescent (h : (l.tens m).relCut W w) (p : P.Limit u)
    (hW : ∀ᶠ i in (u : Filter ι), (W i).HasDescent) : w.HasDescent := by
  choose! U hU using fun (i : ι) (hi : (W i).HasDescent) => hi
  have t : Tendsto (fun i => (Y i).vol) u (𝓝 y.vol) := by
    simpa only [Pi.one_apply, one_mul] using p.tendsto_vol m
  exact ⟨l.cut U, le_of_tendsto_of_tendsto
    (t.mul (dLim ((l.rel_cut U).tens m.rel_top) h p))
    (h.tendsto_scatter p) (hW.mono hU)⟩

end Link.relCut

variable [∀ i, (C i).Full] [D.Full]
variable {F : AddFun E D} {G : ∀ i, AddFun E (C i)}
variable [F.Monoidal] [∀ i, (G i).Monoidal]
variable {a : P.Accompanies F G}

theorem Accompanies.IsMonoidal.descendsAt {X Y : E.Obj} {W : (X ⊗ₒ Y).Cut}
    (h : a.IsMonoidal) (p : P.Limit u)
    (hW : ∀ᶠ i in (u : Filter ι), (G i).DescendsAt W) : F.DescendsAt W := by
  have t := h.tens (a.compat_app X) (a.compat_app Y)
  exact (t.relCut (fun _ => AddFun.Link.rel_cut _ W) (AddFun.Link.rel_cut _ W)).hasDescent p hW

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

namespace OAI.NumberTheory.BSD.C06.Match

/-- A candidate, with score and tie-breaker. -/
@[expose] def Ticket {D : Stage} [D.Tensor] [D.Full] {X Y : D.Obj}
    (W : (X ⊗ₒ Y).Cut) (s t : ℝ) : Prop :=
  ∃ B : D.Obj, B.vol = 1 ∧ ∃ V : (B ⊗ₒ X).Cut, s = cost W V ∧ t = len V

/-- Ticket after applying the functor to W. -/
@[expose] def Entry {E D : Stage} [E.Tensor] [D.Tensor] [D.Full]
    (F : AddFun E D) [F.Monoidal] {X Y : E.Obj} (W : (X ⊗ₒ Y).Cut) (s t : ℝ) : Prop :=
  Ticket (((F.root X).tens (F.root Y)).cut W) s t

section
variable {ι : Type*} {C : ι → Stage} {D E : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor]
variable [∀ i, (C i).Full] [D.Full]
variable {P : Transport C D} [P.Exact] [P.Monoidal] {u : Ultrafilter ι}
variable {F : AddFun E D} {G : ∀ i, AddFun E (C i)}
variable [F.Monoidal] [∀ i, (G i).Monoidal]
variable {a : P.Accompanies F G}

theorem limit_entry {X Y : E.Obj} {W : (X ⊗ₒ Y).Cut} {s t : ι → ℝ}
    (p : P.Limit u) (h : a.IsMonoidal)
    (adm : ∀ B, (∀ i, (B i).vol = 1) → P.adm B)
    (c : ∀ i, Entry (G i) W (s i) (t i)) :
    ∃ s' t', Entry F W s' t' ∧ Tendsto s u (𝓝 s') ∧ Tendsto t u (𝓝 t') := by
  choose B hB V hs ht using c
  obtain ⟨b, ⟨l⟩⟩ := P.has (adm B hB)
  have hb : b.vol = 1 :=
    tendsto_nhds_unique (p.tendsto_vol l) (by simp [hB])
  refine ⟨_, _, ⟨b,hb,(l.tens (a.app X)).cut V,rfl,rfl⟩, ?_, ?_⟩
  · have r := (h.tens (a.compat_app X) (a.compat_app Y)).relCut
      (fun _ => AddFun.Link.rel_cut _ W) (AddFun.Link.rel_cut _ W)
    exact (r.tendsto_cost ((l.tens (a.app X)).rel_cut V) p).congr (fun i => (hs i).symm)
  · exact (p.tendsto_len ((l.tens (a.app X)).rel_cut V)).congr
      (fun i => by rw [Pi.one_apply, one_mul, ht])

end

section
variable {E D : Stage} [E.Tensor] [D.Tensor] [D.Full]
variable {F : AddFun E D} [F.Monoidal]
variable {X Y : E.Obj} {W : (X ⊗ₒ Y).Cut} {s t : ℝ}

theorem Entry.nonneg (c : Entry F W s t) : 0 ≤ s ∧ 0 ≤ t := by
  obtain ⟨B,_,V,rfl,rfl⟩ := c
  exact ⟨dist_nonneg, len_nonneg V⟩

theorem seed_entry [E.Full] [D.TensorFlat] [D.TensorVol]
    (F : AddFun E D) [F.Monoidal] [F.Exact] [F.Vol]
    (W : (X ⊗ₒ Y).Cut) (hY : 0 < Y.vol)
    (A : D.Obj) (hA : A.vol = Y.vol⁻¹) :
    ∃ s t, Entry F W s t ∧ Y.vol * s = W.scatter := by
  obtain ⟨B,hB,V,hV⟩ := seed_cost (((F.root X).tens (F.root Y)).cut W)
    (by rwa [F.vol_obj]) A (by rwa [F.vol_obj])
  rw [F.vol_obj, (((F.root X).tens (F.root Y)).rel_cut W).scatter] at hV
  exact ⟨_,_,⟨B,hB,V,rfl,rfl⟩,hV⟩

end

private theorem closedBelow {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (R : ℝ → Prop) (hne : ∃ s, R s)
    (nn : ∀ s, R s → 0 ≤ s)
    (lim : ∀ f : ℕ → ℝ, (∀ i, R (f i)) → ∃ s, R s ∧ Tendsto f u (𝓝 s)) :
    ∃ s, R s ∧ ∀ t, R t → s ≤ t := by
  have c : IsClosed {s | R s} := by
    apply isClosed_of_closure_subset
    intro s hs
    obtain ⟨f,hf,t⟩ := mem_closure_iff_seq_limit.mp hs
    obtain ⟨a,ha,l⟩ := lim f hf
    exact (tendsto_nhds_unique l (t.mono_left hu)) ▸ ha
  obtain ⟨h,k⟩ := c.isLeast_csInf hne ⟨0, fun s hs => nn s hs⟩
  exact ⟨_,h,fun _ ht => k ht⟩

/-- Two successive minimizations for a nonempty ticket relation
in the positive quadrant, closed under taking limits along `u`. -/
theorem minimize_pair {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (R : ℝ → ℝ → Prop)
    (hne : ∃ s t, R s t)
    (nn : ∀ s t, R s t → 0 ≤ s ∧ 0 ≤ t)
    (lim : ∀ f g : ℕ → ℝ, (∀ i, R (f i) (g i)) →
      ∃ s t, R s t ∧ Tendsto f u (𝓝 s) ∧ Tendsto g u (𝓝 t)) :
    ∃ s t, R s t ∧ (∀ a b, R a b → s ≤ a) ∧ (∀ b, R s b → t ≤ b) := by
  have l (f : ℕ → ℝ) (h : ∀ i, ∃ b, R (f i) b) :
      ∃ a, (∃ b, R a b) ∧ Tendsto f u (𝓝 a) := by
    choose g hg using h
    obtain ⟨a,b,r,t,_⟩ := lim f g hg
    exact ⟨a,⟨b,r⟩,t⟩
  obtain ⟨s,h,k⟩ := closedBelow hu (fun s => ∃ t, R s t) hne
    (fun s ⟨t,r⟩ => (nn s t r).1) l
  have l' (g : ℕ → ℝ) (h : ∀ i, R s (g i)) : ∃ b, R s b ∧ Tendsto g u (𝓝 b) := by
    obtain ⟨a,b,r,t,t'⟩ := lim (fun _ => s) g h
    exact ⟨b, (tendsto_nhds_unique t tendsto_const_nhds) ▸ r, t'⟩
  obtain ⟨t,r,m⟩ := closedBelow hu (R s) h (fun t r => (nn s t r).2) l'
  exact ⟨s,t,r,fun a b h => k a ⟨b,h⟩,m⟩

end OAI.NumberTheory.BSD.C06.Match

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

/-- Reduce descent to a small list of requests. -/
theorem descent_tests (C : Stage) [C.Tensor] [C.Bounded] :
    ∃ (ι : Type 1) (X Y : ι → C.Obj) (W : ∀ i, (X i ⊗ₒ Y i).Cut),
      ∀ {D : Stage} [D.Tensor] [D.Full] (F : AddFun C D) [F.Monoidal],
        (∀ i, F.DescendsAt (W i)) → F.Descends := by
  obtain ⟨κ,Z,h⟩ := Bounded.skeleton (C := C)
  refine ⟨Σ i j : κ, (Z i ⊗ₒ Z j).Cut, fun r => Z r.1, fun r => Z r.2.1, fun r => r.2.2, ?_⟩
  intro D _ _ F _ hF X Y W
  obtain ⟨i,⟨e⟩⟩ := h X
  obtain ⟨j,⟨f⟩⟩ := h Y
  have t : F.DescendsAt ((e.tens f).hom.map W) := hF ⟨i,j,_⟩
  have r := t.iso e.symm f.symm
  rw [← Obj.Iso.tens_symm, Obj.Iso.symm_hom_map] at r
  exact r

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
