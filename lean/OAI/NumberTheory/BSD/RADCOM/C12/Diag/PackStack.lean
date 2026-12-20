module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Ten
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.StackDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Stack

/-!
# More stack laws for packs

Operations on stacks, and bundling slices. See also
`OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ops` for the bundle-only counterparts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Finset
universe u

variable [UPTheory] [Theory.{u}]
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L} {X Y : D.G.Ob}

theorem stable_single (h : P.base = X) :
    Stable (Stack.single X) (fun _ => P) P := by
  subst X
  exact ⟨rfl, fun _ => rfl, fun _ => .id _, fun _ => .id _⟩

theorem stable_pair (h : P.base = X) (k : Q.base = Y) :
    Stable (Stack.pair X Y) (fun i => cond i Q P) (P + Q) := by
  subst X Y
  refine ⟨base_plus .., ?_, ?_, ?_⟩
  · intro i; cases i <;> rfl
  · intro i; cases i
    · exact Graph.inl ..
    · exact Graph.inr ..
  · intro i; cases i
    · exact Graph.fst ..
    · exact Graph.snd ..

theorem stable_tensors {I : Type} [Fintype I] {γ : I → Type} [∀ i, Finite (γ i)]
    {s : ∀ i, D.G.Stack (γ i)} {p : ∀ i, γ i → Pack F L} {A : I → Pack F L}
    (h : ∀ i, Stable (s i) (p i) (A i)) :
    Stable (Stack.tensors s) (fun x => univ.ten (fun i => p i (x i))) (univ.ten A) where
  total := (base_ten ..).trans (ten_congr' fun i _ => (h i).total)
  part _ := (base_ten ..).trans (ten_congr' fun i _ => (h i).part _)
  inc x := Graph.ten_univ fun i => (h i).inc (x i)
  pr x := Graph.ten_univ fun i => (h i).pr (x i)

variable {I J : Type} [Finite I] [Finite J]
variable {s : D.G.Stack I} {t : D.G.Stack J}
variable {p : I → Pack F L} {q : J → Pack F L}

namespace Stable

omit [Theory.{u}] [FreeUl U] [D.Here] in
theorem reindex (h : Stable s p P) (e : J ≃ I) :
    Stable (s.reindex e) (fun j => p (e j)) P where
  total := h.total
  part _ := h.part _
  inc _ := h.inc _
  pr _ := h.pr _

theorem sigma {κ : I → Type} [∀ i, Finite (κ i)]
    {t : ∀ i, D.G.Stack (κ i)} {q : ∀ i, κ i → Pack F L}
    {e : ∀ i, s.part i = (t i).total}
    (h : Stable s p P) (k : ∀ i, Stable (t i) (q i) (p i)) :
    Stable (s.sigma t e) (fun x => q x.1 x.2) P where
  total := h.total
  part x := (k x.1).part x.2
  inc x := (h.inc _).comp ((k x.1).inc x.2)
  pr x := ((k x.1).pr x.2).comp (h.pr _)

theorem prod {t : I → D.G.Stack J} {q : I → J → Pack F L}
    {e : ∀ i, s.part i = (t i).total}
    (h : Stable s p P) (k : ∀ i, Stable (t i) (q i) (p i)) :
    Stable (s.prod t e) (fun x => q x.1 x.2) P :=
  (h.sigma (e := e) k).reindex (Equiv.sigmaEquivProd _ _).symm

theorem tensor (h : Stable s p P) (k : Stable t q Q) :
    Stable (s.tensor t) (fun x => p x.1 * q x.2) (P * Q) where
  total := (base_mul ..).trans (congrArg₂ _ h.total k.total)
  part _ := (base_mul ..).trans (congrArg₂ _ (h.part _) (k.part _))
  inc x := (h.inc x.1).mul (k.inc x.2)
  pr x := (h.pr x.1).mul (k.pr x.2)

theorem tensorLeft (h : Stable s p P) (k : Q.base = X) :
    Stable (s.tensorLeft X) (fun i => Q * p i) (Q * P) := by
  subst X
  exact {
    total := (base_mul ..).trans (congrArg₂ _ rfl h.total)
    part _ := (base_mul ..).trans (congrArg₂ _ rfl (h.part _))
    inc i := (Graph.id _).mul (h.inc i)
    pr i := (Graph.id _).mul (h.pr i)
  }

theorem tensorRight (h : Stable s p P) (k : Q.base = X) :
    Stable (s.tensorRight X) (fun i => p i * Q) (P * Q) := by
  subst X
  exact {
    total := (base_mul ..).trans (congrArg₂ _ h.total rfl)
    part _ := (base_mul ..).trans (congrArg₂ _ (h.part _) rfl)
    inc i := (h.inc i).mul (Graph.id _)
    pr i := (h.pr i).mul (Graph.id _)
  }

theorem plus (h : Stable s p P) (k : Stable t q Q) :
    Stable (s.plus t) (Sum.elim p q) (P + Q) := by
  let d := stable_pair h.total k.total
  refine ⟨d.total, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact h.part i
    · exact k.part j
  · rintro (i|j)
    · exact (d.inc false).comp (h.inc i)
    · exact (d.inc true).comp (k.inc j)
  · rintro (i|j)
    · exact (h.pr i).comp (d.pr false)
    · exact (k.pr j).comp (d.pr true)

theorem push (h : Stable s p P) {f} {he : f :ₒ s.total ⟶ X} {hi : f.Iso}
    (k : P.Isom Q f) :
    Stable (s.push X f he hi) p Q where
  total := k.on.tgt.symm.trans he.tgt
  part _ := h.part _
  inc _ := k.graph.comp (h.inc _)
  pr _ := (h.pr _).comp k.inv.graph

theorem repart (h : Stable s p P) {q : I → Pack F L} {Y : I → D.G.Ob} {f : I → D.G.Arr}
    {he : ∀ i, f i :ₒ Y i ⟶ s.part i} {hi : ∀ i, (f i).Iso}
    (k : ∀ i, (q i).Isom (p i) (f i)) :
    Stable (s.repart Y f he hi) q P where
  total := h.total
  part i := (k i).on.src.symm.trans (he i).src
  inc i := (h.inc i).comp (k i).graph
  pr i := (k i).inv.graph.comp (h.pr i)

theorem mat (h : Stable s p P) (k : Stable t q Q) {f : J → I → D.G.Arr}
    (hf : ∀ j i, (p i).Graph (q j) (f j i)) :
    P.Graph Q (s.mat t f) := by
  unfold Stack.mat
  simp only [← h.total, ← k.part]
  exact k.lift fun j => h.desc (hf j)

theorem isom_diag {t : D.G.Stack I} {q : I → Pack F L}
    (h : Stable s p P) (k : Stable t q Q) {f : I → D.G.Arr}
    (hf : ∀ i, (p i).Isom (q i) (f i)) :
    P.Isom Q (s.diag t f) := by
  have hon i : f i :ₒ s.part i ⟶ t.part i := by
    rw [← h.part, ← k.part]
    exact (hf i).on
  refine ⟨Tight.of_split_mono (h.diag k fun i => (hf i).graph)
    (k.diag h fun i => (hf i).inv.graph) ?_, s.iso_diag t hon fun i => (hf i).iso⟩
  have e i : (f i).inv ⊚ f i = (s.part i).id := by rw [(hf i).iso.inv_comp, (hon i).src]
  rw [Stack.diag_comp_diag _ _ _ hon, funext e, Stack.diag_id, h.total]

theorem compare {t : D.G.Stack I} (h : Stable s p P) (k : Stable t p Q) :
    P.Isom Q (s.compare t) := by
  refine h.isom_diag k fun i => ?_
  rw [← h.part]
  exact .id _

section Slice

variable {t : D.G.Stack I} {q : I → Pack F L} {c : I → D.G.Slice} {d : D.G.Slice}

theorem sliceOK (h : Stable s p P) (hb : Slice.Bundle c d s t)
    (hp : ∀ i, (p i).SliceOK (c i)) : P.SliceOK d where
  valid := hb.total
  host := (h.total.trans hb.host).symm
  lo := by rw [hb.lo]; exact h.box fun i => (hp i).lo
  hi := by rw [hb.hi]; exact h.box fun i => (hp i).hi

theorem sliced_iff (h : Stable s p P) (hb : Slice.Bundle c d s t)
    (hp : ∀ i, (p i).Sliced (c i) (q i)) :
    P.Sliced d Q ↔ Stable t q Q := by
  have aux {R} (hs : P.Sliced d R) : Stable t q R := {
    total := (hb.obj.trans hs.obj).symm
    part := fun i => ((hb.obj_part i).trans (hp i).obj).symm
    inc := fun i => (hp i).over hs (hb.inc i) (h.inc i)
    pr := fun i => hs.over (hp i) (hb.pr i) (h.pr i)
  }
  refine ⟨aux, ?_⟩
  intro hs
  have ds := (h.sliceOK hb fun i => (hp i).ok).sliced
  exact ds.congr (.refl _) ((aux ds).unique hs)

end Slice
end Stable

theorem Same.total {q : I → Pack F L} (s : D.G.Stack I)
    (h : ∀ i, (p i).Same (q i)) (hbase : ∀ i, (p i).base = s.part i) :
    (total s p).Same (total s q) :=
  ((stable_total s hbase).congr h (.refl _)).unique
    (stable_total s fun i => (h i).base.symm.trans (hbase i))

theorem Same.amp (h : P.Same Q) (c : X.Col) (hx : P.base = X) :
    (P.amp c).Same (Q.amp c) :=
  Same.total _ (fun _ => h) fun i => hx.trans (c.part i).symm

theorem amp_oneCol (hx : P.base = X) : (P.amp X.oneCol).Same P :=
  (P.stable_amp _ hx).unique (stable_single hx)

theorem amp_plus (c d : X.Col) (hx : P.base = X) :
    (P.amp (c.plus d)).Same (P.amp c + P.amp d) := by
  refine (P.stable_amp _ hx).unique ?_
  exact ((P.stable_amp c hx).plus (P.stable_amp d hx)).congr
    (by rintro (i|j) <;> exact .refl _) (.refl _)

theorem shift_total [Shifted L] (s : D.G.Stack I) (hp : ∀ i, (p i).base = s.part i) (u) :
    ((total s p).shift u).Same (total s fun i => (p i).shift u) :=
  ((stable_total s hp).shift u).unique
    (stable_total s fun i => (base_shift ..).trans (hp i))

theorem shift_amp [Shifted L] (c : X.Col) (hx : P.base = X) (u) :
    ((P.amp c).shift u).Same ((P.shift u).amp c) :=
  shift_total _ (fun i => hx.trans (c.part i).symm) _

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
