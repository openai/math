module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Image
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Hom
import OAI.NumberTheory.BSD.RADCOM.Selector.Finite

/-!
# Patching pencil actions

Given pencil actions indexed by a partition of the value objects, respecting
the partition, we can patch to a new action. Exactness etc. is preserved.
For behavior of quotient cuts in patching, see `Patched.presents`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {ι : Type*}

set_option maxHeartbeats 60000

/-- Unbundled selector family at one width (we will use finite ι). -/
def PointPart (X : C.Ob) (p : ι → C.Arr) : Prop :=
  ∃ s : Selector X.End ι, ∀ i, p i = (s {i}).arr

namespace PointPart

variable {X Y : C.Ob} {p : ι → C.Arr} (hp : PointPart X p)

include hp

lemma on (i) : p i :ₒ X ⟶ X := by
  obtain ⟨s, hs⟩ := hp
  rw [hs i]
  exact (s {i}).on

lemma idem (i) : p i ⊚ p i = p i := by
  obtain ⟨s, hs⟩ := hp
  rw [hs]
  exact congrArg Ob.Hom.arr (s.orthogonal.idem i)

lemma orth {i j} (h : i ≠ j) : p i ⊚ p j = X.zero X := by
  obtain ⟨s, hs⟩ := hp
  rw [hs, hs]
  exact congrArg Ob.Hom.arr (s.orthogonal.ortho h)

lemma push {D : Sheet} (L : C.Map D) (h : L.Dom X) :
    PointPart (L.ob X) (fun i => L.arr (p i)) := by
  obtain ⟨s, hs⟩ := hp
  refine ⟨s.post (L.mapEnd h), ?_⟩
  intro i
  exact congrArg L.arr (hs i)

lemma pushT {D : Sheet} (L : C.Map D) [L.Total] :
    PointPart (L.ob X) (fun i => L.arr (p i)) :=
  hp.push L (by wt)

variable [Finite ι]

lemma sum : X.sumAll X p = X.id := by
  let := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := hp
  have h := congrArg Ob.Hom.arr s.coi.complete
  rw [Ob.Hom.arr_sumAll] at h
  exact (Ob.sumAll_congr _ _ hs).trans h

lemma ext {f g : C.Arr} (hf : f :ₒ Y ⟶ X) (hg : g :ₒ Y ⟶ X)
    (h : ∀ i, p i ⊚ f = p i ⊚ g) : f = g := by
  rw [← Arr.id_comp hf.tgt, ← Arr.id_comp hg.tgt, ← hp.sum,
    Ob.sumAll_comp _ hf, Ob.sumAll_comp _ hg]
  exact Ob.sumAll_congr _ _ h

lemma lift_quot {U : C.Cut} (hu : U ≤ X.full) (hs : ∀ i, (p i).map U ≤ U)
    (d : C.Stack ι) (q : ι → C.Arr) (hq : ∀ i, q i :ₒ X ⟶ d.part i)
    (he : ∀ i, (q i).Epi) (hk : ∀ i, (q i).ker = (p i).comap U) :
    (d.lift X (fun i => q i ⊚ p i)).Epi ∧ (d.lift X (fun i => q i ⊚ p i)).ker = U := by
  let := Fintype.ofFinite ι
  let f := d.lift X (fun i => q i ⊚ p i)
  have hf : f :ₒ X ⟶ d.total := d.lift_on ..
  have pr (i) (x : C.El) : d.pr i (f x) = q i (p i x) := by
    rw [← Arr.comp_apply]
    unfold f
    rw [d.pr_lift (fun j => (hq j).comp (hp.on j)), Arr.comp_apply]
  have zero (i) {x} (hx : x ∈ X.full) : q i x = 0 ↔ p i x ∈ U := by
    have hh : x ∈ (q i).ker ↔ x ∈ (p i).comap U := by rw [hk]
    simpa only [Arr.mem_ker, Arr.mem_comap, (hp.on i).src, (hq i).src, hx, true_and] using hh
  change f.Epi ∧ f.ker = U
  constructor
  · rw [Arr.epi_iff, hf.src, hf.tgt]
    intro y hy
    have hex (i) : ∃ z ∈ X.full, q i z = d.pr i y := by
      rw [← (hq i).src]
      have := d.pr_on i
      have := hq i
      exact (he i).surj (by wt)
    choose z hz hz' using hex
    refine ⟨∑ i, p i (z i), Cut.sum_mem _ (fun i _ => by have := hp.on i; wt),
      d.el_ext (by wt) hy fun i => ?_⟩
    have := hp.on i
    rw [pr, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← hz', ← Arr.comp_apply (p i) (p i), hp.idem, ← sub_eq_zero, ← map_sub,
        zero i (Cut.sub_mem _ (by wt) (hz i)), map_sub, ← Arr.comp_apply, hp.idem, sub_self]
      exact Cut.zero_mem _
    · intro j _ h
      rw [← Arr.comp_apply, hp.orth h.symm]; simp
  · apply le_antisymm
    · intro x hx
      rw [Arr.mem_ker, hf.src] at hx
      rw [← Ob.id_apply hx.1, ← hp.sum, Ob.sumAll_apply', Ob.id_apply hx.1]
      apply Cut.sum_mem
      intro i _
      have := hp.on i
      rwₒ [Ob.id_apply]
      have hh : q i (p i x) = 0 := by rw [← pr, hx.2, map_zero]
      rwa [zero i (by wt), ← Arr.comp_apply, hp.idem] at hh
    · intro x hx
      rw [Arr.mem_ker, hf.src]
      refine ⟨hu hx, d.el_ext (by wt) (Cut.zero_mem _) (fun i => ?_)⟩
      have := hp.on i
      rw [pr, map_zero, zero i (by wt), ← Arr.comp_apply, hp.idem]
      exact hs i ⟨x, hx, rfl⟩

end PointPart

/-- Patching condition: each partition-projector maps from G to
the corresponding action on the piece. Typically Fᵢ has the same
domain/support as G. -/
structure Patched (G : Pen T C) (F : ι → Pen T C) (p : ι → HMat ℕ → C.Arr) : Prop where
  part {u} : u ∈ G.dom → PointPart (G.obj u) (fun i => p i u)
  hom (i) : G.HomOn (F i) (p i) G.dom

variable {G : Pen T C} {F : ι → Pen T C} {p : ι → HMat ℕ → C.Arr}

lemma Patched.obj (h : G.Patched F p) (i) {u} (hu : u ∈ G.dom) :
    (F i).obj u = G.obj u :=
  ((h.hom i).on hu).tgt.symm.trans ((h.part hu).on i).tgt

lemma Patched.pushT {D : Sheet} (L : C.Map D) [L.Total] (h : G.Patched F p) :
    (G.push L).Patched (fun i => (F i).push L) (fun i u => L.arr (p i u)) where
  part hu := (h.part hu).pushT L
  hom i := (h.hom i).pushT L

variable [Finite ι]

/-- Patch actions, summing after postcomposition with the respective projectors. -/
def patch (S : Finset ℕ) (D : Set (HMat ℕ)) (X : HMat ℕ → C.Ob)
    (F : ι → Pen T C) (p : ι → HMat ℕ → C.Arr) : Pen T C where
  supp := S
  dom := D
  obj := X
  map u v s := (X u).sumAll (X v) (fun i => p i v ⊚ (F i).map u v s)
  map_on _ _ _ := ⟨by simp, by simp⟩

lemma patched_patch {S D} {X : HMat ℕ → C.Ob}
    (hp : ∀ u ∈ D, PointPart (X u) (fun i => p i u))
    (hh : ∀ i, (F i).HomOn (F i) (p i) D) :
    (patch S D X F p).Patched F p := by
  refine ⟨fun hu => hp _ hu, fun i => ⟨fun hu => ⟨((hp _ hu).on i).src, ((hh i).on hu).tgt⟩,
    ?_⟩⟩
  intro u v s hu hv hs
  have hm (j) : (F j).map u v s :ₒ X u ⟶ X v := by
    have := (hh j).on hu
    have := (hh j).on hv
    have : p j u :ₒ X u ⟶ X u := (hp u hu).on j
    have : p j v :ₒ X v ⟶ X v := (hp v hv).on j
    wt
  change _ = _ ⊚ (X u).sumAll (X v) _
  have hi : p i v :ₒ X v ⟶ X v := (hp _ hv).on i
  rw [Ob.comp_sumAll _ hi, Ob.sumAll_eq_single i]
  · rw [← Arr.comp_assoc, (hp v hv).idem i]
    exact (hh i).natural hu hv hs
  · exact hi.comp (hi.comp (hm i))
  · intro j hn
    have := hm j
    rwₒ [← Arr.comp_assoc, (hp v hv).orth hn.symm, Arr.zero_comp, this.src]

/-- Naturality for the patch. Need typings separately to cover empty ι. -/
lemma Patched.natural {G' : Pen T C} {F' : ι → Pen T C} {p' : ι → HMat ℕ → C.Arr}
    {f : HMat ℕ → C.Arr} (h : G.Patched F p) (h' : G'.Patched F' p')
    (hf : ∀ u ∈ G.dom ∩ G'.dom, f u :ₒ G.obj u ⟶ G'.obj u)
    (hp : ∀ i u, u ∈ G.dom ∩ G'.dom → p' i u ⊚ f u = f u ⊚ p i u)
    (hh : ∀ i, (F i).HomOn (F' i) f (G.dom ∩ G'.dom)) :
    G.Hom G' f where
  on hu := hf _ hu
  natural {u v s} hu hv hs := by
    apply (h'.part hv.2).ext ((G'.map_on ..).comp (hf _ hu)) ((hf _ hv).comp (G.map_on ..))
    intro i
    rw [← Arr.comp_assoc, ← (h'.hom i).natural hu.2 hv.2 hs, Arr.comp_assoc, hp i _ hu,
      ← Arr.comp_assoc, (hh i).natural hu hv hs, Arr.comp_assoc, (h.hom i).natural hu.1 hv.1 hs,
      ← Arr.comp_assoc, ← hp i _ hv]
    exact Arr.comp_assoc ..

/-- Quotient of the patch is the direct sum of quotients of individual
actions by piece cuts. Only stability under idempotents for the full
cut is needed; action-stability follows. -/
lemma Patched.presents {K : HMat ℕ → C.Cut} {Q : ι → Pen T C} {R : Pen T C}
    {d : HMat ℕ → C.Stack ι} (h : G.Patched F p) (hd : ∀ i, G.dom ⊆ (F i).dom)
    (hk : ∀ u ∈ G.dom, K u ≤ (G.obj u).full)
    (hs : ∀ i u, u ∈ G.dom → (p i u).map (K u) ≤ K u)
    (hp : ∀ i, ∃ a, (F i).Presents (fun u => (p i u).comap (K u)) (Q i) a)
    (hr : R.Stacked Q d) :
    ∃ b, G.Presents K R b := by
  choose a ha using hp
  let b (u) := (d u).lift (G.obj u) (fun i => a i u ⊚ p i u)
  have hb (u) (hu : u ∈ G.dom) : (b u).Epi ∧ (b u).ker = K u :=
    (h.part hu).lift_quot (hk u hu) (fun i => hs i u hu)
      (d u) (fun i => a i u)
      (fun i => by rw [hr.part, ← h.obj i hu]; exact (ha i).on (hd i hu))
      (fun i => (ha i).epi (hd i hu)) (fun i => (ha i).ker (hd i hu))
  exact ⟨b, hr.homOn_lift (a := fun i u => a i u ⊚ p i u)
    (fun i => ((ha i).toHomOn.mono (hd i)).comp (h.hom i)),
    fun hu => (hb _ hu).1, fun hu => (hb _ hu).2⟩

/-- Patching fine actions. -/
lemma Patched.fine [C.Linear KB] [C.Ab] [T.Laws] [Laws] (h : G.Patched F p)
    (hg : Domain G.supp G.dom) (hne : G.dom.Nonempty) (hf : ∀ i, (F i).Fine)
    (hs : ∀ i, (F i).supp = G.supp) (hd : ∀ i, (F i).dom = G.dom)
    (hh : ∀ i, (F i).HomOn (F i) (p i) G.dom) :
    G.Fine := by
  -- Pieces as quotients by preimages of the zero cut.
  let K (i) (u) := (p i u).comap ⊥
  let Q (i) := (F i).quot (K i)
  have hk (i) : (F i).FlatCut (K i) :=
    (hf i).lex.toSeparated.flatCut_bot.comap_idem (hf i).ex.rawEx
      ((hh i).mono (hd i).le)
      (fun _ hu => (h.part ((hd i).le hu)).idem i) (fun _ _ => (Arr.map_bot _).le)
  have stk := stacked_stackPen G.supp G.dom Q
  obtain ⟨b, hb⟩ := h.presents (K := ⊥) (fun i => (hd i).ge) (fun _ _ => bot_le)
    (fun _ _ _ => (Arr.map_bot _).le) (fun i => ⟨_, (hk i).toStable.presents⟩) stk
  have hi : G.IsoOn _ b G.dom := ⟨hb.toHomOn, fun hu => ⟨hb.ker hu, hb.epi hu⟩⟩
  exact {
    nonempty := hne
    toEx := hi.ex_congr (stk.ex (fun i => (hk i).quot (hf i).ex) hg
      (fun i => (hs i).symm) (fun i => (hd i).ge)) rfl rfl
    toLinear := hi.linear (stk.linear (fun i => (hf i).linear.quot (hk i).toStable)
      (fun i => (hd i).ge)) subset_rfl
  }

end OAI.NumberTheory.BSD.RADCOM.Pen
