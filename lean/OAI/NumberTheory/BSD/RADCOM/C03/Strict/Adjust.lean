module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Adjusting a morphism: normalized link choices

A link is called aligned if its identifying isomorphism goes to
the required comparison `i` generically. We show existence and
uniqueness of aligned links also respecting roofs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Adjustment (W V : Coh) [W.Strict] [V.Strict] where
  c : W.C.Map V.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  g : W.G.Map V.G
  [gt : g.Total]
  [gp : g.PP]
  [gs : g.Sym]
  [gs' : g.Strict]
  i : W.C.Ob → V.G.Arr
  can : CanAdjust c g i

namespace Adjustment

attribute [instance] ct cp cs gt gp gs gs'

variable {W V : Coh} [W.Strict] [V.Strict]
variable (P : Adjustment W V)

@[wt] theorem src_i (A) : (P.i A).src = V.η.ob (P.c.ob A) := (P.can.on A).src
@[wt] theorem tgt_i (A) : (P.i A).tgt = P.g.ob (W.η.ob A) := (P.can.on A).tgt

theorem rank (A) : V.r (P.c.ob A) = W.r A := by
  have h := (P.can.iso A).rk_eq
  rwa [src_i,tgt_i,P.can.rk] at h


theorem bundle (A) : W.Bundle A ↔ V.Bundle (P.c.ob A) := by
  refine ⟨P.can.bundle,fun b => (W.bundle_iff A).mpr ?_⟩
  intro U u e
  have m := P.c.mono_arrT (A.mono_incl U)
  have t := (W.tor_sub u).mpr e
  have tv : V.Tor (P.c.ob (A.sub U)) := by rw [Tor,rank]; exact t
  have bv : V.Bundle (P.c.ob (A.sub U)) := b.of_mono (by wt) m
  have h : W.d (A.sub U) ≤ 0 := by rw [← P.can.d,bv.eq_zero tv,d_zero]
  by_contra ne
  exact (W.charge_pos u e ne).not_ge ((W.d_sub u).symm.trans_le h)

theorem link_bundle (l : P.c.Link) : W.Bundle l.src ↔ V.Bundle l.tgt :=
  (P.bundle _).trans (V.bundle_iso l.iso_on l.isIso)

def Aligned (l : P.c.Link) : Prop := V.η.arr l.iso = P.i l.src

theorem exists_aligned (A) : ∃ l, P.Aligned l ∧ l.src = A := by
  obtain ⟨f,s,j,e,_⟩ := Strict.rename
    (Strict.roof_epi (P.c.ob A)) (Strict.roof_src _) (P.can.iso A)
    (by rw [Strict.roof_tgt,src_i])
  rw [Strict.roof_tgt] at s
  exact ⟨⟨A,f.tgt,by wt,f,⟨s,rfl⟩,j⟩,e,rfl⟩


variable {P} {l m : P.c.Link}

theorem Aligned.eqn (h : P.Aligned l) : V.η.arr l.iso = P.i l.src := h

theorem Aligned.tgt (h : P.Aligned l) :
    V.η.ob l.tgt = P.g.ob (W.η.ob l.src) := by
  simpa only [Map.tgt_arr,Map.Link.tgt_iso,tgt_i] using congrArg Arr.tgt h.eqn

theorem Aligned.arr (h : P.Aligned l) (k : P.Aligned m)
    {f : W.C.Arr} (t : f :ₒ l.src ⟶ m.src) :
    V.η.arr (l.arr m f) = P.g.arr (W.η.arr f) := by
  have v := h.tgt
  apply (P.can.iso l.src).epi.cancel (by wt) (by wt)
  rwₒ [← h.eqn,← Map.arr_comp,Map.Link.arr_iso,Map.arr_comp,k.eqn,
    h.eqn,← t.src,← t.tgt,P.can.natural]

theorem Aligned.cut (h : P.Aligned l) {U} (hu : U ≤ l.src.full) :
    V.η.cut (l.cut U) = P.g.cut (W.η.cut U) := by
  obtain ⟨k,e,t⟩ := P.exists_aligned (l.src.sub U)
  rwₒ [← im_incl hu,Map.Link.cut_im k,Map.cut_imT,e.arr h,Map.cut_imT,Map.cut_imT]

theorem Aligned.cmp (h : P.Aligned l) (k : P.Aligned m) (s : l.src = m.src) :
    V.η.arr (l.cmp m) = (V.η.ob l.tgt).id := by
  rwₒ [← Map.Link.arr_id_cmp l m rfl, h.arr k,Map.arr_id,Map.arr_id,h.tgt]


attribute [local wt] Strict.roof_tgt Strict.roof_epi

theorem Aligned.unique_aux (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src)
    (q : ¬W.Bundle l.src → l.cmp m ⊚ Strict.roof l.tgt = Strict.roof m.tgt) :
    l = m := by
  apply Map.Link.eq_of_cmp s
  rw [← Map.Link.src_cmp l m]
  apply Strict.compare (by wt)
  · rw [h.cmp k s,Map.Link.src_cmp]
  · rw [Map.Link.src_cmp,Map.Link.tgt_cmp,← P.link_bundle]
    exact q

theorem Aligned.unique (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src) (b : W.Bundle l.src) : l = m :=
  h.unique_aux k s (fun nb => (nb b).elim)

variable (P)

/-- Normalized link over A. -/
structure Normal (A : W.C.Ob) (l : P.c.Link) : Prop where
  src : l.src = A
  aligned : P.Aligned l
  matches_roof : ∃ m : P.c.Link,
    m.src = (Strict.roof A).src ∧ P.Aligned m ∧
    m.arr l (Strict.roof A) = Strict.roof l.tgt

variable {P} {A : W.C.Ob}


theorem Normal.roof (h : P.Normal A l)
    (s : m.src = (Strict.roof A).src) (k : P.Aligned m) :
    m.arr l (Strict.roof A) = Strict.roof l.tgt := by
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  have := k.unique u (by wt) (by rw [s]; exact Strict.roof_src A)
  rwa [this]

theorem Normal.unique (h : P.Normal A l) (k : P.Normal A m) : l = m := by
  have s := h.src
  apply h.aligned.unique_aux k.aligned (s.trans k.src.symm)
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  intros
  rwₒ [← v,Map.Link.cmp_arr, k.roof t u]

theorem normal (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.Normal A l := by
  refine ⟨s,h,?_⟩
  subst A
  by_cases b : W.Bundle l.src
  · rw [Strict.roof_id b]
    exact ⟨l,by wt,h,by rw [Map.Link.arr_id,Strict.roof_id ((P.link_bundle l).mp b)]⟩
  exact k b


variable (P)

theorem exists_normal (A) : ∃ l, P.Normal A l := by
  obtain ⟨m,h,s⟩ := P.exists_aligned (Strict.roof A).src
  have b : V.Bundle m.tgt := by
    rw [← P.link_bundle,s]
    exact Strict.roof_src A
  obtain ⟨f,t,j,e,r⟩ := Strict.rename
    (p := P.c.arr (Strict.roof A) ⊚ m.iso.inv) (by wt)
    (by rw [src_comp,src_inv,Map.Link.tgt_iso]; exact b)
    (P.can.iso A) (by wt)
  rw [tgt_comp,Map.tgt_arr,Strict.roof_tgt] at t r
  let l : P.c.Link := ⟨A,f.tgt,by wt,f,by wt,j⟩
  refine ⟨l, normal rfl e (fun nb => ⟨m,s,h,?_⟩)⟩
  exact r ((P.bundle _).not.mp nb)

def link (A) := (P.exists_normal A).choose

theorem normal_link (A) : P.Normal A (P.link A) := (P.exists_normal A).choose_spec

@[wt] theorem src_link (A) : (P.link A).src = A := (P.normal_link A).src

theorem aligned_link (A) : P.Aligned (P.link A) := (P.normal_link A).aligned

theorem roof_link (A) :
    (P.link (Strict.roof A).src).arr (P.link A) (Strict.roof A) =
      Strict.roof (P.link A).tgt :=
  (P.normal_link A).roof (P.src_link _) (P.aligned_link _)


theorem eq_link (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ¬V.Bundle l.tgt → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.link A = l :=
  (P.normal_link A).unique <| normal s h (fun nb =>
    k nb ((P.link_bundle l).not.mp (by rwa [s])))

theorem eq_link_bundle (s : l.src = A) (h : P.Aligned l) (b : W.Bundle A) :
    P.link A = l := P.eq_link s h (fun nb => (nb b).elim)

end Adjustment
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
