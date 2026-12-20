module
public import OAI.NumberTheory.BSD.C06.Transfer.Spec
public import OAI.NumberTheory.BSD.C06.Marked.Shutter
public import OAI.NumberTheory.BSD.C06.Marked.Tests
public import OAI.NumberTheory.BSD.Cat.Exhaust
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# A model with packets

`Light`: the compatibility conditions we need between packets at a
diagonal spectator and a realization for marker transfer.

We check the grade-level conclusions after honest flagging of such
a realized diagram: stability of endpoints, and zero packet-test losses
at each grade.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked

open ShaFiniteness Stage Obj Transfer RankCircuits.EC OrderDual
open scoped ShaFiniteness.AddSeed HeckeWeil.AR.DualLen

variable [RFClosed] {S : ArithSys} {E : Geo}
  {N : Stage} [N.Tensor]
  {α β : Type} [Finite α] [Finite β]

def length (A : Herm α ℚ) (v : Col α) : ℝ := A.span (v.vec ℚ)

section

variable (P : Shape N) (M : P.S.Model (S.R E))

/-- Decorate (restriction of model at each arity) with packets. -/
structure Paint where
  Y {ι : Type} [Finite ι] (A : Herm ι ℚ) : PacketData (Col ι) ((P.rep M).atWidth A).rf

abbrev CommutesOn (R : Herm β ℚ) (b : Box) (w : ℝ) :=
  let L := (rear M (P.gen R.tile)).post (slotFun S E b w)
  L.NatTrans L

def turn (d : P.S.Obj) (A : Herm α ℚ) (R : Herm β ℚ) (b : Box) (w : ℝ) :=
  (slotFun S E b w).map (M.map (reassoc d (P.genSplit A.tile R.tile)).hom)

def Bright (k : N.Scalars Kalg) : Prop :=
  ∀ {ι : Type} [Finite ι] (A : Herm ι ℚ) c, eta P M k A c = (S.kRF E).map _ c

end

variable {P : Shape N} {M : P.S.Model (S.R E)}

abbrev Paint.system (X : Paint P M) (α : Type) [Finite α] : PacketSys S E α :=
  ⟨(P.rep M).atWidth, (P.rep M).wall α, X.Y⟩

def Paint.eye (X : Paint P M) (A : Herm α ℚ) (v : Col α) (b : Box) (w : ℝ) (q : Shutter) :=
  q.project (length A v) (X.Y A b w v)

structure Light {d : P.S.Obj} (X : Paint P (front M d)) (k : N.Scalars Kalg) (K : ℝ) : Prop where
  bright : Bright P (front M d) k
  valid (α : Type) [Finite α] : (X.system α).Valid .full (M.obj d).vol K
  rays {β : Type} [Finite β] (R : Herm β ℚ) (hr : R.PD)
      (v : Col β) (hv : v.Allowed) (b w q) :
    ∃ t : CommutesOn P M R b w,
      t.app d = X.eye R v b w q ∧
      ∀ {α : Type} [Finite α] (A : Herm α ℚ), A.PD →
        Sq (X.eye (A.block R) (v.pad .inr) b w q)
          (t.app (d ⊗ₚ P.gen A.tile)) (turn P M d A R b w) (turn P M d A R b w)


section

variable {C : Stage} {A B X Y : C.Obj} (p : A.Subquot X) (q : B.Subquot Y)

omit [RFClosed]

/-- The lifted relation is preserved by the two projectors.
Thus its original carries projected inputs in-domain to projected outputs (existence). -/
lemma forward_of_stable {f : A ⟶ₒ A} {g : B ⟶ₒ B} {a b} (hf : f.IsProj a) (hg : g.IsProj b)
    (R : Corr X Y) (hr : (f.prodMap g).Stable ((p.prod q).pull R.cut)) :
    p.part a ⊓ R.dom ≤ R.comap (q.part b) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨u,hu,hua⟩ := p.mem_part_iff.mp hx
  obtain ⟨y, hy⟩ := Corr.mem_dom.mp hx'
  obtain ⟨v, hv⟩ := q.cover.hit y
  have hl := Hom.map_le.mp hr (show (u,v) ∈ _ from (p.prod q).mem_pull.mpr
    ⟨(x,y), (p.prod_r q).mpr ⟨hu,hv⟩, hy⟩)
  change (f u, g v) ∈ _ at hl
  rw [hf.fix hua] at hl
  obtain ⟨⟨z,w⟩, he, hw⟩ := (p.prod q).mem_pull.mp hl
  have he := (p.prod_r q (x := (u,g v)) (y := (z,w))).mp he
  have eq : z = x := p.cover.unique he.1 hu
  subst z
  exact Corr.mem_comap.mpr ⟨w, q.mem_part_iff.mpr ⟨_,he.2,hg.mem _⟩, hw⟩

lemma liftRel_eq (L H : A.Cut) (L' H' : B.Cut)
    (U : ((L.interval H) ×ₒ (L'.interval H')).Cut) :
    liftRel L H L' H' U = ((Subquot.interval L H).prod (Subquot.interval L' H')).pull U := by
  ext ⟨a,b⟩
  rw [mem_liftRel, Subquot.mem_pull]
  refine ⟨fun ⟨ha,hb,h⟩ =>
    ⟨(_, _), (Subquot.prod_r ..).mpr
      ⟨(Subquot.r_interval ..).mpr ⟨⟨a,ha⟩,rfl,rfl⟩,
        (Subquot.r_interval ..).mpr ⟨⟨b,hb⟩,rfl,rfl⟩⟩, h⟩, ?_⟩
  simp only [Subquot.prod_r, Subquot.r_interval]
  rintro ⟨⟨_, _⟩, ⟨⟨⟨a,ha⟩, rfl, rfl⟩, ⟨⟨b,hb⟩, rfl, rfl⟩⟩, h⟩
  exact ⟨ha,hb,h⟩

lemma scalar_sq (k : C.Scalars Kalg) (c : Kalg) : p.Sq p (k.map _ c) (k.map _ c) := by
  intro a x h
  let z : p.span := ⟨(a,x), h⟩
  have hh := p.incl_proj (k.map _ c z)
  rw [← Hom.comp_apply, ← Hom.comp_apply, k.comm, k.comm] at hh
  exact hh

end

variable {d : P.S.Obj} {n : ℕ} (s : Frame M d n) (i : Fin n)

def part (a : P.S.Obj) :
    ((front M d).obj a).Subquot ((s.grade i).obj a) :=
  .interval (s.lo i a) (s.hi i a)

lemma square {a r : P.S.Obj} (f : a ⟶ₚ r) :
    (part s i a).Sq (part s i r) ((front M d).map f) ((s.grade i).map f) :=
  Subquot.sq_intervalMap _ _ _ _ _ (s.respects _ f) (s.respects _ f)

lemma Bright.grade {k : N.Scalars Kalg} (h : Bright P (front M d) k) :
    Bright P (s.grade i) k := by
  intro _ _ A c
  have sq :
      (part s i (P.gen A.tile)).Sq (part s i (P.gen A.tile))
        (eta P (front M d) k A c) (eta P (s.grade i) k A c) :=
    square s i _
  rw [h] at sq
  exact sq.unique (scalar_sq _ _ _)

lemma exhaust (a : P.S.Obj) : Subquot.Exhaust (fun j => part s j a) := by
  refine Subquot.exhaust_interval (u := fun j => s.line j a) ?_ (s.zero a) (s.last a)
  exact Fin.monotone_iff_le_succ.mpr (fun i => s.mono i a)

abbrev page (A : Herm α ℚ) := part s i (P.gen A.tile)

lemma square_wall (p) (A B : Herm α ℚ) :
    (page s i A).Sq (page s i B)
      (((P.rep (front M d)).wall α p).run A B)
      (((P.rep (s.grade i)).wall α p).run A B) := by
  by_cases h : A + WallPos.weight p = B
  · rw [TileRep.wall_run _ _ h, TileRep.wall_run _ _ h]
    exact square s i _
  · rw [GOp.off _ (by rwa [WallAct.deg]), GOp.off _ (by rwa [WallAct.deg])]
    exact Subquot.sq_zero ..

lemma pull_bot (a : P.S.Obj) : (part s i a).pull ⊥ = s.line i.castSucc a := by
  refine (Subquot.pull_interval (s.lo i a) (s.hi i a) ⊥).trans ?_
  rw [Cut.pre_bot]
  exact inf_eq_right.mpr (s.mono i a)

lemma pull_top (a : P.S.Obj) : (part s i a).pull ⊤ = s.line i.succ a := by
  refine (Subquot.pull_interval (s.lo i a) (s.hi i a) ⊤).trans ?_
  exact Cut.pre_top ..

def subpage (A : Herm α ℚ) (b : Box) (w : ℝ) :=
  ((slotFun S E b w).root _).subquot ((slotFun S E b w).root _) (page s i A)

def Paint.grade (X : Paint P (front M d)) : Paint P (s.grade i) where
  Y A b w v g r := toDual ((subpage s i A b w).part (ofDual (X.Y A b w v g r)))

lemma lift_part {a b : P.S.Obj}
    (U : ((s.grade i).obj a ×ₒ (s.grade i).obj b).Cut) :
    s.lift i U = ((part s i a).prod (part s i b)).pull U :=
  liftRel_eq (s.lo i a) (s.hi i a) (s.lo i b) (s.hi i b) U

lemma slot_lift (A B : Herm α ℚ) (b : Box) (w : ℝ) (U) :
    (((slotFun S E b w).root _).prod ((slotFun S E b w).root _)).cut
      (s.lift i (x := P.gen A.tile) (y := P.gen B.tile) U) =
    ((subpage s i A b w).prod (subpage s i B b w)).pull
      ((slotFun S E b w).corr (.ofCut U)).cut := by
  rw [lift_part]
  let f := slotFun S E b w
  have h (C : Herm α ℚ) :
      (f.root _).relSubquot (f.root _) (page s i C) (subpage s i C b w) :=
    AddFun.Link.rel_subquot ..
  have g := (f.root_rel_corr (.ofCut U)).cut
  rw [Corr.cut_ofCut] at g
  exact ((h A).prod (h B)).pull g

namespace Light

variable {X : Paint P (front M d)} {k : N.Scalars Kalg} {K : ℝ}
  (h : Light X k K)

include h

theorem stable (hs : s.Honest)
    (R : Herm β ℚ) (hr : PktMode.full.PD R) (v : Col β) (hv : PktMode.full.Column v)
    (b : Box) (w : ℝ) (j : Fin (n+1)) :
    ((h.valid β).law hr hv b w).panel.Stable
      (toDual ((slotFun S E b w).cut (s.line j (P.gen R.tile)))) := by
  refine Shutter.stable _ _ (fun q => ?_)
  obtain ⟨t, ht, _⟩ :=
    h.rays R (PktMode.pd_full.mp hr) v (PktMode.column_full.mp hv) b w q
  have hp := hs (slotFun S E b w) (P.gen R.tile) t j
  rw [ht] at hp
  exact hp

lemma proj (A : Herm β ℚ) (v : Col β) (hv : v.Allowed) (b w g r) :
    (X.eye A v b w (.one g r)).IsProj (ofDual (X.Y A b w v g r)) :=
  (Shutter.OK.packet (h.valid β).toBase A b w v (PktMode.column_full.mpr hv)
    (a := length A v) (fun _ => rfl)).proj_one g r

theorem packet_cost {m : MarkAlg}
    (z : Graphs P (s.grade i) m (Diagonal.InLeft α))
    (hz : s.HonestGraphs i z)
    (p : Probe m (split α)) :
    cost (M := m) (z := split α) ((X.grade s i).system (α ⊕ α)) z (.inr p) = 0 := by
  obtain ⟨_, _, a, ha, hvL, hvR, _, hv', ⟨L,L',R,v,rfl,rfl,rfl⟩, b,w,g,r⟩ := p
  obtain ⟨hl, hr⟩ := Herm.pd_block_iff.mp hvL
  have hl' := (Herm.pd_block_iff.mp hvR).1
  have hv := (Col.allowed_pad_iff _).mp hv'
  let eye (A) := X.eye A (v.pad (.inr (α := α))) b w (.one g r.val)
  obtain ⟨t, _, ht⟩ := h.rays R hr v hv b w (.one g r.val)
  have ht' := hz L L' R a ha (slotFun S E b w) t
    (eye (L.block R)) (eye (L'.block R)) (ht L hl).w.symm (ht L' hl').w.symm
  have fw := forward_of_stable (subpage s i (L.block R) b w) (subpage s i (L'.block R) b w)
      (h.proj (L.block R) _ hv' b w g r.val) (h.proj (L'.block R) _ hv' b w g r.val)
      ((slotFun S E b w).corr (.ofCut (z a ha))) (by rw [← slot_lift]; exact ht')
  have eq := HeckeWeil.AR.gap_of_le fw
  simp only [cost, Probe.loss, Probe.cut, primal, Probe.rel, Paint.system, Paint.grade,
    ofDual_toDual]
  exact eq

lemma law_cost {m : MarkAlg}
    (z : Graphs P (s.grade i) m (Diagonal.InLeft α))
    (t : RawActs.Test m (Diagonal.InLeft α)) :
    cost (M := m) (z := split α) ((X.grade s i).system (α ⊕ α)) z (.inl t) =
      defect P (s.grade i) k z t := by
  have e : eta P (s.grade i) (β := α ⊕ α) k =
      fun _ c => (S.kRF E).map _ c :=
    funext fun A => funext (Bright.grade s i h.bright A)
  rw [defect, e]
  rfl

end Light
end OAI.NumberTheory.BSD.C06.Marked
