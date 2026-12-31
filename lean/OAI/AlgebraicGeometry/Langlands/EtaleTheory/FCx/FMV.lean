module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DSplit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensor
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensorGood

/-! # Mayer-Vietoris for filtered complexes and stability under tensor -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

variable {K : Type} [Field K] {X A B D : FCx K}

@[expose] public def MV (a : X.Hom A) (b : X.Hom B) (c : A.Hom D) (d : B.Hom D) : Prop :=
  ∀ p, Cx.Split (a.fil p) (b.fil p) (c.fil p) (d.fil p)

variable {a : X.Hom A} {b : X.Hom B} {c : A.Hom D} {d : B.Hom D}

public lemma MV.good (h : MV a b c d) {X' A' B' D' : FCx K}
    {a' : X'.Hom A'} {b' : X'.Hom B'} {c' : A'.Hom D'} {d' : B'.Hom D'}
    (h' : MV a' b' c' d')
    {u : X.Hom X'} {v : A.Hom A'} {w : B.Hom B'} {t : D.Hom D'}
    (ka : a'.comp u = v.comp a) (kb : b'.comp u = w.comp b)
    (kc : c'.comp v = t.comp c)
    (hv : v.Good) (hw : w.Good) (ht : t.Good) : u.Good := by
  intro p
  refine (h p).qi (h' p) ?_ ?_ ?_ (hv p) (hw p) (ht p)
  · exact fun i x => Subtype.ext (congrArg (fun r => Hom.f r i x.val) ka)
  · exact fun i x => Subtype.ext (congrArg (fun r => Hom.f r i x.val) kb)
  · exact fun i x => Subtype.ext (congrArg (fun r => Hom.f r i x.val) kc)

structure RowMap (X A : FCx K) where
  f (i) : X.X i →ₗ[K] A.X i
  flag (i) : (X.flag i).Maps (A.flag i) (f i)

lemma MV.sep (h : MV a b c d) (i) {x y}
    (l : a.f i x = a.f i y) (r : b.f i x = b.f i y) : x = y :=
  congrArg Subtype.val ((h 0 i).sep (x := ⟨x,(X.flag i).all x⟩)
    (y := ⟨y,(X.flag i).all y⟩) (Subtype.ext l) (Subtype.ext r))

lemma MV.square (h : MV a b c d) (i x) : c.f i (a.f i x) = d.f i (b.f i x) :=
  congrArg Subtype.val ((h 0 i).square ⟨x,(X.flag i).all x⟩)

lemma MV.lift (h : MV a b c d) {Z : FCx K} (l : RowMap Z A) (r : RowMap Z B)
    (e : ∀ i z, c.f i (l.f i z) = d.f i (r.f i z)) :
    ∃ w : RowMap Z X, (∀ i z, a.f i (w.f i z) = l.f i z) ∧
      ∀ i z, b.f i (w.f i z) = r.f i z := by
  have get (i z p) (hz : z ∈ (Z.flag i).F p) :
      ∃ x, a.f i x = l.f i z ∧ b.f i x = r.f i z ∧ x ∈ (X.flag i).F p := by
    obtain ⟨x,L,R⟩ := (h p i).glue ⟨_,l.flag i hz⟩ ⟨_,r.flag i hz⟩ (Subtype.ext (e i z))
    exact ⟨x.val,congrArg Subtype.val L,congrArg Subtype.val R,x.2⟩
  choose w L R _ using fun i z => get i z 0 ((Z.flag i).all z)
  refine ⟨{
    f i := {
      toFun := w i
      map_add' x y := h.sep i (by simp [L]) (by simp [R])
      map_smul' x y := h.sep i (by simp [L]) (by simp [R]) }
    flag := ?_
  }, L, R⟩
  intro i p z hz
  obtain ⟨x,L',R',hx⟩ := get i z p hz
  change w i z ∈ _
  exact (h.sep i (L'.trans (L i z).symm) (R'.trans (R i z).symm)) ▸ hx

structure Solver (a : X.Hom A) (b : X.Hom B) (c : A.Hom D) (d : B.Hom D) where
  s : RowMap D A
  l : RowMap A X
  r : RowMap B X
  sq (i x) : c.f i (a.f i x) = d.f i (b.f i x)
  cs (i x) : c.f i (s.f i x) = x
  al (i x) : a.f i (l.f i x) = x - s.f i (c.f i x)
  ar (i x) : a.f i (r.f i x) = s.f i (d.f i x)
  bl (i x) : b.f i (l.f i x) = 0
  br (i x) : b.f i (r.f i x) = x
  lr (i x) : l.f i (a.f i x) + r.f i (b.f i x) = x

lemma MV.solver (h : MV a b c d) : Nonempty (Solver a b c d) := by
  choose s k e using fun i => FinFil.splitting _ _ _ (c.flag i) (by
    intro p y hy
    obtain ⟨x,hx⟩ := (h p i).surj ⟨y,hy⟩
    exact ⟨x.val,x.2,congrArg Subtype.val hx⟩)
  obtain ⟨l,al,bl⟩ := h.lift (Z := A)
    ⟨fun i => LinearMap.id - s i ∘ₗ c.f i, fun i _ _ hx =>
      Submodule.sub_mem _ hx (k i (c.flag i hx))⟩
    ⟨fun _ => 0,fun _ _ _ _ => Submodule.zero_mem _⟩
    (by intro i x; change c.f i (x - s i (c.f i x)) = d.f i 0; rw [map_sub,e,sub_self,map_zero])
  obtain ⟨r,ar,br⟩ := h.lift (Z := B)
    ⟨fun i => s i ∘ₗ d.f i, fun i _ _ hx => k i (d.flag i hx)⟩
    ⟨fun _ => LinearMap.id, fun _ _ _ hx => hx⟩
    (fun i x => e i _)
  refine ⟨⟨⟨s,k⟩,l,r,h.square,e,al,ar,bl,br,fun i x => h.sep i ?_ ?_⟩⟩
  · rw [map_add, al, ar]
    change _ - s i (c.f i (a.f i x)) + s i (d.f i _) = _
    rw [h.square, sub_add_cancel]
    rfl
  · rw [map_add, bl, br]; exact zero_add _

lemma Solver.mv (u : Solver a b c d) : MV a b c d := by
  intro p i
  constructor
  · exact fun _ => Subtype.ext (u.sq i _)
  · intro x y ha hb
    have ha' : a.f i x.val = a.f i y.val := congrArg Subtype.val ha
    have hb' : b.f i x.val = b.f i y.val := congrArg Subtype.val hb
    apply Subtype.ext
    rw [← u.lr i x.val, ha', hb', u.lr]
  · intro x y e
    have h : c.f i x.val = d.f i y.val := congrArg Subtype.val e
    refine ⟨⟨_,Submodule.add_mem _ (u.l.flag i x.2) (u.r.flag i y.2)⟩,
      Subtype.ext ?_,Subtype.ext ?_⟩
    · change a.f i (_ + _) = _
      rw [map_add, u.al, u.ar, h, sub_add_cancel]
    · change b.f i (_ + _) = _
      rw [map_add, u.bl, u.br, zero_add]
  · exact fun y => ⟨⟨_,u.s.flag i y.2⟩,Subtype.ext (u.cs ..)⟩

variable (Z : FCx K)

def RowMap.T (f : RowMap A B) : RowMap (A.tensor Z) (B.tensor Z) where
  f _ := kunPure.desc (fun {i _} e => B.pureT Z e ∘ₗ f.f i)
  flag _ := from_pure (by
    intro i _ _ _ _ _ _ hx hy
    rw [GMod.Kunneth.desc_apply]
    exact pure_mem _ (f.flag i hx) hy)

lemma run (f : RowMap A B) {n i j} (e : i+j=n) (x : A.X i) (y : Z.X j) :
    (f.T Z).f n (A.pureT Z e x y) = B.pureT Z e (f.f i x) y :=
  kunPure.desc_apply ..

lemma one i x : Z.id.f i x = x := rfl

public lemma MV.tensor (h : MV a b c d) :
    MV (a.tensor Z.id) (b.tensor Z.id) (c.tensor Z.id) (d.tensor Z.id) := by
  obtain ⟨u⟩ := h.solver
  refine Solver.mv ⟨u.s.T Z, u.l.T Z, u.r.T Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ x
    induction x using inductionT <;> simp [tensor_pure, u.sq, *]
  · intro _ x
    induction x using inductionT <;> simp [run, tensor_pure, one, u.cs, *]
  · intro _ x
    induction x using inductionT with
    | zero => simp
    | tmul => simp [run, tensor_pure, one, u.al]
    | add _ _ h k => simp only [map_add, h, k, sub_add_sub_comm]
  · intro _ x
    induction x using inductionT <;> simp [run, tensor_pure, u.ar, *]
  · intro _ x
    induction x using inductionT <;> simp [run, tensor_pure, u.bl, *]
  · intro _ x
    induction x using inductionT <;> simp [run, tensor_pure, one, u.br, *]
  · intro _ x
    induction x using inductionT with
    | zero => simp
    | tmul e x y =>
      simp only [tensor_pure, one, run]
      simpa using congrArg (fun z => X.pureT Z e z y) (u.lr _ x)
    | add _ _ h k =>
      simp only [map_add]
      rw [add_add_add_comm,h,k]

lemma swapped (f : X.Hom A) (p i x) :
    ((Z.id.tensor f).fil p).f i (((swap X Z).fil p).f i x) =
      ((swap A Z).fil p).f i (((f.tensor Z.id).fil p).f i x) :=
  Subtype.ext (congrArg (fun g => Hom.f g i x.val) (swap_tensor f Z.id).symm)

lemma swap_inv (A Z : FCx K) (p i) :
    Function.LeftInverse (((swap Z A).fil p).f i) (((swap A Z).fil p).f i) :=
  fun x => Subtype.ext (congrArg (fun g => Hom.f g i x.val) (swap_comp A Z))

lemma swap_bij (A Z : FCx K) (p i) : Function.Bijective (((swap A Z).fil p).f i) :=
  ⟨(swap_inv A Z p i).injective, fun x => ⟨_,swap_inv Z A p i x⟩⟩

public lemma MV.tensor' (h : MV a b c d) :
    MV (Z.id.tensor a) (Z.id.tensor b) (Z.id.tensor c) (Z.id.tensor d) :=
  fun p i => (h.tensor Z p i).transfer (swapped Z a p i) (swapped Z b p i)
    (swapped Z c p i) (swapped Z d p i)
    (swap_bij ..) (swap_bij ..) (swap_bij ..) (swap_bij ..)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
