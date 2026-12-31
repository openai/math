module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Take
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Trail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Light
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ChangeCoeff

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

section
variable {A D : Ac.{0}} [Tensor A] [Tensor D] (j : TFun A D)
  {X X' Y Y' : D} {B B' C C' : A}

@[expose] def unroll (j : TFun A D) (X : D) (B : A) {C : A} {Y : D} (t : IsoA (j C) Y) :
    IsoA (X ⊗ₒ j (B ⊗ₒ C)) ((X ⊗ₒ j B) ⊗ₒ Y) :=
  ((tLeft X).iso (j.mul B C).symm).trans
    ((tAssoc ..).symm.trans ((tLeft _).iso t))

theorem unroll_nat (f : Mor X X') (g : Mor B B') (h : Mor C C')
    (t : IsoA (j C) Y) (s : IsoA (j C') Y') (k : Mor Y Y')
    (e : j.map h ≫ₐ s.hom = t.hom ≫ₐ k) :
    (f ⊗ₐ j.map (g ⊗ₐ h)) ≫ₐ (unroll j X' B' s).hom =
    (unroll j X B t).hom ≫ₐ ((f ⊗ₐ j.map g) ⊗ₐ k) := by
  have a : j.map (g ⊗ₐ h) ≫ₐ (j.mul B' C').inv =
      (j.mul B C).inv ≫ₐ j.map g ⊗ₐ j.map h := by
    apply (j.mul B' C').hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,Mor.seq_assoc,j.mul_nat]
    simp

  have b : (f ⊗ₐ j.map (g ⊗ₐ h)) ≫ₐ (unroll j X' B' s).hom =
      (f ⊗ₐ (j.map (g ⊗ₐ h) ≫ₐ (j.mul B' C').inv)) ≫ₐ (tAssoc ..).inv ≫ₐ
        ((X' ⊗ₒ j B') ◁ₐ s.hom) := by
    simp [unroll,tLeft]
    strings
  have c : (f ⊗ₐ j.map (g ⊗ₐ h)) ≫ₐ (unroll j X' B' s).hom =
      X ◁ₐ (j.mul B C).inv ≫ₐ (tAssoc ..).inv ≫ₐ
        ((f ⊗ₐ j.map g) ⊗ₐ (j.map h ≫ₐ s.hom)) := by
    rw [b,a]; strings
  rw [c,e]
  simp [unroll,tLeft]; strings

@[expose] def uncap (X : D) (w : TFun A D) :
    IsoA (X ⊗ₒ w (tUnit A)) X :=
  ((tLeft X).iso w.unit.symm).trans (tRUnit X)

theorem uncap_nat (f : Mor X X') :
    f ▷ₐ j (tUnit A) ≫ₐ (uncap X' j).hom = (uncap X j).hom ≫ₐ f := by
  simp [uncap,tLeft]; strings

end


open Loom

section
variable {D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
    {L : Loom D E} {X X' V V' : D} {Y Y' W W' : E}

theorem Loom.Edge.retag {t : L.Tag X Y} {s : L.Tag X' Y'}
    {i : IsoA X V} {i' : IsoA X' V'} {j : IsoA Y W} {j' : IsoA Y' W'}
    {f : Mor X X'} {g : Mor Y Y'} {a : Mor V V'} {b : Mor W W'}
    (h : Edge t s f g) (l : f ≫ₐ i'.hom = i.hom ≫ₐ a) (r : g ≫ₐ j'.hom = j.hom ≫ₐ b) :
    Edge (t.retag i j) (s.retag i' j') a b := by
  have k := (retag_inv _ i j).seq (h.seq (retag_hom _ i' j'))
  rwa [l,r,IsoA.inv_hom_seq,IsoA.inv_hom_seq] at k

end

variable [Abel M] [Measured M]
  {k : Kit c q.g} {ψ : AF k.p.J R.N}
  {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
  {w : TFun N D} {a : Arm i w} {b : Arm m w}
  {S : Scanner R} {n : ℕ}

theorem scan_square {X Y Z W : R.C} {f : Mor X Z} {i : IsoA X Y} {j : IsoA Z W} {a : Mor Y W}
    (e : f ≫ₐ j.hom = i.hom ≫ₐ a) :
    (S.q n).map f ≫ₐ ((S.q n).iso j).hom =
      ((S.q n).iso i).hom ≫ₐ (S.q n).map a := by
  have h := congrArg (S.q n).map e
  rw [AF.map_seq,AF.map_seq] at h
  exact h

theorem take_of_full
    {L : Loom S.D D} [LengthComplete L.mid] {F : AF R.C D} (sc : b.leg.Scales 1)
    (u : ∀ X j v, L.Tag (S.q n ((X ⊗ₒ tapeLeft ψ j) ⊗ₒ c.coh v))
      ((F X ⊗ₒ tapeRight k b j) ⊗ₒ w v))
    (full : ∀ {X Y : R.C} {j j'} {v v'} (f : Mor X Y) (g : Mor j j') (h : Mor (i v) (i v')),
      Edge (u X j v) (u Y j' v')
        ((S.q n).map ((f ⊗ₐ (tapeLeft ψ).map g) ⊗ₐ q.coh h))
        ((F.map f ⊗ₐ (tapeRight k b).map g) ⊗ₐ a.cast h)) :
    Nonempty (Take ψ a b S n) := by
  refine ⟨{
    F := F
    scales := sc
    L := L
    t := fun X j => (u X j (tUnit N)).retag ((S.q n).iso (uncap _ c.coh)) (uncap _ w)
    bare := fun f g => ?_
    u := u
    full := full }⟩
  have h := full f g (aid (i (tUnit N)))
  simp only [Cue.coh, Arm.cast_aid, AF.map_aid] at h
  exact h.retag (scan_square (uncap_nat c.coh _)) (uncap_nat w _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

end
end

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  [Abel M] [Measured M]
  {w : TFun N K} {a : Arm i w} {b : Arm m w}
  {k : Kit c q.g} {ψ : AF k.p.J R.N} {S : Scanner R}

variable [Abel I] [Measured I]
    [TensorMeasured I] [TensorMeasured K]
    [Serre.Available.{0}] [ModelAPI] [PortCriterion] [RankGenerationAPI]

theorem reels (ext : q.x.leg.External)
    (ac : a.leg.Scales 1) (low : b.leg.Scales 1)
    (α : AF k.p.J I)
    (eq : observe α (.id _) = observe (tapeRight k b) a.leg.toAF) :
    Reels (k := k) (α.seq q.x.leg.toAF) a b S := by
  intro n
  obtain ⟨D,_,_,_,_,_,F,j,sc,ex,law⟩ :=
    trail ac (track_eq eq) ((S.real n).pullCoeff ext)
  refine ⟨D,_,_,_,inferInstance,j,ex,?_⟩
  let xL := (rack (S.q n)).pre (.id _) ((track (.id I) α).seq q.x.leg.toAF)
  let xR := (tensorBi _).pre F ((track a.leg (tapeRight k b)).seq j.toAF)
  have law : observeBi xL = observeBi xR := law
  obtain ⟨L,complete,⟨l⟩⟩ := Loom.lace law
  have := complete
  let tie := q.x.leg.seq R.nObjT
  let link (v : N) : IsoA (tie (i v)) (c.coh v) := R.nObj.iso (q.x.link.app v)
  let t := a.seq (.post _ j)
  let bind (v : N) : IsoA (j (a.leg (i v))) (j (w v)) := t.link.app v
  let bb := BoxAc.box k.p.J I

  refine take_of_full (L := L) (F := F) (low.seq_one sc)
    (fun X y v => (l.t X (bb y (i v))).retag
      ((S.q n).iso (unroll tie X (α y) (link v)))
      (unroll j (F X) (tapeRight k b y) (bind v))) ?_
  intro X Y y z v v' f g h
  have e : tie.map h ≫ₐ (link v').hom = (link v).hom ≫ₐ q.coh h :=
    (q.x.cast_sq h).symm
  have d : j.map (a.leg.map h) ≫ₐ (bind v').hom = (bind v).hom ≫ₐ t.cast h :=
    (t.cast_sq h).symm
  have lft := scan_square (S := S) (n := n) (unroll_nat tie f (α.map g) h _ _ _ e)
  have rgt := unroll_nat j (F.map f) ((tapeRight k b).map g) (a.leg.map h) _ _ _ d
  exact (l.map f (bb.map g h)).retag lft rgt

variable [Abel N] [Measured N]

theorem Kit.Burns.play (ext : q.x.leg.External) (xs : q.x.leg.Scales 1)
    (ac : a.leg.Scales 1) (low : b.leg.Scales 1)
    (eq : observe c.emb.toAF (q.x.leg.toAF.seq R.nGen) =
      observe b.leg.toAF a.leg.toAF)
    {δ} (h : k.Burns δ) :
    ∃ (ψ : AF k.p.J R.N) (f : Flame k ψ), f.Fueled δ ∧ Reels ψ a b S := by
  obtain ⟨χ,cold⟩ := h.shines
  let x := q.x.leg.toAF
  let α := χ.seq i.toAF
  let ψ := α.seq x
  have shine : k.Shines ψ := cold.of_iso (q.x.link.toAI.pre χ)
  obtain ⟨f,fuel⟩ := h.fuel shine
  refine ⟨ψ,f,fuel,reels ext ac low α ?_⟩
  have law : observe ψ (.id _) = observe (k.p.book.incl.seq c.emb.toAF) R.nGen := by
    funext t
    rw [mirror_observe ψ,mirror_observe _ R.nGen]
    exact congrFun shine _
  calc
    observe α (.id _) = observe ψ x := (observe_post _ _ xs).symm
    _ = observe (k.p.book.incl.seq c.emb.toAF) (x.seq R.nGen) :=
      congrArg (fun L => TLaw.pullCoeff L x) law
    _ = _ := congrArg (fun L => TLaw.pull L k.p.book.incl) eq

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
