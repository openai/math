module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES

/-!
# Data for transferring wide exact sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}


namespace Signal
variable (s : Signal V R W) (b : PBase W I) {X Y Z : I → Wide V (Raw R)}
  {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

/-- Given a section exact sequence, the hypotheses on its splittings.
Analogous to `GoodMap`. -/
structure GoodESES (e : ∀ i, ESES (f i) (g i)) : Prop where
  tame : ESES.Tame (Raw.tameSys s.L) s.D.h b.u e
  support (i : I) (U : Subring R) : s.supp b i ≤ U →
    ESES.Tame (Raw.supportSys U) s.D.h (fun _ : Unit => 0) (fun _ => e i)

lemma GoodESES.reindex {s : Signal V R W} {b : PBase W I}
    {e : ∀ i, ESES (f i) (g i)} (he : s.GoodESES b e)
    {J : Type} {c : PBase W J} {r : J → I} (hr : b.CanReindex c r) :
    s.GoodESES c (fun j => e (r j)) where
  tame := (he.tame.reindex r).mono hr.param
  support j U h := he.support _ U ((s.supp_le hr j).trans h)

end Signal

namespace Mechanism

variable [CostLinear ℝ C] {b : PBase W I} {A B D : PCat b}

structure CanForward (A B : PCat b) (M : PMatrix (End W) B.l A.l) : Prop where
  right : M * A.e = M
  left : B.e * M = M
  supported : ∀ i r c, M i r c ∈ b.S i
  decay : M.const.Decay b 0 PMatrix.dropF

def CanForward.map {M : PMatrix (End W) B.l A.l} (h : CanForward A B M) : A ⟶ B :=
  PCat.ofStatic M h.right h.left h.supported h.decay.delay_of_dropF

structure SplitValid (f : A ⟶ B) (g : B ⟶ D)
    (r : PMatrix (End W) A.l B.l) (s : PMatrix (End W) B.l D.l) : Prop where
  back : CanForward B A r
  section_ : CanForward D B s
  zero : g.floor * f.floor = 0
  retraction : r * f.floor = A.e
  section_right : g.floor * s = D.e
  total : f.floor * r + s * g.floor = B.e

namespace SplitValid

variable {f : A ⟶ B} {g : B ⟶ D}
    {r : PMatrix (End W) A.l B.l} {s : PMatrix (End W) B.l D.l}
    (h : SplitValid f g r s)

def split (h : SplitValid f g r s) (hf : f.Static) (hg : g.Static) : Splitting f g :=
  have hr : h.back.map.Static := rfl
  have hs : h.section_.map.Static := rfl
  { r := h.back.map
    s := h.section_.map
    zero := (hf.comp hg).ext PCat.static_zero (by rw [PCat.floor_comp]; exact h.zero)
    i_r := (hf.comp hr).ext PCat.static_id (by rw [PCat.floor_comp]; exact h.retraction)
    s_p := (hs.comp hg).ext PCat.static_id (by rw [PCat.floor_comp]; exact h.section_right)
    total := ((hr.comp hf).add (hg.comp hs)).ext PCat.static_id (by
      rw [PCat.floor_add, PCat.floor_comp, PCat.floor_comp]; exact h.total) }

end SplitValid

variable {s : Signal V R W}

/-- Internal: pointwise data for chosen splittings on positive ports. -/
structure Rack (q : PlusBox s) where
  pair (x y z : Oval V R) {f : x.wide ⟶ y.wide} {g : y.wide ⟶ z.wide}
    (e : ESES f g) :
    Matrix (q.piece x).l (q.piece y).l (End W) × Matrix (q.piece y).l (q.piece z).l (End W)
  valid {I : Type} {b : PBase W I} {X Y Z : I → Oval V R}
    (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {g : ∀ i, (Y i).wide ⟶ (Z i).wide} {a c}
    (hf : s.ReadyMap b a f) (hg : s.ReadyMap b c g)
    {e : ∀ i, ESES (f i) (g i)} (he : s.GoodESES b e) :
    SplitValid (q.mapY hx hy hf) (q.mapY hy hz hg)
      (fun i => (pair (X i) (Y i) (Z i) (e i)).1)
      (fun i => (pair (X i) (Y i) (Z i) (e i)).2)

end Mechanism
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
