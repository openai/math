module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Vocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Melody
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Threshold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Fast

/-!
# Solution via sharp voices and depth
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

/-- Depth properties for the singer. -/
structure Holds (W : Windows p (len : C → ℝ) L) (i) (A : Actor p (W.V i)) : Prop where
  vanishes : A.Vanishes i.dur
  depth (a : TiltInt p) (B : Set ℝ) {g} (hg : 0 ≤ g)
      (hd : ∀ x ∈ B, ↑(g * Real.exp x) ≤ Tilt.v a.val) (d) :
    Sends (A.scalar (AInf.teich a) * A.time B) (W.tail i d) (W.tail i (d+g))
  rebound (hn : i.m = 1) (a : TiltInt p) (B : Set ℝ) (d) {t} (ht : t ≤ i.dur)
      (hd : ∀ x ∈ B, Tilt.v a.val ≤ ↑((t-d)*Real.exp x)) :
    A.space B ⊓ (W.tail i t).pull (A.scalar (AInf.teich a)).coeHom ≤ W.tail i d

def Sings (k : Keys (Cp p) M W) (i) (A : Actor p (W.V i)) (μ : M) :=
  ∀ rev, ∃ (u : Pitch) (c : Console _ _ u), Sounds k i μ rev c ∧ A.Sharp c

variable {A : Actor p (W.V i)}

lemma Sings.heard (s : Sings k i A μ) (h : Holds W i A) (rev) :
    Heard k i A μ rev := by
  obtain ⟨u,c,hs,g⟩ := s rev
  exact ⟨_,_,hs,g.resonates h.vanishes (le_max_right ..)⟩

lemma Holds.fine (h : Holds W i A) (s : Vocal k i A) : Fine k i (hear A) where
  forward B hb b u hu t _ := by
    change Tilt.v b.val = _ at hu
    have hp : 0 ≤ u := WithTop.coe_le_coe.mp (hu ▸ (valp_nonneg p).mpr b.2)
    have hz := (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p.val)).trans hb.1
    refine sends_push.mp ?_
    intro f hf
    obtain ⟨ht,hd⟩ := FM.mem_inf.mp hf
    have le x (hx : x ∈ times B) :
        ↑(B.fst * u * Real.exp x) ≤ Tilt.v b.val := by
      rw [hu, WithTop.coe_le_coe]
      calc
        _ ≤ Real.exp (-x) * u * Real.exp x := by gcongr; exact hx.1
        _ = u := by rw [mul_right_comm, ← Real.exp_add]; simp
    have r := h.depth b _ (mul_nonneg hz hp) le t hd
    rwa [mul_act, Actor.mem_space.mp ht] at r
  rebound hn B _ b u hu t ht := by
    change Tilt.v b.val = _ at hu
    have hp : 0 ≤ u := WithTop.coe_le_coe.mp (hu ▸ (valp_nonneg p).mpr b.2)
    refine h.rebound hn b _ _ ht.2 fun x hx => ?_
    rw [hu,WithTop.coe_le_coe,sub_sub_cancel]
    calc
      u = Real.exp (-x) * u * Real.exp x := by rw [mul_right_comm, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr; exact hx.2
  shift μ r B _ j I J hl x := by
    obtain ⟨u,c,s,g⟩ := s μ r
    dsimp only
    rw [s.H,s.taylor,s.jet,s.flip.jet]
    obtain ⟨a,b⟩ := g.leap (s.span.mp hl.1) (s.span.mp hl.2.1) (hl.flight le_rfl) x
    exact ⟨sends_push.mp a,sends_push.mp b⟩

def Song (k : Keys (Cp p) M W) (i) :=
  ∃ A, Holds W i A ∧ Vocal k i A

lemma Song.sound (h : Song k i) : SoundsAll k i := by
  intro μ r
  obtain ⟨_,_,v⟩ := h
  obtain ⟨_,_,s,_⟩ := v μ r
  exact ⟨_,_,s⟩

theorem plays {S : Stack (Cp p) M W} (hk : Elementary S k)
    (w : Wide k.width Set.univ) (g : ∀ i, Song k i) :
    Nonempty (Solution (timbre p) k) := by
  have u := fun i => (g i).sound
  choose A h s using g
  have r := fun i => (s i).reads (h i).vanishes
  have lower {i j} (h : j ≤ i) (x) :
      wire (W.lower h) ((hear (A i)).sel x) ((hear (A j)).sel x) := by
    refine intertwines (u i) (u j) (r i) (r j) (fun d => ?_) x
    obtain ⟨μ,-,hw⟩ := w d
    exact ⟨μ,μ,true,true,hw,rfl,hk.lower h μ true⟩
  exact ⟨{
    a := fun i => hear (A i)
    reads := r
    lower := lower
    unique := fun i _ b => Reads.unique (u i) w b (r i)
    fine := fun i => (h i).fine (s i)
    approx := reads_approx u hk _ r lower
    obstruction := fun x hx i => Reads.half_bound hk (u i) (r i) x hx
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
