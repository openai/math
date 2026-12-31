module

public import OAI.NumberTheory.Langlands.Fock.Shaft
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.Show
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.DMapSummit
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Seal restriction and lifting with phase control

Adapts `Show` (ready_of_shows) to allow non-positive or varying mass
factors for the functor being lifted, still requiring the lifting projection
to be a display. Uses also transformations into negative shifts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG CategoryTheory LatticeModifications

variable {A D : DGCat.{0}} [Stable A] [Stable D]

section
variable {P : Price A.triCat} {Q : Price D.triCat}
    {F : Enh A D} (h : P.Display Q F.h)

include h

private lemma reflect_bound {x : ℕ → A.Obj} :
    Q.Bounded (fun n => F.h.obj (x n)) → P.Bounded x := by
  simp only [Price.Bounded, Cuts.Ioc, h.high_iff, h.low_iff, imp_self]

private lemma reflect_seq {x : Diag seq A} (a : Q.SeqSummit (F.comp x)) :
    P.SeqSummit x := by
  refine ⟨reflect_bound h a.bounded,?_⟩
  have b : Summable (fun n => Q.cost (F.h.map (x.step n))) := by
    simpa only [DGCat.Obj.comp_step] using! a.summable
  simpa only [h.cost] using b

private lemma reflect_twr {x : Diag twr A} (a : Q.TwrSummit (F.comp x)) :
    P.TwrSummit x := by
  refine ⟨reflect_bound h a.bounded,?_⟩
  have b : Summable (fun n => Q.cost (F.h.map (x.back n))) := by
    simpa only [DGCat.Obj.comp_back] using! a.summable
  simpa only [h.cost] using b

end

variable {B : SealBase} {m : Seal.Mode}

/-- Price families for transformations out of a seal. -/
def Shines (s : Seal B) (Q : B.I → Price D.triCat) (d : ℝ) (F : Enh s.S D) : Prop :=
  ∀ i, Shaft (s.price i) (Q i) F.ob d

namespace Shines

variable {s : Seal B} {Q : B.I → Price D.triCat} {d : ℝ} {F G : Enh s.S D}

lemma echo (c : ∀ i, m.Complete (Q i)) (h : Shines s Q d F) : s.Echo m F :=
  Seal.echo_of_bounded c (fun i => Shaft.bounded (h i))

lemma restriction (w : s.Spec m) (c : ∀ i, m.Complete (Q i))
    (h : Shines s Q 0 F) (k : Shines s Q d G) (l : d ≤ 0) :
    Function.Bijective ((s.restrict D).map (X := F) (Y := G)) :=
  w.bijective (echo c h) (echo c k) (fun i _ _ _ x y =>
    (Q i).orth ((h i).high x) ((Q i).low_mono ((k i).lowShift y) (by linarith)))

lemma shift (h : Shines s Q 0 F) {n : ℤ} (z : (s.S ⇉ D).Shift F n) :
    Shines s Q n z.obj :=
  fun i => ((h i).trans (Shaft.shift (Q i) n)).iso (fun X =>
    (z.map (vert D X)).tri_iso.some.symm)

variable {P : B.I → Price A.triCat} {p : Enh A D}
    (cp : ∀ i, m.Complete (P i)) (cq : ∀ i, m.Complete (Q i))
    (disp : ∀ i, (P i).Display (Q i) p.h)
    (cons : p.h.ReflectsIsomorphisms)

include cp cq disp cons

lemma ready (h : Shines s Q 0 F) : s.Ready m p F where
  conservative := cons
  echo := echo cq h
  cuts i _ _ _ c _ _ t a b y e := by
    obtain ⟨u,v,ty⟩ := ((P i).cut c y).ext
    exact ⟨_,u,(Q i).compareLift (p.exact ty)
      ((disp i).high ((P i).cut c y).high) ((disp i).low ((P i).cut c y).low)
      (F.exact t) ((h i).high a) ((h i).low b) e⟩
  up u i X a x e := by
    have b := reflect_seq (disp i) (Price.SeqSummit.iso
      (Price.SeqSummit.comp a (Shaft.bounded (h i))) e.some.symm)
    obtain ⟨y,f,c⟩ := ((cp i).direct u).seqConv b
    obtain ⟨z,g,t⟩ := (seq ⤇ A).triCat.cone f
    exact ⟨_,_,_,_,t,c.isConst, ((cq i).direct u).isNull
      (((Price.seqConv_iff t).mp c).2.map_bounded (disp i).mapBounded)⟩
  down u i X a x e := by
    have b := reflect_twr (disp i) (Price.TwrSummit.iso
      (Price.TwrSummit.comp a (Shaft.bounded (h i))) e.some.symm)
    obtain ⟨y,f,c⟩ := ((cp i).inverse u).twrConv b
    obtain ⟨z,g,t⟩ := (twr ⤇ A).triCat.cone f
    exact ⟨_,_,_,_,t,c.isConst, ((cq i).inverse u).isNull
      (((Price.twrConv_cone t).mp c).2.map_bounded (disp i).mapBounded)⟩

lemma lift (w : s.Spec m) (h : Shines s Q 0 F)
    {K : Diag B.K A} (k : Nonempty (p.comp K ≅ F.comp s.gen)) :
    ∃ G, Shines s P 0 G ∧ Nonempty (G.comp s.gen ≅ K) := by
  obtain ⟨G,⟨e⟩,g⟩ := w.lift (ready cp cq disp cons h) k
  exact ⟨G, fun i => Shaft.reflect (disp i)
    ((h i).iso fun X => (vert D X).h.mapIso e.symm), g⟩

end Shines
end OAI.NumberTheory.Langlands.Fock
