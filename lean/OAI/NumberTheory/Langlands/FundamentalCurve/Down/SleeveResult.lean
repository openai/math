module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sleeve.SleeveYaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sleeve.SleeveFill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sleeve.SleeveIce

/-!
# Dressing with markers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code Mirror Spindle Var Hull.Cross
open scoped Ac Space

variable [Division] [TorsionData] [Phases]


namespace Sleeve

section

variable {D : Ac.{0}} [Tensor D] [Abel D] [Space D]
  {Z : D} {w : Spindle.Tree} {F : Coil Z} {A : Diagram w.channel D}
  {j : IsoA (A 0) (w.eval Z)}

structure Bearings (F : Coil Z) (A : Diagram w.channel D)
    (j : IsoA (A 0) (w.eval Z)) : Prop where
  pencil : IsPencil (gallery (ink D)) Set.univ A
  denom {n : Channel w} (hn : n ≠ 0) : Denominators A (vp n)
  track {n : Channel w} (hn : n ≠ 0) (s) :
    ratio A (vp n) s 0 ≫ₐ j.hom = j.hom ≫ₐ F w n s

lemma Bearings.beacon (h : Bearings F A j) :
    Beacon A j.hom ((compass F).amp w) := by
  classical
  intro i
  let : DecidableEq w.channel := fun a b => Classical.propDecidable _
  rw [← vpax]
  exact ⟨h.denom (axne i) 0,h.track (axne i)⟩

def Formula (z : P) (a b : K0) : Prop :=
  ∀ {G : Ac.{0}} {T : Target G} {d : Type} [Fintype d] {A : Diagram d G},
    IsPencil T Set.univ A → ∀ {p}, Denominators A p → ∀ W,
      i₀ A W p ≫ₐ legPoly T A p z a b _ = i₁ A W p

lemma Bearings.pitch [MaskKit] (h : Bearings F A j)
    {z : P} {a b : K0} (hf : Formula z a b) :
    Pitch (yaw z a b F) A j where
  mask _ hn := MaskKit.iso h.pencil (h.denom hn)
  slope n hn W e := by
    have aux V (ev : V = 0) :
        let f := ((IsoA.ofEq (congrArg A ev)).trans j).hom
        legPoly (gallery (ink D)) A (vp n) z a b V ≫ₐ f =
          f ≫ₐ (yaw z a b F).y w n := by
      subst V
      dsimp only [yaw,legPoly,gallery,ink,IsoA.trans_hom]
      rw [show (IsoA.ofEq (congrArg A (rfl : (0 : Width w.channel) = 0))).hom = aid _ from rfl,
        Mor.aid_seq,Mor.add_seq,Mor.seq_add,Space.nat a,Mor.seq_assoc,Mor.seq_assoc,h.track hn,
        ← Mor.seq_assoc (ratio _ _ _ _),h.track hn,Mor.seq_assoc,
        ← Mor.seq_assoc (Space.scalar _ b),Space.nat b,Mor.seq_assoc]
    dsimp only
    erw [← aux _ e, ← Mor.seq_assoc, hf h.pencil (h.denom hn)]
    rfl

end

end Sleeve

open Sleeve

variable [TorsionLaws] [MatchingLaw] [RatioLaws] [MaskKit] [ShellAPI.{0}] [GeoAPI]

theorem coatAPI : CoatAPI where
  dress := by
    intro C D N _ _ _ _ _ _ _ _ _ _ I Λ _ x Z M s e t ht ha col
    obtain ⟨z,a,b,h⟩ := MaskKit.formula
    have hf : Formula z a b := fun hp _ hd W => (h hp hd W).1
    refine ⟨compass t.F,yaw z a b t.F,steady ht.coil,
      coherent (tint D).effective ht.coil col z a b, ?_⟩
    intro w G _ _ S U r g i hi hw
    obtain ⟨_,lin,tints⟩ := colors ht ha hi
    obtain ⟨H,hH,he⟩ := liftedCoordinates ht ha hi lin
    obtain ⟨A,rfl,pen,ma⟩ := Wire.matching (tint G).effective (fun _ => rfl) hH
    have matchF {p} (hp : p ≠ 0) u : i.send i (ratio A (vp p) u 0) = t.F w p u := by
      have eq : ratio A (vp p) u 0 = H p u := by
        simpa [IsoA.ofEq] using (ma p hp).commute u
      rw [eq,he]
    have k : Keys A (gallery (ink G)) r := {
      pen
      sound := fun a => tints.good a r
      denom := fun hp => (ma _ hp).denominators
      free := fun {_} hp {_} hj u => integral ht ha hi hp (matchF hp u) hj
    }
    have view : Bearings t.F (A.post g) i.i := {
      pencil := pen.post (tint D).effective ⟨lin, hi.shell.exact⟩
      denom := fun hp => Wire.post g (k.denom hp)
      track := fun hp u => by
        rw [Wire.post_ratio g (k.denom hp),← matchF hp]
        exact (i.commute i _).symm
    }
    obtain ⟨F,rfl⟩ := k.filled hi.toStock
    have sketch : Sketches (gallery (ink G)) A := {
      id := fun W => pen.id W trivial
      comp := pen.comp trivial trivial trivial
      add := pen.add trivial trivial
      scalar := fun W => pen.scalar W trivial
      short := F.patch.short
    }
    refine ⟨A,F,inferInstance,rfl,?_,?_⟩
    · exact { hw with
        toIllustration := hi
        weft := k.weft
        ink := ⟨_,tints,sketch,lin⟩
        pitch := view.pitch hf
        beacon := view.beacon
      }
    · intro l
      change Seal F i (t.post w l)
      exact GeoAPI.mkSeal {
        valid := ht.marker w l
        exact := hi.shell.exact
        faithful := hi.shell.faithful
        linear := lin
        tints
        sketch
        denominators := k.denom
        realize := fun hp u => by rw [matchF hp,ht.restrict]
        gauge := gauge ht ha hi l
      }

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
