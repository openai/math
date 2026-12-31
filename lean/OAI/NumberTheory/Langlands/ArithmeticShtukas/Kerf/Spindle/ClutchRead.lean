module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Clutch
import OAI.NumberTheory.Langlands.Price.CuffRead

/-!
# Reading plates through the clutch
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}


namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

abbrev Reel.read {d} {w : Win} (l : Reel (K := K) (S := S) (M := M) d w)
    (b : ℝ) {X Y : (d.Y w).Obj} (f : X ⟶ Y) :=
  (d.price w).readIm l.yy b f

omit [GeneralizedBooleanAlgebra M] in
lemma heartbeat {w : Win} {b : ℝ} {V : (d.Y w).Obj}
    (hb : b ∈ floors) (hv : d.Low w V) :
    (d.price w).Ioc b (b + 1) V :=
  ⟨hv.1 (hb.2.trans_lt (by norm_num)),
    (d.price w).low_mono hv.2 (by linarith only [hb.1])⟩

namespace Clutch

variable {d} {l : d.Stock} (p : d.Press l)
  {h w : Win} (k : d.Clutch l h w)

lemma cuff : Cuffed (C := (d.X w).triCat) k.q :=
  let ⟨p,c⟩ := k.cuffed
  ⟨p,_,c⟩

include p k

lemma quiet {V : (d.X w).Obj} (e : V ≅ d.shortX h w) :
    (l w).yy ((l w).T.obj V) = (h : ℝ) / w * (l h).yy (l h).target :=
  ((p.charge w).iso ((l w).T.mapIso e ≪≫ k.θ)).trans
    (p.transfer k.le (l h).target)

lemma scale {X Y : (d.Y h).Obj} (f : X ⟶ Y) (b : ℝ) :
    (l w).read b ((d.widenY h w).h.map f) = (h : ℝ) / w * (l h).read b f := by
  have cuts : ∀ {b A X B}, (d.price h).IsCut b A X B →
      (d.price w).IsCut b ((d.widenY h w).h.obj A) ((d.widenY h w).h.obj X)
        ((d.widenY h w).h.obj B) :=
    fun z => ⟨k.shows.high z.high, k.shows.low z.low,
      z.ext.map (d.widenY h w).exact⟩
  refine (Price.readIm_map (d.widenY h w).exact cuts (p.charge w)
    (v := fun X => (h : ℝ) / w * (l h).yy X) (p.transfer k.le) b f).trans ?_
  exact (mul_sub _ _ _).symm

variable {a : d.wr}

lemma forward (f : Arr a d.box) (hf : Supported d.r f)
    {b : ℝ} (hb : b ∈ floors) :
    (l w).read b ((l w).plate f hf ≫ (l w).T.map k.q) =
      (h : ℝ) / w * (l h).read b ((l h).plate f hf) := by
  rw [← k.scale p]
  obtain ⟨s,c,e⟩ := k.square a f hf
  have slim := d.heartbeat hb (p.slim w a)
  have low := d.heartbeat hb (p.slender h)
  have thin : (d.price w).Ioc b (b+1) ((d.widenY h w).h.obj (l h).target) :=
    ⟨k.shows.high low.1,k.shows.low low.2⟩
  apply Eq.symm
  apply (d.price w).readIm_cuffed (p.charge w) slim thin c (Iso.refl _) k.θ.symm
  rw [← Category.assoc, ← e, Category.assoc, Iso.symm_hom, Category.assoc ((l w).T.map k.q),
    Iso.hom_inv_id, Category.comp_id, Iso.refl_hom, Category.id_comp]

lemma backward (f : Arr a d.box) (hf : Supported d.r f) :
    ∃ n hn g hg, Stamp d.R d.U n ((w : ℝ) - h) ∧
      ∀ b ∈ floors, ((l w).badge a).read n hn g hg b =
        (h : ℝ) / w * (l h).read b ((l h).plate f hf) := by
  obtain ⟨n,hn,g,hg,mark,e⟩ := k.reverse a f hf
  refine ⟨n,hn,g,hg,mark,fun b hb => ?_⟩
  change (l w).read b (d.skim w a a n hn ≫ (l w).plate g hg) = _
  rw [← e, ← k.forward p f hf hb]
  obtain ⟨_,c⟩ := k.cuffed
  exact (d.price w).readIm_cuff_post (p.charge w)
    (d.heartbeat hb (p.slender w)) (d.heartbeat hb (p.slim w a))
    (c.map (l w).s.tgt.exact) _

end Clutch

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
