module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.MDS
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Release
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Profile
import OAI.NumberTheory.Langlands.ThroughTransverse

/-!
# MDS by universal projections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

open Transverse

private theorem tf {C D : Ac.{0}} [Tensor C] [Tensor D] {r : C → ℝ}
    {X Y Z : C} {p : Mor (X ⊗ₒ Z) Y}
    (hp : Projects r p (r Y) 0)
    (F : TFun C D) {s : D → ℝ} (hs : ∀ X, s (F X) = r X) :
    Projects s ((F.mul X Z).hom ≫ₐ F.map p) (s (F Y)) 0 := by
  have h := hp.tf F hs (IsoA.refl _)
  rw [IsoA.refl_hom, Mor.seq_aid] at h
  rwa [hs]

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

private theorem iso_hom (d) (c : IsoA (P.ob X) (P.ob Y)) :
    π.eval d c.hom = (π.evalIso d c).hom := rfl

private theorem iso_inv (d) (c : IsoA (P.ob X) (P.ob Y)) :
    π.eval d c.inv = (π.evalIso d c).inv := rfl

omit [Wires.ExtensionKit] in
private theorem rank (X : K) (hz : G.rank Z = 1) :
    G.rank (X ⊗ₒ Z) = G.rank X := by
  change G.port.rank _ = _
  rw [Porthole.rank_tensor, show G.port.rank Z = 1 from hz, mul_one]

variable [H.Sound] (hw : w.Clear t)

include hw

private theorem sub (fwd : Strong G.rank) (X Y : K) :
    ∃ f : P.arr X Y, ∀ {d} {p : Sb (B.W.eval d (F X))}, π.Unbound p → ∀ a,
      (len B.C).profile ((π.eval d f).push p).obj a =
        min ((len B.C).profile p.obj a) (B.W.rank (F Y)) := by
  obtain ⟨Z,q,hz,hq⟩ := fwd.project X Y
  have r := rank Y hz
  rw [← r] at hq
  have h := tf hq F π.mass
  obtain ⟨c⟩ := P.iso r
  obtain ⟨e,he⟩ := π.landing_unbound X hz
  refine ⟨(e.hom ≫ₐ P.ob.map q) ≫ₐ c.hom, ?_⟩
  intro d p hp a
  rw [eval_seq, Mor.seq_push, iso_hom _ _ c, profile_push, landing_then, Mor.seq_push,
    he hp, B.R.profile_project _ h ((π.mass _).trans hz) (hp.free _ hw), π.mass, π.mass, r]

variable [B.Central] [Abel B.C.op]

private theorem quot (bwd : Strong (fun X : K.op => G.rank X.unop)) (X Y : K) :
    ∃ f : P.arr X Y, ∀ {d} {p : Sb (B.W.eval d (F Y))}, π.Unbound p → ∀ a,
      (len B.C).profile ((π.eval d f).pull p).quot a =
        min ((len B.C).profile p.quot a) (B.W.rank (F X)) := by
  obtain ⟨Z,q,hz,hq⟩ := bwd.project Y.op X.op
  have r : G.rank (X ⊗ₒ Z.unop) = G.rank X := rank X hz
  change Projects _ q (G.rank X) 0 at hq
  rw [← r] at hq
  have h := tf hq F.op (s := B.W.op.rank) (fun X => π.mass X.unop)
  obtain ⟨c⟩ := P.iso r.symm
  obtain ⟨e,he⟩ := π.landing_unbound Y (Z := Z.unop) hz
  let u : Mor (X ⊗ₒ Z.unop) (Y ⊗ₒ Z.unop) := q.unop
  refine ⟨c.hom ≫ₐ P.ob.map u ≫ₐ e.inv, ?_⟩
  intro d p hp a
  have k := B.R.profile_project_quot
    (F.map u ≫ₐ (F.mul Y Z.unop).inv) h
    ((π.mass Z.unop).trans hz) (hp.free _ hw) a
  rw [eval_seq, Mor.seq_pull, iso_hom, profile_pull, then_landing, Mor.seq_pull,
    ← IsoA.push_eq_pull, he hp, ← profile_proj, k, π.mass, π.mass, r]

theorem mds (fwd : Strong G.rank) (bwd : Strong (fun X : K.op => G.rank X.unop)) :
    π.MDS where
  sub X Y d s n h := by
    obtain ⟨U,c,hc⟩ := π.release d s n h
    obtain ⟨f,hf⟩ := π.sub hw fwd U Y
    refine ⟨c.hom ≫ₐ f, fun i hi t => ?_⟩
    rw [eval_seq, Mor.seq_push, hf (hc i hi), iso_hom, profile_push]
  quot X Y d s n h := by
    obtain ⟨U,c,hc⟩ := π.release d s n h
    obtain ⟨f,hf⟩ := π.quot hw bwd X U
    refine ⟨f ≫ₐ c.inv, fun i hi t => ?_⟩
    rw [profile_proj, eval_seq, Mor.seq_pull, iso_inv, ← IsoA.push_eq_pull, ← iso_hom,
      hf (hc i hi), iso_hom, profile_push_quot]

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
