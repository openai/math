module

public import OAI.NumberTheory.Langlands.AG.Calibration
public import OAI.NumberTheory.Langlands.AG.EG
public import OAI.NumberTheory.Langlands.AG.RegSmoothAPI.RegSmooth
public import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.EtaleAtlas
public import OAI.NumberTheory.Langlands.AG.ChowFlat

/-!
# Mixed smooth stages
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}


variable {X Y : Space k}

structure Sleek (f : X ⟶ Y) : Prop where
  smooth : Smooth f
  qc : QuasiCompact f
  sep : Separated f

lemma Sleek.base {f : X ⟶ Y} (h : Sleek f)
    {U V : Space k} {g : U ⟶ V} {i : U ⟶ X} {j : V ⟶ Y} (sq : IsPullback i g f j) :
    Sleek g := ⟨h.smooth.base sq, h.qc.base sq, h.sep.base sq⟩

section
variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]

lemma sleek [QPFlatAPI k] [SmoothModelAPI k]
    {f : X ⟶ Y} {d} (h : BSmooth f d) (hy : PerfectQP Y) : Sleek f := by
  obtain ⟨p,_,_,_,Z,_,⟨e⟩⟩ := hy
  have g : BSmooth (f ≫ e.hom) (d + 0) := h.comp (.iso _)
  obtain ⟨i,_,_,_,a,u,s,-,hu⟩ := SmoothModelAPI.descend g.flat
  exact (show Sleek u from ⟨(hu g).smooth, quasiCompact _, separated _⟩).base
    (square e s)
where
  square {T Z W : Space k} (e : Y ≅ Z) {j : Z ⟶ T} {a : X ⟶ W} {u : W ⟶ T}
      (sq : IsPullback a (f ≫ e.hom) u j) : IsPullback a f u (e.hom ≫ j) := by
    have t : IsPullback (𝟙 X) f (f ≫ e.hom) e.hom :=
      IsPullback.of_horiz_isIso (by simp)
    simpa using t.paste_horiz sq

end

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]


def LiveAtlas (Y : Space k) : Prop :=
  ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Y), Flat u ∧ FpqcSurj u ∧
    ∃ (X : Space k) (_ : PerfectLocal p X) (d : ℕ) (f : Spec B ⟶ X),
      SmoothModel p X d ∧ Smooth f

variable {p}

lemma liveAtlas (h : SmoothAtlas p Y) : LiveAtlas p Y := by
  obtain ⟨_,_,u,_,_,e,r,m⟩ := h
  refine ⟨_,u,e.smooth.flat,?_,_,inferInstance,_,𝟙 _,m,?_⟩
  · have c : FpqcJoint (fun _ : Unit => u) :=
      .of_flat_lfp (fun _ => e.smooth.flat) (fun _ => e.smooth.locallyFinitePresentation)
        (fun y => ⟨(),r y⟩)
    intro _ x
    exact (c x).mono (fun _ ⟨_,h⟩ => h)
  · exact (OpenImm.of_isIso _).etale.smooth

lemma LiveAtlas.reg [RegSmoothAPI k] (h : LiveAtlas p Y) : RegAtlas Y := by
  obtain ⟨_,u,fu,c,_,_,_,_,m,e⟩ := h
  exact ⟨_,u,fu,c,RegSmoothAPI.regCoh m e⟩

lemma LiveAtlas.source (h : LiveAtlas p Y) {f : X ⟶ Y} (g : Sleek f) :
    LiveAtlas p X := by
  obtain ⟨_,u,fu,c,_,_,_,_,m,e⟩ := h
  have b := g.base (pb.isPullback f u)
  have := b.smooth.1.scheme
  have := ((quasiCompact_affine _ (.spec _)).mp b.qc).compact
  obtain ⟨_,v,hv,r⟩ := exists_affine_atlas (pb f u)
  exact ⟨_,_,hv.smooth.flat.comp (fu.pb_fst f),r.comp (c.base (pb.isPullback f u).flip),
    _,inferInstance,_,_,m,hv.smooth.comp (b.smooth.comp e)⟩

end Orbit
end OAI.NumberTheory.Langlands.AG
