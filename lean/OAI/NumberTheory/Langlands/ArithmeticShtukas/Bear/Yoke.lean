module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Follow
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Yoke.PinFrame
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Align

/-! Moving sensors, given yoked rolls preserving the designated kernel. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Emission Probe _root_.Filter

open scoped Ac

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {H : Heart} {G G' : Graph}
  {R : Roll G (Line ℚ d) H.C} {S : Roll G' (Line ℚ d) H.C} {sig : Signal G G'}
  {v : G.Obj}
  {ok ok' : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)} {k' : ∀ t, Sb (S.obj (sig.v v) t)}
  {D : DGCat.{0}}

omit [Fintype σ] in
private theorem shift {g : G.Rep D.Obj} {g' : G'.Rep D.Obj}
    (full : sig.Full) (yoke : sig.Yoke R S) (carry : sig.Carry g g')
    {Y : Mint H} {j : Light D Y.metal d}
    (x : Light.Frame j (S.post Y.up) g') :
    ∃ y : Light.Frame j ((sig.overlap R S).post Y.up) g,
      ∀ i t h, y.iso i t h =
        (j.trace t).mapIso (carry.iso i) ≪≫ x.iso _ t h.2 ≪≫
          (Y.up.mapIso (yoke.iso i t h.1 h.2)).symm := by
  exact ⟨(yoke.post Y.up).shift full (carry.post (j.h ⋙ (Y.metal.portrait d).view)) x,
    fun _ _ _ => rfl⟩

private theorem returnRead {V W : H.C} {Y : Mint H}
    {C : Type} [Category* C] (F : C ⥤ Y.metal.C.Obj)
    {B A T : C} {u : B ⟶ T}
    (peg : A ≅ B) {x : F.obj B ≅ Y.up.obj W} {j : V ≅ W}
    {y : F.obj A ≅ Y.up.obj V} {P : Sb V} {Q : Sb W}
    (eq : y = F.mapIso peg ≪≫ x ≪≫ (Y.up.mapIso j).symm)
    (ke : Mor.push j.hom P = Q)
    (read : Reads Y (F.map u) Q x) :
    Reads Y (F.map u) P (F.mapIso peg.symm ≪≫ y) := by
  have eq' : Mor.push j.inv Q = P := by
    erw [← ke, ← Mor.seq_push, show j.hom ≫ₐ j.inv = aid V from j.hom_inv_id]
    exact Mor.aid_push _
  simpa [eq] using read.change j.symm eq'

variable [Stable D] {p : (ι → ℂ) → Price D.triCat}
  {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed} {F : (A.sec c).C ⟶ D}
  {g : G'.Rep D.Obj}
  {Z} {u : ((A.gen c).pre f).obj v ⟶ Z}
  {Z'} {u' : g.obj (sig.v v) ⟶ Z'}
  {r a b h : ℝ}

theorem Exhibits.fly [CanvasLaw]
    (e : Exhibits (H := H) L s (A.sec c).P.price r ((A.gen c).pre f) R v u ok k)
    (ready : A.Ready) (res : (A.gen c).Resolves f) (covers : s.Covers L)
    (showF : ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec c).P.price z) (p z) h)
    (high : R.High) (high' : S.High)
    (full : sig.Full) (yoke : sig.Yoke R S)
    (carry : sig.Carry (((A.gen c).pre f).post F.h) g)
    {Y : Mint H} (m : Y.Good a)
    {j : Light D Y.metal d} (sh : Light.Shines j L s p b)
    {x : Light.Frame j (S.post Y.up) g} (read : On x (sig.v v) u' ok' k')
    (bridge : ∀ᶠ t in probeHigh d, ok t ∧ ok' t ∧
      ∀ h h', Mor.push (yoke.iso v t h h').hom (k t) = k' t) :
    Align (F.h.map u) u' (carry.iso v) := by
  have t : Exhibits (H := H) L s (A.sec c).P.price r ((A.gen c).pre f)
      (sig.overlap R S) v u ok k :=
    e.restrict (R.matchTrim _) (fun _ _ o => ⟨o,Mor.aid_push _⟩)
  obtain ⟨y,eq⟩ := shift full yoke carry x
  refine t.follow ready res covers (fun i => (high i).and (high' _))
    (bridge.mono fun _ b => b.1) showF m sh y ?_
  exact bridge.mono fun l b w => returnRead (j.trace l) (carry.iso v)
    (eq v l w) (b.2.2 _ _) (read l w.2 b.2.1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
