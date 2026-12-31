module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Poster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning
import OAI.NumberTheory.Langlands.Price.Compare
public import OAI.NumberTheory.Langlands.IntegerDb
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows

/-!
# Sonar via a larger stencil

The slot Γ action in our Posters goes all the way through a
potentially larger aperture, followed by evaluation to its metal.
Also, the metal needn't be the sonar metal (the latter is the master mint).
To hear a sonar on a beam station, we can identify Γ on each width
with particular vertices of the corresponding larger light,
up to a display of metals. Need agreement of these vertices'
**packet choices** with a rod of the beam tuner.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open _root_.CategoryTheory DG LatticeModifications Supply Sweep ArithmeticGeometry.Langlands.Slot Probe Mountain
open scoped Ac

/-- Map from a derived coefficient category into the master mint. -/
theorem into_master [MintLaw] [Db.Law] (H : Heart) :
    ∃ f : Db H.C ⟶ H.mint.metal.C,
      f.Shows (Db.price H.C) H.mint.metal.price 1 ∧
      Nonempty (Db.up H.C ⋙ f.h ≅ H.mint.up) := by
  obtain ⟨F, h⟩ := Db.realize H.master.exact
  have i := H.master.metal.integral
  let := i.iMeasured
  refine ⟨DMap.mk F, Db.shows_realize i ?_ one_pos h,
    ⟨Functor.isoWhiskerLeft _ (DMap.hMk F) ≪≫ eqToIso h⟩⟩
  apply AF.scales_one_iff.mpr
  exact ⟨H.master.exact, fun X =>
    (i.iMeasured_length _).trans ((H.master.mass X).trans (one_mul _))⟩

variable [RoofLaw]

lemma lamp_vertex {ι σ : Type} [Fintype σ] (W : Studio ι)
    (L : Lab ι) (m : Seal.Mode)
    (Y : Mint W.heart)
    {s : Lab.Stencil σ ι} {d : σ → ℕ}
    (P : W.test.Pencil d s) (u : σ → ℚ) :
    W.lamp L m Y P ≫ (vert _ (corner d u)).arr =
      W.look Y L m ≫ (W.test.atPacket _ (P.f.obj (bundle d u))).arr := by
  rw [Studio.lamp, Category.assoc]
  congr 1
  change (P.arm.pre _).arr ≫ _ = _
  rw [← Strict.arr_comp]
  congr 1
  exact (P.arm.barMap.vert_pull _ _).trans
    (congrArg (vert _) (P.arm_ob u))

variable [MintLaw] {F : Face}
  (w : Beam F) (W : Studio F)

omit [RoofLaw] [MintLaw] in
abbrev tunedStation := w.dial (Scene.sec (W.stage F.cone) .direct)

open UpperHalfPlane

variable {d : ℕ}
  (pencil : (w.tuner W).Rod d) (q : ℍ → Price (tunedStation w W).C.triCat)

abbrev sound : Sonar d { tunedStation w W with price := q } :=
  let s := (w.tuner W).sonar (drum W.heart) pencil
  ⟨s.C, s.base, s.see⟩

variable {σ : Type} [Fintype σ] {e : σ → ℕ}
  {s : Lab.Stencil σ F}
  (P : W.test.Pencil e s)
  (v : ℚ → σ → ℚ)

lemma hear (packet : ∀ t, P.f.obj (bundle e (v t)) = (w.tuner W).wave pencil t) (t : ℚ) :
    (sound w W pencil q).hear t =
      W.lamp F.cone .direct W.heart.mint P ≫ (vert _ (corner e (v t))).arr := by
  change ((w.tuner W).sonar (drum W.heart) pencil).hear t = _
  rw [Tuner.hear, lamp_vertex, packet]
  rfl

lemma sound_reports [PricingAPI] [Test.PianoLaw]
    (read : (w.tuner W).Reads d (drum W.heart))
    (hq : q = (tunedStation w W).price)
    {C : TriCat.{0}} (Q : Price C) (Γ : ℚ → (tunedStation w W).C.Obj ⥤ C)
    (ex : ∀ t, TriCat.Exact (C := (tunedStation w W).C.triCat) (Γ t))
    (packet : ∀ t, P.f.obj (bundle e (v t)) = (w.tuner W).wave pencil t)
    (f : C ⥤ W.heart.mint.metal.C.Obj)
    (showf : Q.Display W.heart.mint.metal.price f)
    (seen : ∀ t, Nonempty (Γ t ⋙ f ≅
      (W.lamp F.cone .direct W.heart.mint P ≫ (vert _ (corner e (v t))).arr).h)) :
    (Bill.Base.berth ⟨{ tunedStation w W with price := q }, C, Q, Γ⟩).Reporting
      (sound w W pencil q) := by
  subst q
  refine ⟨fun _ => Price.Display.refl _, ex, ?_, read.truePrice _ pencil⟩
  intro t
  refine ⟨f, showf, ?_⟩
  rw [hear w W pencil _ P v packet]
  exact ⟨(seen t).some.symm⟩

theorem reports_via_light [PricingAPI] [Test.PianoLaw]
    (read : (w.tuner W).Reads d (drum W.heart))
    (hq : q = (tunedStation w W).price)
    (packet : ∀ t, P.f.obj (bundle e (v t)) = (w.tuner W).wave pencil t)
    {M : Metal} (Γ : ℚ → (tunedStation w W).C.Obj ⥤ M.C.Obj)
    (L : Light (tunedStation w W).C M e)
    (tested : ∀ t, Nonempty (Γ t ≅ (L ≫ (vert _ (corner e (v t))).arr).h))
    (f : M.C ⟶ W.heart.mint.metal.C)
    (showf : f.Shows M.price W.heart.mint.metal.price 1)
    (aligned : L ≫ f.diag (shape ℚ e) = W.lamp F.cone .direct W.heart.mint P) :
    (Bill.Base.berth ⟨{ tunedStation w W with price := q }, M.C.triCat, M.price, Γ⟩).Reporting
      (sound w W pencil q) := by
  refine sound_reports w W pencil q P v read hq M.price Γ (fun t =>
    (DMap.exact _).of_iso (tested t).some.symm) packet f.h (DMap.shows_one.mp showf) ?_
  intro t
  erw [← aligned, Category.assoc, DMap.diag_vert, ← Category.assoc]
  exact ⟨Functor.isoWhiskerRight (tested t).some f.h ≪≫ (DMap.hComp ..).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
