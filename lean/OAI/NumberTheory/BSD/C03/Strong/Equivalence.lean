module

public import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.Cat.AddEquivalence

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' : AC} (F : Map A A')

theorem exists_bundle [F.C.Faithful] [F.C.EssSurj] (x : A'.Bundle) :
    ∃ X, Nonempty (F.Link X x) := by
  obtain ⟨U, ⟨e⟩⟩ := F.C.exists_link x.obj
  let X := Bundle.mkObj A U ((F.free_iff e).mp x.free)
  exact ⟨X, ⟨⟨e, F.sq.bottom X.link x.link e, F.sq.compat_bottom _ _ _⟩⟩⟩

namespace Link

variable {F} {X Y : A.Bundle} {x y : A'.Bundle} (l : F.Link X x) (m : F.Link Y y)
  [F.C.Full]

theorem exists_relHom (g : x ⟶ᵦ y) : ∃ f, l.relHom m f g := by
  exact ⟨X.ofObj Y (l.obj.preimage m.obj g.obj), l.obj.rel_preimage m.obj g.obj⟩

theorem surjective_map : Surjective (l.map m) :=
  fun g => (l.exists_relHom m g).imp fun _ h => h.eq

theorem exists_relIso [F.C.Faithful] (g : x ≅ᵦ y) : ∃ f, l.relIso m f g := by
  exact ⟨X.ofIso Y (l.obj.preimageIso m.obj g.obj), l.obj.rel_preimageIso m.obj g.obj⟩

theorem integral_iff_of_full [F.G.Faithful]
    {f g} (h : l.fiber.relHom m.fiber f g) :
    x.Integral y g ↔ X.Integral Y f := by
  refine ⟨fun hg => ?_, l.integral m h⟩
  obtain ⟨k, hk⟩ := l.exists_relHom m hg.lift
  rw [(h.eq_iff hk.fiber).mp rfl]
  exact k.integral

variable [F.C.EssSurj]

theorem exists_good {s} (hs : x.Good s) :
    ∃ S, l.fiber.relCut S s ∧ X.Good S := by
  obtain ⟨u, rfl⟩ := x.good_iff.mp hs
  obtain ⟨Z, ⟨z⟩⟩ := F.C.exists_link u.sub
  have hr := (z.rel_preimage l.obj u.incl).range
  rw [u.range_incl] at hr
  exact ⟨_, l.rel_generic hr, X.good_generic _⟩

variable [F.G.Faithful]

theorem good_iff_of_full {S s} (h : l.fiber.relCut S s) :
    x.Good s ↔ X.Good S := by
  rw [← h.eq]
  refine ⟨fun hs => ?_, l.good⟩
  obtain ⟨T, e, hT⟩ := l.exists_good hs
  rwa [← l.fiber.injective_cut e.eq]

theorem deg_cut_of_full [F.PresDegree] (S : X.Cut) : x.deg (l.fiber.cut S) = X.deg S := by
  by_cases h : X.Good S
  · exact l.deg_of_good h
  rw [X.deg_of_not_good h,
    x.deg_of_not_good (mt (l.good_iff_of_full (l.fiber.rel_cut S)).mp h)]

end Link
end OAI.NumberTheory.BSD.AC.Map
