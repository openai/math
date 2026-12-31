module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft
import OAI.NumberTheory.Langlands.BlochKato.Cart.MiniLoft
import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft.LoftLaw

/-!
# Site constructor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


variable [Fam.SweepAPI] [Cart.WindowAPI] [Fam.UnfoldAPI] [Scope.RoomAPI]
  [Scope.SunAPI] [StabilizeAPI]

namespace Cart.Valid

variable {C : Cart F} (v : C.Valid)
include v

private theorem positive {i d} (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) :
    ∃ S : C.Site (F.axisScope d F.free i), S.Works := by
  have := v.sound
  have h := (v.window hd hm).toBeam.loft v (Fam.UnfoldAPI.axis v.sweep hd hm)
  exact ⟨h.site, h.covers.toSound, fun _ _ => h.covers.toRealizes⟩

theorem any_site (i d) : ∃ S : C.Site (F.axisScope d F.free i), S.Works := by
  by_cases a : 0 ≤ d ∧ 0 < B.D.deg d i
  · exact v.positive a.1 a.2
  · obtain ⟨p,hp,dp⟩ := B.D.axis i zero_le_one
    have m : 0 < B.D.deg p i := by simp [dp]
    obtain ⟨S,k⟩ := v.positive hp m
    exact ⟨⟨S.H,S.J,fun _ _ => 0⟩,⟨k.law,k.swap⟩,fun h g => (a ⟨h,g⟩).elim⟩

theorem far_site {i p} {P : (F.farScope i p).Pool} (ok : C.FarOK P) :
    ∃ S : C.Site (F.farScope i p), S.Covers P := by
  have := v.sound
  have hd := B.far_nonneg i p
  have hm := B.deg_far_pos i p
  have h : C.Loft _ P := {
    cart := v
    beam := (v.window hd hm).toBeam
    unfold := Fam.UnfoldAPI.axis v.sweep hd hm
    pool := ok.valid
    bar := ok.sun
  }
  exact ⟨_,h.covers⟩

end Cart.Valid

theorem Kit.siteAPI : Kit.SiteAPI where
  exists_site v :=
    ⟨fun i d => Kit.site_works _ i d (v.toValid.any_site i d),
      fun i p => Kit.farSite_covers _ i p (v.toValid.far_site (v.small i p))⟩

end OAI.NumberTheory.Langlands.BlochKato
