module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Seats.Trunk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Etui.Tail

/-!
# Turning on the pin jet agrees through the shifted section lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Filter

namespace BSD.P3.Raw.Cabin
open P4 Etui Pin P2 Wide Rect Backdrop Sound Landing Band.Hom

variable {C : Context} {b : Cabin C}
namespace Covers

variable {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a) (Y : Primary) (c : ℝ) (p : Nat.Primes)

/-- The gridded polynomial on the pin jet projects to the same mist action
on the band. -/
lemma turn_pin {t w d} (x : Dial (.finite p) w t 0 d) (n q τ : ℕ) :
    fugue p (fun k => h.turnJ Y c p n k 0) q τ ≫ (D.hull a Y c p n).jetπ 0 d =
      (D.hull a Y c p n).jetπ 0 d ≫
      (h.tapeD (Y.pitch c) p n x).radioMist (b.anchor p n a w) (ladder p q ^ τ) := by
  rw [← fugue_ladder]
  refine fugue_natural _ _ (fun k => ?_) _ _
  have t := h.capstan_tunes p n (Y.pitch c) k
  refine (congrArg (· ≫ _) (congr_mapJ (h.turn_eq_capstan Y c p n k) _)).trans ?_
  exact (mapJ_π _ _ (t.fits.refl _)).trans (congrArg (_ ≫ ·) (t.played x).eq.symm)

end Covers

namespace Seats

variable {a : C.Coast}
variable (e : b.Seats a) (Y : Primary) (I : Slab) (c : ℝ) (p : Nat.Primes)

lemma reel {q : ℕ} (lo : 0 ≤ I.lo) (hi : I.hi ≤ Local.grid p q) (d : ℝ) :
    let X := (C.buoy Y a).toShore
    let v := Place.finite p
    let F := (powerEval C.R p).flip
    ∀ᶠ t in comap deg atTop, ∀ (z : t v = 0) (h : (X.X c).High t),
      ∃ (M : Log.Raw C.R.A) (mult : M ⟶ (X.X c).E t),
        mult ≫ (nominal C).legRes Y a.val I c t = 0 ∧
        ∃ g : F.obj (((X.X c).band v).B 0 d) ⟶ F.obj M, ∀ n : ℕᵒᵖ,
          let π := ((((X.test p n).X c).band v).jetπ 0 d)
          fugue p (fun k => e.covers.turnJ Y c p n.unop k 0) q Y.height ≫ π =
            π ≫ g.app n ≫
            (F.map (mult ≫ (X.X c).read v d h
              (show 0 ≤ _ from by rw [z, neg_zero]))).app n := by
  intro X v F
  filter_upwards [e.tall Y I c p d] with t u z h
  obtain ⟨s,res,read,⟨k⟩⟩ := u z h
  obtain ⟨g,hg⟩ := reach k (b.killed_yoke a.val.uniform p _)
    (fun n => b.anchor p n a.val.uniform (d-0)) (slab_inside I p lo hi)
  refine ⟨_,s.mult,?_,g,fun n => ?_⟩
  · erw [← res,s.vanishes]
  · erw [read] at hg
    intro π
    have x : Dial v (d-0) t 0 d := ⟨zero_cap z,rfl⟩
    exact (e.covers.turn_pin Y c p x n.unop q _).trans
      (congrArg (π ≫ ·) (NatTrans.congr_app hg n).symm)

end Seats
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
