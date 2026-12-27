module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Desk.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Steps.Slip


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Desk
open P2 Radial SharedCat FM Shape Filter
open scoped FastTower FastRoll
universe v u

variable {I : Type} [Fintype I] {p : Nat.Primes} {W : Coloring}
variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
variable [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
variable (G : Desk I p W C) {e : Edge I} {A : Band} {x : I → ℝ} {b : ℝ} {u : El G.L}

lemma bdd_union (h : ∀ᶠ z in G.mesh.steps.supp u, total z < b) :
    G.mesh.steps.Bdd u ↔ ∃ x, u ∈ G.box (rays x) := by
  constructor
  · intro hu
    choose x y k using fun i => hu.tight (ax i)
    exact ⟨x,G.mesh.supp_box.mp ((eventually_all.mpr k).mono fun _ hk i => (hk i).1)⟩
  · rintro ⟨x,hx⟩
    refine ⟨_, Mesh.bdd_below x b, ?_⟩
    exact ((G.mesh.supp_box.mpr hx).and h).mono fun _ hk => ⟨hk.1,hk.2.not_ge⟩

/-- In any quadrant, the test detects precisely the image of the local
edge kernel modulo high (so for a band ending at b any such witness
`v` automatically respects its lower bound too). -/
lemma slip_union (h : u ∈ G.box (rays x)) :
    ap (G.mesh.steps.slip e A b) u = 0 ↔
      ∃ v ∈ G.J (rays x) e A.width, ∀ᶠ z in G.mesh.steps.supp (u - v), b ≤ total z := by
  rw [← G.trace (e := e) lit_rays A.pos]
  constructor
  · intro k
    let B := A.move (x e.i)
    let w := ap (G.mesh.W e B) u
    have wk : ap (G.mesh.steps.slip e B b) u = 0 :=
      G.mesh.steps.slip_shrink (I := A) le_rfl k
    have wm : w ∈ G.mesh.box (rays x) :=
      mem_of_le (G.mesh.mono (front_le (q := rays x) (i := e.i) trivial B.pos))
        (G.mesh.W_front lit_rays rfl h)
    exact ⟨u-w, FM.mem_inf.mpr ⟨(G.mesh.box _).sub_mem h wm, G.mesh.W_diff e B u⟩,
      by rw [sub_sub_cancel]; exact G.mesh.steps.slip_zero.mp wk⟩
  · rintro ⟨v,hv,l⟩
    have k := G.mesh.steps.raises_total e A l
    have z : ap (G.mesh.steps.W e A) v = 0 := G.mesh.W_zero.mpr (FM.mem_inf.mp hv).2
    rw [map_sub, z, sub_zero] at k
    exact G.mesh.steps.slip_zero.mpr k

theorem twoIntervals (hc : 7 ≤ Fintype.card I) (hi : IsIso ((p.1 : ℕ) • 𝟙 G.L)) :
    G.mesh.steps.Interpolates :=
  G.mesh.steps.interpolates hc G.mesh.regular (G.mesh.canScale (G.large hi))

end BSD.P3.Absolute.Desk

end OAI.NumberTheory.BirchSwinnertonDyer
