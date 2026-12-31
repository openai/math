module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Pan
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Slit

/-!
# Sector layout slit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {I C : Type} [Finite I] [Finite C]


namespace Line
open Ctx

variable {Color : Type} {σ : Color → Cartridge} (l : Line σ I C) {i j : I}

def duo (ne : i ≠ j) : ((leaf (l.size i)).pair (leaf (l.size j))).Emb l.ctx :=
  (l.lane i).join (l.lane j) fun _ _ h => ne (Sum.inl.inj (l.coords.injective h))

lemma finish_duo (ne : i ≠ j) :
    (((l.erase j).lane ⟨i,ne⟩).pair (.refl _)).trans (l.finish j) = l.duo ne := by
  apply Emb.ext
  rintro (_|_)
  · exact l.tail_coords ..
  · rfl

lemma swap_duo (ne : i ≠ j) :
    (Iso.braid ..).emb.trans (l.duo ne.symm) = l.duo ne :=
  Emb.ext (by rintro (_|_) <;> rfl)

end Line

namespace Shoot

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


def blaze (l : Line (Sector.rate (μ := m.μ)) I C) {i j : I} (ne : i ≠ j) (F : Light L.K) :
    (m.stands l).L :=
  rev (put m.reel.W L.unary.ten (l.duo ne) (m.slit (l.shade i) (l.shade j) (l.w i) (l.w j) F))

def glint {n} (l : Line (Sector.rate (μ := L.compactLaw n)) I C)
    {i j : I} (ne : i ≠ j) (F : Light L.K) (x : L.CompactPt) :
    (m.standsAt l j x).L :=
  rev (put (m.takes n).W (x.read (l.w j)).ten ((l.erase j).lane ⟨i,ne⟩)
    (m.spotAt (l.shade i) (l.w i) F x (l.w j)))

variable (l : Line (Sector.rate (μ := m.μ)) I C) {i j : I} (ne : i ≠ j)

lemma blaze_pan (he : ∀ k, OnReel (l.shade k)) {F} (h : m.site.Covers (l.w i) (l.w j) F) :
    m.Pan l j (m.blaze l ne F) (m.glint l ne F) := by
  have p := m.slit_pass (l.w.pos i) (l.w.pos j) (he i) (he j) h
  refine ⟨_,_,p.place (l.w.pos j) ((l.erase j).lane ⟨i,ne⟩),?_,?_⟩
  · erw [← put_trans,l.finish_duo]; rfl
  · intro x hx
    rw [m.front_spot (l.w.pos i) (l.w.pos j) (he i) h (Real.le_coe_toNNReal _) (he j _ hx)]
    rfl

lemma blaze_free [L.unary.Independent] (F) {x}
    (hx : (m.stands l).Built ∅ Set.univ x) :
    rk (m.blaze l ne F ⊓ x) = rk (m.blaze l ne F) * rk x := by
  obtain ⟨_,_,p,b,d⟩ := l.split Set.univ ∅
  rw [Set.compl_univ,Set.compl_empty] at d
  obtain ⟨_,rfl⟩ := m.reel.raw_held l d hx
  have sub : (l.duo ne).Sub ((Ctx.Emb.inl ..).trans p.emb) := by
    rintro (_|_)
    · exact b.lanes i trivial ()
    · exact b.lanes j trivial ()
  exact tint_indep _ p (m.valid.room l) (put_sub _ _ sub _) ⟨_,rfl⟩

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
