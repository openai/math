module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Band
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Blaze
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Raw stage prefix lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac


variable {I C : Type} [Finite I] [Finite C]

namespace Line
open Ctx

variable {Color : Type} {σ : Color → Cartridge} (l : Line σ I C) (i : I)

def chamber : ((l.erase i).ctx.pair (leaf (l.size i))).Iso l.ctx where
  equiv := Equiv.ofBijective (l.finish i) ⟨(l.finish i).injective,by
    intro x
    obtain ⟨j|c,rfl⟩ := l.coords.surjective x
    · by_cases h : j = i
      · subst j; exact ⟨.inr (),rfl⟩
      · exact ⟨.inl _,l.tail_coords i (.inl ⟨j,h⟩)⟩
    · exact ⟨.inl _,l.tail_coords i (.inr c)⟩⟩
  lab := (l.finish i).lab

end Line

namespace Shoot

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


variable (l : Line (Sector.rate (μ := m.μ)) I C) (i : I)

local notation "W" => Reel.W m.reel
local notation "band₀" => m.band (l.shade i) i (l.erase i) (l.w i)
local notation "raw" => m.stands l

def lock : (band₀).L ≃o (raw).L :=
  (L.unary.iso ((l.chamber i).coh W)).dual

omit [Projector] [T.Valid] in
lemma lock_put (x) : m.lock l i x =
    rev (put W L.unary.ten (l.finish i) x) :=
  congrArg rev (put_iso W L.unary.ten (l.chamber i) x).symm

lemma rank_lock (x) : rk (m.lock l i x) = rk x := by
  rw [lock_put]; exact tint_wire W (l.finish i) (m.valid.room l) x

set_option backward.isDefEq.respectTransparency.types false in
def locked (j : ExceptOne i) :
    (band₀).Match raw (m.lash (l.shade i) i (l.erase i) j (l.w i))
      (m.blaze l j.property.symm) where
  iso := m.lock l i
  gaps x y := by rw [gap, ← map_inf, rank_lock,rank_lock]; rfl
  lit g := (m.lock_put l i ((band₀).lit g)).trans (congrArg rev (m.valid.raw_signal l i g))
  beam F := by
    rw [lock_put,lash]
    let q := m.slit (l.shade i) (l.shade j) (l.w i) (l.w j) F
    let d := L.unary.map (tBraid ..).hom q
    refine (congrArg rev (put_trans W L.unary.ten (((l.erase i).lane j).pair (.refl _)) (l.finish i) d).symm).trans ?_
    rw [l.finish_duo,blaze, ← l.swap_duo j.property.symm,put_trans,put_iso,Ctx.Iso.coh_braid]
    rfl

def lockAt (j : ExceptOne i) (r : Line (Sector.rate (μ := m.μ)) (ExceptOne i) C) (d : l.erase i = r) :
    (m.band (l.shade i) i r (l.w i)).Match raw (m.lash (l.shade i) i r j (l.w i))
      (m.blaze l j.property.symm) :=
  d ▸ m.locked l i j

def hopAt (e : I → Sector m.μ) {u w : Shape I} (R : u.Slice w) (ha : R.a = 0)
    (v : Magazine C) (he : ∀ i, OnReel (e i)) {j : I} (ne : R.i ≠ j) :
    (m.stands ⟨u,v,e⟩).Hop (m.stands ⟨w,v,e⟩) R.i (u R.i) (w R.i)
      (m.blaze _ ne) (m.blaze _ ne) := by
  have k : u R.i ≤ w R.i := by rw [← R.width,ha,sub_zero]; exact R.le
  let q : Line (Sector.rate (μ := m.μ)) I C := ⟨u,v,e⟩
  refine (m.hop (e R.i) R.i (q.erase R.i) (u.pos _) k (he R.i) ⟨j,ne.symm⟩ (he j)).matches
    (m.locked q R.i _) (m.lockAt ⟨w,v,e⟩ R.i _ _ ?_)
  exact (Line.ext (Shape.ext (funext fun i => (R.other i i.property).symm)) rfl rfl)

end Shoot
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
