module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Blaze

/-!
# Slits between passive axes with another axis active
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot


open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open _root_.Filter hiding map_sup

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

lemma slit_clear {e d : Sector m.μ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (he : OnReel e) (hd : OnReel d) (F) :
    L.constants.mem (m.slit e d s t F) := by
  obtain ⟨_,r,h⟩ := ((m.wide_slit (F:=F) hs ht he hd).and (eventually_ge_atTop (e.width s))).exists
  rw [← r,wide,Plug.down]
  exact L.constants.pre _ (L.constants.sup (m.runs.wind d.tag (d.date ht.le) _)
    (L.constants.cyl _ (m.runs.kernel e.tag (m.portDate hs.le h))))

variable {I C : Type} [Finite I] [Finite C]
    (l : Line (Sector.rate (μ := m.μ)) I C) (k : I)
    (i j : ExceptOne k) (ne : i.val ≠ j.val) (F : Light L.K)

def wingBase (ne : i.val ≠ j.val) (F : Light L.K) :
    L.unary.pred (m.reel.room (l.erase k)) :=
  put m.reel.W L.unary.ten ((l.erase k).duo (ne ∘ congrArg Subtype.val))
    (m.slit (l.shade i) (l.shade j) (l.w i) (l.w j) F)

/-- Slit of two passive axes in active layout. -/
def wingRay (ne : i.val ≠ j.val) (F : Light L.K) : (m.standsAt l k m.χ).L :=
  rev ((m.χ.read (l.w k)).sp (m.wingBase l k i j ne F))

omit [Projector] in
private lemma sup_ {X Y : Type} [Lattice X] [Lattice Y] [BoundedOrder X] [BoundedOrder Y]
    (f : BoundedLatticeHom X Y) (a b) : f (a ⊔ b) = f a ⊔ f b := map_sup ..

theorem wing_overlap (he : ∀ a, OnReel (l.shade a)) {x : Script L.K I C} (hx : x.In {k}ᶜ Set.univ) :
    rk ((m.standsAt l k m.χ).read x ⊓ m.wingRay l k i j ne F) =
    rk ((m.stands l).read x ⊓ m.blaze l ne F) := by
  have g := m.runs.good m.χ (l.w k)
  have light := (drift m.χ).tan.lights (l.w k)
  obtain ⟨a,ha,e,f⟩ := m.valid.passive_read l k g light hx
  let b := m.wingBase l k i j ne F
  have hb : L.constants.mem b := m.reel.put_clear _ (m.slit_clear (l.w.pos _) (l.w.pos _) (he _) (he _) _)
  have row : m.blaze l ne F = rev (put m.reel.W L.unary.ten (l.tail k) b) := by
    have s : ((l.erase k).duo (ne ∘ congrArg Subtype.val)).trans (l.tail k) = l.duo ne := by
      apply Ctx.Emb.ext; rintro (_|_) <;> exact l.tail_coords ..
    dsimp only [b,wingBase]
    erw [← put_trans,s]
    rfl
  erw [row,e,f,wingRay, ← rev_sup,← rev_sup,
    ← sup_ (put m.reel.W L.unary.ten (l.tail k)),← light.sp_sup ha hb,
    tint_sp g (l.w.pos k),tint_wire _ _ (m.valid.room l)]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
