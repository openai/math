module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Turn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pupil

/-!
# Reservoir

A reading on an output dock comes with reservoirs, containing the
annual procedures connecting its result at each meter setting to
the reference (joint sensor). Includes the "cuff" (a tag at the
payload cell).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory Filter DG DG.Brand
open LatticeModifications PIT Supply Emission Probe Galley Galley.Brine
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U}

section Stamp

variable {A B : x.C.Obj} {a b : x.Bundle}
    (r : Spot a A) (s : Spot b B) (u : Thick a b)

def Written (w : Brand x.C.Obj) : Prop :=
  ∃ e : A ≅ B, sig e = w ∧ r.Seen s e.hom u

def script : Brand x.C.Obj := Classical.epsilon (Written r s u)

lemma written (a : r.Clear) (b : s.Clear) (h : ∀ᶠ i in U.f, (u i).IsIso) :
    Written r s u (script r s u) := by
  obtain ⟨f,t⟩ := Spot.lift a b u
  have := t.iso a b h
  exact Classical.epsilon_spec (p := Written r s u) ⟨_, asIso f,rfl,t⟩

end Stamp

variable {z : Bow x} {F : Face} {L : Layout S} {b : Dock z F L}

structure Buoy (b : Dock z F L) where
  σ : Type
  [fin : Fintype σ]
  d : σ → ℕ
  apt : Aperture z F d
  zone : Set (σ → ℚ)

attribute [instance] Buoy.fin

variable [Db.Law] (r : Buoy b)

namespace Buoy

abbrev tuner := Pelican.tuner b r.apt r.zone

abbrev T := r.tuner.Label
abbrev tick (i : r.T) := bundle r.d i.val
abbrev cash (i : r.T) := r.apt.snapshot b 1 (r.tick i)

lemma cash_eq (i : r.T) : (r.tuner.read i).h = r.cash i := meter_h ..

end Buoy

set_option backward.isDefEq.respectTransparency.types false in
/-- Memory for the reference result `Z`. -/
structure Reservoir (Z : r.T → x.C.Obj) where
  cell : z.Cell F L
  cuff : Brand b.D.Obj
  target : r.T → x.Bundle
  spot (i : r.T) : Spot (target i) (Z i)
  via (i : r.T) : Thick (r.apt.raw cell (r.tick i)) (target i)

namespace Reservoir

variable {r} {Z Z' : r.T → x.C.Obj} (u : Reservoir r Z) (v : Reservoir r Z')

abbrev out := b.cell u.cell.y u.cell.X

abbrev pupil (i : r.T) := r.apt.pupil b 1 u.cell (r.tick i)
abbrev note (i : r.T) := script (u.pupil i) (u.spot i) (u.via i)

def word (i : r.T) : Brand x.C.Obj := Brand.map (r.cash i) u.cuff * u.note i

structure Valid (E : b.D.Obj) : Prop where
  fits : Fits u.cuff E u.out
  sees (i) : r.apt.Sees u.cell.y (r.tick i)
  spot (i) : (u.spot i).Clear
  iso (i) : ∀ᶠ n in U.f, (u.via i n).IsIso

/-- Annual passage from a payload shoot along the rib bridge. -/
def Pass (f : z.Arrow F L u.cell v.cell) (i) (g : Z i ⟶ Z' i) : Prop :=
  ∃ w : Thick (u.target i) (v.target i),
    (u.spot i).Seen (v.spot i) g w ∧
    ∀ᶠ n in U.f, Rollout.edge z.M n (r.apt.stamp n) (f.atYear n)
      (r.apt.reel.packet (r.tick i) n) ≫ₐ v.via i n = u.via i n ≫ₐ w n

variable {u v} {E E' : b.D.Obj} (h : r.apt.Inked b 1) (a : u.Valid E) (a' : v.Valid E')

include h a

lemma written (i) : Written (u.pupil i) (u.spot i) (u.via i) (u.note i) :=
  Pelican.written _ _ _ (h.pupil_clear _ _ (a.sees i)) (a.spot i) (a.iso i)

lemma fits (i) : Fits (u.word i) ((r.tuner.read i).ob E) (Z i) :=
  (a.fits.map (r.cash i)).trans (let ⟨e,k,_⟩ := written h a i; ⟨e,k⟩)

lemma pure : r.tuner.Pure E := by
  intro i
  have c := h.pupil_clear _ _ (a.sees i)
  have : IsIso (u.pupil i).mark := c.iso
  let e := asIso (u.pupil i).mark ≪≫ (r.cash i).mapIso a.fits.iso.symm
  have n := Db.lands x.E (x.Ws.F (u.pupil i).wire)
  exact ⟨Cuts.high_iso _ n.1 e,Cuts.low_iso _ n.2 e⟩

include a'

lemma transmit {f : z.Arrow F L u.cell v.cell} {l : E ⟶ E'} {i} {g}
    (k : Across u.cuff v.cuff l (b.send f))
    (p : u.Pass v f i g) :
    Across (u.word i) (v.word i) ((r.tuner.read i).h.map l) g := by
  obtain ⟨w,d,s⟩ := p
  rw [Buoy.cash_eq]
  refine (k.map (r.cash i)).trans ?_
  obtain ⟨_,e,h₁⟩ := written h a i
  obtain ⟨_,e',h₂⟩ := written h a' i
  rw [← e, ← e',across]
  have n := h.pupil_send _ f (a.sees i) (a'.sees i)
  refine (n.seq h₂).eq (h₁.seq d) ?_ (h.pupil_clear _ _ (a.sees i))
  exact s.mono fun _ t => by rw [Aperture.feed_one]; exact t

end Reservoir
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
