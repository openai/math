module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Harness

/-!
# T sleeve signal
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


open scoped Ac

abbrev lay (i : Bill.Cell a F) (X : a.br.Spool) : Bill.Cell a F :=
  ⟨i.y,i.X ⊗ₒ X⟩

variable {W : u.Awake F (big r)} {X : a.br.Spool} {Y : o.br.Spool}

@[instance_reducible]
def PairCell.add (q : Echo u X Y) :
    ∀ {i j}, PairCell W i j → PairCell W (lay i X) (lay j Y)
  | _,_,.pair v l => .pair v (l.mul q)

lemma zip_add {q : Echo u X Y}
    (h : (Strap.lay (Wind.id _) q.cover).Ready W W)
    {i j} (p : PairCell W i j) :
    Zip W.pier
      (tip ((Strap.lay (Wind.id _) q.cover).leg W W) (Bill.carrier i) p.signal)
      ((p.add q).signal)
      (sig (h.left.grip i.y i.X)) (sig (h.right.grip j.y j.X)) := by
  obtain ⟨v,l⟩ := p
  exact zip_lay _ _ h v l


namespace Tour.Good

variable (h : t.Good δ) {v w} (k : t.Harness v w) {i j} (b : PairCell t.wx.low i j)

abbrev pairT :
    PairCell t.wx.top (h.left.dynT v i) (h.right.dynT w j) :=
  (k.haul b).add (h.weight k)


lemma zip_hitch :
    Zip t.wx.top.pier (tip (h.cap k) (smallVert i) b.signal)
      (k.haul b).signal (h.left.hitch v i) (h.right.hitch w j) := by
  have r := h.sx.graft (h.mark k)
  obtain ⟨y,l⟩ := b
  cases k with
  | base => exact zip_boost _ _ (d := breeze _) r y l
  | extra _ x m _ =>
    exact zip_insert _ _ (d := breeze _) (D := a.oar x) (p := m) r y l

abbrev capLeg := (h.cap k).comp t.k.k

lemma zip_cap :
    Zip t.wx.top.pier (tip (h.capLeg k) (largeVert i) b.puff.signal)
      (k.haul b).signal (h.left.capT v i) (h.right.capT w j) := by
  have f : (h.cap k).Fits := h.sx.little_fits _
  have z := (h.zip_fold b).leg f (h.left.fold_ok i)
  rw [h.cap_left,h.cap_right] at z
  rw [capLeg,tip_comp]
  exact z.trans (h.zip_hitch k b)

omit [o.U.CI] in
lemma cap_ok :
    Fits (h.left.capT v i) ((h.capLeg k).a.ob (largeVert i)) (Bill.carrier (v.1.toe i)) := by
  rw [capLeg,Hall.Leg.comp,h.cap_left]
  exact h.left.capT_fits v i

lemma zip_cuffT :
    Zip t.wx.top.pier (tip (h.legT k) (largeVert i) b.puff.signal)
      (h.pairT k b).signal (h.left.cuffT v i) (h.right.cuffT w j) := by
  rw [legT,Marker.T,tip_comp]
  exact ((h.zip_cap k b).leg (h.sx.T₂_fits _) (h.cap_ok k)).trans
    (zip_add (q := h.weight k) (h.sx.bunk (h.mark k)) (k.haul b))

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
