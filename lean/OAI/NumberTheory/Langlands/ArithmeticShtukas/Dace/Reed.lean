module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Thread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Oar
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Beacon

/-!
# Oars on a rig yoke
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

open Projector
variable {t : Twin} {ι : Type} [Fintype ι] {d : ι → ℕ} {s : Lab.Stencil ι t.face}
variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

variable (p : Tracer a t d s) (q : Tracer o t d s)

abbrev Reed :=
  ∀ {x y}, (x ⟶ y) → MX a.bow.M (slot p x).val.box (slot p y).val.box

variable {p q} (i : Reed p) (j : Reed q)

abbrev rigOf : Rig (forest a t) allFees (Probe.Line ℚ d) where
  stamp := (a.stamp t.face).batch
  reel := ⟨_, i⟩
  live := ((atelier a t).film p).live

abbrev Reads : Prop :=
  Same (X := (rigOf i).roll) ((atelier a t).film p).map

abbrev beam (e : Link a o) (t : Twin) := e.projector t.face (joint r)

abbrev band (z : (beam e t).Band) : (bridge e t).Band :=
  ⟨z.atRow,z.good,z.large⟩

abbrev strip {d : (beam e t).Band} {x : LotBatch a} {y : LotBatch o}
    (v : Strip d x y) : Strip (band d) x y :=
  ⟨v.pkt,v.left,v.right⟩

lemma plugged_beam (t : Twin) (u : Arc e g) : (beam e t).Plugged :=
  ⟨(plugged t u).whole,(plugged t u).one⟩

lemma Reads.glows {i : Reed p} (h : Reads i) (D : MintHere a) :
    Same (X := (((rigOf i).roll.pre (cutting a t)).post D.up)) (glowing p D).map :=
  fun _ _ _ f ht hu => congrArg D.up.map (h _ f ht hu)

variable (W : u.Awake t.face (joint r))

abbrev signal := W.admits.signal allFees

variable {i j}
    (hi : Reads i) (hj : Reads j)
    (h : (rigOf i).Fits) (b : (beam e t).Splice (rigOf i) (rigOf j))
    (n : Mint (mirror e t))

def yoke : (signal W).Yoke (glowing p (front (plugged t u) n)) (glowing q (back n)) :=
  changeMaps (hi.glows (front (plugged t u) n)) (hj.glows (back n))
    ((b.yoke W.admits (plugged_beam t u) h).post n.up)

lemma yoke_hom (x z hz hz') :
    ((yoke W hi hj h b n).iso x z hz hz').hom =
      payment (plugged t u) n (strip (b.strip x.1.val z)) (h ((cutting a t).obj x) z hz) :=
  rfl

abbrev HoldsOn (p : Tracer a t d s) (q : Tracer o t d s) :=
  ∀ c z, (coreFilm p).live c z → (coreFilm q).live ((signal W).v c) z

variable [CanvasLaw]

include hi hj h b in
theorem sew (e' : HoldsOn W p q) (v : JointWord a t) (z)
    (hz : (coreFilm p).live (trunk v) z) (y : DrawHere o t (back n)) :
    Lace W v p q z n y := by
  let J := (light q (back n)).h ⋙ (n.metal.portrait d).view
  obtain ⟨f,E⟩ := spun (yoke W hi hj h b n) (W.admits.full _)
    (W.carry.post J) (barkFrame q y) e'
  refine ⟨hz,e' (trunk v) z hz,f,_,strip (b.strip (trunk v).1.val z),
    h ((cutting a t).obj (trunk v)) z hz, ?_⟩
  have c := E (trunk v) z hz (e' _ _ hz)
  erw [yoke_hom] at c
  exact c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
