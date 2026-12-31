module

import OAI.NumberTheory.Langlands.Price.Continuation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Deck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dock.Title
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.WinchCost

/-!
# Stands in the podium rooms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

open Probe
variable {L : Layout S}

variable [SealLaw]
lemma full (h : (a.dock F L).Open) : Full (a.dock F L) :=
  fun _ m => (h.ready.complete _ m).direct trivial

section

variable [Db.Law] [InkLaw] [S.Pulls] [a.U.CI] [Cache.ScannerLaw] [PricingAPI]

lemma tiny (h : (a.dock F L).Open) : (mainStand (a.dock F L)).Tiny := by
  obtain ⟨_,_,_,_,v⟩ := h.watch
  exact tiny_inked (v.inked h.ready (bay_one L)) (full h)

variable [RoofLaw]

lemma offers (h : (a.dock F L).Open) (k : (a.dock F L).Titled) :
    (mainStand (a.dock F L)).Offers ((a.dock F L).price (mid F)) :=
  let ⟨_,g⟩ := k.gift
  offersMain g (mem_mid F) (full h _ (mem_mid F)) (tiny h)

abbrev Widen (a : Room K r) (F : Face) :=
  (Winch.boost (widen r)).Tight (a.dock F (small r)) (arena a F)

abbrev widening (a : Room K r) (F : Face) :=
  (Winch.boost (widen r)).send (a.dock F (small r)) (arena a F)

lemma offersSmall (h : (a.dock F (small r)).Open) (k : (a.dock F (small r)).Titled)
    (h' : (arena a F).Open)
    (w : Widen a F) (eqv : (widening a F).h.IsEquivalence) :
    (subStand a F).Offers (center a F) :=
  (offers h k).post (full h' _ (mem_mid F)) (widening a F)
    (w.bounded (mem_mid F)) (fun _ _ => tiny h' _ _)
    (fun c => w.grip c.y c.X) (fun f => w.turns f)

end


omit [SealLaw] in
lemma wake_bound {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    (W : u.Awake F L) :
    ((a.dock F L).price (mid F)).MapBounded
      ((o.dock F L).price (mid F)) (e.pass F L).h :=
  (W.runs.choose_spec (mem_mid F)).bounded.of_iso (DMap.hMk _)

lemma zone_bound [Db.Law] [InkLaw] [S.Pulls] [a.U.CI] [Cache.ScannerLaw] [PricingAPI]
    (h : (a.dock F L).Open) {z w} (hz : z ∈ F.cone.tube) (hw : w ∈ F.cone.tube) :
    ((a.dock F L).price z).MapBounded ((a.dock F L).price w) (𝟭 _) := by
  obtain ⟨σ,_,d,v,k⟩ := h.watch
  have ink := k.inked h.ready (bay_one L)
  obtain ⟨_,mz,dz⟩ := (dash_inked ink (full h) hz).display
  obtain ⟨_,mw,dw⟩ := (dash_inked ink (full h) hw).display
  have c : IsPreconnected (upper (ι := σ)) := by
    apply Convex.isPreconnected
    intro x hx y hy s t ms mt e i
    have p := hx i
    have q := hy i
    change 0 < (s • x i + t • y i).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact convex_Ioi (0:ℝ) p q ms mt e
  have m := model d ⟨_, a.br.good.complete⟩
  obtain ⟨_,q⟩ := Price.exists_close c m.continuousOn mz mw
  exact (dz.close dw q).mapBounded

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
