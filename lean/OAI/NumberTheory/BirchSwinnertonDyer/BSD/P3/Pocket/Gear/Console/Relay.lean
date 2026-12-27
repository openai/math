module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Horn

/-!
# Transferring through a monochrome connector

Relink is on the actual principal system: root change includes a
coefficient turn. If this turn is constant on the receiving colour,
the guarded finite-depth transfer is directly calibrated. At a
fixed root we obtain in particular compatibility with all hres's.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Console

open _root_.CategoryTheory CategoryTheory Limits Common Raw SharedCat FM P4 P2 Stars

variable {g : Gear} (c : g.Console)
    {a b : g.slot} {d e : ℝ}

abbrev RouteOK (a b : g.slot) (d e : ℝ) :=
  c.B.Voyage g.D a.val b.val (ticket g.S d) (ticket g.S e)

/-- The calibrated H¹ transfer *before* applying the colour turn. -/
abbrev cross (v : c.RouteOK a b d e) : c.box a d ⟶ c.box b e :=
  (firstCo ..).map (v.push g.M.ab)

private abbrev slide (a b : g.slot) (l : a.val ≤ b.val) :
    g.principal a ⟶ g.principal b :=
  (moveY (a := a) (b := b) (le_refl g.D) l).app g.M.ab

private lemma over (v : c.RouteOK a b d e) :
    c.horn (a:=a) v.src d ≫ c.cross v = slide a b v.sub ≫ c.horn v.tgt e :=
  v.src.tone_shift g.M.ab v.tgt (supp g d) (supp g e) v
    (((Pass.ofWheel le_rfl v.sub).integral _).mono (Set.empty_subset _))

private lemma turn (i : ℝ) (hi : i ∈ b.val.face) (x : Paint) :
    (Route.refl g.station).turn b.val.face i b.val.root x =
      g.M.spin (GalS.proj ℚ g.S ((x i * (x b.val.root)⁻¹)⁻¹)) := by
  rw [Route.turn_tags _ hi b.val.root_mem (ratGlob_tags g.S _ x),Route.refl_ab,Category.id_comp,
    mul_inv_rev,inv_inv,map_mul,map_inv,FRep.spin_mul]
  rfl

private lemma fixed (l : a.val ≤ b.val) (n : a.val.root ≠ b.val.root)
    (h : Alone g.S g.M (b.val.spoke a.val.root)) :
    ∃ f : g.M.ab ⟶ g.M.ab,
      g.actual.map (show a ⟶ b from homOfLE l) =
        slide a b l ≫ (g.D.Y b).map f := by
  obtain ⟨f,t⟩ := h
  refine ⟨f,(g.station.systemY_map rfl g.D a b _).trans (congrArg _ ?_)⟩
  have m := l.1 a.val.root_mem
  exact ((g.D.venueY g.S).act_ext b
    ((Route.refl g.station).label_turn m b.val.root_mem) (.const f)
    (fun x good => (turn (b:=b) _ m x).trans (t _ (good _ ⟨m,n⟩)))).trans
      ((g.D.venueY g.S).act_const b f)

private lemma cross_same (v : c.RouteOK a b d e) (r : a.val.root = b.val.root) (y) :
    pap (c.horn v.tgt e) (relink a b v.sub y) =
      pap (c.cross v) (pap (c.horn v.src d) y) := by
  unfold relink
  rw [← pap_comp, ← pap_comp, c.over v]
  exact pap_congr (congrArg (· ≫ _) (g.station.systemY_map_root rfl g.D a b _ r)) y

lemma silent_cross (v : c.RouteOK a b d e)
    (h : a.val.root ≠ b.val.root → Alone g.S g.M (b.val.spoke a.val.root))
    (y) (z : pap (c.cross v) (pap (c.horn v.src d) y) = 0) :
    pap (c.horn v.tgt e) (relink a b v.sub y) = 0 := by
  by_cases r : a.val.root = b.val.root
  · exact (c.cross_same v r _).trans z
  obtain ⟨f,t⟩ := fixed (a:=a) (b:=b) v.sub r (h r)
  have coeff : (g.D.Y b).map f ≫ c.horn v.tgt e =
      c.horn v.tgt e ≫ (firstCo ..).map ((c.upper b e).pageMap (c.B.change f)) :=
    (v.tgt.tone_coeff f (supp g e) ((g.D.coeff_fits _ _).integral _)).symm
  unfold relink
  rw [← pap_comp,t,Category.assoc,coeff,← Category.assoc,← c.over v,pap_comp,pap_comp,z,map_zero]

lemma route_same (h : c.Cased a) (k : c.Cased b) (l : a.val ≤ b.val)
    (r : a.val.root = b.val.root) (ge : e ≤ d) :
    c.RouteOK a b d e :=
  ⟨h,k,l,fun m => (Aster.buys_same r).mpr (ticket_le _ ge m)⟩

lemma carries (h : c.Cased a) (k : c.Cased b) (l : a.val ≤ b.val)
    (r : a.val.root = b.val.root) (ge : e ≤ d)
    (u : c.upper a d ≤ c.upper b e) (y) :
    pap (c.horn k e) (relink a b l y) =
      pap ((firstCo ..).map (Folio.sends c.air u).fwd) (pap (c.horn h d) y) := by
  have v := c.route_same h k l r ge
  rw [← v.push_eq g.M.ab (Folio.sends c.air u)]
  exact c.cross_same v r y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Console
