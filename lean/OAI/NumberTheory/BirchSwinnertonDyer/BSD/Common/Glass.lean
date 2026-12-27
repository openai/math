module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory MarkDivision Function FrameGrid

namespace LiftFile

variable {A : AV ℚ} {r : ℕ}
variable (C : LiftFile A.toGS r)
variable (q : Nat.Primes)

instance sheet_generic_av : ((C.sheet q).G.scheme.bc (frac q)).IsAV :=
  GS.IsAV.of_iso (asIso (C.sheet q).G.generic)

abbrev Swap :=
  (C.sheet q).L.Morphism (C.sheet q).L.flip (𝟙 _) (𝟙 _)

/-- The swap extends over any of the sheets. -/
lemma swap_exists : Nonempty (C.Swap q) := by
  obtain ⟨d,g⟩ := ModelExtension.rigidity (R := LocalInt ℚ_[q]) ℚ_[q]
  have h := g (C.sheet q).G.scheme
  rw [Swap,d.morphism_iff h h h]
  change (C.sheet q).L.line.cl = (C.sheet q).L.flip.line.cl
  apply ModelExtension.unique ℚ_[q]
  exact ((C.sheet q).matchLine.trans (C.swap.bc _)).line_cl.trans
    (C.sheet q).matchLine.flip.line_cl.symm

variable {S K : Type} [CommRing S] [CommRing K] (u : C.Swap q)

lemma swap_compatible (g : ℚ_[q] →+* K) (x) :
    (C.sheet q).matchLine.app g (u.app (g.comp (frac q)) x) =
      C.swap.app (g.comp (adic q)) ((C.sheet q).matchLine.app g x) :=
  ((u.bc _).trans (C.sheet q).matchLine.flip).unique
    ((C.sheet q).matchLine.trans (C.swap.bc _)) rfl rfl g x

lemma swap_marks (i j) :
    u.app _ ((C.integral q).h i j) = (C.integral q).h j i := by
  have hi : Injective (frac q) := IsFractionRing.injective ..
  refine (C.sheet q).send.inj (fun _ _ e => Units.ext (hi (congrArg Units.val e))) ?_ ?_ ?_
  · exact (u.snd_app ..).trans (((C.integral q).snd ..).trans ((C.integral q).fst ..).symm)
  · exact (u.fst_app ..).trans (((C.integral q).fst ..).trans ((C.integral q).snd ..).symm)
  suffices g : ∀ x, (C.sheet q).send.app (u.app _ x) =
      C.swap.app _ ((C.sheet q).send.app x) by
    rw [g,C.match_lift,C.match_lift,C.swap.naturality,C.symmetric]
    rfl
  intro x
  refine Eq.trans ?_ (C.swap_compatible q u (.id ℚ_[q]) ((C.sheet q).L.map (frac q) rfl x))
  exact congrArg ((C.sheet q).matchLine.app _) (u.naturality (frac q) rfl x).symm

abbrev under := Classical.choice (C.swap_exists q)

abbrev ground (f : LocalInt ℚ_[q] →+* S) :=
  (C.sheet q).L.atSeat (C.integral q) f

def glass [IsLocalRing S] (f : LocalInt ℚ_[q] →+* S) : (C.ground q f).Mirror :=
  let d := ModelExtension.rigidity (R := LocalInt ℚ_[q]) ℚ_[q]
  d.choose.mirror (d.choose_spec _) _ (C.under q) (C.swap_marks q _) f

variable (f : LocalInt ℚ_[q] →+* S) (g : ℚ_[q] →+* K)
    (i : S →+* K) (h : i.comp f = g.comp (frac q))

@[instance_reducible]
def promote (h : i.comp f = g.comp (frac q)) :
    (C.ground q f).Arrow (C.M.atSeat C.marks (g.comp (adic q))) where
  unit := Units.map i.toMonoidHom
  g := ((C.sheet q).G.generic.app g).comp ((C.sheet q).G.scheme.map i h)
  f := ((C.sheet q).L.mapHom i h).trans ((C.sheet q).matchLine.grid g)
  maps a b := by
    let y := (C.integral q).h a b
    let z := C.marks.h a b
    change (C.sheet q).matchLine.app g
      ((C.sheet q).L.map i h ((C.sheet q).L.map f rfl y)) =
        C.M.map (g.comp (adic q)) rfl z
    have e := (C.sheet q).matchLine.naturality (f := .id _) g rfl
      ((C.sheet q).L.map (frac q) rfl y)
    refine Eq.trans ?_ (e.trans ?_)
    · apply congrArg
      refine Eq.trans ?_ ((C.sheet q).L.map_map (frac q) rfl g rfl y).symm
      rw [Biext.map_map]
      congr 1
    · refine Eq.trans ?_ (C.M.map_map (adic q) rfl g rfl z)
      exact congrArg (C.M.map g rfl) (C.match_lift q a b)

lemma promote_reflect [IsLocalRing S] [IsLocalRing K] (x) :
    (C.promote q f g i h).f.app ((C.glass q f).reflect x) =
      (C.mirror _).reflect ((C.promote q f g i h).f.app x) :=
  (congrArg ((C.sheet q).matchLine.app g) ((C.under q).naturality i h x).symm).trans
    (C.swap_compatible q _ g _)

lemma promote_comm
    (s : S →+* S) (hs : s.comp f = f)
    (t : K →+* K) (ht : t.comp g = g) (e : i.comp s = t.comp i) (x) :
    (C.promote q f g i h).points (((C.sheet q).L.stepSeat (C.integral q) s hs).points x) =
      (C.M.stepSeat C.marks (f := g.comp (adic q)) (g := g.comp (adic q)) t
        (by rw [← RingHom.comp_assoc,ht])).points ((C.promote q f g i h).points x) := by
  refine BlochPt.ext ?_ (funext fun a => ?_)
  · refine Eq.trans ?_ ((C.sheet q).G.generic.naturality t ht ((C.sheet q).G.scheme.map i h x.base))
    change (C.sheet q).G.generic.app g ((C.sheet q).G.scheme.map i h
      ((C.sheet q).G.scheme.map s hs x.base)) = _
    apply congrArg
    refine Eq.trans ?_ ((C.sheet q).G.scheme.map_map i h t
      (right_whisker _ ht) x.base).symm
    rw [GS.map_map]; congr 2

  · refine Eq.trans ?_ ((C.sheet q).matchLine.naturality t ht
      ((C.sheet q).L.map i h (x.frame a)))
    change (C.sheet q).matchLine.app g ((C.sheet q).L.map i h
      ((C.sheet q).L.map s hs (x.frame a))) = _
    apply congrArg
    refine Eq.trans ?_ ((C.sheet q).L.map_map i h t
      (right_whisker _ ht) (x.frame a)).symm
    rw [Biext.map_map]; congr 2

end LiftFile

namespace Biext

variable {R S K : Type} [CommRing R] [CommRing S] [CommRing K] {G : GS R} {r : ℕ}
    (P : Biext G G) (M : (P.obj (.id _)).Seat r) {f : R →+* S} {g : R →+* K}

lemma step_comm
    (i : S →+* K) (h : i.comp f = g)
    (s : S →+* S) (hs : s.comp f = f)
    (t : K →+* K) (ht : t.comp g = g) (e : i.comp s = t.comp i) (x) :
    (P.stepSeat M i h).points ((P.stepSeat M s hs).points x) =
    (P.stepSeat M t ht).points ((P.stepSeat M i h).points x) := by
  refine BlochPt.ext ?_ (funext fun a => ?_)
  · change G.map i h (G.map s hs x.base) = G.map t ht (G.map i h x.base)
    rw [GS.map_map, GS.map_map]; congr 2
  · change P.map i h (P.map s hs (x.frame a)) = P.map t ht (P.map i h (x.frame a))
    rw [Biext.map_map, Biext.map_map]; congr 2

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
