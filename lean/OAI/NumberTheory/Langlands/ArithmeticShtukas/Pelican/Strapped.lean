module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Wake

/-!
# Straps run with zips
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

open DG.Brand Hall Brine

omit [Serre.Available] in
/-- The zip seen through a leg whose components whisker onto cells. -/
lemma zip_grip {X Y : Pier} {f : Leg X Y} (h : f.Fits)
    {x x' y y'} (e : X.η.ob x ≅ x') (d : Y.η.ob y ≅ y')
    (w : f.a.ob x ≅ y) (v : f.o.ob x' ≅ y')
    (p : atV h.iso.hom x ≫ f.o.h.map e.hom ≫ v.hom =
      Y.η.h.map w.hom ≫ d.hom) :
    Zip Y (tip f x (sig e)) (sig d) (sig w) (sig v) := by
  rw [Zip, tip, ← h.sig_iso, ← sig_vertex,mul_assoc,
    push,push, ← sig_map, ← sig_map, ← sig_trans _ v, ← square]
  exact p.symm


variable {L N : Layout S}
    {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    (W : u.Awake F L) (T : u.Awake F N)

variable [Db.Law] [WakeLaw] [S.Pulls] [a.U.CI] [o.U.CI]

section
variable {X : a.br.Spool} {Y : o.br.Spool}

/-- Signal at an echoed payload. -/
abbrev Echo.signal (v) (k : Echo u X Y) :=
  (PairCell.pair (W := W) v k).signal

lemma zip_boost {d : Wind L N} (h : (Strap.boost d).Ready W T)
    (v) (k : Echo u X Y) :
    Zip T.pier
      (tip ((Strap.boost d).leg W T) ((a.dock F L).cell v X) (k.signal W v))
      (k.signal T (v.enlarge d.roles))
      (sig (h.left.grip v X)) (sig (h.right.grip (W.echo v) Y)) := by
  refine zip_grip h.leg_fits (PairCell.startIso W _ _) (PairCell.startIso T _ _) _ _ ?_
  exact h.step v k.cover


variable [CertLaw] {d : Wind L N} {X' : a.br.Spool} {Y' : o.br.Spool}

lemma zip_lay {p : Echo u X' Y'} (h : (Strap.lay d p.cover).Ready W T)
    (v) (k : Echo u X Y) :
    Zip T.pier
      (tip ((Strap.lay d p.cover).leg W T) ((a.dock F L).cell v X) (k.signal W v))
      ((k.mul p).signal T (v.enlarge d.roles))
      (sig (h.left.grip v X)) (sig (h.right.grip (W.echo v) Y)) := by
  refine zip_grip h.leg_fits (PairCell.startIso W _ _) (PairCell.startIso T _ _) _ _ ?_
  exact h.step v k.cover

lemma zip_insert {D : Oar a.bow F L N} {p : Echo u X' Y'}
    (h : (Strap.insert d D p.cover).Ready W T)
    (v) (k : Echo u X Y) :
    Zip T.pier
      (tip ((Strap.insert d D p.cover).leg W T) ((a.dock F L).cell v X) (k.signal W v))
      ((k.mul p).signal T (D.label d v))
      (sig (h.left.grip v X)) (sig (h.right.grip (W.echo v) Y)) := by
  refine zip_grip h.leg_fits (PairCell.startIso W _ _) (PairCell.startIso T _ _) _ _ ?_
  exact h.step v k.cover

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
