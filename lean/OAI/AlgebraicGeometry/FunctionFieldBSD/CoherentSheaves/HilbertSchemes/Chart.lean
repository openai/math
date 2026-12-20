module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Detect
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface

/-! # Coefficient chart equations -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.HilbertProof

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X : SchFT A} {Y : SchFT R} {p : R →+* A} {i : X.X ⟶ Y.X}

structure Chart {R : Type} [CommRing R] (Y : SchFT R) where
  L : Y.X.Line
  m : ℕ
  n : ℕ
  s : Fin m → S Y.π L
  t : Fin n → S Y.π L

namespace Chart
variable (d : Chart Y)

abbrev P := MvPolynomial (Fin d.m × Fin d.n) R

def f : R →+* d.P := MvPolynomial.C

def coeff (i : Fin d.m) (j : Fin d.n) : d.P := MvPolynomial.X (i,j)

lemma finiteType : d.f.FiniteType := by
  change (algebraMap R d.P).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

variable {W : Scheme.{0}}

def eqn (j : W ⟶ Y.X) (r : W ⟶ Sp d.P) (l : Fin d.m) : W.Raw :=
  j.rawMap (S.raw (d.s l)) -
    ∑ h, r.spCoord (d.coeff l h) * j.rawMap (S.raw (d.t h))

lemma eqn_sections (j : W ⟶ Y.X) (π : W ⟶ Sp A)
    (x : d.P →+* A) (l : Fin d.m) :
    d.eqn j (π ≫ Sp.map x) l =
      S.raw (S.pull (q := π) j rfl (d.s l) -
        ∑ h, x (d.coeff l h) • S.pull j rfl (d.t h)) := by
  simp only [eqn, Scheme.Hom.spCoord_comp_map, map_sub, map_sum, S.raw_smul, S.raw_pull]

lemma natural {V : Scheme.{0}} (g : V ⟶ W) (j : W ⟶ Y.X)
    (r : W ⟶ Sp d.P) (l : Fin d.m) :
    d.eqn (g ≫ j) (g ≫ r) l = g.rawMap (d.eqn j r l) := by
  simp [eqn, Scheme.Hom.comp_rawMap, Scheme.Hom.comp_spCoord]

/-- Solves the equations over point x. -/
@[mk_iff] structure Sat (x : d.P →+* A) (π : W ⟶ Sp A) (j : W ⟶ Y.X) : Prop where
  sq : j ≫ Y.π = π ≫ Sp.map (x.comp d.f)
  zero (l) : d.eqn j (π ≫ Sp.map x) l = 0

lemma sat_move {x : d.P →+* A} {y : d.P →+* B} {u : A →+* B}
    (e : u.comp x = y) (π : W ⟶ Sp B) (j : W ⟶ Y.X) :
    d.Sat x (π ≫ Sp.map u) j ↔ d.Sat y π j := by
  subst y
  simp only [sat_iff, Sp.map_comp, Category.assoc]

lemma Sat.pre {d : Chart Y} {x : d.P →+* A} {π : W ⟶ Sp A} {j : W ⟶ Y.X}
    (s : d.Sat x π j) {V : Scheme.{0}} (g : V ⟶ W) :
    d.Sat x (g ≫ π) (g ≫ j) where
  sq := by rw [Category.assoc, s.sq, Category.assoc]
  zero l := by rw [Category.assoc, d.natural, s.zero, map_zero]

/-- Exhibits the zero locus, and is projective. -/
structure Cut (x : d.P →+* A) {Z : SchFT A} (j : Z.X ⟶ Y.X) : Prop where
  sat : d.Sat x Z.π j
  ext {V : Scheme.{0}} {g h : V ⟶ Z.X} : g ≫ j = h ≫ j → g ≫ Z.π = h ≫ Z.π → g = h
  fac {V : Scheme.{0}} {π : V ⟶ Sp A} {k : V ⟶ Y.X} :
    d.Sat x π k → ∃ g, g ≫ j = k ∧ g ≫ Z.π = π
  proj : IsProjective Z.π

lemma Cut.cart {d : Chart Y} {x : d.P →+* A} {y : d.P →+* B}
    {U : SchFT A} {V : SchFT B} {j : U.X ⟶ Y.X} {k : V.X ⟶ Y.X}
    (c : d.Cut x j) (c' : d.Cut y k) (u : A →+* B) (e : u.comp x = y) :
    ∃ f : SFT.Cart (Sp.map u) V U, f.hom ≫ j = k := by
  obtain ⟨g,hg,gw⟩ := c.fac ((d.sat_move e _ _).mpr c'.sat)
  have pb : IsPullback g V.π U.π (Sp.map u) := by
    refine IsPullback.mk' gw (fun _ _ _ e h =>
      c'.ext (by rw [← hg, ← Category.assoc, e, Category.assoc]) h) ?_
    intro W a b w
    have s := c.sat.pre a
    rw [w, d.sat_move e] at s
    obtain ⟨h,hh,hb⟩ := c'.fac s
    refine ⟨h,c.ext ?_ ?_,hb⟩
    · rw [Category.assoc, hg, hh]
    · rw [Category.assoc, gw, ← Category.assoc, hb, w]
  exact ⟨⟨g,pb⟩,hg⟩

variable [IsProjective Y.π]

lemma exists_cut_embedded (x : d.P →+* A) {Y' : SchFT A}
    (g : SFT.Cart (Sp.map (x.comp d.f)) Y' Y) :
    ∃ (Z : SchFT A) (e : Z ⟶ Y'), IsClosedImmersion e.hom ∧
      d.Cut x (e.hom ≫ g.hom) := by
  have reg (l) : (g.hom.lineMap d.L).Reg
      (d.eqn g.hom (Y'.π ≫ Sp.map x) l) := by
    rw [d.eqn_sections]
    exact S.reg _
  choose Z j hyp using fun l => (reg l).exists_isHypersurface
  let I := ⨆ l, (j l).ker
  have criterion {W : Scheme.{0}} (k : W ⟶ Y'.X) :
      I ≤ k.ker ↔ ∀ l, d.eqn (k ≫ g.hom) ((k ≫ Y'.π) ≫ Sp.map x) l = 0 := by
    refine iSup_le_iff.trans (forall_congr' fun l => ?_)
    rw [(hyp l).le_ker_iff, Category.assoc, d.natural]
  have := IsProjective.of_isPullback g.pb inferInstance
  have : IsSFT (I.subschemeι ≫ Y'.π) := .mk
  have := IsProjective.of_isClosedImmersion I.subschemeι
  let Z₀ : SchFT A := ⟨_, I.subschemeι ≫ Y'.π⟩
  refine ⟨Z₀, ⟨I.subschemeι,rfl⟩, inferInstanceAs (IsClosedImmersion I.subschemeι), ?_⟩
  change d.Cut x (Z := Z₀) (I.subschemeι ≫ g.hom)
  refine ⟨⟨?_, (criterion _).mp I.ker_subschemeι.ge⟩, ?_, ?_, IsProjective.comp ..⟩
  · rw [Category.assoc, g.over, ← Category.assoc]
  · intro W a b e h
    rw [← cancel_mono I.subschemeι]
    apply g.pb.hom_ext
    · rw [Category.assoc, e, Category.assoc]
    · rw [Category.assoc, Category.assoc]; exact h
  · intro W π k hs
    let a := g.pb.lift k π hs.sq
    have le : I.subschemeι.ker ≤ a.ker := by
      rw [I.ker_subschemeι, criterion]
      unfold a
      rw [g.pb.lift_fst, g.pb.lift_snd]
      exact hs.zero
    refine ⟨IsClosedImmersion.lift _ _ le, ?_, ?_⟩
    · rw [← Category.assoc, IsClosedImmersion.lift_fac]
      exact g.pb.lift_fst ..
    · change _ ≫ I.subschemeι ≫ Y'.π = _
      rw [← Category.assoc, IsClosedImmersion.lift_fac]
      exact g.pb.lift_snd ..

lemma exists_cut (x : d.P →+* A) :
    ∃ (Z : SchFT A) (j : Z.X ⟶ Y.X), d.Cut x j := by
  obtain ⟨Z,e,-,cut⟩ := d.exists_cut_embedded x (Y.cart _)
  exact ⟨_,_,cut⟩

end Chart
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.HilbertProof
