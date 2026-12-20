module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.LawEt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBLaurent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.HC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.End
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.High
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBEtale

/-! # Local laws on the Laurent line -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable (p : ℕ) [Fact p.Prime]

lemma seed_id : Seed (RingHom.id (G p)) := pbG p

lemma seed_end (v : Bool) : Seed (ι v : G p →+* L p) :=
  pbL p v

lemma seed_geo : Seed (cG p) := by
  simpa [Seed,cG,Gmap_T] using pbGg p

variable {p}

lemma locus_sp {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {s : G p →+* R} (h : Seed s) : Locus (Sp.map s) where
  noeth := inferInstance
  regular x := by
    let point : PrimeSpectrum R := x
    let : Algebra R ((structurePresheafInCommRingCat R).stalk point) :=
      (StructureSheaf.toStalk R point).hom.toAlgebra
    exact .of_ringEquiv (StructureSheaf.stalkIso R point).toRingEquiv
  rooted x := by simpa [Seed,mark] using h.stalk x


lemma locusU : Locus (𝟙 (Sp (G p))) := by
  have := laurent_pid (ZMod p)
  simpa using locus_sp (seed_id p)

lemma locusL (v : Bool) : Locus (tip p v).hom :=
  locus_sp (seed_end p v)

lemma locusG : Locus (Sp.map (cG p)) :=
  have := laurent_pid (k p)
  locus_sp (seed_geo p)

namespace Law

variable {A B D E : Album p} (f : Law A B) (g : Law B D)

def pocket : A.gp.pocket.Hom B.gp.pocket where
  U := f.et locusU
  L v := f.et (locusL v)
  res v := f.pull locusU (locusL v) _ (Category.comp_id _)

lemma joint (f f' : Law A B)
    (e : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
      (h : Seed s) (a : A.val s), f.act h a = f'.act h a) :
    f.pocket = f'.pocket :=
  Pocket.Hom.ext (et_eq _ _ e locusU) (fun v => et_eq _ _ e (locusL v))

lemma Short.pocket {f : Law A B} {g : Law B D} (e : Short f g) :
    Pocket.ShortExact f.pocket g.pocket :=
  ⟨e.et locusU, fun v => e.et (locusL v)⟩

lemma Four.pocket {f : Law A B} {g : Law B D} {k : Law D E} (e : Four f g k) :
    Pocket.ExactFour f.pocket g.pocket k.pocket :=
  ⟨e.et locusU, fun v => e.et (locusL v)⟩

abbrev compact (i : ℤ) : HC A.gp i →+ HC B.gp i :=
  hc f.pocket i

lemma compact_joint (f f' : Law A B)
    (e : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
      (h : Seed s) (a : A.val s), f.act h a = f'.act h a) (i : ℤ) :
    f.compact i = f'.compact i :=
  congrArg (hc · i) (joint f f' e)

lemma compact_comp (i : ℤ) :
    (g.comp f).compact i = (g.compact i).comp (f.compact i) :=
  hc_comp g.pocket f.pocket

lemma compact_add (f' : Law A B) (i : ℤ) :
    (f.add f').compact i = f.compact i + f'.compact i := by
  change hc (f.pocket + f'.pocket) _ = _
  rw [hc, Pocket.Hom.add_C, Cx.Hom.add_H]

lemma compact_zero (i : ℤ) :
    (zero A B).compact i = 0 :=
  by change hc (0 : A.gp.pocket.Hom B.gp.pocket) _ = _; simp [hc]

lemma compact_id (i : ℤ) :
    (id A).compact i = AddMonoidHom.id _ := hc_id


end Law

variable {A B : Album p}

namespace Album

def tails (A : Album p) :
    (∀ v, A.val (ι v : G p →+* L p)) →+ HC A.gp 1 :=
  A.gp.endPair.comp (AddEquiv.piCongrRight fun v => (A.code (ι v)).symm).toAddMonoidHom

lemma tails_def (a : ∀ v, A.val (ι v : G p →+* L p)) :
    A.tails a = A.gp.endPair (fun v => (A.code _).symm (a v)) := rfl

lemma surjective_tails (h : Subsingleton (A.gp.pocket.U.H 1)) :
    Surjective A.tails :=
  (A.gp.surjective_endPair h).comp
    (AddEquiv.piCongrRight fun v => (A.code (ι v : G p →+* L p)).symm).surjective

end Album

lemma Law.compact_tails (f : Law A B) (a : ∀ v, A.val (ι v : G p →+* L p)) :
    f.compact 1 (A.tails a) = B.tails (fun v => f.act (seed_end p v) (a v)) := by
  rw [Album.tails_def, Album.tails_def]
  exact AGp.endPair_map_of_sections f.pocket _ _ fun v =>
    f.section_local _ (seed_end p v) (locusL v) (a v)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
