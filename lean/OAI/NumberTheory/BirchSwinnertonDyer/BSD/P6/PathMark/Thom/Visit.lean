module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Skyway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.OfWord

/-!
# Visiting the fiber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate

open CategoryTheory Dia

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable (x : R →+* Qbar)

abbrev vista (D : Dia (VI R)) := fiber x (space k a ha D)

variable {D E F : Dia (VI R)} {d e : ℤ}

abbrev visit (f : D.Hom E d) :
    (vista k a ha x E).Hom (vista k a ha x D) d :=
  side x (through k a ha f)

variable (f : D.Hom E d)

private abbrev T (x : R →+* Qbar) := (Sing ℚ).pre (QP.ptFunctor (arch x))

theorem visit_seq (g : E.Hom F e) (z) :
    visit k a ha x (f.seq g) z =
      visit k a ha x f (visit k a ha x g z) := by
  unfold visit through
  rw [← Banner.seq]
  exact DFunLike.congr_fun (Dia.Hom.ev_seq (through k a ha f) (through k a ha g) (T x)) z

theorem visit_rez (e : ℤ) (h : d = e) (z) :
    visit k a ha x (f.rez e h) z = visit k a ha x f z := by
  subst e; rfl

theorem visit_pre (g : F ⟶ᵈ D) (z) :
    visit k a ha x (f.pre g) z = visit k a ha x g (visit k a ha x f z) := by
  rw [Dia.Hom.pre,visit_rez,visit_seq]

theorem visit_post (g : E ⟶ᵈ F) (z) :
    visit k a ha x (f ≫ᵈ g) z = visit k a ha x f (visit k a ha x g z) := by
  rw [Dia.Hom.post,visit_rez,visit_seq]

theorem visit_id (D : Dia (VI R)) (z) :
    visit k a ha x D.id z = z := by
  unfold visit through
  rw [Banner.id]
  exact DFunLike.congr_fun (Dia.Hom.ev_id (space k a ha D) (T x)) z

theorem visit_add (g : D.Hom E d) (z) :
    visit k a ha x (f + g) z = visit k a ha x f z + visit k a ha x g z := by
  unfold visit through
  rw [← Banner.add]
  exact DFunLike.congr_fun (Dia.Hom.ev_add (through k a ha f) (through k a ha g) (T x)) z

def visitAt (D E : Dia (VI R)) (d) (z : vista k a ha x E) : D.Hom E d →+ vista k a ha x D :=
  AddMonoidHom.mk' (fun f => visit k a ha x f z) (fun _ _ => visit_add ..)

theorem visit_zero (D E : Dia (VI R)) (d) (z) :
    visit k a ha x (0 : D.Hom E d) z = 0 :=
  map_zero (visitAt ..)

theorem visit_consts {u v : VI R} (f : of u ⟶ᵈ of v)
    {z} {r} (h : ∀ g : u ⟶ v, visit k a ha x (ofHom g) z = r) :
    visit k a ha x f z = ((f.mat ()).run (fun _ => 1) : ℤ) • r := by
  obtain ⟨w,rfl⟩ := ofWord.surjective f
  change visitAt k a ha x _ _ _ z (ofWord w) = (w.run (fun _ => (1 : ℤ))) • _
  induction w using Word.induction_on with
  | single g => rw [Word.run_single,one_smul]; exact h g
  | zero => simp
  | add _ _ i j => simp [i,j,add_smul]
  | neg _ i => simp [i]

theorem visit_cone {f : D ⟶ᵈ E} (b : ConeView f F) :
    DG.LES (visit k a ha x f) (visit k a ha x b.π) (visit k a ha x b.ι) :=
  (across k a ha b).les (T x)

theorem visit_ses {f : D ⟶ᵈ E} {g : E ⟶ᵈ F} (s : SES f g) :
    ∃ h : (vista k a ha x D).Hom (vista k a ha x F) 1,
      DG.LES (visit k a ha x g) (visit k a ha x f) h :=
  ⟨_,(Banner.ses (hyp k a ha) s).les (T x)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
