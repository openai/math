module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Diagram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Banner.Banner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# The skyway comparison of Thom cones
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate Dia CategoryTheory

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {D E : Dia (VI R)} {d : ℤ}

abbrev through {i} (f : D.Hom E i) : (space k a ha D).Hom (space k a ha E) i :=
  Banner.map (hyp k a ha) f

abbrev across {F} {f : D ⟶ᵈ E} (b : ConeView f F) :
    ConeView (through k a ha f) (space k a ha F) :=
  Banner.view (hyp k a ha) b

abbrev ground (D : Dia (VI R)) :
    D.map ((Functor.const _).obj (B k a)) ⟶ᵈ space k a ha D :=
  D.nat (sec k a ha) ≫ᵈ (pair k a ha D).ι

theorem ground_nat {i} (f : D.Hom E i) :
    (through k a ha f).pre (ground k a ha D) =
      f.map ((Functor.const _).obj (B k a)) ≫ᵈ ground k a ha E := by
  rw [ground,ground,← Hom.post_assoc,naturality]
  have e : (through k a ha f).pre (pair k a ha D).ι =
      f.map (Q k a ha) ≫ᵈ (pair k a ha E).ι := Banner.through ..
  rw [show ((through k a ha f).pre _) =
    ((through k a ha f).pre (pair k a ha D).ι).pre (D.nat (sec k a ha)) from by apply Hom.ext; simp,e]
  apply Hom.ext; simp

abbrev foot (R : Type) [CommRing R] := of (⟨0⟩ : VI R)
abbrev footD (R : Type) [CommRing R] (d : ℤ) := (foot R).raise d
abbrev footUp (R : Type) [CommRing R] (d : ℤ) := (foot R).up d

variable (z : D.Intro (-d)) (c : footD R d ⟶ᵈ D)

/-- Express the bare cycle identity after forgetting labels. -/
def Corner (z : D.Intro (-d)) (c : footD R d ⟶ᵈ D) : Prop :=
  (c.mat ()).map Sigma.fst = z.word

lemma sky_sq (p : Corner z c) :
    arrow k a ha z ≫ᵈ (space k a ha D).id =
      ground k a ha (footD R d) ≫ᵈ through k a ha c := by
  rw [show (_ ≫ᵈ through k a ha c) =
    _ ≫ᵈ ground k a ha D from ground_nat k a ha c, arrow, launch,Hom.post_id, Hom.post_assoc]
  apply congrArg (fun u => u ≫ᵈ ground k a ha D)
  apply Hom.ext
  rw [Hom.mat_rez,Hom.mat_seq,mat_up]
  refine (DMat.id_seq (z.atObj (B k a)).mat).trans ?_
  funext i
  rcases i with ⟨⟩
  exact congrArg (fun w : Word D.I => w.map fun j => (⟨j, 𝟙 (B k a)⟩ : Σ _ : D.I, B k a ⟶ B k a)) p.symm

abbrev skyView :=
  across k a ha c.view

abbrev sky (p : Corner z c) : family k a ha z ⟶ᵈ space k a ha c.cone :=
  (arrow k a ha z).view.square (skyView k a ha c) _ _ (sky_sq k a ha z c p)

lemma sky_ι (p : Corner z c) :
    (arrow k a ha z).ι ≫ᵈ sky k a ha z c p = through k a ha c.ι := by
  rw [sky, ConeView.ι_square, Hom.id_post]; rfl

abbrev tipoff : c.cone.Hom (foot R) (1+d) :=
  c.π.seq (footUp R d)

lemma sky_tipoff (p : Corner z c) :
    (through k a ha (tipoff c)).pre (sky k a ha z c p) =
      pin k a ha z ≫ᵈ ground k a ha (foot R) := by
  have e : through k a ha (tipoff c) =
      (skyView k a ha c).π.seq (through k a ha (footUp R d)) :=
    (Banner.seq _ c.π (footUp R d)).symm
  have v : ((skyView k a ha c).π.pre (sky k a ha z c p)) =
      (arrow k a ha z).π ≫ᵈ ground k a ha (footD R d) :=
    ConeView.square_π ..
  have g : (through k a ha (footUp R d)).pre (ground k a ha (footD R d)) =
      (of (B k a)).up d ≫ᵈ ground k a ha (foot R) :=
    ground_nat k a ha _
  rw [e,pin]
  apply Hom.ext
  apply_fun Hom.mat at v g
  simp only [Hom.mat_seq, Hom.mat_pre, Hom.mat_post] at *
  rw [DMat.after v,DMat.seq_assoc,g,DMat.seq_assoc]

open Function

lemma Banner.up {A C : Type*} [Category A] [Category C] {H Q : A ⥤ C} (η : H ⟶ Q)
    (D : Dia A) (d : ℤ) (T : Theory C) :
    Bijective ((Banner.map η (D.up d)).ev T) := by
  have a := congrArg (fun f => (Banner.map η f).ev T) (D.up_down d)
  have b := congrArg (fun f => (Banner.map η f).ev T) (D.down_up d)
  rw [← Banner.rez,← Banner.seq, Banner.id, Hom.ev_rez,Hom.ev_seq,Hom.ev_id] at a b
  have l : LeftInverse ((Banner.map η (D.down d)).ev T) ((Banner.map η (D.up d)).ev T) :=
    DFunLike.congr_fun b
  have r : RightInverse ((Banner.map η (D.down d)).ev T) ((Banner.map η (D.up d)).ev T) :=
    DFunLike.congr_fun a
  exact ⟨l.injective, r.surjective⟩

lemma sky_bij (p : Corner z c) (T : Theory (QP R))
    (h : Bijective ((ground k a ha (foot R)).ev T)) :
    Bijective ((sky k a ha z c p).ev T) := by
  apply ConeView.ev_square_bijective
  · have g : (through k a ha (footUp R d)).pre (ground k a ha (footD R d)) =
        (of (B k a)).up d ≫ᵈ ground k a ha (foot R) :=
      ground_nat k a ha _
    apply_fun (fun f => f.ev T) at g
    rw [Hom.ev_pre,Hom.ev_post ((of _).up d)] at g
    have v : Bijective ((through k a ha (footUp R d)).ev T) := Banner.up ..
    apply (v.of_comp_iff _).mp
    refine Eq.mpr (congrArg (fun f => Bijective f) ?_) (((of (B k a)).ev_up_bijective d T).comp h)
    exact funext (DFunLike.congr_fun g)
  · rw [Hom.ev_id]; exact bijective_id

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
