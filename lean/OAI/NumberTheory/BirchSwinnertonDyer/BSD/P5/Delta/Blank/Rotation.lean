module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Move.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.North.Bearing

/-! Rotation and calibrated operators

Earn comparison with the reference placement on any scene, at
any relative shift (also earning every Frobenius power). On a
critical singleton retain a calibrated crystalline basis at
tower level; transport to other singletons. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat

variable {s : Setting} {X : Scene s} {i c d : ℝ}

namespace Blank

/-- Regard the integral object as a supported wallet. -/
abbrev pocket {q : Motif} (A : Blank X q) : s.SA :=
  SWallet.make s.B A.raw (A.id_over.support X.live)

section
variable (A : Blank X (.lead i c)) (B : Blank X (.lead s.k.o d))

/-- Shifted identification to reference. -/
theorem forward (w : ℤ) : s.QEarns X.face (A.turn B (s.hold w + s.via i)) := by
  exact (Move.in_and_out A B w).1

theorem backward (w : ℤ) : s.QEarns X.face (B.turn A (-(s.hold w + s.via i))) := by
  exact (Move.in_and_out A B w).2

lemma ahead : s.QEarns X.face (A.turn B (s.via i)) := by
  simpa only [show s.hold 0 = 0 from rfl, zero_add] using A.forward B 0

lemma back : s.QEarns X.face (B.turn A (-s.via i)) := by
  simpa only [show s.hold 0 = 0 from rfl, zero_add] using A.backward B 0

lemma rotation (w : ℤ) : s.QEarns X.face (B.turn B (s.hold w)) := by
  simpa only [s.via_o, add_zero] using B.forward B w

end

theorem calibration {U : Chest s} (A : Blank U.scene (.lead i c))
    (face : U.face = {i}) (time : U.time i = s.R.b)
    {phi : A.obj ⟶ A.obj} {g : s.J → (A.obj ⟶ A.obj)}
    (p : s.H.map phi = A.turn A (s.hold 1))
    (q : ∀ a, s.H.map (g a) = A.op a) :
    CompassAt s i A.obj phi g := by
  exact North.calibration A face time p q

variable (A : Blank (Desk.reference s.k).scene (.lead s.k.o c))

/-- Tight tower basis with scalar matrices for the earned operators. -/
theorem compass {phi : A.obj ⟶ A.obj} {g : s.J → (A.obj ⟶ A.obj)}
    (p : s.H.map phi = A.turn A (s.hold 1))
    (q : ∀ a, s.H.map (g a) = A.op a) :
    Compass s A.obj phi g := by
  exact A.calibration rfl (Desk.time_ref _) p q

/-! ### Transport as the reference axis varies -/

namespace Transport

abbrev exam (s : Setting) := s.report ⋙ s.H

variable {Y Z : Scene s} {j k e : ℝ} {L : Blank X (.lead i c)}
  {M : Blank Y (.lead j d)} {N : Blank Z (.lead k e)}

/-- Desired test Frobenius (none) or coefficient action. -/
def tone (L : Blank X (.lead i c)) :
    Option s.J → ((exam s).obj L.pocket ⟶ (exam s).obj L.pocket)
  | none => L.turn L (s.hold 1)
  | some t => L.op t

/-- Slide to another placement preserving these operators. -/
def Slide (L : Blank X (.lead i c)) (M : Blank Y (.lead j d)) : Prop :=
  ∃ a : L.pocket ≅ M.pocket, ∀ t,
    tone L t ≫ (exam s).map a.hom = (exam s).map a.hom ≫ tone M t

lemma Slide.trans (h : Slide L M) (g : Slide M N) : Slide L N := by
  obtain ⟨a, f⟩ := h
  obtain ⟨b, f'⟩ := g
  refine ⟨a ≪≫ b, fun t => ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, ← Category.assoc,
    f, Category.assoc, f', Category.assoc]

lemma Slide.symm (h : Slide L M) : Slide M L := by
  obtain ⟨a, f⟩ := h
  refine ⟨a.symm, fun t => ?_⟩
  rw [← cancel_epi ((exam s).map a.hom), ← Category.assoc, ← f, Category.assoc,
    ← Category.assoc ((exam s).map _) _ (tone L t),
    ← Functor.map_comp, Iso.symm_hom, Iso.hom_inv_id, (exam s).map_id,
    Category.comp_id, Category.id_comp]

lemma pockets {I : Finset ℝ} (live : (I : Set ℝ) ⊆ s.k.axes)
    {f : (exam s).obj L.pocket ⟶ (exam s).obj M.pocket}
    (h : s.QEarns I (show s.H.obj L.obj ⟶ s.H.obj M.obj from f)) :
    ∃ g : L.pocket ⟶ M.pocket, (exam s).map g = f :=
  ⟨SWallet.hom h.get (h.over.support live), h.paid⟩

lemma of_iso {I : Finset ℝ} (live : (I : Set ℝ) ⊆ s.k.axes)
    (v : L.metal ≅ M.metal) (h : s.QEarns I v.hom) (h' : s.QEarns I v.inv)
    (law : ∀ t, tone L t ≫ v.hom = v.hom ≫ tone M t) : Slide L M := by
  let w : (exam s).obj L.pocket ≅ (exam s).obj M.pocket := v
  obtain ⟨a, f⟩ := pockets live (f := w.hom) h
  obtain ⟨b, g⟩ := pockets live (f := w.inv) h'
  refine ⟨⟨a, b, (exam s).map_injective ?_, (exam s).map_injective ?_⟩, fun t => ?_⟩
  · rw [Functor.map_comp, f, g, w.hom_inv_id, (exam s).map_id]
  · rw [Functor.map_comp, f, g, w.inv_hom_id, (exam s).map_id]
  · change _ ≫ (exam s).map a = (exam s).map a ≫ _
    rw [f]
    exact law t

lemma give (R : Blank Y (.lead i c)) (inc : X.Inc Y)
    (unit : s.UnitOver Y.face (L.res R)) : Slide L R := by
  have := unit.iso
  refine of_iso Y.live (asIso (L.give R)) (inc.over L R).qEarns unit.earns.q ?_
  rintro (_|t)
  · exact inc.turn L L R R (.hold 1)
  · exact inc.drive L L R R _

lemma move (B : Blank X (.lead s.k.o d)) : Slide L B := by
  refine of_iso X.live (L.swivel B _) (L.ahead B) (L.back B) ?_
  rintro (_|t)
  · change L.turn L _ ≫ L.turn B _ = L.turn B _ ≫ B.turn B _
    rw [turn_turn, turn_turn, add_comm]
  · exact L.op_turn B t _

lemma activate {U D : Chest s} (F : Blank U.scene (.lead i c)) (G : Blank D.scene (.lead i c))
    (sub : U.face ⊆ D.face) (u : ∀ x, U.time x = s.R.b) (g : ∀ x, D.time x = s.R.b) :
    Slide F G :=
  have same x := (g x).trans (u x).symm
  have le : U ≤ D := ⟨sub, fun _ => (same _).le⟩
  give G (Chest.inc le) (Chest.unit le (fun x _ => same x) (fun x _ _ => g x) F G)

lemma slide (h : i ∈ s.k.axes) (B : Blank (Chest.one h).scene (.lead i d)) :
    Slide A B := by
  let D : Chest s :=
    { face := {i, s.k.o}
      live := by simpa [Set.insert_subset_iff] using And.intro h s.k.has
      nonempty := Finset.insert_nonempty ..
      time := fun _ => s.R.b
      pos := fun _ _ => s.R.b_pos }
  have r : (Desk.reference s.k).face ⊆ D.face := Finset.subset_insert ..
  have l : (Chest.one h).face ⊆ D.face := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  let C := D.scene.lead (l B.mem) d
  let O := D.scene.lead (r A.mem) c
  have a := activate A O r Desk.time_ref (fun _ => rfl)
  have b := activate B C l (fun _ => rfl) (fun _ => rfl)
  exact a.trans (b.trans (move O)).symm

lemma conjugate {a : L.pocket ≅ M.pocket}
    (law : ∀ t, tone L t ≫ (exam s).map a.hom = (exam s).map a.hom ≫ tone M t)
    {f : L.pocket ⟶ L.pocket} (t) (h : (exam s).map f = tone L t) :
    (exam s).map (a.inv ≫ f ≫ a.hom) = tone M t := by
  rw [Functor.map_comp, Functor.map_comp, h, law, ← Category.assoc, ← Functor.map_comp,
    a.inv_hom_id, (exam s).map_id, Category.id_comp]

end Transport

/-- Calibrate also after transporting to another axis. -/
theorem moved {phi : A.pocket ⟶ A.pocket} {g : s.J → (A.pocket ⟶ A.pocket)}
    (p : s.H.map (s.report.map phi) = A.turn A (s.hold 1))
    (q : ∀ a, s.H.map (s.report.map (g a)) = A.op a) :
    Moved s A.pocket phi g := by
  intro x h _
  let B := (Chest.one (s := s) h).scene.lead (Finset.mem_singleton_self x) c
  obtain ⟨a, law⟩ := Transport.slide A h B
  refine ⟨B.pocket, a.inv ≫ phi ≫ a.hom, fun t => a.inv ≫ g t ≫ a.hom, a,
    ?_, by rw [Iso.hom_inv_id_assoc], fun t => by rw [Iso.hom_inv_id_assoc]⟩
  exact B.calibration rfl rfl (Transport.conjugate law none p)
    (fun t => Transport.conjugate law (some t) (q t))

end Blank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
