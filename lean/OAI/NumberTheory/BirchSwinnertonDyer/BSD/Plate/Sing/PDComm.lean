module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm

@[expose] public noncomputable section

/-!
# Graded commutativity with supports

The cochain homotopy between cup product and its flip respects supports,
by locality. Thus graded commutativity.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology Filter

variable {X : Type} [TopologicalSpace X]
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R : Type} [CommRing R]
  {F G H : Filter X} {i j : ℤ}

theorem supp_commKWith (p : M →+ N →+ L) (a : Co X M) (b : Co X N) :
    supp (commKWith X p a b) ⊆ supp a ∩ supp b :=
  fun _ h => ⟨fun ha => h (ha.commKWith_left p b), fun hb => h (hb.commKWith_right p a)⟩

theorem supp_commK (a b : Co X R) :
    supp (commK X R a b) ⊆ supp a ∩ supp b :=
  supp_commKWith ..

theorem coe_kCupWith_flip (h : H ≤ F ⊔ G) (p : M →+ N →+ L)
    (a : KCo F M) (b : KCo G N) :
    ((kCupWith h p).flip b a : Co X L) = (cupWith X p).flip b a := by
  induction a using DG.induction with
  | add _ _ hx hy => simp [hx,hy]
  | deg i a ha =>
    have ha' : (Co X M).Deg i a := (kι F M).deg₀ ha
    rw [DG.Pair.flip_right _ ha,DG.Pair.flip_right _ ha',coe_kCupWith,DG.Sub.coe_par]

theorem kCupWith_flip (h : H ≤ F ⊔ G) (p : M →+ N →+ L) :
    (kCupWith (h.trans_eq (sup_comm ..)) p.flip).H.flip = (kCupWith h p).H := by
  symm
  rw [← DG.Pair.H_flip]
  ext a b
  obtain ⟨a,ha,rfl⟩ := (KCo F M).exists_cl a
  obtain ⟨b,hb,rfl⟩ := (KCo G N).exists_cl b
  have da : (Co X M).d a = 0 := (kι F M).cycle ha
  have db : (Co X N).d b = 0 := (kι G N).cycle hb
  rw [DG.Pair.H_cl,DG.Pair.H_cl,DG.cl_eq]
  refine ⟨⟨commKWith X p a b,?_⟩,Subtype.ext ?_⟩
  · exact h (eventually_sup.mpr ⟨(kEventually a).mono fun _ h => h.commKWith_left p _,
      (kEventually b).mono fun _ h => h.commKWith_right p _⟩)
  · simp [coe_kCupWith_flip,commKWith_homotopy,da,db]

theorem kLeftWith_flip (F : Filter X) (p : M →+ N →+ L) :
    (kLeftWith F p.flip).H.flip = (kRightWith F p).H := by
  ext a b
  obtain ⟨b,rfl⟩ := (kι_QI (X := X) rfl N).2 b
  induction b using DG.induction with
  | add _ _ hx hy => simp [hx,hy]
  | deg i b hb =>
    rw [DG.Pair.flip_right _ ((kι _ _).H.deg₀ hb),kLeftWith_kι_H,kRightWith_kι_H,
      ← DG.Pair.flip_right _ hb, kCupWith_flip _ p]

theorem kRightWith_flip (F : Filter X) (p : M →+ N →+ L) :
    (kRightWith F p.flip).H.flip = (kLeftWith F p).H := by
  rw [← kLeftWith_flip,DG.Pair.flip_flip]; rfl

private theorem flip_mul : (AddMonoidHom.mul (R := R)).flip = .mul := by
  ext; exact mul_comm ..

theorem kCup_flip (h : H ≤ F ⊔ G) (R : Type) [CommRing R] :
    (kCup (h.trans_eq (sup_comm ..)) R).H.flip = (kCup h R).H := by
  simpa [kCup,flip_mul] using kCupWith_flip h (AddMonoidHom.mul (R := R))

@[simp] theorem kLeft_flip (F : Filter X) (R : Type) [CommRing R] :
    (kLeft F R).H.flip = (kRight F R).H := by
  simpa [kRight,kLeft,flip_mul] using kLeftWith_flip F (AddMonoidHom.mul (R := R))

@[simp] theorem kRight_flip (F : Filter X) (R : Type) [CommRing R] :
    (kRight F R).H.flip = (kLeft F R).H := by
  simpa [kRight,kLeft,flip_mul] using kRightWith_flip F (AddMonoidHom.mul (R := R))

theorem kCupWith_comm_left (h : H ≤ F ⊔ G) (p : M →+ N →+ L) {a}
    (ha : (KCo F M).H.Deg i a) (b) :
    (kCupWith h p).H a b =
      (kCupWith (h.trans_eq (sup_comm ..)) p.flip).H ((KCo G N).H.par i b) a := by
  rw [← DG.Pair.flip_left _ ha, kCupWith_flip h]

theorem kCupWith_comm_right (h : H ≤ F ⊔ G) (p : M →+ N →+ L) {b}
    (a) (hb : (KCo G N).H.Deg j b) :
    (kCupWith h p).H a b =
      (kCupWith (h.trans_eq (sup_comm ..)) p.flip).H b ((KCo F M).H.par j a) := by
  rw [← DG.Pair.flip_right _ hb, kCupWith_flip h]

theorem kCupWith_comm (h : H ≤ F ⊔ G) (p : M →+ N →+ L) {a} {b}
    (ha : (KCo F M).H.Deg i a) (hb : (KCo G N).H.Deg j b) :
    (kCupWith h p).H a b =
      tw (i*j) ((kCupWith (h.trans_eq (sup_comm ..)) p.flip).H b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, kCupWith_flip h]

theorem kCup_comm_left (h : H ≤ F ⊔ G) {a}
    (ha : (KCo F R).H.Deg i a) (b) :
    (kCup h R).H a b =
      (kCup (h.trans_eq (sup_comm ..)) R).H ((KCo G R).H.par i b) a := by
  rw [← DG.Pair.flip_left _ ha, kCup_flip h]

theorem kCup_comm_right (h : H ≤ F ⊔ G) {b}
    (a) (hb : (KCo G R).H.Deg j b) :
    (kCup h R).H a b =
      (kCup (h.trans_eq (sup_comm ..)) R).H b ((KCo F R).H.par j a) := by
  rw [← DG.Pair.flip_right _ hb, kCup_flip h]

theorem kCup_comm (h : H ≤ F ⊔ G) {a} {b}
    (ha : (KCo F R).H.Deg i a) (hb : (KCo G R).H.Deg j b) :
    (kCup h R).H a b =
      tw (i*j) ((kCup (h.trans_eq (sup_comm ..)) R).H b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, kCup_flip h]

theorem kLeftWith_comm_left (p : M →+ N →+ L) {a}
    (ha : (Betti X M).Deg i a) (b) :
    (kLeftWith F p).H a b =
      (kRightWith F p.flip).H ((KCo F N).H.par i b) a := by
  rw [← DG.Pair.flip_left _ ha, kRightWith_flip]

theorem kLeftWith_comm_right (p : M →+ N →+ L) {b}
    (a) (hb : (KCo F N).H.Deg j b) :
    (kLeftWith F p).H a b =
      (kRightWith F p.flip).H b ((Betti X M).par j a) := by
  rw [← DG.Pair.flip_right _ hb, kRightWith_flip]

theorem kLeftWith_comm (p : M →+ N →+ L) {a} {b}
    (ha : (Betti X M).Deg i a) (hb : (KCo F N).H.Deg j b) :
    (kLeftWith F p).H a b =
      tw (i*j) ((kRightWith F p.flip).H b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, kRightWith_flip]

theorem kLeft_comm_left {a}
    (ha : (Betti X R).Deg i a) (b) :
    (kLeft F R).H a b =
      (kRight F R).H ((KCo F R).H.par i b) a := by
  rw [← DG.Pair.flip_left _ ha, kRight_flip]

theorem kLeft_comm_right {b}
    (a) (hb : (KCo F R).H.Deg j b) :
    (kLeft F R).H a b =
      (kRight F R).H b ((Betti X R).par j a) := by
  rw [← DG.Pair.flip_right _ hb, kRight_flip]

theorem kLeft_comm {a} {b}
    (ha : (Betti X R).Deg i a) (hb : (KCo F R).H.Deg j b) :
    (kLeft F R).H a b =
      tw (i*j) ((kRight F R).H b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, kRight_flip]

theorem kRightWith_comm_left (p : M →+ N →+ L) {a}
    (ha : (KCo F M).H.Deg i a) (b) :
    (kRightWith F p).H a b =
      (kLeftWith F p.flip).H ((Betti X N).par i b) a := by
  rw [← DG.Pair.flip_left _ ha, kLeftWith_flip]

theorem kRightWith_comm_right (p : M →+ N →+ L) {b}
    (a) (hb : (Betti X N).Deg j b) :
    (kRightWith F p).H a b =
      (kLeftWith F p.flip).H b ((KCo F M).H.par j a) := by
  rw [← DG.Pair.flip_right _ hb, kLeftWith_flip]

theorem kRightWith_comm (p : M →+ N →+ L) {a} {b}
    (ha : (KCo F M).H.Deg i a) (hb : (Betti X N).Deg j b) :
    (kRightWith F p).H a b =
      tw (i*j) ((kLeftWith F p.flip).H b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, kLeftWith_flip]

theorem kRight_comm_left {a}
    (ha : (KCo F R).H.Deg i a) (b) :
    (kRight F R).H a b =
      (kLeft F R).H ((Betti X R).par i b) a := by
  rw [← DG.Pair.flip_left _ ha, kLeft_flip]

theorem kRight_comm_right {b}
    (a) (hb : (Betti X R).Deg j b) :
    (kRight F R).H a b =
      (kLeft F R).H b ((KCo F R).H.par j a) := by
  rw [← DG.Pair.flip_right _ hb, kLeft_flip]

theorem kRight_comm {a} {b}
    (ha : (KCo F R).H.Deg i a) (hb : (Betti X R).Deg j b) :
    (kRight F R).H a b =
      tw (i*j) ((kLeft F R).H b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, kLeft_flip]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
