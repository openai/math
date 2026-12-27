module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.DetGrid
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex SharedCat Filter BSDSpec.Volumes

variable {I : Type} [AddCommGroup I] [One I]
variable {R : Type*} [Category* R] [Abelian R] {P : ObjectProperty R}
variable {C D E : CochainComplex R I} {f : C ⟶ D}

open FM Preadditive

section
variable {X Y Z A V B : R}

private lemma ex {a : X ⟶ Y} {b : Y ⟶ Z} (s : ExactPair a b)
    (y) (hy : ap b y = 0) : ∃ x, ap a x = y :=
  (exact_mk_iff ..).mp s.exact y hy

/-- Missing row in a flag calculation, companion to
`ObjectProperty.SES.flag₁`, `flag₃` (`OAI/NumberTheory/BirchSwinnertonDyer/DetGrid.lean`). -/
lemma flag₂ {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z}
    {q : Y ⟶ A} {p : Z ⟶ V} {a : A ⟶ V}
    {b : V ⟶ B} {r : Z ⟶ B}
    (s : IsSES i q) (u : IsSES k p) (v : IsSES a b)
    (h : i ≫ j = k) (g : q ≫ a = j ≫ p) (hr : p ≫ b = r) :
    IsSES j r := by
  subst r
  have := s.epi
  have := u.epi
  have := v.epi
  have := v.mono
  have := u.mono
  refine ⟨⟨?_, (exact_mk_iff ..).mpr (fun z hz => ?_)⟩, ?_, inferInstance⟩
  · rw [← Category.assoc, ← g, Category.assoc, v.zero, comp_zero]
  · obtain ⟨w, hw⟩ := ex v.toExactPair (ap p z) (by rwa [← ap_comp])
    obtain ⟨y, rfl⟩ := surjective_ap q w
    rw [← ap_comp, g, ap_comp] at hw
    obtain ⟨x, hx⟩ := ex u.toExactPair (z - ap j y) (by rw [map_sub, hw, sub_self])
    exact ⟨ap i x + y, by rw [map_add, ← ap_comp, h, hx, sub_add_cancel]⟩
  · rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := ex s.toExactPair y (injective_ap a
      (by rw [← ap_comp, g, ap_comp, hy, map_zero, map_zero]))
    have : x = 0 := injective_ap k (by rwa [map_zero, ← h, ap_comp])
    rw [this, map_zero]

end

namespace Frame

variable (w : Frame P f E) (i : I)

abbrev M := D.X i ⊞ w.x.Z (i+1)

def A : w.M i ⟶ E.X i :=
  biprod.desc (w.u i) (w.x.z (i+1) ≫ w.t i)

abbrev N : E.X i ⟶ w.x.B (i+1+1) :=
  w.v i ≫ w.x.p (i+1)

def r : w.M i ⟶ w.y.Z (i+1) :=
  biprod.desc (w.y.p i ≫ w.y.j _) (w.g (i+1))

@[reassoc] lemma inl_A : biprod.inl ≫ w.A i = w.u i :=
  biprod.inl_desc ..

@[reassoc] lemma A_v :
    biprod.snd ≫ w.x.z _ = w.A i ≫ w.v i := by
  ext <;> simp [A, w.tv, (w.ses _).zero]

lemma ses_A : IsSES (w.A i) (w.N i) := by
  have s := (⊤ : ObjectProperty R).ses_inl' (X := D.X i) (Y := w.x.Z (i+1))
    trivial trivial trivial
  exact flag₂ s.shortExact.ses (w.ses i) (w.x.outer _).shortExact.ses
    (w.inl_A i) (w.A_v i) rfl

instance : Mono (w.A i) := (w.ses_A i).mono

@[reassoc] lemma inl_r :
    biprod.inl ≫ w.r i = w.y.p i ≫ w.y.j _ :=
  biprod.inl_desc ..

@[reassoc] lemma A_d :
    w.A i ≫ E.d i (i+1) = w.r i ≫ w.y.z _ ≫ w.u _ := by
  ext
  · rw [w.inl_A_assoc, w.inl_r_assoc, w.ud, w.y.fac_assoc]
  · simp [A, r, w.td, comp_add, w.x.zd_assoc, w.gz_assoc]

abbrev foot : w.x.Z i ⟶ w.y.H i :=
  w.x.q i ≫ w.h i

lemma r_q :
    biprod.snd ≫ w.foot _ = w.r i ≫ w.y.q _ := by
  ext <;> simp [r, foot, (w.y.inner _).zero, w.gq]

def e : w.z.Z i ⟶ w.M i :=
  (w.ses_A i).lift (w.z.z i) (by
    rw [← cancel_mono (w.x.j _ ≫ w.x.z _)]
    dsimp [N]
    rw [Category.assoc, Category.assoc, w.x.fac]
    have hd := w.dv i
    rw [← neg_eq_iff_eq_neg] at hd
    rw [← hd, comp_neg, w.z.zd_assoc, zero_comp, neg_zero, zero_comp])

@[reassoc] lemma e_A : w.e i ≫ w.A i = w.z.z i :=
  by rw [e, IsSES.lift_f]

instance : Mono (w.e i) := by
  have : Mono (w.e i ≫ w.A i) := by rw [w.e_A]; infer_instance
  exact mono_of_mono _ (w.A i)

lemma row_pair : ExactPair (w.e i) (w.r i) := by
  refine ⟨?_, (exact_mk_iff ..).mpr (fun m hm => ?_)⟩
  · rw [← cancel_mono (w.y.z _ ≫ w.u _), Category.assoc,
      ← w.A_d, w.e_A_assoc, w.z.zd, zero_comp]
  · obtain ⟨z, hz⟩ := ex (w.z.exactPair i) (ap (w.A i) m)
      (by rw [← ap_comp, w.A_d, ap_comp, hm, map_zero])
    exact ⟨z, injective_ap (w.A i) (by rwa [← ap_comp, w.e_A])⟩

def c : w.y.Z i ⟶ w.z.Z i :=
  (w.row_pair i).lift (w.y.z i ≫ biprod.inl)
    (by rw [Category.assoc, w.inl_r, (w.y.outer _).zero_assoc, zero_comp])

@[reassoc] lemma c_e : w.c i ≫ w.e i = w.y.z i ≫ biprod.inl := by
  rw [c, ExactPair.lift_f]

instance : Mono (w.c i) := by
  have : Mono (w.c i ≫ w.e i) := by rw [w.c_e]; infer_instance
  exact mono_of_mono _ (w.e i)

abbrev s : w.z.Z i ⟶ w.x.Z (i+1) :=
  w.e i ≫ biprod.snd

lemma col_pair : ExactPair (w.c i) (w.s i) := by
  refine ⟨by rw [s, w.c_e_assoc, biprod.inl_snd, comp_zero],
    (exact_mk_iff ..).mpr (fun z hz => ?_)⟩
  have u := (⊤ : ObjectProperty R).ses_inl' (X := D.X i) (Y := w.x.Z (i+1))
    trivial trivial trivial
  rw [s, ap_comp] at hz
  obtain ⟨d, hd⟩ := ex u.exact.pair _ hz
  change ap biprod.inl d = ap (w.e i) z at hd
  obtain ⟨y, rfl⟩ := ex (w.y.outer_pair i) d (injective_ap (w.y.j _) (by
    rw [map_zero, ← ap_comp, ← w.inl_r, ap_comp, hd, ← ap_comp,
      (w.row_pair i).zero, ap_zero]))
  exact ⟨y, injective_ap (w.e i) (by rwa [← ap_comp, w.c_e, ap_comp])⟩

private lemma fill (x) (y) (h : ap (w.foot (i+1)) x = ap (w.y.q _) y) :
    ∃ m, ap biprod.snd m = x ∧ ap (w.r i) m = y := by
  obtain ⟨m, rfl⟩ := surjective_ap (biprod.snd : w.M i ⟶ _) x
  rw [← ap_comp, w.r_q, ap_comp] at h
  obtain ⟨b, hb⟩ := ex (w.y.inner_pair (i+1)) (y - ap (w.r i) m)
    (by rw [map_sub, h, sub_self])
  obtain ⟨d, rfl⟩ := surjective_ap (w.y.p i) b
  refine ⟨ap biprod.inl d + m, ?_, ?_⟩
  · rw [map_add, ← ap_comp, biprod.inl_snd, ap_zero, zero_add]
  · rw [map_add, ← ap_comp, w.inl_r, ap_comp, hb, sub_add_cancel]

lemma foot_pair : ExactPair (w.s i) (w.foot _) := by
  refine ⟨?_, (exact_mk_iff ..).mpr (fun x hx => ?_)⟩
  · rw [s, Category.assoc, w.r_q, (w.row_pair i).zero_assoc, zero_comp]
  · obtain ⟨m, rfl, hm⟩ := w.fill i x 0 (by rwa [map_zero])
    obtain ⟨z, rfl⟩ := ex (w.row_pair i) m hm
    exact ⟨z, ap_comp ..⟩

lemma mono_h :
    Mono (w.h (i+1)) ↔ w.s i ≫ w.x.q _ = 0 := by
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · rw [← cancel_mono (w.h _), Category.assoc, zero_comp]
    exact (w.foot_pair i).zero
  · rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨x, rfl⟩ := surjective_ap (w.x.q (i+1)) t
    rw [← ap_comp] at ht
    obtain ⟨z, rfl⟩ := ex (w.foot_pair i) x ht
    rw [← ap_comp, h, ap_zero]

lemma epi_h : Epi (w.h (i+1)) ↔ Epi (w.r i) := by
  constructor
  · intro hh
    rw [FM.epi_iff_surjective]
    intro y
    obtain ⟨x, hx⟩ := surjective_ap (w.x.q _ ≫ w.h _) (ap (w.y.q _) y)
    obtain ⟨m, _, hm⟩ := w.fill i x y hx
    exact ⟨m,hm⟩
  · intro hr
    have : Epi ((biprod.snd : w.M i ⟶ _) ≫ w.foot (i+1)) := by
      rw [w.r_q]; infer_instance
    have : Epi (w.foot (i+1)) := epi_of_epi (biprod.snd : w.M i ⟶ _) _
    exact epi_of_epi (w.x.q (i+1)) _

abbrev out := w.z.p i ≫ w.z.j (i+1)

lemma epi_out : Epi (w.out i) ↔ IsZero (w.z.H (i+1)) := by
  rw [← (w.z.inner _).shortExact.ses.isIso_f_iff]
  change Epi (w.z.p i ≫ w.z.j (i+1)) ↔ IsIso (w.z.j (i+1))
  constructor
  · intro h
    have := epi_of_epi (w.z.p i) (w.z.j (i+1))
    exact isIso_of_mono_of_epi _
  · intro h; infer_instance

@[reassoc] lemma c_z : w.c i ≫ w.z.z i = w.y.z i ≫ w.u i := by
  rw [← w.e_A, w.c_e_assoc, w.inl_A]

lemma A_out : w.r i ≫ w.c _ = w.A i ≫ w.out i := by
  rw [← cancel_mono (w.z.z _), out, Category.assoc, w.c_z,
    Category.assoc, Category.assoc, w.z.fac, w.A_d]

lemma s_z : w.s i ≫ w.x.z _ = w.z.z i ≫ w.v i := by
  rw [s, Category.assoc, w.A_v, w.e_A_assoc]

lemma out_s :
    w.out i ≫ w.s _ = -(w.N i ≫ w.x.j _) := by
  rw [← cancel_mono (w.x.z _), Category.assoc, w.s_z, out,
    Category.assoc, w.z.fac_assoc, w.dv, neg_comp, Category.assoc,
    N, Category.assoc, w.x.fac]

lemma of_acyclic (hz : ∀ j, IsZero (w.z.H j)) (j) : IsIso (w.h j) := by
  have ep (i) : Epi (w.out i) := (w.epi_out i).mpr (hz _)
  have zero (t) : w.s t ≫ w.x.q _ = 0 := by
    obtain ⟨k,rfl⟩ : ∃ k, k + 1 = t := (Equiv.addRight 1).surjective t
    rw [← cancel_epi (w.out k), ← Category.assoc, w.out_s, neg_comp, Category.assoc,
      (w.x.inner _).zero, comp_zero, neg_zero, comp_zero]
  obtain ⟨k,rfl⟩ : ∃ k, k + 1 = j := (Equiv.addRight 1).surjective j
  have := (w.mono_h k).mpr (zero k)
  have : Epi (w.h (k+1)) := by
    rw [w.epi_h, FM.epi_iff_surjective]
    intro y
    obtain ⟨t, ht⟩ := surjective_ap (w.out k) (ap (w.c _) y)
    have q : ap (w.s _) (ap (w.out k) t) = 0 := by
      rw [ht, ← ap_comp, (w.col_pair _).zero, ap_zero]
    rw [← ap_comp, w.out_s, ap_neg, neg_eq_zero, ap_comp] at q
    obtain ⟨m, rfl⟩ := ex (w.ses_A k).toExactPair t
      (injective_ap (w.x.j _) (by rwa [map_zero]))
    exact ⟨m, injective_ap (w.c _) (by rw [← ap_comp, w.A_out, ap_comp, ht])⟩
  exact isIso_of_mono_of_epi _

variable [hh : ∀ j, IsIso (w.h j)]

def k : w.z.Z i ⟶ w.x.B (i+1) :=
  (w.x.inner_pair _).lift (w.s i) ((w.mono_h i).mp inferInstance)

lemma k_j : w.k i ≫ w.x.j _ = w.s i := by
  rw [k, ExactPair.lift_f]

lemma out_k : w.out i ≫ (-w.k (i+1)) = w.N i := by
  rw [← cancel_mono (w.x.j _), comp_neg, neg_comp, Category.assoc,
    w.k_j, w.out_s, neg_neg]

lemma good_h : P.GoodIso (w.h i) :=
  ⟨(w.x.inner i).right, (w.y.inner i).right, hh i⟩

lemma left_col : P.SES (w.c i) (w.k i) := by
  have s : IsSES (w.c i) (w.k i) := by
    refine ⟨(exactPair_comp_mono_iff (w.x.j _)).mp ?_, inferInstance, ?_⟩
    · rw [w.k_j]
      exact w.col_pair i
    · rw [FM.epi_iff_surjective]
      intro b
      obtain ⟨z,hz⟩ := ex (w.foot_pair i) (ap (w.x.j _) b) (by
        rw [← ap_comp, foot, (w.x.inner _).zero_assoc, zero_comp, ap_zero])
      exact ⟨z, injective_ap (w.x.j _) (by rwa [← ap_comp, w.k_j])⟩
  exact .of_shortExact s.shortExact (w.y.outer _).left (w.z.outer _).left
    (w.x.inner _).left

lemma good_neg {X : R} (hX : P X) : P.GoodIso (-(𝟙 X)) :=
  ⟨hX, hX, ⟨⟨-𝟙 X, by simp, by simp⟩⟩⟩

lemma left_col_neg : P.SES (w.c i) (-w.k i) :=
  let s := w.left_col i
  s.of_goodIso (P.goodIso_id s.left) (P.goodIso_id s.mid) (good_neg s.right)
    (by simp) (by simp)

variable [P.IsClosedUnderBinaryProducts]

omit hh in
lemma mid_col : P.SES (biprod.inl : D.X i ⟶ w.M i) biprod.snd :=
  P.ses_inl (w.side i).left (w.x.outer _).left

omit hh in
lemma tail : P.SES (w.A i) (w.N i) :=
  .of_shortExact (w.ses_A i).shortExact
    (w.mid_col i).mid (w.side i).mid (w.x.outer _).right

lemma mid_row : P.SES (w.e i) (w.r i) :=
  let s : IsSES (w.e i) (w.r i) :=
    ⟨w.row_pair i, inferInstance, (w.epi_h i).mp inferInstance⟩
  .of_shortExact s.shortExact (w.z.outer _).left (w.mid_col i).mid (w.y.outer _).left

lemma acyclic_row : P.SES (w.z.z i) (w.out i) :=
  (w.mid_row i).flag₃ (w.tail i) (w.left_col_neg _)
    (w.e_A i) (w.A_out i) (w.out_k i)

lemma acyclic : IsZero (w.z.H i) := by
  obtain ⟨t,rfl⟩ : ∃ t, t + 1 = i := (Equiv.addRight 1).surjective i
  exact (w.epi_out t).mp (w.acyclic_row t).epi

omit hh in
lemma iso_iff :
    (∀ j, IsIso (w.h j)) ↔ (∀ j, IsZero (w.z.H j)) :=
  ⟨fun _ i => w.acyclic i, w.of_acyclic⟩

end Frame

lemma quasi_iff_cone [DecidableEq I] :
    QuasiIso f ↔ ∀ j, IsZero ((homotopyCofiber f).homology j) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]
  exact (Frame.ofCone f).iso_iff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet
