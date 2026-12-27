module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber

@[expose] public noncomputable section

/-!
# The smooth de Rham complex with supports
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Function Set Topology Filter Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Stage X) (B : Stage Y)
  {F F' : Filter X} {G : Filter Y} {f : X → Y} {s : Set X}

def dRKSub (F : Filter X) : A.dR.Sub where
  carrier := {a | ∀ᶠ x in F, x ∉ A.supp a.val}
  zero_mem' := .of_forall fun _ => by simp [A.supp_zero]
  add_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun _ h t =>
    (A.supp_add a.val b.val t).elim h.1 h.2
  neg_mem' := fun ha => Eventually.mono ha fun _ h => by simpa [A.supp_neg]
  d_mem' a ha := Eventually.mono ha fun _ h t => h (A.supp_d a.val t)
  part_mem' a ha i := Eventually.mono ha fun _ h t => h (A.supp_part i a.val t)

/-- The smooth de Rham complex with supports away from F. -/
abbrev dRK (F : Filter X) := (A.dRKSub F).dg

abbrev dRIn (s : Set X) := A.dRK (outside s)
abbrev dRCompact := A.dRK (cocompact X)

theorem mem_dRKSub {a : A.dR} : a ∈ A.dRKSub F ↔ ∀ᶠ x in F, x ∉ A.supp a.val := Iff.rfl
theorem mem_dRKSub_iff {a : A.dR} : a ∈ A.dRKSub F ↔ F ≤ outside (A.supp a.val) :=
  le_outside.symm

theorem mem_dRKSub_in {a : A.dR} : a ∈ A.dRKSub (outside s) ↔ A.supp a.val ⊆ s :=
  A.mem_dRKSub_iff.trans outside_le_outside

theorem mem_dRKSub_compact {a : A.dR} :
    a ∈ A.dRKSub (cocompact X) ↔ IsCompact (A.supp a.val) := by
  rw [A.mem_dRKSub_iff]
  refine ⟨fun h => ?_, compact_le_outside⟩
  obtain ⟨t,ht,hsub⟩ := mem_cocompact.mp (le_outside.mp h)
  exact ht.of_isClosed_subset (A.isClosed_supp _) (compl_subset_compl.mp hsub)

instance : (A.dRKSub F).Linear ℂ :=
  ⟨fun r a ha => Eventually.mono ha fun _ h t => h (A.supp_smul r a.val t)⟩

theorem dRK_eventually (a : A.dRK F) : ∀ᶠ x in F, x ∉ A.supp a.val.val := a.2

theorem dRK_good (a : A.dRK F) (x) : A.Good a.val.val x := a.val.2 x

theorem dRIn_supp (a : A.dRIn s) : A.supp a.val.val ⊆ s :=
  A.mem_dRKSub_in.mp a.2

theorem dRCompact_test (a : A.dRCompact) : A.Test a.val.val :=
  ⟨a.val.2,A.mem_dRKSub_compact.mp a.2⟩

theorem dRK_ext {a b : A.dRK F} (e : a.val.val = b.val.val) : a = b :=
  Subtype.ext (A.dR_ext e)

/-- A test form as a compact form. -/
def Test.form {A : Stage X} {a : A.Form} (ha : A.Test a) : A.dRCompact :=
  ⟨⟨a,ha.good⟩,A.mem_dRKSub_compact.mpr ha.compact⟩

@[simp] theorem Test.form_val {A : Stage X} {a : A.Form} (ha : A.Test a) :
    ha.form.val.val = a := rfl

theorem dRK_deg {i} {a} : (A.dRK F).Deg i a ↔ A.Deg i a.val.val :=
  DG.Sub.dg_deg.trans A.dR_deg

theorem dRK_cycle {a} : (A.dRK F).Cycle a ↔ A.d a.val.val = 0 :=
  DG.Sub.dg_cycle.trans A.dR_cycle

theorem Test.cycle {A : Stage X} {a : A.Form} (ha : A.Test a) (da : A.d a = 0) :
    A.dRCompact.Cycle ha.form := A.dRK_cycle.mpr da

abbrev dRKι (F : Filter X) := (A.dRKSub F).ι

theorem dRKι_linear (F : Filter X) : (A.dRKι F).Linear ℂ :=
  DG.Sub.ι_linear _ _

def dRKIncl (h : F' ≤ F) : (A.dRK F).Hom (A.dRK F') :=
  DG.Sub.inclusion fun _ ha => h ha

theorem dRKIncl_linear (h : F' ≤ F) : (A.dRKIncl h).Linear ℂ :=
  DG.Sub.inclusion_linear _ _

@[simp] theorem coe_dRKIncl (h : F' ≤ F) (a : A.dRK F) :
    (A.dRKIncl h a).val = a.val := rfl

def dRKFull (h : F = ⊥) : A.dR.Hom (A.dRK F) :=
  A.dR.id.codRestrict _ (fun _ => A.mem_dRKSub.mpr (by rw [h]; simp))

@[simp] theorem coe_dRKFull (h : F = ⊥) (a : A.dR) :
    (A.dRKFull h a).val = a := rfl

theorem dRKFull_linear (h : F = ⊥) : (A.dRKFull h).Linear ℂ :=
  fun _ _ => Subtype.ext rfl

abbrev dRCompactFull [CompactSpace X] := A.dRKFull cocompact_eq_bot

def dRKPull (hf : A.Smooth B f) (ht : Tendsto f F G) : (B.dRK G).Hom (A.dRK F) :=
  (A.dRPull B hf).restrict _ _ (fun a ha => A.mem_dRKSub.mpr
    ((ht.eventually (B.mem_dRKSub.mp ha)).mono fun _ h t =>
      h (A.supp_pull B hf.continuous a.val t)))

theorem dRKPull_linear (hf : A.Smooth B f) (ht : Tendsto f F G) :
    (A.dRKPull B hf ht).Linear ℂ :=
  (A.dRPull_linear B hf).restrict _ _ _

@[simp] theorem coe_dRKPull (hf : A.Smooth B f) (ht : Tendsto f F G) (a : B.dRK G) :
    (A.dRKPull B hf ht a).val = A.dRPull B hf a.val := rfl

theorem dRKPull_id_eq (h : F' ≤ F) :
    A.dRKPull A A.smooth_id (tendsto_id'.mpr h) = A.dRKIncl h := by
  ext; simp

variable {L : Filter X}

def dRKCup (h : L ≤ F ⊔ F') :
    DG.Pair (A.dRK F) (A.dRK F') (A.dRK L) :=
  A.dRCup.restrict _ _ _ fun a ha b hb =>
    A.mem_dRKSub.mpr ((eventually_sup.mpr
      ⟨(A.mem_dRKSub.mp ha).mono fun _ h t => h (A.supp_mul a.val b.val t).1,
       (A.mem_dRKSub.mp hb).mono fun _ h t => h (A.supp_mul a.val b.val t).2⟩).filter_mono h)

@[simp] theorem coe_dRKCup (h : L ≤ F ⊔ F') (a : A.dRK F) (b : A.dRK F') :
    (A.dRKCup h a b).val = a.val * b.val := rfl

theorem dRKCup_bilinear (h : L ≤ F ⊔ F') : (A.dRKCup h).Bilinear ℂ :=
  A.dRCup_bilinear.restrict _ _ _ _

def dRKRight (F : Filter X) : DG.Pair (A.dRK F) A.dR (A.dRK F) :=
  (A.dRKCup le_sup_left).comp (A.dRK F).id (A.dRKFull rfl)

def dRKLeft (F : Filter X) : DG.Pair A.dR (A.dRK F) (A.dRK F) :=
  (A.dRKCup le_sup_right).comp (A.dRKFull rfl) (A.dRK F).id

@[simp] theorem coe_dRKRight (F : Filter X) (a b) :
    (A.dRKRight F a b).val = a.val * b := rfl

@[simp] theorem coe_dRKLeft (F : Filter X) (a b) :
    (A.dRKLeft F a b).val = a * b.val := rfl

theorem dRKRight_bilinear (F : Filter X) : (A.dRKRight F).Bilinear ℂ :=
  (A.dRKCup_bilinear _).comp (fun _ _ => rfl) (A.dRKFull_linear rfl)

theorem dRKLeft_bilinear (F : Filter X) : (A.dRKLeft F).Bilinear ℂ :=
  (A.dRKCup_bilinear _).comp (A.dRKFull_linear rfl) (fun _ _ => rfl)

variable {U : Filter (X × Y)}

def dRKOuter (h : U ≤ F.coprod G) :
    DG.Pair (A.dRK F) (B.dRK G) ((A.prod B).dRK U) :=
  ((A.prod B).dRKCup h).comp
    ((A.prod B).dRKPull A (A.smooth_fst B) tendsto_comap)
    ((A.prod B).dRKPull B (A.smooth_snd B) tendsto_comap)

abbrev dRCompactOuter := A.dRKOuter B coprod_cocompact.ge

@[simp] theorem coe_dRKOuter (h : U ≤ F.coprod G) (a b) :
    (A.dRKOuter B h a b).val =
      (A.prod B).dRPull A (A.smooth_fst B) a.val *
      (A.prod B).dRPull B (A.smooth_snd B) b.val := rfl

theorem dRKOuter_bilinear (h : U ≤ F.coprod G) : (A.dRKOuter B h).Bilinear ℂ :=
  ((A.prod B).dRKCup_bilinear h).comp ((A.prod B).dRKPull_linear _ _ _) ((A.prod B).dRKPull_linear _ _ _)

theorem dRPull_dRKι_zero (hf : A.Smooth B f) (h : 𝓟 (range f) ≤ G) (a : B.dRK G) :
    A.dRPull B hf a.val = 0 := by
  have e := eventually_principal.mp ((B.dRK_eventually a).filter_mono h)
  apply A.dR_ext; funext x
  exact A.eq_zero_of_notMem_supp fun t =>
    e _ (mem_range_self x) (A.supp_pull B hf.continuous a.val.val t)

/-- Supported to relative forms for a map whose range misses the supports. -/
def dRKRel (hf : A.Smooth B f) (h : 𝓟 (range f) ≤ G) :
    (B.dRK G).Hom (A.dRPull B hf).Fiber :=
  (A.dRPull B hf).toFiber (B.dRKι G) 0 (fun _ _ _ => DG.deg_zero ..)
    (fun a => by simpa using A.dRPull_dRKι_zero B hf h a)

theorem dRKRel_apply (hf : A.Smooth B f) (h : 𝓟 (range f) ≤ G) (a : B.dRK G) :
    A.dRKRel B hf h a = (a.val,0) := rfl

namespace Window

variable {A B}

/-- Extension by zero on compactly supported forms. -/
def dRPush (w : A.Window B f) : A.dRCompact.Hom B.dRCompact :=
  .mkZero
    { toFun := fun a => (w.test_push (A.dRCompact_test a)).form
      map_zero' := B.dRK_ext (map_zero w.push)
      map_add' := fun _ _ => B.dRK_ext (map_add w.push _ _) }
    (.of_part (fun i _ => B.dRK_ext (w.push_part i _).symm))
    (fun a => B.dRK_ext (w.push_d (A.dRCompact_test a)).symm)

variable (w : A.Window B f)

@[simp] theorem dRPush_val (a : A.dRCompact) :
    (w.dRPush a).val.val = w.push a.val.val := rfl

theorem dRPush_linear : w.dRPush.Linear ℂ :=
  fun z _ => B.dRK_ext (map_smul w.push z _)

theorem dRPull_dRPush (a : A.dRCompact) :
    A.dRPull B w.smooth (w.dRPush a).val = a.val :=
  A.dR_ext (w.pull_push _)

theorem dRPush_supp (a : A.dRCompact) :
    B.supp (w.dRPush a).val.val = f '' A.supp a.val.val :=
  w.supp_push_of_compact (A.dRCompact_test a).compact

/-- Extension by zero corestricted to supports in the range. -/
def dRInside : A.dRCompact.Hom (B.dRIn (range f)) :=
  ((B.dRKι _).comp w.dRPush).codRestrict _ (fun a =>
    B.mem_dRKSub_in.mpr ((w.dRPush_supp a).subset.trans (image_subset_range ..)))

@[simp] theorem dRInside_val (a : A.dRCompact) :
    (w.dRInside a).val = (w.dRPush a).val := rfl

end Window

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
