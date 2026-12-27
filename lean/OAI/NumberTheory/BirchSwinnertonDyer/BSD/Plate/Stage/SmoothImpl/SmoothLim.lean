module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothSpec

/-!
# Smooth period with supports by passage to the limit of pair periods

For each open U we first define the period on supports missing U,
using the diagram period of (X,U). Here only on the Betti side is
the supported-to-relative cohomology map necessarily an isomorphism.
Then for an arbitrary filter we pass to the direct limit over U in it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl

open Function Set Topology TopologicalSpace Filter Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Stage X) (B : Stage Y)
  {F F' : Filter X} {G : Filter Y}

abbrev away (U : Opens X) := 𝓟 (U : Set X)

lemma away_mono : Monotone (@away X _) := fun _ _ h => principal_mono.mpr h

lemma away_inf (U V : Opens X) : away (U ⊓ V) = away U ⊓ away V :=
  inf_principal.symm

lemma away_sup (U V : Opens X) : away (U ⊔ V) = away U ⊔ away V :=
  sup_principal.symm

lemma incl_ok (U : Opens X) : 𝓟 (range (Subtype.val : U → X)) ≤ away U :=
  principal_mono.mpr (Subtype.range_val.subset)

abbrev waB (U : Opens X) :=
  kRel continuous_subtype_val (incl_ok U) ℂ

lemma waB_qi (U : Opens X) : (waB U).QI :=
  kRel_germ _ _ (gRestr_qi_open U.2.isOpenEmbedding_subtypeVal Subtype.range_val ℂ)

abbrev waD (U : Opens X) :=
  (A.cut U).dRKRel A (A.smooth_cut U) (incl_ok U)

abbrev waPer (U : Opens X) :=
  (A.cut U).perRel A (A.smooth_cut U)

lemma waPer_bijective (U : Opens X) : Bijective (waPer A U) :=
  perRel_bijective ..

/-- Period on supports away from U. -/
def loc (U : Opens X) :
    (A.dRK (away U)).H.Hom (KCo (away U) ℂ).H :=
  ((waB U).H.inverse₀ (waB_qi U)).comp ((waPer A U).comp (waD A U).H)

lemma waB_loc (U : Opens X) (x) :
    (waB U).H (loc A U x) = waPer A U ((waD A U).H x) := by
  simp [loc]

lemma loc_linear (U : Opens X) : (loc A U).Linear ℂ := by
  have h : (waD A U).Linear ℂ := by
    intro _ _; ext <;> simp [waD,dRKRel_apply]
  intro z x
  apply (waB_qi U).injective
  rw [(kRel_linear _ _ _ ℂ).H, waB_loc, waB_loc, h.H]
  exact perRel_smul ..

lemma loc_forget (U : Opens X) (x) :
    (kι _ ℂ).H (loc A U x) = A.per ((A.dRKι _).H x) := by
  rw [← bRelOut_kRel continuous_subtype_val (incl_ok U), waB_loc, ← per_fiberFst]
  induction x using DG.H_induction
  simp; rfl

variable {f : X → Y} (hf : A.Smooth B f) {V : Opens Y}

lemma loc_square (ht : Tendsto f F (away V))
    {Z : Type} [TopologicalSpace Z] (C : Stage Z)
    {g : Z → X} (hg : C.Smooth A g) (h : 𝓟 (range g) ≤ F) (x) :
    (kRel hg.continuous h ℂ).H ((kPull hf.continuous ht ℂ).H (loc B V x)) =
      C.perRel A hg ((C.dRKRel A hg h).H ((A.dRKPull B hf ht).H x)) := by
  let i (z : Z) : V := ⟨f (g z), tendsto_principal_principal.mp
    (ht.mono_left h) _ (mem_range_self _)⟩
  have hi : C.Smooth (B.cut V) i := (C.smooth_toCut_iff ..).mpr (hg.trans hf)
  rw [← bRelPull_kRel hg.continuous h continuous_subtype_val (incl_ok V)
      hi.continuous _ (by intro _; rfl),
    waB_loc, ← perRel_pull C A _ _ hg _ hi hf]
  congr 1
  apply DG.Hom.H_comm
  intro _
  simp [waD,dRKRel_apply,dRRelPull]

variable {U : Opens X}

lemma loc_pull (ht : Tendsto f (away U) (away V)) (x) :
    loc A U ((A.dRKPull B hf ht).H x) = (kPull hf.continuous ht ℂ).H (loc B V x) := by
  apply (waB_qi U).injective
  rw [waB_loc]
  exact (loc_square A B hf ht _ (A.smooth_cut U) (incl_ok U) x).symm

lemma kPull_lambda (h : F' ≤ F) :
    kPull (show Continuous (fun x : X => x) from continuous_id')
      (by exact tendsto_id'.mpr h : Tendsto (fun x => x) F' F) ℂ = kIncl h ℂ :=
  kPull_id_eq h ℂ

lemma loc_incl {U' : Opens X} (h : away U' ≤ away U) (x) :
    loc A U' ((A.dRKIncl h).H x) = (kIncl h ℂ).H (loc A U x) := by
  rw [← dRKPull_id_eq, loc_pull, kPull_lambda]

/-! ### Passage to the limit -/

section
variable {R : DG} {s : Filter X → R.Sub}

structure COL (s : Filter X → R.Sub) : Prop where
  anti : Antitone s
  cover {F : Filter X} : ∀ x ∈ s F, ∃ U, F ≤ away U ∧ x ∈ s (away U)

lemma COL.lift (c : COL s) (x : (s F).dg.H) :
    ∃ U, ∃ h : F ≤ away U, ∃ y, (DG.Sub.inclusion (c.anti h)).H y = x := by
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ x
  obtain ⟨U,h,ha'⟩ := c.cover a.1 a.2
  exact ⟨U,h,DG.cl _ ⟨a,ha'⟩ (DG.Sub.dg_cycle.mpr (DG.Sub.dg_cycle.mp ha :)),
    by rw [DG.Hom.H_cl]; rfl⟩

lemma COL.kill (c : COL s) (h : F ≤ away U) (x)
    (hx : (DG.Sub.inclusion (c.anti h)).H x = 0) :
    ∃ V, F ≤ away V ∧ ∃ k : away V ≤ away U,
      (DG.Sub.inclusion (c.anti k)).H x = 0 := by
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl, DG.cl_eq_zero] at hx
  obtain ⟨b,hb⟩ := hx
  obtain ⟨W,w,hb'⟩ := c.cover b.1 b.2
  refine ⟨U ⊓ W, by rw [away_inf]; exact le_inf h w, away_mono inf_le_left, ?_⟩
  rw [DG.Hom.H_cl, DG.cl_eq_zero]
  exact ⟨⟨b,c.anti (away_mono inf_le_right) hb'⟩, Subtype.ext (congrArg Subtype.val hb :)⟩
end

lemma colD : COL A.dRKSub where
  anti := fun _ _ h _ ha => h ha
  cover a ha := ⟨⟨_,(A.isClosed_supp a.val).isOpen_compl⟩,
    A.mem_dRKSub_iff.mp ha, A.mem_dRKSub_iff.mpr le_rfl⟩

lemma colB : COL (fun F : Filter X => KSub F ℂ) where
  anti := fun _ _ h _ ha => h ha
  cover a ha := ⟨⟨_,isOpen_zeroNear a⟩,le_principal_iff.mpr ha, by
    exact eventually_principal.mpr (fun _ h => h)⟩

lemma liftD (x : (A.dRK F).H) :
    ∃ U, ∃ h : F ≤ away U, ∃ a, (A.dRKIncl h).H a = x :=
  (colD A).lift x

lemma liftB (x : (KCo F ℂ).H) :
    ∃ U, ∃ h : F ≤ away U, ∃ a, (kIncl h ℂ).H a = x :=
  colB.lift x

lemma killB (h : F ≤ away U) (x) (hx : (kIncl h ℂ).H x = 0) :
    ∃ V, F ≤ away V ∧ ∃ k : away V ≤ away U, (kIncl k ℂ).H x = 0 :=
  colB.kill h x hx

lemma joinD {F'' : Filter X} (h : F'' ≤ F') (k : F' ≤ F) (x) :
    (A.dRKIncl h).H ((A.dRKIncl k).H x) = (A.dRKIncl (h.trans k)).H x := by
  induction x using DG.H_induction
  simp; rfl

def Hit (F : Filter X) (x : (A.dRK F).H) (y : (KCo F ℂ).H) : Prop :=
  ∃ U, ∃ h : F ≤ away U, ∃ a,
    (A.dRKIncl h).H a = x ∧ (kIncl h ℂ).H (loc A U a) = y

lemma hit (x : (A.dRK F).H) : ∃ y, Hit A F x y := by
  obtain ⟨U,h,a,rfl⟩ := liftD A x
  exact ⟨_,U,h,a,rfl,rfl⟩

section
variable {A} {x x' : (A.dRK F).H} {y y' : (KCo F ℂ).H}

lemma Hit.sub (h : Hit A F x y) (h' : Hit A F x' y') :
    Hit A F (x - x') (y - y') := by
  obtain ⟨U,g,a,rfl,rfl⟩ := h
  obtain ⟨V,k,b,rfl,rfl⟩ := h'
  refine ⟨U ⊓ V, by rw [away_inf]; exact le_inf g k,
    (A.dRKIncl (away_mono inf_le_left)).H a -
    (A.dRKIncl (away_mono inf_le_right)).H b, ?_, ?_⟩
  · rw [map_sub,joinD,joinD]
  · rw [map_sub,map_sub,loc_incl,loc_incl,kIncl_kIncl_H,kIncl_kIncl_H]

lemma Hit.kill (h : Hit A F 0 y) : y = 0 := by
  obtain ⟨U,g,a,e,rfl⟩ := h
  obtain ⟨V,w,k,e'⟩ := (colD A).kill g a e
  change (A.dRKIncl k).H a = 0 at e'
  rw [← kIncl_kIncl_H w k, ← loc_incl, e', map_zero,map_zero]

def send (x : (A.dRK F).H) := (hit A x).choose

lemma Hit.send_eq (h : Hit A F x y) : send x = y := by
  apply sub_eq_zero.mp
  have g := (hit A x).choose_spec.sub h
  rw [sub_self] at g
  exact g.kill

lemma send_sub (x x' : (A.dRK F).H) : send (x - x') = send x - send x' :=
  ((hit A x).choose_spec.sub (hit A x').choose_spec).send_eq
end

lemma send_incl (h : F ≤ away U) (x) :
    send ((A.dRKIncl h).H x) = (kIncl h ℂ).H (loc A U x) :=
  Hit.send_eq ⟨U,h,x,rfl,rfl⟩

def pass (F : Filter X) : (A.dRK F).H.Hom (KCo F ℂ).H :=
  .mkZero (AddMonoidHom.ofMapSub send send_sub)
    (.of_part (by
      intro i x
      obtain ⟨U,h,a,rfl⟩ := liftD A x
      simp [send_incl]))
    (fun _ => by rw [DG.d_H,DG.d_H,map_zero])

lemma pass_incl (h : F ≤ away U) (x) :
    pass A F ((A.dRKIncl h).H x) = (kIncl h ℂ).H (loc A U x) :=
  send_incl A h x

lemma pass_linear (F : Filter X) : (pass A F).Linear ℂ := by
  intro z x
  obtain ⟨U,h,a,rfl⟩ := liftD A x
  have e : (A.dRKIncl h).H (z • a) = z • (A.dRKIncl h).H a :=
    (A.dRKIncl_linear h).H z a
  rw [← e, pass_incl, pass_incl, loc_linear, (kIncl_linear _ _ ℂ).H]
  rfl

lemma pass_rel (h : 𝓟 (range f) ≤ G) (x) :
    (kRel hf.continuous h ℂ).H (pass B G x) =
      A.perRel B hf ((A.dRKRel B hf h).H x) := by
  obtain ⟨U,k,a,rfl⟩ := liftD B x
  rw [pass_incl, ← kPull_lambda, ← dRKPull_id_eq]
  exact loc_square ..

lemma pass_forget (F : Filter X) (x) :
    (kι F ℂ).H (pass A F x) = A.per ((A.dRKι F).H x) := by
  obtain ⟨U,h,a,rfl⟩ := liftD A x
  rw [pass_incl,kι_kIncl_H,loc_forget]
  induction a using DG.H_induction
  simp

lemma pass_pull (ht : Tendsto f F G) (x) :
    pass A F ((A.dRKPull B hf ht).H x) = (kPull hf.continuous ht ℂ).H (pass B G x) := by
  obtain ⟨V,k,a,rfl⟩ := liftD B x
  let U : Opens X := ⟨_,V.2.preimage hf.continuous⟩
  have h : F ≤ away U := le_principal_iff.mpr (ht (le_principal_iff.mp k))
  have t : Tendsto f (away U) (away V) := tendsto_principal_principal.mpr (fun _ e => e)
  have e : (A.dRKPull B hf ht).H ((B.dRKIncl k).H a) =
      (A.dRKIncl h).H ((A.dRKPull B hf t).H a) :=
    DG.Hom.H_comm (by intro _; rfl) a
  rw [e, pass_incl, loc_pull, pass_incl]
  exact DG.Hom.H_comm (by intro _; rfl) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl
