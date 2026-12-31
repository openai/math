module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Palette
public import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Budget compatibility
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ]

variable (b : Box E R Γ)

theorem toll_add (d e : D) : b.toll (d + e) = b.toll d + b.toll e := by
  ext i; simp [toll,add_mul,add_smul]

theorem toll_sub (d e : D) : b.toll (d - e) = b.toll d - b.toll e := by
  ext i; simp [toll,sub_mul,sub_smul]

theorem toll_zero : b.toll 0 = 0 := by ext i; simp [toll]

theorem toll_single (i : I) (q : ℚ) :
    b.toll (Pi.single i q) = b.cost i q := by
  ext j; simp [toll,cost,Pi.single_apply]; split <;> simp_all

theorem toll_decomp (d : D) :
    b.toll d = b.cost 2 (d 2) + b.cost 1 (d 1) + b.cost 0 (d 0) := by
  ext i; fin_cases i <;> simp [toll,cost]

variable {b} {S : Slot E R Γ}
variable {C B : I → Γ}

theorem here (h : b.Wide S C) : b.At S C 0 0 C :=
  ⟨Width.diag_zero.symm,by rw [toll_zero,add_zero],h⟩

theorem At.good {d U} (h : b.At S C d U B) : b.good S C U :=
  ⟨d,h.shift ▸ h.wide,by rw [h.diag,sub_self]; exact Width.nonneg_zero⟩

theorem good_plus {U V} (h : b.good S C U) (hv : Width.Nonneg (V-U)) : b.good S C V := by
  obtain ⟨d,h,k⟩ := h
  exact ⟨d,h,by simpa using hv.add k⟩

variable [Division] [TorsionData] [Lattice Γ]

theorem rectTrack : b.Track rect := .inl rfl

theorem Track.thresholds (t : b.Track S) : 0 ≤ S.thresholdX ∧ 0 ≤ S.thresholdY := by
  rcases t with rfl | h
  exact ⟨le_rfl,le_rfl⟩
  exact ⟨h.thresholdX_nn,h.thresholdY_nn⟩

theorem Track.wider (t : b.Track S) (hc : b.Wide S C) : b.Wide rect C :=
  ⟨t.thresholds.1.trans_lt hc.1,t.thresholds.2.trans_lt hc.2.1,hc.2.2⟩

theorem Track.better (t : b.Track S) {U} (hu : b.good S C U) : b.good rect C U := by
  obtain ⟨_,hd,h⟩ := hu; exact ⟨_,t.wider hd,h⟩

theorem Track.pull (t : b.Track S) (h : C ≤ B) : S.Z C = b.W C ⊓ S.Z B := by
  rcases t with rfl | v
  exact (inf_bot_eq _).symm
  exact v.pull _ _ h

theorem Track.le (t : b.Track S) (C) : S.Z C ≤ b.W C := by
  rw [t.pull (le_refl C)]; exact inf_le_left

theorem Track.mono (t : b.Track S) : Monotone S.Z := by
  intro _ _ h; rw [t.pull h]; exact inf_le_right

theorem Track.supports (t : b.Track S) (h : b.Valid) : b.Supports S.Z := by
  rcases t with rfl|k
  · change b.Supports (fun _ => ⊥)
    constructor
    · intro _
      right
      refine ⟨0, ?_⟩
      ext x
      change (∃ m : E.M, m • (0:R) = x) ↔ x = 0
      simp [eq_comm]
    · simp
    · intro i
      obtain ⟨e,he,g⟩ := h.supports.pair i
      refine ⟨e,he,fun j => ?_⟩
      obtain ⟨_,_,hxy,_⟩ := g j
      exact ⟨_,_,hxy,by simp⟩
  exact k.supports

namespace Valid
variable (h : b.Valid)
include h

theorem mono : Monotone b.W := by
  intro X Y e
  exact inf_eq_left.mp (by rw [← h.meet,inf_eq_left.mpr e])

theorem wide (hc : b.Wide S C) (e : C ≤ B) : b.Wide S B :=
  ⟨hc.1.trans_le (h.width_mono (e 0)),
   hc.2.1.trans_le (h.width_mono (e 1)),
   hc.2.2.trans_le (h.width_mono (e 2))⟩

theorem regX : b.wall.x.Regular := h.regular 0
theorem regY : b.wall.y.Regular := h.regular 1
theorem regZ : b.wall.z.Regular := h.regular 2
theorem actor_one : b.wall.actor 0 1 = 1 := b.wall.actor_one h.regX h.regY h.regZ

theorem width_toll (C : I → Γ) (d : D) (i) :
    b.width ((C + b.toll d) i) = b.width (C i) + (d i : ℝ) * b.height i := by
  simp [toll,h.H_width]

theorem good_mono [IsOrderedAddMonoid Γ] {U} (hu : b.good S C U) (e : C ≤ B) :
    b.good S B U := by
  obtain ⟨d,k,g⟩ := hu
  exact ⟨d,h.wide k (by gcongr),g⟩

theorem toll_nn [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ] {d : D} (e : 0 ≤ d) :
    0 ≤ b.toll d :=
  fun i => smul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (e i)) (h.height_nn _)) h.H_nn

theorem there [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ] (hc : b.Wide S C) {d : D}
    (e : 0 ≤ d) : b.At S C d (Width.diag d) (C+b.toll d) :=
  ⟨rfl,rfl,h.wide hc (le_add_of_nonneg_right (h.toll_nn e))⟩

end Valid

variable [TorsionLaws] [Division.Laws] {M : (I → Γ) → Submodule E.R R}

theorem Supports.actor (g : b.Supports M)
    {d : D} {f} (hf : f ∈ gamma (Width.diag d)) {u} (hu : u ∈ M C) :
    b.wall.actor d f * u ∈ M (C + b.toll d) := by
  refine diag_ind hf ?_ ?_
  · intro _ hx _ hy _ hz
    rw [actor_sep,toll_decomp,mul_assoc,mul_assoc, ←add_assoc,←add_assoc]
    exact g.unary 0 _ _ hx _ _ (g.unary 1 _ _ hy _ _ (g.unary 2 _ _ hz _ _ hu))
  · intro _ _ ih jh
    rw [map_add, add_mul]
    exact (M _).add_mem ih jh

theorem Supports.smul_mem (g : b.Supports M) (h : b.Valid) (c : K0)
    {u} (hu : u ∈ M C) : c • u ∈ M C := by
  have e : c • (1 : Fn) ∈ gamma (Width.diag 0) :=
    Submodule.smul_mem _ _ (by rw [Width.diag_zero]; exact gamma_one)
  have := g.actor e hu
  rwa [map_smul,h.actor_one,smul_mul_assoc,one_mul,toll_zero,add_zero] at this

omit [TorsionLaws] [Division.Laws] in
theorem test_diag {d e : D} {f} (hf : Tests f (Width.diag d) (Width.diag e)) :
    f ∈ gamma (Width.diag (e-d)) := by
  have : Width.diag (e-d) = Width.diag e - Width.diag d :=
    map_sub Width.diagLinear _ _
  rwa [this]

theorem Supports.switch (g : b.Supports M)
    {A d e U V} (ha : b.At S C d U A) (hb : b.At S C e V B)
    {f} (hf : Tests f U V) {u} (hu : u ∈ M A) :
    b.wall.actor (e-d) f * u ∈ M B := by
  obtain ⟨rfl,rfl,_⟩ := ha
  obtain ⟨rfl,rfl,_⟩ := hb
  have := g.actor (test_diag hf) hu
  rw [toll_sub] at this
  convert this using 2
  abel

omit [TorsionLaws] [Division.Laws] [Lattice Γ]

theorem Proper.here {a : b.Plot} (p : Proper S C a) :
    b.At S C 0 0 C := Box.here p.wide

theorem Proper.inject {a : b.Plot} (p : Proper rect C a)
    {d U} (e : b.At rect C d U B) : Function.Injective (a.stamp U B) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => Subtype.ext ?_
  exact (p.ker e u).mp hu
