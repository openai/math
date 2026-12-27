module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection

/-!
Length comparisons up to small error; recognition and descent of
summands via sensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}

open scoped ENNReal

/-- Pointwise length domination up to a minor expense. -/
def Paid (b : Budget ι) (X Y : SensorPi C ι) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ ∀ j z, len (X (j,z)) ≤ len (Y (j,z)) + k * Real.exp (- b.u j)

omit [∀ d, Length.Complete (C d)] in
theorem balance_diff [∀ d, Length.Complete (C d)]
    {X Y : SensorPi C ι} (f : X ⟶ Y) (j z) :
    len (kernel f (j,z)) - len (cokernel f (j,z)) = len (X (j,z)) - len (Y (j,z)) := by
  let G := SensorPi.eval (C := C) j z
  change len (G.obj (kernel f)) - len (G.obj (cokernel f)) = len (G.obj X) - len (G.obj Y)
  rw [len_iso (PreservesKernel.iso G f),len_iso (PreservesCokernel.iso G f)]
  linarith only [len_kernel_add_rk (G.map f),rk_add_len_cokernel (G.map f)]

variable (S : F.Sound L M rk)

section

variable {ρ : ErrorRate ι} (hρ : ErrorRate.near b.u ≤ ρ)
include S hρ

omit S hρ [∀ d, Length.Complete (C d)] in
theorem kept_zero [∀ d, Length.Complete (C d)]
    {F : SensorSystem R C} {rk : Rank R} (S : F.Sound L M rk)
    {ρ : ErrorRate ι} (hρ : ErrorRate.near b.u ≤ ρ)
    {X Y : SensorPi C ι} (p : Paid b X Y)
    (h : IsZero ((F.Q ρ).obj Y)) : IsZero ((F.Q ρ).obj X) := by
  obtain ⟨k,n,l⟩ := p
  rw [F.isZero_iff] at *
  have s : ρ.Small (fun j => ENNReal.ofReal (k * Real.exp (- b.u j))) :=
    hρ ⟨k,n,fun _ => le_rfl⟩
  refine (h.add s).of_le (fun j => iSup_le fun z => ?_)
  rw [S.len_eq]
  refine ((ENNReal.ofReal_le_ofReal (l j z)).trans ENNReal.ofReal_add_le).trans ?_
  rw [← S.len_eq]
  exact add_le_add (F.len_le ..) le_rfl

theorem paid_mono {X Y : SensorPi C ι} (f : X ⟶ Y) (p : Paid b Y X)
    (m : Mono ((F.Q ρ).map f)) : IsIso ((F.Q ρ).map f) := by
  obtain ⟨k,n,l⟩ := p
  have e := (isZero_kernel_of_mono ((F.Q ρ).map f)).of_iso (PreservesKernel.iso (F.Q ρ) f)
  have e' := (kept_zero S hρ (X := cokernel f)
    ⟨k,n,fun j z => by linarith only [l j z,balance_diff f j z]⟩ e).of_iso
      (PreservesCokernel.iso (F.Q ρ) f).symm
  exact (isIso_iff_mono_and_epi _).mpr ⟨m,Abelian.epi_of_cokernel_π_eq_zero _ (e'.eq_of_tgt ..)⟩

theorem paid_epi {X Y : SensorPi C ι} (f : X ⟶ Y) (p : Paid b X Y)
    (m : Epi ((F.Q ρ).map f)) : IsIso ((F.Q ρ).map f) := by
  obtain ⟨k,n,l⟩ := p
  have e := (isZero_cokernel_of_epi ((F.Q ρ).map f)).of_iso (PreservesCokernel.iso (F.Q ρ) f)
  have e' := (kept_zero S hρ (X := kernel f)
    ⟨k,n,fun j z => by linarith only [l j z,balance_diff f j z]⟩ e).of_iso
      (PreservesKernel.iso (F.Q ρ) f).symm
  exact (isIso_iff_mono_and_epi _).mpr ⟨Abelian.mono_of_kernel_ι_eq_zero _ (e'.eq_of_src ..),m⟩

variable {Ω : ι → Subring R} {P Q : VP L b Ω} {f : P ⟶ Q}

theorem full_near (m : IsSplitMono ((rk.Q ρ).map f))
    (p : Paid b (F.sense.obj Q) (F.sense.obj P)) :
    IsIso ((rk.Q ρ).map f) := by
  have i : IsIso ((S.measures.realize ρ).map ((rk.Q ρ).map f)) :=
    paid_mono S hρ (F.sense.map f) p (by
      change Mono ((S.measures.realize ρ).map ((rk.Q ρ).map f))
      infer_instance)
  have := (S.measures.realize ρ).epi_of_epi_map (f := (rk.Q ρ).map f) inferInstance
  exact isIso_of_epi_of_isSplitMono _

theorem full_near_epi (m : IsSplitEpi ((rk.Q ρ).map f))
    (p : Paid b (F.sense.obj P) (F.sense.obj Q)) :
    IsIso ((rk.Q ρ).map f) := by
  have i : IsIso ((S.measures.realize ρ).map ((rk.Q ρ).map f)) :=
    paid_epi S hρ (F.sense.map f) p (by
      change Epi ((S.measures.realize ρ).map ((rk.Q ρ).map f))
      infer_instance)
  have := (S.measures.realize ρ).mono_of_mono_map (f := (rk.Q ρ).map f) inferInstance
  exact isIso_of_mono_of_isSplitEpi _

theorem full_near_of_eq (m : IsSplitMono ((rk.Q ρ).map f))
    (e : ∀ j z, heft F P j z = heft F Q j z) :
    IsIso ((rk.Q ρ).map f) :=
  full_near S hρ m ⟨0,le_rfl,fun j z => by rw [zero_mul,add_zero]; exact (e j z).ge⟩

end

theorem pay_projection {ρ : ErrorRate ι} (hρ : ErrorRate.near b.u ≤ ρ)
    {A X B : SensorPi C ι} (i : A ⟶ X) [Mono i]
    (e : X ⟶ B) (l : B ⟶ X) (r : i ≫ e ≫ l = i) (p : Paid b B A)
    (s : F.Sound L M rk) :
    ∃ q, (F.Q ρ).map i ≫ q = 𝟙 _ ∧ (F.Q ρ).map (e ≫ l) = q ≫ (F.Q ρ).map i := by
  let G := F.Q ρ
  have : Mono ((i ≫ e) ≫ l) := by rw [Category.assoc,r]; infer_instance
  have := mono_of_mono (i ≫ e) l
  have : IsIso (G.map (i ≫ e)) := paid_mono s hρ _ p (by infer_instance)
  refine ⟨G.map e ≫ inv (G.map (i ≫ e)), ?_, ?_⟩
  · rw [← Category.assoc, ← G.map_comp,IsIso.hom_inv_id]
  · have k : G.map (i ≫ e) ≫ G.map l = G.map i := by rw [← G.map_comp,Category.assoc,r]
    rw [G.map_comp,Category.assoc,← k,IsIso.inv_hom_id_assoc]

include S

omit S [∀ d, Length.Complete (C d)] in
theorem faithful_sizes [∀ d, Length.Complete (C d)]
    {F : SensorSystem R C} {rk : Rank R} (S : F.Sound L M rk) : F.Faithful := by
  intro z X h
  apply len_eq_zero.mp
  have e : ENNReal.ofReal (len X) = 0 := (S.len_eq z X).symm.trans h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp e) (len_nonneg _)

variable {Ω : ι → Subring R} {P Q : VP L b Ω}

theorem descend_tight (closed : ∀ j, rk.Closed (Ω j))
    {X : SensorPi C ι} (i : X ⟶ F.sense.obj P) [Mono i]
    {B : VP L b.bump (fun j => Ω j.1)}
    (e : (VP.expand b).obj P ⟶ B) (l : B ⟶ (VP.expand b).obj P)
    (r : (SensorPi.pull Prod.fst).map i ≫ F.sense.map e ≫ F.sense.map l =
      (SensorPi.pull Prod.fst).map i)
    (p : Paid b.bump (F.sense.obj B) ((SensorPi.pull Prod.fst).obj X)) :
    ∃ (Z : VP L b Ω) (u : F.sense.obj Z ≅ X) (g : Z ⟶ P),
      IsSplitMono g ∧ F.sense.map g = u.hom ≫ i := by
  obtain ⟨q,h,k⟩ := pay_projection b.near_bump_le_error ((SensorPi.pull Prod.fst).map i)
    (F.sense.map e) (F.sense.map l) r p S
  rw [← F.sense.map_comp] at k
  exact S.measures.descend_mono (faithful_sizes S) S.complete closed i q h
    ((rk.Q b.error).map (e ≫ l)) k

omit S [∀ d, Length.Complete (C d)] in
/-- Joint faithfulness in pointwise form. -/
theorem felt_ext [∀ d, Length.Complete (C d)]
    {F : SensorSystem R C} {rk : Rank R} (S : F.Sound L M rk)
    {Ω : ι → Subring R} {P Q : VP L b Ω}
    {f g : P ⟶ Q}
    (h : ∀ j z, (feel F j z).map f = (feel F j z).map g) : f = g :=
  S.measures.sense_faithful.map_injective (funext fun p => h p.1 p.2)

theorem zero_heft (h : ∀ j z, heft F P j z = 0) : IsZero P := by
  rw [IsZero.iff_id_eq_zero]
  exact felt_ext S (fun j z => (len_eq_zero.mp (h j z)).eq_of_src ..)

theorem full_of_eq (f : P ⟶ Q) (m : IsSplitMono f)
    (e : ∀ j z, heft F P j z = heft F Q j z) : IsIso f := by
  refine ⟨retraction f,IsSplitMono.id f,felt_ext S (fun j z => ?_)⟩
  let G := feel F j z (L := L) (b := b) (S := Ω)
  have : Epi (G.map f) := (rk_eq_len_target_iff _).mp ((rk_of_mono _).trans (e j z))
  rw [← cancel_epi (G.map f),← G.map_comp,← G.map_comp,IsSplitMono.id_assoc,Category.comp_id]

section
omit S
variable {U V : Type*} [Category* U] [Preadditive U] [Category* V] [Preadditive V]
  {X Y Z W : U} {i : X ⟶ Z} {j : Y ⟶ Z} {k : X ⟶ W} {l : Y ⟶ W}

theorem tandem_iso (p : Duo i j) (q : Duo k l) (f : Z ⟶ W)
    (a : i ≫ f = k) (b : j ≫ f = l) : IsIso f :=
  ⟨q.desc i j,
    p.desc_ext (by rw [← Category.assoc,a]; simp) (by rw [← Category.assoc,b]; simp),
    q.desc_ext (by simp [a]) (by simp [b])⟩

theorem tandem_reflect [HasBinaryBiproduct X Y]
    (G : U ⥤ V) [G.Additive] [G.ReflectsIsomorphisms]
    (q : Duo (G.map i) (G.map j)) : Duo i j := by
  have p : Duo (biprod.inl : X ⟶ X ⊞ Y) biprod.inr :=
    ⟨biprod.fst,biprod.snd,by constructor <;> simp⟩
  have : IsIso (G.map (p.desc i j)) := tandem_iso (p.map G) q _
    (by rw [← G.map_comp,p.left_desc]) (by rw [← G.map_comp,p.right_desc])
  have : IsIso (p.desc i j) := isIso_of_reflects_iso _ G
  exact p.of_iso (𝟙 _) (𝟙 _) (inv (p.desc i j))
    (by rw [← cancel_mono (p.desc i j)]; simp)
    (by rw [← cancel_mono (p.desc i j)]; simp)

end

omit S [∀ d, Length.Complete (C d)] in
theorem descend_pair [∀ d, Length.Complete (C d)]
    {F : SensorSystem R C} {rk : Rank R} (S : F.Sound L M rk)
    {Ω : ι → Subring R} {P Q : VP L b Ω}
    {Z : VP L b Ω} {i : P ⟶ Z} {j : Q ⟶ Z}
    (closed : ∀ j, rk.Closed (Ω j))
    (h : Duo ((rk.echo b).map i) ((rk.echo b).map j)) : Duo i j := by
  have := (Complete.reflectsGInv S.complete closed b).reflectsIsomorphisms
  have := hasBinaryBiproducts_of_finite_biproducts (VP L b Ω)
  exact tandem_reflect _ h

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
