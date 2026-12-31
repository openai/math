module

public import OAI.NumberTheory.Langlands.Digit.MovesGraph
import OAI.NumberTheory.Langlands.Digit.DirectPi
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-! # Presentation by weighted generators -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set BLine Real

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {h k : ℝ}

variable {ι : Type}

section Cyclic

variable [Fintype ι] {m : ℕ} (hm : ∀ x : DA p D, m • x = 0)

private def send (x : DA p D) : ZMod m →+ DA p D :=
  ZMod.lift m ⟨⟨⟨fun z => z • x, zero_smul ..⟩, fun _ _ => add_smul ..⟩,
    (natCast_zsmul x m).trans (hm x)⟩

private lemma send_cast (x : DA p D) (z : ℤ) : send hm x z = z • x :=
  ZMod.lift_coe ..

private def sendPi (x : ι → DA p D) : DA p (ι → ZMod m) →ₗ[A] DA p D :=
  DA.extend p (∑ i, (send hm (x i)).comp (Pi.evalAddMonoidHom _ i))

private lemma reg_sendPi (a : K → ι → DA p D)
    (hr : ∀ i, S.MRegOn V (fun z => a z i)) (x : DA p (ι → ZMod m)) :
    S.MRegOn V (fun z => sendPi hm (a z) x) := by
  classical
  induction x using DA.induction_on with
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul r f =>
    simp only [map_smul, sendPi, DA.extend_ι, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
    refine Study.MRegOn.smul ?_ (Study.wRegOn_const r)
    induction Finset.univ (α := ι) using Finset.induction with
    | empty => simpa using Study.mRegOn_const 0
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine Study.MRegOn.add ?_ ih
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective (f i)
      simp only [← hz, send_cast]
      exact (hr i).map (z • LinearMap.id)

private lemma sendPi_single [DecidableEq ι] (a : ι → DA p D) (i : ι) :
    ((std p (DA p (ZMod m))).map (DA.loc p (AddMonoidHom.single (fun _ => ZMod m) i))).map
      (locMap (sendPi hm a)) = A ∙ inc p _ (a i) := by
  let f := (locMap (sendPi hm a)).comp
    ((DA.loc p (AddMonoidHom.single (fun _ => ZMod m) i)).comp (inc p _))
  have hf (z : ℤ) : f (DA.ι p (z : ZMod m)) = z • inc p _ (a i) := by
    simp only [f, LinearMap.comp_apply, DA.loc, locMap_inc, DA.map_ι, sendPi, DA.extend_ι,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
    rw [Finset.sum_eq_single i]
    · simp [send_cast]
    · intro j _ h; simp [h]
    · simp
  rw [std, ← LinearMap.range_comp, ← LinearMap.range_comp]
  change f.range = _
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using DA.induction_on with
    | smul r z =>
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
      rw [map_smul, hf]
      exact Submodule.smul_mem _ _ (zsmul_mem (Submodule.mem_span_singleton_self _) _)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  · exact (Submodule.span_singleton_le_iff_mem ..).mpr
      ⟨_, (hf 1).trans (one_smul ..)⟩

end Cyclic

open MeasureTheory

variable [ShellAPI] [Finite D] [PPower p D] [Finite ι]
variable {U : Tilt p (Cp p) → DShell p D}

omit [Finite D] in
theorem existsMap_generators (a : ℝ → K → ι → DA p D) (hs : StepOn a (slit p))
    (hr : ∀ u ∈ slit p, ∀ i, S.MRegOn V (fun z => a u z i))
    (w : ι → ℝ → ℝ)
    (hw : ∀ i, AEMeasurable (w i) (volume.restrict (slit p)))
    (hbw : ∀ i, ∀ u ∈ slit p, w i u ∈ Icc (h * exp (-u)) (k * exp (-u))) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Finite E) (_ : PPower p E)
      (X : DShell p E) (m : ℝ → K → DA p E →ₗ[A] DA p D),
      IsShell X ∧ BetweenOn h k X (-logP p) 0 ∧ StepOn m (slit p) ∧
      (∀ u ∈ slit p, ∀ x, S.MRegOn V (fun z => m u z x)) ∧
      ∀ u z, (X u).map (locMap (m u z)) = ⨆ i, shift (w i u) (A ∙ inc p _ (a u z i)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨n,hn⟩ := PPower.exists_kill (p := p) (D := DA p D)
  let X (i) : DShell p (ZMod (p^n)) := fun u => shift (w i u) (std p _)
  have hX i : IsShell (X i) := by
    apply ShellFacts.shift_var (B := max (-h) (max k 0) * exp (logP p)) isShellOn_std (hw i)
    intro u hu
    have he' : -u ≤ logP p := neg_le.mp hu.1.le
    obtain ⟨hl,hr'⟩ := hbw i u hu
    refine abs_le.mpr ⟨neg_le.mp ((neg_le_neg hl).trans ?_), hr'.trans ?_⟩
    · rw [← neg_mul]
      gcongr
      exact le_max_left ..
    · gcongr
      exact le_max_of_le_right (le_max_left ..)
  have hbX i : BetweenOn h k (X i) (-logP p) 0 :=
    fun u hu => ⟨shift_anti (hbw i u hu).2, shift_anti (hbw i u hu).1⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, directPi X,
    (fun u z => sendPi hn (a u z)), .directPi hX, .directPi hbX,
    hs.map (fun f z => sendPi hn (f z)), (fun u hu => reg_sendPi hn _ (hr u hu)), ?_⟩
  intro u z
  simp only [directPi_apply, dPi, X, Submodule.map_iSup, map_shift, sendPi_single]

/-- Analytic columns with arbitrary bounded measurable weights, added to a fixed lattice. -/
theorem ShowsOn.generators (a : ℝ → K → ι → DA p D) (hs : StepOn a (slit p))
    (hr : ∀ u ∈ slit p, ∀ i, S.MRegOn V (fun z => a u z i))
    (w : ι → ℝ → ℝ) (Y : DShell p D) (hY : IsShell Y)
    (hb : BetweenOn h k Y (-logP p) 0)
    (hw : ∀ i, AEMeasurable (w i) (volume.restrict (slit p)))
    (hbw : ∀ i, ∀ u ∈ slit p, w i u ∈ Icc (h * exp (-u)) (k * exp (-u)))
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = Y u ⊔ ⨆ i, shift (w i u) (A ∙ inc p _ (a u z i))) :
    ShowsOn S V U h k := by
  obtain ⟨_,_,_,_,X,m,hX,hbX,hs',hr',eq⟩ := existsMap_generators a hs hr w hw hbw
  exact .images X Y m hX hY hs' hr' hbX hb (fun z hz u hu => by rw [he z hz u hu,eq])

/-- Analytic columns up to a positive depth buffer. -/
theorem ShowsOn.columns {t : ℝ} (a : ℝ → K → ι → DA p D) (hs : StepOn a (slit p))
    (hr : ∀ u ∈ slit p, ∀ i, S.MRegOn V (fun z => a u z i))
    (ht : 0 ≤ t)
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = shift (t * exp (-u)) (std p _) ⊔
        Submodule.span A (range (fun i => inc p _ (a u z i)))) :
    ShowsOn S V U 0 t := by
  refine .generators a hs hr (fun _ _ => 0) _ (isShellOn_std.delta t) ?_
    (fun _ => aemeasurable_const) ?_ ?_
  · exact betweenOn_zero.mpr fun u _ => ⟨le_rfl, shift_le (by positivity)⟩
  · exact fun _ _ _ => ⟨(zero_mul _).le, by positivity⟩
  · intro z hz u hu
    simp only [he z hz u hu, Submodule.span_range_eq_iSup, shift_zero, delta]

end OAI.NumberTheory.Langlands.Digit
