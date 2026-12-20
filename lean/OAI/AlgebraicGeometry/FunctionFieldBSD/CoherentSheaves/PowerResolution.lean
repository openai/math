module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.QC.Projective

/-! Partial resolutions by powers of an ample line. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {M N : X.Mod} {L : X.Line}
  {d : ℕ} {S : Set ℤ}

/-- `n` copies of `L⁻ᵃ`. -/
abbrev powerTerm (L : X.Line) (a : ℤ) (n : ℕ) : X.Mod :=
  ModSh.pi fun _ : Fin n => (L ^ (-a)).toMod

lemma vb_powerTerm (L : X.Line) (a : ℤ) (n : ℕ) : (powerTerm L a n).VB :=
  .pi (fun _ => LineBundle.vb _)

/-- First `d` terms resolved with generators in degrees in `S`. -/
inductive HasResolution (L : X.Line) (S : Set ℤ) : ℕ → X.Mod → Prop
  | zero (M : X.Mod) : HasResolution L S 0 M
  | step {M K : X.Mod} {a : ℤ} {d n : ℕ}
    {u : K.Hom (powerTerm L a n)} {v : (powerTerm L a n).Hom M}
    (mem : a ∈ S) (ses : ShortExact u v)
    (tail : HasResolution L S d K) :
    HasResolution L S (d+1) M

lemma HasResolution.mono (h : HasResolution L S d M) {T : Set ℤ} (le : S ⊆ T) :
    HasResolution L T d M := by
  induction h with
  | zero => exact .zero _
  | step mem ses _ ih => exact .step (le mem) ses ih

lemma FP.exists_resolution (h : M.FP) (pol : L.Polarized) (d : ℕ) :
    ∃ b : ℤ, HasResolution L (Set.Iic b) d M := by
  have := pol.noetherian
  induction d generalizing M with
  | zero => exact ⟨0, .zero _⟩
  | succ d ih =>
    obtain ⟨a,n,K,step,hK⟩ : ∃ (a : ℤ) (n : ℕ) (K : X.Mod),
        (∃ (u : K.Hom (powerTerm L a n)) (v : (powerTerm L a n).Hom M),
          ShortExact u v) ∧ K.FP := by
      obtain ⟨a,n,K,u,v,s,hK⟩ := pol.ample.resolution_step h
      refine ⟨-a,n,K,?_,hK⟩
      unfold powerTerm
      rw [neg_neg]
      exact ⟨_,_,s⟩
    obtain ⟨u,v,s⟩ := step
    obtain ⟨b,hb⟩ := ih hK
    exact ⟨max a b, .step (Set.mem_Iic.mpr (le_max_left ..)) s
      (hb.mono (Set.Iic_subset_Iic.mpr (le_max_right ..)))⟩

/-- Dimension shifting. An operation exact on bundles has regularity
controlled by its values on generators. -/
lemma HasResolution.regular [CompactSpace Y] [QuasiSeparatedSpace Y]
    (h : HasResolution L S (QC.dimBound Y) M) (vb : M.VB)
    {K : Y.Line} {b : ℤ} (F : X.Mod → Y.Mod)
    (qc : ∀ {A : X.Mod}, A.VB → (F A).QC)
    (ex : ∀ {A B C : X.Mod} {u : A.Hom B} {v : B.Hom C},
      ShortExact u v → A.VB → B.VB → C.VB →
        ∃ (f : (F A).Hom (F B)) (g : (F B).Hom (F C)), ShortExact f g)
    (powers : ∀ a ∈ S, ∀ n, (F (powerTerm L a n)).Regular K b) :
    (F M).Regular K b := by
  intro t ht i hi
  suffices aux : ∀ {A : X.Mod} {d : ℕ}, HasResolution L S d A → A.VB →
      ∀ j : ℤ, 0 < j → QC.dimBound Y < j+d →
        Subsingleton (((F A).twist (K^t)).H j) from aux h vb _ hi (by omega)
  intro A d hA
  induction hA with
  | zero => exact fun h' j _ hj => ((qc h').twist _).vanishes j (by omega)
  | step mem ses _ ih =>
    intro hv j hj hj'
    have ha := ses.vb_left (vb_powerTerm _ _ _) hv
    obtain ⟨_,_,s⟩ := ex ses ha (vb_powerTerm _ _ _) hv
    exact Cx.zero_of_exact_zero ((s.twist _).les.right rfl) (powers _ mem _ _ ht j hj)
      (ih ha (j+1) (by omega) (by omega))

lemma HasResolution.regular_tensor [CompactSpace X] [QuasiSeparatedSpace X]
    (h : HasResolution L S (QC.dimBound X) M) (vb : M.VB)
    {b c : ℤ} (le : ∀ a ∈ S, a ≤ b)
    (qn : N.QC) (rn : N.Regular L c) :
    (M.tensor N).Regular L (b+c) := by
  refine h.regular vb (fun A => A.tensor N)
    (fun ha => ha.fp.qc.tensor qn)
    (fun s _ _ hc => ⟨_,_,s.rTensor N (.inr hc)⟩) ?_
  intro a ha n
  have e := (tensorComm (powerTerm L a n) N).trans (tensorPi _ _)
  have hle := le a ha
  refine Regular.of_equiv (Regular.pi ?_) e.symm
  intro _
  have e' := (tensorComm N _).trans (N.tensorTwist (L^(-a)))
  exact ((rn.twist (-a)).mono (by omega)).of_equiv e'.symm

/-- Tensoring with a fixed bundle. -/
lemma VB.regular_tensor_fixed (h : M.VB) (pol : L.Polarized) :
    ∃ C : ℤ, ∀ {N : X.Mod} {b : ℤ}, N.QC → N.Regular L b →
      (M.tensor N).Regular L (C+b) := by
  have := pol.noetherian
  obtain ⟨C,hC⟩ := h.fp.exists_resolution pol (QC.dimBound X)
  exact ⟨C, fun q r => hC.regular_tensor h (fun _ ha => ha) q r⟩

end OAI.NumberTheory.Transcendence.ModSh
