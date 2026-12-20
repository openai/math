module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.Pos.Ample
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.VB.Affine
import OAI.NumberTheory.BSD.AG.VB.Pi
import OAI.NumberTheory.BSD.AG.QC.Clear
import OAI.NumberTheory.BSD.AG.VB.TensorExact

/-!
# Generation by ampleness

A high twist by an ample line ensures generation by global sections,
or a cover/embedding into sums of lines in the appropriate sign.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

variable {X : Space} {L : Line X} {E : VB X}

open Filter

namespace VB.Generated

theorem cover_zero (h : E.Generated) :
    ∃ n : ℕ, ∃ f : pi (fun _ : Fin n => (0 : Line X).vb) ⟶ᵥ E, f.Surj := by
  obtain ⟨n,s,hs⟩ := h.sections
  let v (i : Fin n) : (0 : Line X).vb ⟶ᵥ E := E.homΓEquiv.symm (s i)
  refine ⟨n,Hom.copi v,fun p => LinearMap.range_eq_top.mp ?_⟩
  refine top_unique ((hs p).le fun i => ?_)
  refine ⟨(single _ i).fiber p (Pi.single () 1),?_⟩
  rw [← LinearMap.comp_apply, ← Hom.comp_fiber, Hom.copi_single]
  unfold v
  rw [Hom.fiber_single_one, homΓEquiv_symm_apply, ofCols_col]

theorem cover (h : (E.twist (-L)).Generated) :
    ∃ n : ℕ, ∃ f : pi (fun _ : Fin n => L.vb) ⟶ᵥ E, f.Surj := by
  obtain ⟨n,f,hf⟩ := h.cover_zero
  have hx := Exists.intro (p := Hom.Surj) (f.twist L) hf
  rw [twist_twist, neg_add_cancel, twist_zero, pi_twist, line_twist, zero_add] at hx
  exact ⟨n,hx⟩

theorem embed (h : (E.dual.twist L).Generated) :
    ∃ n : ℕ, ∃ f : E ⟶ᵥ pi (fun _ : Fin n => L.vb), f.Inj := by
  obtain ⟨n,f,hf⟩ := cover (E := E.dual) (L := -L) (by rwa [neg_neg])
  have hx := Exists.intro (p := Hom.Inj) f.dual hf.dual
  rw [dual_dual, pi_dual, line_dual, neg_neg] at hx
  exact ⟨n,hx⟩

end VB.Generated

namespace Line

private theorem residues (Q : ℕ → Prop) {d : ℕ} (hd : 0 < d)
    (h : ∀ i : ℕ, ∀ᶠ n in atTop, Q (i + d * n)) : ∀ᶠ n in atTop, Q n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_all.mpr fun i : Fin d => h i)
  refine (eventually_ge_atTop (N*d)).mono fun n hn => ?_
  rw [← Nat.mod_add_div n d]
  exact hN _ ((Nat.le_div_iff_mul_le hd).mpr hn) ⟨_,Nat.mod_lt _ hd⟩

private theorem generate_chart [QCS X] {s} (hs : L.Section s) [Affine hs.basic.space] (E : VB X) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∃ t : Fin k → (E.twist (n • L)).Γ,
      ∀ p ∈ hs.basic, VB.Spans t p := by
  obtain ⟨k,v,hv⟩ := (E.pull hs.basic.incl).generated.sections
  refine (eventually_all.mpr fun i => hs.clear_eval (v i)).mono fun n he => ?_
  choose w hw using he
  refine ⟨k,w,fun p hp => ?_⟩
  let p' : Point hs.basic.space := ⟨p.R,p.x,hp⟩
  refine VB.spans_iff.mpr fun U h => (hv p').le fun i => ?_
  have hu : IsUnit (s p.x ^ n) := IsUnit.pow _ hp
  have heq : (E.twist (n • L)).eval p (w i) =
      s p.x ^ n • (E.pull hs.basic.incl).eval p' (v i) :=
    hw i p'
  exact (U.smul_mem_iff_of_isUnit hu).mp (heq ▸ h i)

theorem Ample.generated (h : L.Ample) (E : VB X) :
    ∀ᶠ n : ℕ in atTop, (E.twist (n • L)).Generated := by
  have := h.qcs
  obtain ⟨d,hd,c⟩ := h.charted
  obtain ⟨ι,fin,s,hs,a,c⟩ := c.sections
  refine residues _ hd fun i => ?_
  refine (eventually_all.mpr fun j => generate_chart (hs j) (E.twist (i • L))).mono
    fun n hn => ?_
  rw [add_smul, mul_comm, mul_smul, ← VB.twist_twist]
  exact .of_good_open_family _ c hn

namespace Ample

theorem cover_add (h : L.Ample) (E : VB X) (M : Line X) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∃ f : VB.pi (fun _ : Fin m => (M - n • L).vb) ⟶ᵥ E,
      f.Surj := by
  refine (h.generated (E.twist (-M))).mono fun n hn => ?_
  apply VB.Generated.cover
  rw [VB.twist_twist, show -M + n • L = -(M - n • L) by abel] at hn
  exact hn

theorem cover (h : L.Ample) (E : VB X) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∃ f : VB.pi (fun _ : Fin m => (-(n • L)).vb) ⟶ᵥ E,
      f.Surj :=
  (h.generated E).mono fun _ hn => VB.Generated.cover (by rwa [neg_neg])

theorem embed_add (h : L.Ample) (E : VB X) (M : Line X) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∃ f : E ⟶ᵥ VB.pi (fun _ : Fin m => (M + n • L).vb),
      f.Inj :=
  (h.generated (E.dual.twist M)).mono fun _ hn =>
    VB.Generated.embed (by rwa [← VB.twist_twist])

theorem embed (h : L.Ample) (E : VB X) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∃ f : E ⟶ᵥ VB.pi (fun _ : Fin m => (n • L).vb),
      f.Inj :=
  (h.generated E.dual).mono fun _ hn => VB.Generated.embed hn

theorem generated_add (h : L.Ample) (M : Line X) :
    ∀ᶠ n : ℕ in atTop, (M + n • L).Generated :=
  (h.generated M.vb).mono fun _ hn => by
    rw [VB.line_twist] at hn
    exact hn

theorem charted_add (h : L.Ample) (M : Line X) :
    ∀ᶠ n : ℕ in atTop, (M + n • L).Charted := by
  obtain ⟨d,-,c⟩ := h.charted
  refine (h.generated_add (M - d • L)).mono fun n hn => ?_
  convert c.add_generated hn using 1
  abel

theorem eventually_charted (h : L.Ample) : ∀ᶠ n : ℕ in atTop, (n • L).Charted := by
  simpa using h.charted_add 0

end Ample
end Line

end OAI.NumberTheory.BSD.AG
