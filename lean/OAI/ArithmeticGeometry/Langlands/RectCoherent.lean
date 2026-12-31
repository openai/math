module

public import OAI.ArithmeticGeometry.Langlands.RectangleRegularity
public import OAI.Algebra.Langlands.BoxCoherent.Coherence

/-!
# Rectangle quotient modules are coherent
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Algebra.Langlands NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

/-- Mod `p`, a finitely generated ideal is principal. -/
theorem boxPrincipal (I : Ideal A) (hp : (p : A) ∈ I) (hf : I.FG) :
    ∃ a : A, I = boxPair (p : A) a := by
  classical
  obtain ⟨s,hs⟩ := hf
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (insert (p : A) s) (boxVal p)
    (Finset.insert_nonempty _ _)
  have ha' : a ∈ I := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hp
    · rw [← hs]; exact subset_span ha
  refine ⟨a, le_antisymm ?_ ((boxPair_le _).mpr ⟨hp,ha'⟩)⟩
  rw [← hs]
  exact span_le.mpr fun x hx ↦ (mem_boxPair_p p _ _).mpr
    (hmin x (Finset.mem_insert_of_mem hx))

theorem boxCoherent_residue {b : A} (hb : ¬ (p : A) ∣ b) :
    BoxCoherent A (A ⧸ boxPair (p : A) b) := by
  intro X hX
  let I := boxPair (p : A) b
  let q := I.mkQ
  have ker_q : q.ker = I := ker_mkQ _
  have hI : I ≤ X.comap q := ker_q.ge.trans (LinearMap.ker_le_comap q)
  have hf : (X.comap q).FG :=
    BoxCoherent.comap_fg q (mkQ_surjective I) (by rw [ker_q]; exact boxPair_fg _ _) X hX
  have hp : (p : A) ∈ I := boxPair_left _ _
  obtain ⟨a, ha⟩ := boxPrincipal _ (hI hp) hf
  have haX : q a ∈ X := mem_comap.mp (ha.symm ▸ boxPair_right _ _)
  have hv : boxVal p a ≤ boxVal p b := (mem_boxPair_p p _ _).mp (ha ▸ hI (boxPair_right _ _))
  obtain ⟨c,hc⟩ := boxVal_div p hv
  have haFin := hv.trans_lt (lt_top_iff_ne_top.mpr ((boxVal_eq_top p b).not.mpr hb))
  let g : A →ₗ[A] X := LinearMap.toSpanSingleton A X ⟨q a, haX⟩
  have e (x : A) : (g x : A ⧸ I) = q (x*a) := (q.map_smul x a).symm
  apply Module.finitePresentation_of_surjective g
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := I.mkQ_surjective y
    obtain ⟨u,v,rfl⟩ := mem_boxPair.mp (ha ▸ (mem_comap.mpr hy : y ∈ X.comap q))
    refine ⟨v, Subtype.ext ?_⟩
    change ↑(g v) = q _
    have : q (u*p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left u hp)
    rw [e, map_add, this, zero_add]
  · have k : g.ker = boxPair (p : A) c := by
      ext x
      rw [LinearMap.mem_ker, ← Subtype.coe_inj, e]
      change Ideal.Quotient.mk I _ = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_boxPair_p, mem_boxPair_p,
        boxVal_congr p hc, boxVal_mul, boxVal_mul, ENNReal.add_le_add_iff_right haFin.ne]
    rw [k]
    exact boxPair_fg _ _

theorem boxCoherent_rect (p : ℕ) [Fact p.Prime] (n : ℕ) (r : ℚ) :
    BoxCoherent (AinfC p) (AinfC p ⧸ boxRect p n r) := by
  induction n with
  | zero =>
    rw [boxRect, pow_zero, boxPair_one_left]
    exact BoxCoherent.subsingleton _ _
  | succ n ih =>
    rw [boxRect, pow_succ']
    exact BoxCoherent.of_exact _ _
      ((boxP_regular_mod p r).inj _) (boxPair_exact _ _ _) ih
      (boxCoherent_residue (boxP_not_dvd_boxBracket p r))

end OAI.ArithmeticGeometry.Langlands
