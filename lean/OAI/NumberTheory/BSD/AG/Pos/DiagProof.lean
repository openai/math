module
public import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.Pos.Movement
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.Widths.Level
import OAI.NumberTheory.BSD.AG.Widths.MatrixReal
import OAI.NumberTheory.BSD.C06.Lex.Grid

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits.EC (Geo)
open scoped ComplexOrder

variable {A : Type} [CommRing A]

public theorem line_two_proj_eq [GradeAPI] (E : Geo) (u : A) (t : Bool) (J : Scope) :
    line E u t J (2 • projW J) = ∑ i, (setup E A t J).d i := by
  have eq : (∑ i : ↥J, i.val.sq) = projW J := by
    simpa using (Finset.sum_attach J Axis.sq).trans (sum_sq J)
  rw [← eq, Finset.smul_sum, line_sum _ _ _ _ (fun i _ => i.val.rawWidth.nsmul _)]
  exact Finset.sum_congr rfl fun i _ => by rw [line_axis_nsmul, setup_d]

private structure Nice (E : Geo) (u : A) (J : Scope) (W : Width) : Prop where
  gw : GoodWidth W
  pos : (line E u true J W).vb.Positive (diagFamily E u J)

variable {E : Geo} {u : A} {I J : Scope} {V W : Width}

private theorem Nice.diag (h : DiagonalWidthIn J W) : Nice E u J W :=
  ⟨h.valid.1,.line (L := diagFamily E u J) ⟨W,h⟩⟩

private theorem real_diag (h : DiagonalWidthIn J W) : RealMatrix W := by
  intro i j
  rcases eq_or_ne i j with rfl|ne
  · exact h.valid.1.diag_im i
  · rw [h.off ne]; rfl

private theorem induction_psd {p : Width → Prop}
    (hw : GoodWidthIn J W) (hw0 : 0 ≤ W) (hu : u^2 = -1 ∨ RealMatrix W)
    (zero : p 0)
    (add : ∀ ⦃V W⦄, GoodWidthIn J V → GoodWidthIn J W → p V → p W → p (V+W))
    (ord : ∀ i ∈ J, p (2 • i.sq))
    (div : ∀ ⦃c x⦄, GoodRowIn J c x → (u^2 = -1 ∨ ∀ i, (x i).im = 0) → p (FMat.outer x)) :
    p W := by
  have ord' : ∀ i ∈ J, i.div = false → p (FMat.single i i 2) := by
    intro i hi _
    simpa only [Axis.two_smul_sq] using ord i hi
  have double {c x} (hx : GoodRowIn J c x)
      (hr : u^2 = -1 ∨ ∀ i, (x i).im = 0) : p (2 • FMat.outer x) := by
    rw [two_smul]
    exact add hx.outer hx.outer (div hx hr) (div hx hr)
  rcases hu with h|h
  · exact hw.psd_induction_two hw0 zero
      (fun _ _ a _ i b _ j => add a b i j) ord' (fun _ _ hx => double hx (.inl h))
  · exact hw.psd_induction_two_real hw0 h zero
      (fun _ _ a _ _ i b _ _ j => add a b i j) ord' (fun _ _ hx hr => double hx (.inr hr))

private theorem buffer {ε : ℚ} (h : 0 < ε) : DiagonalWidthIn J (ε • projW (divPart J)) :=
  (((DiagonalWidthIn.proj (allDiv_divPart J)).qsmul (allDiv_divPart J) h.le).mono (divPart_subset J))

variable [GradeAPI]

private theorem Nice.resize (h : Nice E u I W) (hw : W.In I) (hs : I ⊆ J) : Nice E u J W := by
  refine ⟨h.gw,?_⟩
  rw [← pull_line_resize E u true J hw]
  apply h.pos.pull
  rintro ⟨V,hv : DiagonalWidthIn I _⟩
  simp only [diagFamily, pull_line_resize _ _ _ _ hv.2]
  exact .line (L := diagFamily E u J) ⟨V,hv.mono hs⟩

private def lineAdd (hV : GoodWidth V) (hW : GoodWidth W) :
    (line E u true J (V+W)).Iso (line E u true J V + line E u true J W) :=
  (rel_line_add E u J hV.toRawWidth hW.toRawWidth).iso

private theorem Nice.add (h : Nice E u J V) (k : Nice E u J W) : Nice E u J (V+W) := by
  refine ⟨h.gw.add k.gw, .iso ?_ (lineAdd h.gw k.gw).symm.vb⟩
  apply h.pos.add k.pos
  rintro ⟨X,hx : DiagonalWidthIn J _⟩ ⟨Y,hy : DiagonalWidthIn J _⟩
  exact ((Nice.diag (hx.add hy)).pos).iso (lineAdd hx.valid.1 hy.valid.1).vb

private theorem diag_stable (E : Geo) (u : A) (J : Scope) :
    (setup E A true J).Stable (diagFamily E u J) where
  nonempty := ⟨⟨0,DiagonalWidthIn.zero⟩⟩
  add := by
    rintro ⟨V,hv : DiagonalWidthIn J _⟩ i
    have hi := DiagonalWidthIn.step i.property
    rw [setup_d, ← line_axis_nsmul E u]
    exact ⟨⟨_,hv.add hi⟩, ⟨(lineAdd hv.valid.1 hi.valid.1).symm⟩⟩

private theorem Nice.scale (h : Nice E u J W) (hu : u^2 = -1 ∨ RealMatrix W)
    (hw : W.In J) (d : AllDiv J) (q : ℚ) : Nice E u J (q^2 • W) := by
  refine ⟨h.gw.qsmul hw d _,?_⟩
  let f := sub E u true J true J (lev J q)
  have e {X : Width} (hx : GoodWidth X) (hs : X.In J)
      (hr : u^2 = -1 ∨ RealMatrix X) :
      Rel ((line E u true J X).pull f) (line E u true J (q^2 • X)) := by
    rw [← d.pullW_lev hs]
    exact rel_pull_line_sub E u J .lev hx.toRawWidth hs
      (hr.imp_right fun h => ⟨h,.lev⟩) hx.pullOK
  refine .iso (h.pos.pull f ?_) (e h.gw hw hu).iso.vb
  rintro ⟨X,hx : DiagonalWidthIn J _⟩
  exact (Nice.diag (hx.qsmul d (sq_nonneg q))).pos.iso
    (e hx.valid.1 hx.2 (.inr (real_diag hx))).iso.symm.vb

/-- Generation for all nonnegative good widths. -/
public theorem generated_line_of_nonneg (E : Geo) (u : A)
    (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W)
    (h : 0 ≤ W) :
    (line E u true J W).Generated := by
  apply induction_psd hw h hu
  · rw [line_zero]
    exact .zero
  · intro V W hv hw p q
    exact (p.add q).iso (lineAdd hv.1 hw.1).symm
  · intro i hi
    let j : ↥J := ⟨i,hi⟩
    rw [line_axis_nsmul, ← setup_d E A true J j]
    exact ((setup E A true J).pen j).generated
  · intro c x hx hu
    obtain ⟨p⟩ := pencil_outer E u J hx.1 hu
    exact p.generated

variable [SetupAPI]

section
variable [Smooth E A]

private theorem Nice.progression (h : Nice E u J V) (hw : GoodWidth W)
    (k : Nice E u J (V+W)) (p : Line.Pencil (line E u true J W))
    (n : ℕ) : Nice E u J (V + n • W) := by
  refine ⟨h.gw.add (hw.nsmul _), ?_⟩
  have site := setup_good E A true J _ (diag_stable E u J)
  refine .iso (site.progression_add p h.pos (k.pos.iso (lineAdd h.gw hw).vb) n) ?_
  exact ((lineAdd h.gw (hw.nsmul n)).trans
    ((Line.Iso.refl _).add (rel_line_nsmul E u J hw.toRawWidth n).iso)).symm.vb

private theorem nice_large (J : Scope) (hw : GoodWidth W) :
    ∃ N : ℕ, Nice E u J (N • projW J + W) := by
  obtain ⟨n,hn⟩ := (Line.Setup.Good.eventually_positive_add (setup_good E A true J)
    (diag_stable E u J) (line E u true J W)).exists
  refine ⟨n * 2, ?_⟩
  rw [mul_smul, add_comm]
  have hd := GoodWidth.two_smul_proj (J := J)
  refine ⟨hw.add (hd.nsmul n), .iso ?_ (lineAdd hw (hd.nsmul n)).symm.vb⟩
  rw [line_nsmul _ _ _ _ (RawWidth.proj.nsmul 2), line_two_proj_eq]
  exact hn

/-- Every divided pencil width is positive in the diagonal domain after
adding an arbitrarily small identity. -/
private theorem nice_div (d : AllDiv J)
    (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W)
    (p : ∀ q : ℚ, Nonempty (Line.Pencil (line E u true J (q^2 • W))))
    {ε : ℚ} (hε : 0 < ε) : Nice E u J (ε • projW J + W) := by
  obtain ⟨N,hN⟩ := nice_large (E := E) (u := u) J hw.1
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (N/ε))
  obtain ⟨hm, hm'⟩ := max_lt_iff.mp hm
  let q := (m : ℚ)⁻¹
  have hq : 0 ≤ ε - q^2 * N := by
    rw [sub_nonneg, show q^2 * N = N / (m:ℚ)^2 by rw [div_eq_mul_inv, mul_comm, ← inv_pow]]
    exact (div_le_iff₀' (sq_pos_of_pos (by linarith))).mpr
      ((div_le_iff₀ hε).mp (hm'.le.trans (le_self_pow₀ hm.le (by decide))))
  have hu' := hu.imp_right (RealMatrix.add (RealMatrix.proj (J := J) |>.nsmul N))
  have hsmall := hN.scale hu' ((FMat.In.proj.smul N).add hw.2) d q
  have D := DiagonalWidthIn.proj d
  have hadd := (Nice.diag (D.qsmul d hq)).add hsmall
  rw [smul_add, ← add_assoc, ← Nat.cast_smul_eq_nsmul ℚ N,
      ← mul_smul, ← add_smul, sub_add_cancel] at hadd
  obtain ⟨pen⟩ := p q
  have h := (Nice.diag (D.qsmul d hε.le)).progression (hw.qsmul d _).1 hadd pen (m^2)
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, ← mul_smul, ← mul_pow,
    mul_inv_cancel₀ (by linarith), one_pow, one_smul] at h
  exact h

private theorem nice_psd (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W)
    (h : 0 ≤ W) :
    ∀ ε : ℚ, 0 < ε → Nice E u J (ε • projW (divPart J) + W) := by
  apply induction_psd hw h hu
  · intro ε he
    rw [add_zero]
    exact .diag (buffer he)
  · intro V W _ _ p q ε he
    rw [← add_halves ε, add_smul, add_add_add_comm]
    exact (p _ (half_pos he)).add (q _ (half_pos he))
  · intro i hi ε he
    exact .diag ((buffer he).add (.step hi))
  · intro c x hx hu ε he
    have hx' : GoodRowIn (divPart J) c x := by
      refine ⟨hx.1, fun i hi => mem_divPart.mpr ⟨hx.2 hi, ?_⟩⟩
      exact Bool.eq_true_of_not_eq_false fun e => Finsupp.mem_support_iff.mp hi (hx.1.divided e)
    refine Nice.resize ?_ ((FMat.In.proj.smul ε).add hx'.outer.2) (divPart_subset J)
    refine nice_div (allDiv_divPart J) hx'.outer (hu.imp_right RealMatrix.of_outer) ?_ he
    exact fun q => pencil_q_outer E u _ hx.1 hu (sq_nonneg q)

end

public theorem pddAPI : PDDAPI where
  generated_line E _ _ u _ _ := generated_line_of_nonneg E u
  positive_line E _ _ u _ J W hw hu h := by
    obtain ⟨ε,he,hε⟩ := h
    have d := buffer (J := J) he
    have h' := nice_psd (E := E) (hw.sub d.valid)
      (hu.imp_right fun r => r.sub (real_diag d))
      (sub_nonneg.mpr hε) ε he
    rw [add_sub_cancel] at h'
    exact h'.pos

end OAI.NumberTheory.BSD.AG.stage
