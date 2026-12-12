module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchCalculations
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.DiagonalBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTests
import all OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Plurisubharmonicity
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.MaximumPrinciple
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTestsProof

/-! A solo console dial with a single free matrix. Uses and adapts
HodgeBounds.AnnularComparison.Console{,Proof}, also TensorArrays (Lacquer etc.).
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT TensorArrays Real
open Matrix Equiv Filter _root_.Topology

section finite

variable {X : Type} [Fintype X]
  (g : Gen X) (t : PairTag g.portLayout g.portLayout)

@[implicit_reducible]
def face (A : Matrix X X ℂ) : Gen X where
  portLayout := t.portLayout
  mat := g.mat * probe t.inL + (A * g.mat) * probe t.inR
  surj := by
    rw [add_comm]
    exact (TensorArrays.dial g g A ⟨_, _, _, t.locR, t.locL, t.injR, t.injL,
      fun i j => (t.ne j i).symm⟩).surj

variable (b : VolumeData)

def read (A : Matrix X X ℂ) : ℝ := (face g t A).vol b - g.vol b

lemma read_zero : read g t b 0 = 0 := by
  apply sub_eq_zero.mpr
  change (Wheel.arch b).vol _ = (Wheel.arch b).vol _
  classical
  rw [Wheel.vol_eq, Wheel.vol_eq]
  congr 1
  apply Wheel.total_pad _ _ t.locL t.injL
  · intro x i
    simp only [face, Matrix.zero_mul, add_zero]
    simp [Matrix.mul_apply, probe_apply, t.injL.eq_iff]
  · intro x i hi
    have h j : t.inL j ≠ i := fun e => hi ⟨_,e⟩
    simp only [face, Matrix.zero_mul, add_zero]
    simp [Matrix.mul_apply, probe_apply, h]

lemma read_usc [Nonempty X] : UpperSemicontinuous (read g t b) := by
  apply UpperSemicontinuous.add _ upperSemicontinuous_const
  intro A r hr
  have e (A) : Mural.gloss b t.portLayout (face g t A).mat = exp ((face g t A).vol b) :=
    dite_eq_left (face g t A).surj
  have c : Continuous (Y := Matrix X t.portLayout.port ℂ) (fun A => ((face g t A).mat : Matrix X t.portLayout.port ℂ)) := by unfold face; fun_prop
  simpa only [e, exp_lt_exp] using (c.tendsto A).eventually

    (Mural.usc b t.portLayout _ (exp r) (by beta_reduce; rw [e, exp_lt_exp]; exact hr))

open scoped Matrix.Norms.L2Operator

lemma read_dsh {s : Set ℂ} {A : ℂ → Matrix X X ℂ}
    (d : DifferentiableOn ℂ A s) :
    SubharmonicLimit (fun z => read g t b (A z)) s := by
  simp only [read, sub_eq_add_neg]
  have d' i (j : t.portLayout.port) :
      DifferentiableOn ℂ (fun z => (face g t (A z)).mat i j) s := by
    simp only [face, Matrix.add_apply]
    apply DifferentiableOn.add (differentiableOn_const _)
    apply DigitBand.ddot
    · apply DigitBand.ddot
      · intro l m
        classical
        let f := (Matrix.entryLinearMap ℂ ℂ l m).toContinuousLinearMap
        exact f.differentiable.comp_differentiableOn d
      · exact fun _ _ => differentiableOn_const _
    · exact fun _ _ => differentiableOn_const _
  apply SubharmonicLimit.add_const
  exact Gen.dsh_vol b t.portLayout (fun z => (face g t (A z)).surj)
    (fun i j => (d' i j).continuousOn) (fun i j => (d' i j).mono interior_subset)

end finite

open Rect

variable [OperatorBounds] {F : ThermalInput} {M E S : Safe F.C.mood}

variable (M S) (x : Slide F E)
local notation "X" => ax M E S
local notation "D" => Console.solo (M := M) (S := S) x 0 1 1

abbrev edge := (D).input false
abbrev tag : (edge M S x).rep.Tags (edge M S x).rep := (D).tag false

def dial (i : F.ι) (A : Matrix (X i) (X i) ℂ) :=
  read ((edge M S x).rep.gen i) (tag M S x i) ⟨_, F.price i, F.side i⟩ A

variable {M S}

lemma dial_invariant {i : F.ι} {A B : GL (X i) ℂ} {d : Perm (M i)}
    (conj : pm ℂ (turn d) * A = B * pm ℂ (turn d)) :
    dial M S x i A.val = dial M S x i B.val := by
  classical
  let u := Function.update (fun i (_ : ℂ) => (1 : GL (X i) ℂ)) i
    (fun z => if z = 0 then A else B)
  have a : u i 0 = A := by simp [u]
  have b : u i 1 = B := by simp [u]
  let p := Console.solo (M := M) (S := S) x 0 u 1
  have t : p.Turns i 0 1 (turn d) (fun _ => prodCongr d (.refl _)) := by
    apply Console.build_turns (d := d) (fun _ => rfl)
    intro r
    cases r
    · simp
    · exact show _ * u i 0 = u i 1 * _ by rw [a,b]; exact conj
  have e (z) : p.test false i z 0 =
      face _ (tag M S x i) (u i z).val := by
    apply Clay.gen_eq
    simp only [Console.operand, Gen.push, neg_zero, zero_div, exp_zero, Complex.ofReal_one,
      one_smul, Matrix.one_mul]
    rw [show p.u false i z = 1 from rfl]
    rw [Units.val_one, Matrix.one_mul]
    rfl
  rw [← a, ← b]
  unfold dial read
  rw [← e, ← e]
  exact congrArg (· - _) (t.bill false 0)

abbrev lamp (M S : Safe F.C.mood) (z : Hall F.C E) :=
  Rect.operand (hallO F.C M) z (hallO F.C S)

/-- Adapted from ConsoleProof (build_fine, solo_law, tendsto_bill). -/
lemma dial_limit [FlagTests.PresentationLaws] (law : Strike.Laws) (hx : x.Fine)
    (u : X ⇝ X) (s : ℝ) (c : F.ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (hs : Tendsto (fun i => F.b.t i * log ‖c i‖) F.b.U (𝓝 (-s))) :
    Tendsto (fun i => dial M S x i (c i • u.mat i)) F.b.U
      (𝓝 (call (lamp M S x.x) (run u (lamp M S x.x)) s)) := by
  let p := edge M S x
  let q := p.move u
  let m := Slide.base F M
  have hp : p.Fine :=
    ((Slide.fine_base M).pack (hx.pack (Slide.fine_base S))).move law _
  have inp : p.x = lamp M S x.x := run_inv_assoc ..
  rw [← inp]
  have eq := Zone.liftH_call p.x q.x s
  let t := (x.pack (Slide.base F S)).rep
  have fits : PairFits F.C.mood (tag M S x) := by
    have h := t.pairBook_fits t
    exact ⟨m.rep.rad.rad_prod h.rad, m.rep.sites.sites_prod h.sites⟩
  rw [hp.1.realizes, hp.1.moved_realizes law u] at eq
  rw [(law.price _ F.C X).opening p.rep q.rep (tag M S x) fits s c hc
    (fun _ => trivial) hs] at eq
  refine (OAI.Analysis.trim_tendsto_iff.mp eq.symm).congr (fun i => ?_)

  apply congrArg (· - _)
  apply congrArg (F.C.wheel i).vol
  apply Clay.gen_eq
  simp only [Gen.push, Matrix.smul_mul, Matrix.one_mul]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
