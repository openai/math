module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Ray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Profile.Pull

/-! Initial finite lighting via dual spindle -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open Langlands

open Langlands.ArithmeticIntersections Langlands.FundamentalCurve Tower Arith Langlands.TimeGroup Filter
open scoped Langlands.Ac Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

variable {F : GField}

lemma solar_in (l : t.Label q.G) (e : F.G →ₜ* q.G) (he : Function.Bijective e)
    (f : Profile F.G) {a : ℝ} (ha : 0 < a)
    (big : ∀ x : ℝ, 0 < x → x < a → a ≤ f (Multiplicative.ofAdd x, 1)) :
    ∀ᶠ g in solar l, g.pull e ≤ f := by
  have : Finite q.G := Finite.of_surjective _ he.2
  have n : {x : TimeGroup q.G | x.1.toAdd < a ∧ x.2 = 1} ∈ 𝓝 1 :=
    inter_mem ((isOpen_lt continuous_fst.toAdd continuous_const).mem_nhds ha)
      ((isOpen_discrete {1}).preimage continuous_snd |>.mem_nhds rfl)
  have u := solar_aims_one l
  filter_upwards [solar_pos l,u.support n,u.le ha] with g p s k
  rintro ⟨x,y⟩
  change g (x,e y) ≤ _
  by_cases z : g (x,e y) = 0
  · rw [z]; exact f.nonneg _
  obtain ⟨lt,eq⟩ := s z
  have ye : y = 1 := he.1 (eq.trans (map_one e).symm)
  subst y
  exact (k _).trans (big x.toAdd (p _ z) lt)


variable [B.Valid] [B.R.Ambient] [LevelSourceAPI] [KernelAPI]
  [T.Valid] [SecondCountableTopology T.K]

lemma light (d : Mixed.DualSpindle B) (laws : d.Laws) (du : d.E.Dual B d.r)
    (e : F.G →ₜ* q.G) (he : Function.Bijective e)
    (hl : (Level.lie q).IsTape ((d.label F).post e)) (hw : 0 < w)
    (v : FinPlace F) (spec : ((d.E.pal F).spec v).Good) (D : ℝ)
    (X : (d.s.X w).Cut) (hx : (d.tape.T w).Rational (d.r.cut X))
    (ign : ∃ (f : Profile F.G) (a : ℝ), 0 < a ∧ (∀ x : ℝ, 0 < x → x < a →
      a ≤ f (Multiplicative.ofAdd x, 1)) ∧
      (d.E.pal F).sp v 0 D _ (d.s.slot w F f) ≤ (d.E.pal F).sp v 0 D _ X) :
    ∀ᶠ u in rays hl hw 1, u.beam (B.place F v.toPlace) D (d.r.cut X) = ⊥ := by
  obtain ⟨f,a,ha,big,seed⟩ := ign
  have ar := laws.artin F
  let v' := d.E.place F v.toPlace
  let s : Specialization v' := (d.E.pal F).spec v
  let : s.Good := spec
  have ref : d.r.Reflects v' (B.place F v.toPlace) := du.place F v.toPlace
  let r := ref.spec s
  apply eventually_map.mpr
  filter_upwards [solar_in _ e he f ha big,ray_K_one hl hw] with g le k

  apply Lens.beam_bot
  rw [←r.sp_eq_spRat _ _ hx,←r.sp_eq_spRat _ _ (Lens.rational _),k,
    ar.label.kernel_post ar.tape _ he.2]
  have mono := (ar.label.kernel_laws ar.tape hw.le).anti le
  refine le_trans ?_ (r.sp_mono _ _ _ mono)
  rw [laws.kernel F hw.le]
  change (ref.spec s).sp (-D) 0 (d.r.bundle _) _ ≤ (ref.spec s).sp (-D) 0 (d.r.bundle _) _
  rw [←ref.windowCut_sp s (zero_add _) (add_neg_cancel _),
    ←ref.windowCut_sp s (zero_add _) (add_neg_cancel _),ref.windowCut_le_windowCut]
  exact seed

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
