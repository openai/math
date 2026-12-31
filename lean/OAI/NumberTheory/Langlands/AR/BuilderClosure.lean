module

public import OAI.NumberTheory.Langlands.AR.BuilderAPI
import OAI.NumberTheory.Langlands.AR.Cylinder.Valid.CylinderBasic
import OAI.NumberTheory.Langlands.AR.Hom.CellExtend
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.AR.Register.RegisterCuts
import OAI.NumberTheory.Langlands.AR.PassiveDense

noncomputable section

/-!
# A cell projecting onto a neutral cut
-/

namespace OAI.NumberTheory.Langlands.AR.Builder

open scoped Ac

variable {I Ω : Type} {n : I → ℝ} [SatAPI] (b : Builder n Ω)

abbrev A (i : ℕ) := (b.R i).sat

variable (i : ℕ)

theorem scales : (b.hom i).Scales 1 := (b.valid i).scales.sat _

theorem saturated : (b.A i).Saturated := (b.R i).saturated_sat

theorem dense_gen : (b.A i).gen.SubquotDense := by
  intro Y
  obtain ⟨X, ⟨q⟩⟩ := b.gen_dense i Y
  exact ⟨X, _, _, _, q.hi.incl_monic, q.proj_epic⟩

theorem dense_win (v) : ((b.A i).win v).WinDense := by
  intro Y
  obtain ⟨X, a, r, ⟨q⟩⟩ := b.loc_dense i v Y
  exact ⟨⟨X, a, r⟩, _, _, _, q.hi.incl_monic, q.proj_epic⟩

structure Realizes (U V : Sb (b.T.gen b.P)) (X : (b.A i).C)
    (f : Mor ((b.hom i).row X) ((b.hom i).row X)) : Prop where
  idem : ((b.A (i+1)).gen.map f).Idem
  range : ((b.A (i+1)).gen.map f).range = (b.cyl i).right X U
  ker : ((b.A (i+1)).gen.map f).ker = (b.cyl i).right X V

variable {b i} {U V : Sb (b.T.gen b.P)}

theorem exists_realizes (b : Builder n Ω) (i : ℕ) {U V : Sb (b.T.gen b.P)}
    (huv : IsCompl U V) (hu : b.T.d b.P U = 0) (hv : b.T.d b.P V = 0)
    (X : (b.A i).C) : ∃ f, b.Realizes i U V X f := by
  obtain ⟨e, he, hr, hk⟩ := Sb.exists_projector ((b.valid i).right_isCompl X huv)
  have hi : (b.A (i+1)).Integral (X := (b.hom i).row X) (Y := (b.hom i).row X) e :=
    (b.flat (i+1)).integral_idem e he.eq
      (by rw [hk]; exact (b.valid i).d_right (b.flat i) (b.flat _) _ hv)
      (by rw [hr]; exact (b.valid i).d_right (b.flat i) (b.flat _) _ hu)
  obtain ⟨f, hf⟩ := (b.saturated _).exists_lift _ hi
  subst e
  exact ⟨f, he, hr, hk⟩

namespace Realizes

variable {X : (b.A i).C} {f : Mor ((b.hom i).row X) ((b.hom i).row X)}
  (h : b.Realizes i U V X f)

include h

theorem row_idem : f.Idem := by
  apply (b.saturated (i+1)).faithful
  rw [AF.map_seq, h.idem.eq]

theorem win_idem (v a r) : (((b.A (i+1)).winAt v a r).map f).Idem := by
  rw [Mor.Idem, ← AF.map_seq, h.row_idem.eq]

theorem win_range (v a r) :
    (((b.A (i+1)).winAt v a r).map f).range =
      (b.cyl i).rightWin v X (b.T.sp v U a r) := by
  rw [← ((b.flat (i+1)).sat.strict f).sp_range, h.range]
  exact ((b.valid i).rightWin_sp _ _ _ _ _).symm

theorem win_ker (v a r) :
    (((b.A (i+1)).winAt v a r).map f).ker =
      (b.cyl i).rightWin v X (b.T.sp v V a r) := by
  rw [← ((b.flat (i+1)).sat.strict f).sp_ker, h.ker]
  exact ((b.valid i).rightWin_sp _ _ _ _ _).symm

theorem rect (s : Sb ((b.A i).gen X)) :
    rk ((b.hom i).genSub s ⊓ ((b.A (i+1)).gen.map f).range) = rk s * rk U := by
  rw [h.range]
  exact (b.valid i).rect ..

theorem win_rect (v a r) (s : Sb ((b.A i).win v X a r)) :
    rk ((b.hom i).winSub v s ⊓ (((b.A (i+1)).winAt v a r).map f).range) =
      rk s * rk U := by
  rw [h.win_range]
  exact (b.valid i).rect_right ..

theorem compl : b.Realizes i V U X (aid _ - f) where
  idem := by rw [AF.map_sub, AF.map_aid]; exact h.idem.compl
  range := by rw [AF.map_sub, AF.map_aid, h.idem.range_compl, h.ker]
  ker := by rw [AF.map_sub, AF.map_aid, h.idem.ker_compl, h.range]

end Realizes

omit [SatAPI] in
private theorem sends_of_split {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {X : C} {e : Mor X X} {D : Sb X}
    {r : ℝ} (huv : IsCompl U V) (he : e.Idem)
    (hd : rk D = r)
    (hp : rk (D ⊓ e.range) = r * rk U)
    (hn : rk (D ⊓ e.ker) = r * rk V) :
    e.Sends D D := by
  rw [he.invariant]
  apply eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left)
  have h0 : (D ⊓ e.range) ⊓ (D ⊓ e.ker) = ⊥ :=
    bot_unique ((inf_le_inf inf_le_right inf_le_right).trans he.isCompl.inf_eq_bot.le)
  have eq := rk_sup_add_rk_inf (D ⊓ e.range) (D ⊓ e.ker)
  rw [h0, rk_bot, add_zero, hp, hn, ← mul_add, ← rk_sup_add_rk_inf, huv.inf_eq_bot,
      huv.sup_eq_top, rk_bot, add_zero, Sb.rk_top, b.reg.unit, mul_one] at eq
  exact le_of_eq (hd.trans eq.symm)

variable (b i) in
theorem cut_exists (huv : IsCompl U V) (hu : b.T.d b.P U = 0) (hv : b.T.d b.P V = 0) :
    ∃ p : (b.hom i).Cell (b.hom i),
      ∀ X, b.Realizes i U V X (p.row.app X) := by
  choose f hf using b.exists_realizes i huv hu hv
  have hg : Hom.GuardedRow (F := b.hom i) (G := b.hom i) f := by
    constructor
    · intro X s
      apply sends_of_split huv (hf X).idem ?_ ((hf X).rect s)
      · rw [(hf X).ker]
        exact (b.valid i).rect ..
      · exact ((b.scales i).genSub_sb _).trans (one_mul _)
    · intro v X a r s
      apply sends_of_split huv ((hf X).win_idem v a r) ?_ ((hf X).win_rect v a r s)
      · rw [(hf X).win_ker]
        exact (b.valid i).rect_right ..
      · exact ((b.scales i).winSub_sb _).trans (one_mul _)
  obtain ⟨p, hp⟩ := hg.exists_cell (b.scales i) (b.scales i) (b.saturated _).faithful
    (b.dense_gen i) (b.dense_win i) (b.R i).fill (fun _ => ⟨_, rfl⟩) (by
      intro X Y g
      apply (b.saturated _).faithful
      rw [Hom.sat_map_fill, AF.map_seq, AF.map_seq]
      symm
      apply ((hf _).idem.intertwiners (hf _).idem).mpr
      rw [(hf _).range, (hf _).range, (hf _).ker, (hf _).ker]
      exact ⟨Mor.sends_iff_push.mpr ((b.valid i).right_naturality g U),
        Mor.sends_iff_push.mpr ((b.valid i).right_naturality g V)⟩)
  exact ⟨p, fun X => by rw [hp]; exact hf _⟩

end OAI.NumberTheory.Langlands.AR.Builder

/-!
# Constructing one passive step

Make an arithmetic cell for each cut and gate, check all algebraic laws
on rows (hence everywhere, by density), then prove rectangle laws
and prices by tracking the corresponding neutral cuts.
-/

namespace OAI.NumberTheory.Langlands.AR.Builder

open scoped Ac

variable {I Ω : Type} {n : I → ℝ} [SatAPI] (b : Builder n Ω) (i : ℕ)
  {ι : Type} [Fintype ι]

theorem dense : (b.A i).RowDense := ⟨b.dense_gen i, b.dense_win i⟩

theorem cut (p : Page Ω ι) (x t) :
    ∃ c : (b.hom i).Cell (b.hom i),
      ∀ X, b.Realizes i (b.reg.plus p x t) (b.reg.minus p x t) X (c.row.app X) :=
  b.cut_exists i (b.reg.isCompl ..) (b.reg.d_plus ..) (b.reg.d_minus p b.t_flat ..)

abbrev gateRaw (e) := (b.cyl i).gate (b.reg.gate e)

def gateCell (e : Equiv.Perm Ω) : (b.hom i).Cell (b.hom i) :=
  let c := b.gateRaw i e
  .ofFaithful (b.saturated _).faithful
    (fun X => (b.R _).fill.map (c.row.app X))
    c.gen c.loc c.gen_sq c.loc_sq

def op : Panel.Gen Ω → (b.hom i).Cell (b.hom i)
  | @Panel.Gen.proj _ _ _ p x t => (b.cut i p x t).choose
  | .gate e => b.gateCell i e

@[instance_reducible]
def step : Passive Ω (b.A i) (b.A (i+1)) :=
  ⟨b.hom i, b.op i⟩

def proj (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) (X : (b.A i).C) :
    Mor ((b.hom i).row X) ((b.hom i).row X) :=
  (b.op i (.proj p x t)).row.app X

def gate (e : Equiv.Perm Ω) (X : (b.A i).C) :
    Mor ((b.hom i).row X) ((b.hom i).row X) :=
  (b.op i (.gate e)).row.app X

theorem realizes (p : Page Ω ι) (x t X) :
    b.Realizes i (b.reg.plus p x t) (b.reg.minus p x t) X (b.proj i p x t X) :=
  (b.cut i p x t).choose_spec X

theorem gate_eq (e X) :
    b.gate i e X = (b.R (i+1)).fill.map ((b.gateRaw i e).row.app X) := rfl

theorem gate_right (e X U) :
    ((b.A (i+1)).gen.map (b.gate i e X)).push ((b.cyl i).right X U) =
      (b.cyl i).right X ((b.T.gen.map (b.reg.gate e).hom).push U) :=
  (b.valid i).gate_right ..

theorem lower {κ : Type} [Fintype κ] (p : Page Ω ι) (q : Page Ω κ)
    {x y} (h : p.point x = q.point y) {s t} (hst : s ≤ t) (X) :
    b.proj i p x t X ≫ₐ b.proj i q y s X = b.proj i p x t X := by
  have h₁ := b.realizes i p x t X
  have h₂ := b.realizes i q y s X
  have hr := (b.valid i).right_mono X (b.reg.plus_lower p q h hst)
  rw [← h₁.range, ← h₂.range] at hr
  apply (b.saturated _).faithful
  rw [AF.map_seq]
  exact Mor.ext fun z => by rw [Mor.seq_apply]; exact h₂.idem.mem_range.mp (hr ⟨z, rfl⟩)

set_option backward.isDefEq.respectTransparency.types false in
theorem comm (p : Page Ω ι) (x y s t X) :
    b.proj i p x s X ≫ₐ b.proj i p y t X = b.proj i p y t X ≫ₐ b.proj i p x s X := by
  have h := b.realizes i p x s X
  have k := b.realizes i p y t X
  apply (b.saturated _).faithful
  rw [AF.map_seq, AF.map_seq, h.idem.intertwiners h.idem,
      k.idem.invariant, k.idem.invariant, h.range, h.ker, k.range, k.ker]
  simp only [← (b.valid i).right_inf, ← (b.valid i).right_sup,
    b.reg.split_plus, b.reg.split_minus, and_self]

theorem gate_proj (p : Page Ω ι) (x t e X) :
    b.proj i p x t X ≫ₐ b.gate i e X = b.gate i e X ≫ₐ b.proj i (p.comap e) x t X := by
  have h := b.realizes i p x t X
  have k := b.realizes i (p.comap e) x t X
  apply (b.saturated _).faithful
  rw [AF.map_seq, AF.map_seq, h.idem.intertwiners k.idem,
      h.range, k.range, h.ker, k.ker, Mor.sends_iff_push, Mor.sends_iff_push,
      b.gate_right, b.gate_right, b.reg.gate_plus, b.reg.gate_minus]
  exact ⟨le_rfl, le_rfl⟩

theorem gate_one (X) : b.gate i 1 X = aid _ := by
  erw [gate_eq, gateRaw, b.reg.gate_one, (b.valid i).gate_refl, AF.map_aid]
  rfl

theorem gate_mul (e f X) :
    b.gate i (e * f) X = b.gate i e X ≫ₐ b.gate i f X := by
  erw [gate_eq, gateRaw, b.reg.gate_mul, (b.valid i).gate_trans, AF.map_seq]
  rfl

theorem algebraic : (b.step i).rowOp.Algebraic := by
  intro _ _ h X
  cases h with
  | idem p x t => exact (b.realizes i p x t X).row_idem
  | lower p q h hst => exact b.lower i p q h hst X
  | comm p x y s t => exact b.comm i p x y s t X
  | gate_one => exact b.gate_one i X
  | gate_mul e f => exact b.gate_mul i e f X
  | gate_proj p x t e => exact b.gate_proj i p x t e X

theorem realizes_pair (p : Page Ω ι) (x y s t X) :
    b.Realizes i
      (b.reg.plus p x s ⊓ b.reg.plus p y t)
      (b.reg.minus p x s ⊔ b.reg.minus p y t) X
      (b.proj i p x s X ≫ₐ b.proj i p y t X) := by
  have h := b.realizes i p x s X
  have k := b.realizes i p y t X
  have hc := congrArg (b.A (i+1)).gen.map (b.comm i p x y s t X)
  rw [AF.map_seq, AF.map_seq] at hc
  constructor
  · rw [AF.map_seq]
    exact h.idem.seq k.idem hc
  · erw [AF.map_seq, h.idem.range_seq k.idem hc, h.range, k.range, (b.valid i).right_inf]
  · erw [AF.map_seq, h.idem.ker_seq k.idem hc, h.ker, k.ker, (b.valid i).right_sup]

theorem priced {w r} (h : b.reg.canonical.Prices w r) :
    ∃ U V, IsCompl U V ∧ b.T.d b.P U = 0 ∧ b.T.d b.P V = 0 ∧ rk U = r ∧
      ∀ X, b.Realizes i U V X (((b.step i).rowOp.eval w).app X) := by
  induction h with
  | single p x t =>
    exact ⟨_, _, b.reg.isCompl p x t, b.reg.d_plus .., b.reg.d_minus p b.t_flat ..,
      b.reg.price .., b.realizes i p x t⟩
  | pair p x y s t =>
    exact ⟨_, _, b.reg.isCompl_pair p x y s t,
      b.t_flat.d_inf_zero (b.reg.d_plus ..) (b.reg.d_plus ..),
      b.t_flat.d_sup_zero (b.reg.d_minus p b.t_flat ..) (b.reg.d_minus p b.t_flat ..),
      b.reg.price_pair .., b.realizes_pair i p x y s t⟩
  | compl _ ih =>
    obtain ⟨U,V,hc,hu,hv,rfl,h⟩ := ih
    refine ⟨_, _, hc.symm, hv, hu, ?_, fun X => by
      rw [Panel.Action.eval, AT.sub_app, AT.id_app]
      exact (h X).compl⟩
    rw [eq_sub_iff_add_eq', ← rk_sup_add_rk_inf, hc.sup_eq_top, hc.inf_eq_bot, rk_bot, add_zero,
      Sb.rk_top, b.reg.unit]

theorem step_valid : (b.step i).Valid b.reg.canonical := by
  apply (b.dense i).valid (b.scales i) (b.algebraic i)
  intro w r h
  obtain ⟨U, V, -, hu, -, rfl, hr⟩ := b.priced i h
  constructor
  · intro X D
    rw [Passive.rect, (hr X).idem.push_eq (((b.step i).cell w).sends_genSub D)]
    exact (hr X).rect D
  · intro v X a r' D
    rw [Passive.winRect, ← winAt_map,
      ((hr X).win_idem v a r').push_eq (((b.step i).cell w).sends_winSub D)]
    exact (hr X).win_rect v a r' D
  · intro X D
    rw [Passive.rect, (hr X).idem.push_eq (((b.step i).cell w).sends_genSub D),
      (hr X).range]
    exact (b.valid i).d_rect D hu

end OAI.NumberTheory.Langlands.AR.Builder

/-!
# Swaps and final assembly of built passive ladders
-/

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I Ω : Type} {n : I → ℝ}

namespace Hom.Scales

variable {R S : AR n} {F : Hom R S} {r : ℝ} (hf : F.Scales r)
  {X Y : R.C} (f : Mor X Y)

include hf

theorem range_aux :
    F.genSub (R.gen.map f).range = (S.gen.map (F.row.map f)).range := by
  rw [← Mor.push_top, hf.genSub_push, genSub_top, Mor.push_top]

theorem ker_aux :
    F.genSub (R.gen.map f).ker = (S.gen.map (F.row.map f)).ker := by
  rw [← Mor.pull_bot, hf.genSub_pull, genSub_bot, Mor.pull_bot]

end Hom.Scales

namespace Builder

variable [SatAPI] (b : Builder n Ω) (i : ℕ)

theorem swap_proj {ι : Type} [Fintype ι] (p : Page Ω ι) (x t) (X : (b.A i).C)
    (s : Mor ((b.hom (i+1)).row ((b.hom i).row X)) ((b.hom (i+1)).row ((b.hom i).row X)))
    (hs : ∀ U, ((b.A (i+1+1)).gen.map s).push ((b.hom (i+1)).genSub ((b.cyl i).right X U)) =
      (b.cyl (i+1)).right ((b.hom i).row X) U) :
    (b.hom (i+1)).row.map (b.proj i p x t X) ≫ₐ s =
      s ≫ₐ b.proj (i+1) p x t ((b.hom i).row X) := by
  have h := b.realizes i p x t X
  have k := b.realizes (i+1) p x t ((b.hom i).row X)
  have hi :
      ((b.A (i+1+1)).gen.map ((b.hom (i+1)).row.map (b.proj i p x t X))).Idem := by
    rw [Mor.Idem, ← AF.map_seq, ← AF.map_seq, h.row_idem.eq]
  apply (b.saturated _).faithful
  rw [AF.map_seq, AF.map_seq, hi.intertwiners k.idem,
      ← (b.scales _).range_aux, ← (b.scales _).ker_aux,
      h.range, h.ker, k.range, k.ker, Mor.sends_iff_push, Mor.sends_iff_push, hs, hs]
  exact ⟨le_rfl, le_rfl⟩

theorem step_swap : (b.step i).HasSwap (b.step (i+1)) := by
  obtain ⟨s, hs, hr, hg⟩ := b.swap i
  let F := (b.hom i).seq (b.hom (i+1))
  let S : F.Cell F :=
    .ofFaithful (b.saturated _).faithful
      (fun X => (b.R (i+1+1)).fill.map (s.row.app X)) s.gen s.loc s.gen_sq s.loc_sq
  have hi : S.IsIso :=
    ⟨fun X => (b.R (i+1+1)).fill.map_isIso (hs.row X), hs.gen, hs.loc⟩
  refine ⟨S, (b.dense i).swap (b.scales i) (b.scales _) hi ?_⟩
  intro g X
  cases g with
  | proj p x t => exact b.swap_proj i p x t X (S.row.app X) (hr X)
  | gate e =>
    change (b.hom (i+1)).row.map (b.gate i e X) ≫ₐ S.row.app X =
      S.row.app X ≫ₐ b.gate (i+1) e ((b.hom i).row X)
    rw [gate_eq, Hom.sat_map_fill]
    have eq := congrArg (b.R (i+1+1)).fill.map (hg X (b.reg.gate e))
    rw [AF.map_seq, AF.map_seq] at eq
    exact eq

theorem output : Nonempty b.Output :=
  ⟨{ op := b.op
     good := ⟨fun i => (b.flat i).sat,
       b.step_valid, fun i => b.clocks i, b.step_swap⟩
     gate i e X := b.gate_eq i e X
     proj_gen i _ _ p x t X := (b.realizes i p x t X).range
     proj_win i v _ _ p x t X l r := (b.realizes i p x t X).win_range v l r }⟩

end Builder

public theorem builderAPI : BuilderAPI where
  builds := Builder.output

end OAI.NumberTheory.Langlands.AR
