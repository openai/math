module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Product
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Base
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral

/-!
# Labels and calibration data from painted chests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open C12 CategoryTheory
open scoped Quaternion

section Labels

variable {C : Sheet} [C.Length] [C.Ranked]
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem all_map {X : C.Ob} {P : C.Arr → Prop} {L : Label X.End α}
    (h : ∀ E, P (L.proj E)) {f : α → β} (hf : Measurable f) (E) :
    P ((L.map f).proj E) := by
  by_cases m : MeasurableSet E
  · rw [L.proj_map hf m]; apply h
  · rw [Label.proj_nonmeas _ m, ← L.proj_empty]; apply h

end Labels

namespace Paint

variable {D : Coh} [D.Here] [D.Linear KB]
variable {S T : Shell D.G} {a : ℕ} {I : Type} [Fintype I] {J : Type*}
variable (p : Paint S T a I J)

def Y : Label p.B.End p.k.frames.Val := p.k.Y.tensorLeft p.Q
def R : Label (p.B*p.B).End (Rot a) := p.k.R.cyl₂ p.Q p.Q
def coarse : Label (p.B*p.B).End p.k.frames.PairVal := (p.Y.tensor p.Y).pair p.R

section
omit [D.Here]

theorem dag (f) (hf : f :ₒ p.k.W ⟶ p.k.W) :
    p.g.dag f = p.Q.id * f :=
  Gauge.dag_left p.Q hf

theorem Y_proj (E) : p.Y.proj E = p.g.dag (p.k.Y.proj E) := by
  rw [Y, Label.proj_tensorLeft, p.dag _ (p.k.Y.on_proj E)]

theorem proj_cyl₂ {α : Type} [MeasurableSpace α] [Nonempty α]
    (L : Label (p.k.W*p.k.W).End α) (E) :
    (L.cyl₂ p.Q p.Q).proj E = p.g2.dag (L.proj E) := by
  rw [Label.proj_cyl₂, ← Ob.inv_interchange p.Q p.Q p.k.W p.k.W]
  rfl

theorem R_proj (E) : p.R.proj E = p.g2.dag (p.k.R.proj E) :=
  p.proj_cyl₂ _ E

end

variable {Z : Type*}

def cal (o : J) (r : Setting Z → J) : CalBase D a I Z where
  X := p.k.X
  marks := p.k.marks
  P := p.k.P
  left := p.k.left
  right := p.k.right
  F ρ := p.one (r ρ)
  G ρ τ := p.two (r ρ) (r τ)
  γ ρ τ := p.gamma (r ρ) (r τ)
  B := p.B
  N := p.base o
  S := p.k.frames
  Y := p.Y
  R := p.R

namespace Valid
variable {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {b : S.Box S T}
variable {v : J → ℍ} {p} (h : p.Valid c d b v)
include h

set_option synthInstance.maxHeartbeats 80000 in
theorem R_acts (z w E) : p.k.two.Acts (d z w) (p.k.R.proj E) := by
  rw [← Label.map_snd_pair h.chest.comm]
  exact all_map (h.chest.pair_acts z w) measurable_snd E

set_option synthInstance.maxHeartbeats 80000 in
theorem comm : (p.Y.tensor p.Y).Commutes p.R := by
  rw [Y, ← Label.cyl₂_tensor]
  exact h.chest.comm.cyl₂ _ _

set_option synthInstance.maxHeartbeats 80000 in
theorem coarse : p.coarse = p.k.coarse.cyl₂ p.Q p.Q := by
  rw [Chest.coarse, Label.cyl₂_pair h.chest.comm, Label.cyl₂_tensor]
  rfl

theorem coarse_compat (m n E) :
    (p.two m n).Compat (p.gamma m n) (p.coarse.proj E) := by
  rw [h.coarse, p.proj_cyl₂]
  exact h.compat m n (h.chest.pair_acts _ _ _)

set_option synthInstance.maxHeartbeats 80000 in
theorem YY_compat (m n E) :
    (p.two m n).Compat (p.gamma m n) ((p.Y.tensor p.Y).proj E) := by
  rw [← Label.map_fst_pair h.comm]
  exact all_map (h.coarse_compat m n) measurable_fst E

set_option synthInstance.maxHeartbeats 80000 in
theorem Y_compat_1 (m n E) :
    (p.two m n).Compat (p.gamma m n) ((p.Y.tensorRight p.B).proj E) := by
  rw [← Label.fst_tensor p.Y p.Y]
  exact all_map (h.YY_compat m n) measurable_fst E

set_option synthInstance.maxHeartbeats 80000 in
theorem Y_compat_2 (m n E) :
    (p.two m n).Compat (p.gamma m n) ((p.Y.tensorLeft p.B).proj E) := by
  rw [← Label.snd_tensor p.Y p.Y]
  exact all_map (h.YY_compat m n) measurable_snd E

theorem coarse_deg (m n L E) :
    D.deg (p.e2 m n L) (p.coarse.cut E) =
      (d (v m) (v n)).deg (p.k.two.ev L) (p.k.coarse.cut E) := by
  have t := h.two m n
  have a := h.chest.pair_acts (v m) (v n) E
  have reg : (d (v m) (v n)).Reg (p.k.two.ev L) (p.k.coarse.cut E) :=
    (t.valid.ev_integral a L).im t.valid.law
  rw [h.coarse, Label.cut_cyl₂]
  exact ((t.at_ev L).isom.deg_map (t.display.reg reg)).trans (t.display.deg reg)

theorem coarse_len (m n : J) (E) :
    len (p.coarse.cut E) = len (p.k.coarse.cut E) := by
  rw [h.coarse, Label.cut_cyl₂, (p.Q.iso_interchange ..).mono.len_map]
  · rw [Cut.len_mul le_rfl (p.k.coarse.cut_le_full _), Ob.len_full,
      (h.pair m n).rk, one_mul]
  · rw [Ob.src_interchange]
    exact Cut.mul_le_full le_rfl (p.k.coarse.cut_le_full _)

theorem linear (o : J) (r : Setting Z → J) : (p.cal o r).Linear where
  unary ρ := (h.one (r ρ)).linear
  pair ρ τ := (h.two (r ρ) (r τ)).linear

set_option synthInstance.maxHeartbeats 80000 in
theorem good [Coh.ChartTheory] (o : J) (r : Setting Z → J) (s : Z → ℍ)
    (e : ∀ ρ, v (r ρ) = ρ.val s) (n : ∀ m, D.Neutral (p.base m)) :
    (p.cal o r).Good s where
  gen := (h.form o).eta
  neutral := n o
  pos := by
    change 0 < (p.Q * p.k.W).rk
    rw [Ob.rk_mul, (h.unary o).rk, one_mul]
    exact h.chest.pos
  ex ρ := (h.one (r ρ)).ex
  over ρ := (h.one (r ρ)).over
  neutral_zero ρ := (h.one _).neutral (h.base _) (n (r ρ))
  ex_pair ρ τ := (h.two (r ρ) (r τ)).ex
  over_pair ρ τ := (h.two (r ρ) (r τ)).over
  product ρ τ := h.product (r ρ) (r τ)
  cocycle := h.chest.cocycle.cyl₂ p.Q
  comm_1 := by
    change p.R.Commutes (p.Y.tensorRight p.B)
    rw [← Label.fst_tensor p.Y p.Y]
    exact h.comm.symm.map_right Prod.fst
  comm_2 := by
    change p.R.Commutes (p.Y.tensorLeft p.B)
    rw [← Label.snd_tensor p.Y p.Y]
    exact h.comm.symm.map_right Prod.snd
  Y_compat_1 ρ τ E := h.Y_compat_1 (r ρ) (r τ) E
  Y_compat_2 ρ τ E := h.Y_compat_2 (r ρ) (r τ) E
  Y_acts ρ E := by
    change (p.one (r ρ)).Acts (p.Y.proj E)
    rw [Y_proj]
    exact (h.one (r ρ)).acts (h.chest.unary_acts _ _)
  R_compat ρ τ E := by
    change (p.two (r ρ) (r τ)).Compat _ (p.R.proj E)
    rw [R_proj]
    exact h.compat _ _ (h.R_acts _ _ _)
  R_acts_amp ρ E := by
    change ((p.one (r ρ)).amp (p.base o)).Acts (p.R.proj E)
    rw [R_proj]
    exact h.acts_amp _ _ (h.R_acts _ _ _)
  R_compat_amp ρ τ E := by
    change ((p.two (r ρ) (r τ)).amp (p.base o)).Compat _ ((p.R.tensorLeft p.B).proj E)
    rw [Label.proj_tensorLeft, R_proj]
    exact h.compat_amp _ _ _ (h.R_acts _ _ _)
  coarse_bound ρ τ x y E hE bnd he := by
    change D.deg (p.e2 (r ρ) (r τ) (p.k.pairLine x y)) (p.coarse.cut E) ≤ len (p.coarse.cut E) * bnd
    rw [h.coarse_deg, h.coarse_len o o, e, e τ]
    exact h.chest.bound _ _ x y E hE bnd he

theorem opt (m : J) (e : v m = 1) (x t)
    (call : (D.D (p.e m (p.k.unaryLine x))).H t =
      ((c 1).D (p.k.one.ev (p.k.unaryLine x))).H t) :
    (D.D (p.e m (p.k.unaryLine x))).Opt t (p.Y.cut (p.k.high x t)) := by
  let A := p.k.one.ev (p.k.unaryLine x)
  let X := p.k.Y.cut (p.k.high x t)
  have s := h.unary m
  rw [e] at s
  rw [Y, Label.cut_tensorLeft]
  obtain ⟨reg, score⟩ := h.chest.opt x t
  refine ⟨s.reg reg, ?_⟩
  rw [call]
  change D.deg (p.unary m A) (p.Q.full * X) - t * len (p.Q.full * X) = _
  have bound : X ≤ p.k.W.full := p.k.Y.cut_le_full _
  have deg : (c 1).Reg A X := reg
  rw [s.deg deg, Cut.len_mul le_rfl bound, Ob.len_full, s.rk, one_mul]
  exact score

theorem prefixAt [One Z] (o : J) (r : Setting Z → J)
    (e : v (r .lhs) = 1) {out : D.G.Cut → Prop} {x t}
    (pre : PrefixAt ((c 1).D (p.k.one.ev (p.k.unaryLine x)))
      ((p.cal o r).D .lhs x) ((p.cal o r).D .rhs x) out t) :
    (p.cal o r).PrefixAt out x t where
  lhs := pre.lhs
  rhs := pre.rhs
  opt _ hx l k := h.opt _ e x t (pre.call hx l k)

end Valid
end Paint
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
