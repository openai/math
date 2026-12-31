module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.Flux
public import OAI.NumberTheory.Langlands.CellFlame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer.CellPaste
public import OAI.NumberTheory.Langlands.BlochKato.Spin
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Fresh external heating charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Scope Descent Trace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)
namespace Meter

open ArithmeticGeometry.Langlands

variable {C} (A : C.Meter) (q : Dial C.Ext)

open ArithmeticIntersections.Packet

variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
include A

open scoped RealInnerProductSpace in
private lemma slope (m : F.Model) (hm : m.Admissible) (D : B.D) :
    ∃ b, ∀ a : ℝ, χ (twist (a • D) m) = χ m + a * b + a ^ 2 * B.form D := by
  refine ⟨polar m.charges (B.D.deg D) - ⟪m.spectral ⊤,B.cls D⟫, fun a => ?_⟩
  have e := A.affine.full hm (a • D)
  simp only [inc,map_smul,polar,Pi.smul_apply,smul_eq_mul,B.form_smul,inner_smul_right] at e
  unfold polar
  linarith

lemma flux_bare {m : F.Model} (hm : m.Admissible) (center : q.up.mean = 0)
    (apart : ∀ u i, Apart (twist u m).val (q.frame.cell i)) (D : B.D) :
    A.flux q D m = dist q.up 0 ^ 2 * B.form D := by
  let r i := rk (q.frame.cell i)
  let N i := twist (q.f i • D) m
  have unit : ∑ i, r i = 1 := External.Standard.rk_sum q.frame A.std
  have t : (A.tilted q D m).Trace r N := by
    constructor
    · exact unit
    intro w
    change (F.ell w ((q.frame.map C.ext.inc).blend (fun i => (N i).val)) ⊥).toReal = _
    rw [C.ext.ell_blend q.frame _ (fun i => (N i).small) (fun i => apart _ i),ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (A.std.nonneg _)]
      rfl
    exact fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((N i).small.finite ..).ne
  have sum : χ (A.tilted q D m) = ∑ i, r i * χ (twist (q.f i • D) m) := by
    unfold χ
    rw [t.chi (fun i => (A.affine.twist hm _).finite),EReal.toReal_coe]
  have mu : ∑ i, r i * q.f i = 0 := (q.frame.mean_point q.f).symm.trans center
  obtain ⟨b,e⟩ := A.slope m hm D
  rw [flux,sum,Dial.up,← q.frame.point_zero,q.frame.dist_sq_point]
  simp only [e,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
    Pi.zero_apply, sub_zero,mu,unit]
  simp [r]

variable [OrdinaryAPI] [RoomAPI]
variable [Fintype B.Bad] {ι : Type} [Fintype ι] {d : ι → B.D}
variable {x : ι → Score2 C.Ext}

def Fresh (x : ι → Score2 C.Ext) : Prop := ∀ s, Apart x (q.frame s)

lemma flux_cold (t : Tray d) (fx : Fine x) (center : q.up.mean = 0)
    (fresh : Fresh q x) (D) :
    A.flux q D (C.bill d x (fun _ => F.free)) = dist q.up 0 ^ 2 * B.form D := by
  have hm := Coin.base A.affine
  refine A.flux_bare q (A.adm t fx hm) center (fun u i => ?_) D
  apply apart_comm.mpr
  exact (fresh {i}).symm.imp fun g h => by
    have e := A.bill_smul F.ren (fun _ _ => rfl) (fun _ _ => C.ext.inc_smul ..)
      t g fx hm
    have k : g • (fun _ : Bank B => F.free) = fun _ => F.free := by
      funext p; exact (F.ren g).model_free
    rw [h,k] at e
    change _ = (F.ren g).model _ at e
    change (F.ren g) _ = _
    rw [← (F.ren g).val_model,(F.ren g).twist_model,← e]
omit [OrdinaryAPI] [RoomAPI] [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
  [Fintype B.Bad] [Fintype ι] in
lemma frozen (bare : BareProduct C.Ext) (fr : Fresh q x) (i t) :
    q.frame.Framed ((x i).ge t) := by
  set a := (x i).ge t
  have g s : rk (a ⊓ q.frame s) = rk a * rk (q.frame s) := by
    apply bare.rk_inf
    apply apart_comm.mpr
    refine (fr s).symm.imp fun g h => ?_
    simpa [a] using congrArg (fun v => (v i).ge t) h
  refine q.frame.framed_of_seams (fun u v n => ⟨{u}, q.frame.seam_iff.mpr ?_, by simp [Ne.symm n]⟩)
  generalize ({u} : Set q.ι) = s
  have c : IsCompl (q.frame s) (q.frame sᶜ) := by
    rw [isCompl_iff,disjoint_iff,codisjoint_iff,← q.frame.union,← q.frame.inter]
    simp
  apply (sup_le inf_le_left inf_le_left).eq_or_lt.resolve_right
  intro e
  have p := rk_sup_add_rk_inf (q.frame s) (q.frame sᶜ)
  rw [c.inf_eq_bot,c.sup_eq_top,A.std.bot,A.std.top,add_zero] at p
  have k := rk_sup_add_rk_inf (a ⊓ q.frame s) (a ⊓ q.frame sᶜ)
  rw [(c.disjoint.mono inf_le_right inf_le_right).eq_bot,A.std.bot,g,g,add_zero,← mul_add,
    ← p, mul_one] at k
  exact (rk_strictMono e).ne k

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
