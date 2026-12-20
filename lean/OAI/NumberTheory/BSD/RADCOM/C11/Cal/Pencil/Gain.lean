module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Flag
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology

/-!
# Degree inequality for a pencil fork

We conveniently do this one scalar test at a time (often a trace test).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

variable {C : Sheet} {V : C.Ob} {d : Deg (Lat V) ℝ}

structure Mask.Positive (m : Mask V) (d : Deg (Lat V) ℝ) : Prop where
  left {X} : d.Reg X → d.Reg (X ⊓ m.space)
  right {X} : d.Reg X → d.Reg (act mᶜ.p X)
  le {X} : d.Reg X → d.deg X ≤ d.deg (X ⊓ m.space) + d.deg (act mᶜ.p X)

structure Pencil.Fork.Gain (f : Pencil.Fork V)
    (d : Deg (Lat V) ℝ) (e : Bool → Deg (Lat V) ℝ) : Prop where
  reg {X} : d.Reg X → ∀ b, (e b).Reg (f.out b X)
  le {X} : d.Reg X →
    2 * d.deg X ≤ (e false).deg (f.out false X) + (e true).deg (f.out true X)
  top : 2 * d.deg ⊤ = (e false).deg ⊤ + (e true).deg ⊤

lemma add_le_deg_sup (l : d.Law) {X Y}
    (hx : d.Reg X) (hy : d.Reg Y) (disj : X ⊓ Y = ⊥) :
    d.deg X + d.deg Y ≤ d.deg (X ⊔ Y) := by
  simpa only [disj, l.deg_bot, zero_add] using l.supermod hx hy

private lemma cap_pushF {L : Type*} [RankLat L] {f : L → L} {a b c : ℝ} {x : F L}
    (h : Push c f) (hx : InCap a b x) : InCap a b (pushF f x) :=
  ⟨(h.pushF_anchor _).ge.trans (h.pushF_mono hx.1),
    (h.pushF_mono hx.2).trans (h.pushF_anchor _).le⟩

namespace Mask

lemma disjoint_of_le (m : Mask V) {X Y} (hx : X ≤ m.space) (hy : Y ≤ mᶜ.space) : X ⊓ Y = ⊥ :=
  le_bot_iff.mp ((inf_le_inf hx hy).trans m.disjoint.le)

namespace Positive
variable {m : Mask V} (h : m.Positive d) (l : d.Law)
include h l

lemma reg {X} (hx : d.Reg X) : d.Reg (m.grade X) :=
  l.sup (h.left hx) (h.right hx)

lemma le_grade {X} (hx : d.Reg X) : d.deg X ≤ d.deg (m.grade X) :=
  (h.le hx).trans (add_le_deg_sup l (h.left hx) (h.right hx)
    (m.disjoint_of_le inf_le_right (mᶜ.le_space _)))

lemma eq_of_stable {X} (hx : d.Reg X) (hs : Stable m.p X) :
    d.deg X = d.deg (X ⊓ m.space) + d.deg (X ⊓ mᶜ.space) := by
  rw [← mᶜ.act_of_stable (m.stable_compl hs)]
  exact (h.le hx).antisymm <| (add_le_deg_sup l (h.left hx) (h.right hx)
    (m.disjoint_of_le inf_le_right (mᶜ.le_space _))).trans
      (congrArg d.deg (m.grade_of_stable hs)).le

variable [C.Length] [C.Complete] {x : V.Flag}

lemma finReg (hx : d.FinReg x) : d.FinReg (m.gradeF x) := by
  refine ⟨hx.simple.push m.push, fun t => ?_⟩
  rw [cut_gradeF]
  exact h.reg l (hx.reg t)

lemma le_fd (hx : d.FinReg x) : d.fd x ≤ d.fd (m.gradeF x) := by
  refine integral_mono (hx.adm_of_bot l.deg_bot).integrable
    ((h.finReg l hx).adm_of_bot l.deg_bot).integrable fun t => ?_
  rw [Deg.slab, Deg.slab, cut_gradeF]
  exact sub_le_sub (h.le_grade l (hx.reg t)) le_rfl

end Positive

lemma cap_gradeF [C.Length] [C.Complete] (m : Mask V) {x : V.Flag} {a b : ℝ} (hx : InCap a b x) :
    InCap a b (m.gradeF x) :=
  cap_pushF m.push hx

end Mask

namespace Pencil.Fork

variable [C.Length] [C.Complete] {x : V.Flag}

lemma cap_outF (f : Fork V) {l u : ℝ} (hx : InCap l u x) (b) : InCap l u (f.outF b x) :=
  cap_pushF (f.push b) hx

variable {f : Fork V} {e : Bool → Deg (Lat V) ℝ} (h : f.Gain d e)
include h

lemma Gain.finReg (hx : d.FinReg x) (b) : (e b).FinReg (f.outF b x) := by
  refine ⟨hx.simple.push (f.push b), fun t => ?_⟩
  rw [cut_outF]
  exact h.reg (hx.reg t) b

lemma Gain.le_fd (hx : d.FinReg x)
    (hd : d.deg ⊥ = 0) (he : ∀ b, (e b).deg ⊥ = 0) :
    2 * d.fd x ≤ (e false).fd (f.outF false x) + (e true).fd (f.outF true x) := by
  have hi (b) := ((h.finReg hx b).adm_of_bot (he b)).integrable
  unfold Deg.fd
  rw [← integral_const_mul, ← integral_add (hi _) (hi _)]
  refine integral_mono ((hx.adm_of_bot hd).integrable.const_mul _) ((hi _).add (hi _)) ?_
  intro t
  simp only [Deg.slab, cut_outF, sub_add_sub_comm, mul_sub]
  exact sub_le_sub (h.le (hx.reg t)) (by split <;> simp [h.top])

end Pencil.Fork

section Chart
variable {c : Chart V.columnShell ℝ}

abbrev Integral (c : Chart V.columnShell ℝ) (a : V.End) : Prop :=
  c.Integral V.oneCol V.oneCol a.arr

lemma mask_positive {m : Mask V} (hc : c.Law) (h : Integral c mᶜ.p) :
    m.Positive c.single where
  left {X} hx := hc.inf hx (m.ker ▸ h.ker hc)
  right {X} hx := h.map hc hx
  le {X} hx := by
    have k := h.deg_map hc hx
    rw [m.ker] at k
    exact k

lemma act_deg_le {a : V.End} (hc : c.Law) (ha : Integral c a)
    {X} (hx : c.single.Reg X) (hk : ∀ Y, Y ≤ X → act a Y = ⊥ → Y = ⊥) :
    c.single.deg X ≤ c.single.deg (act a X) := by
  let Y : Lat V := ⟨(X : C.Cut) ⊓ a.arr.ker, show _ ≤ V.full from inf_le_left.trans X.2⟩
  have h : act a Y = ⊥ := by
    apply Subtype.ext
    exact (Arr.map_eq_bot_iff (by rw [a.on.src]; exact Y.2)).mpr inf_le_right
  have k := ha.deg_map hc hx
  have hy : Y ≤ X := show (Y : C.Cut) ≤ X from inf_le_left
  have hh : (X : C.Cut) ⊓ a.arr.ker = ⊥ := congrArg Subtype.val (hk Y hy h)
  rw [hh, hc.deg_bot trivial, zero_add] at k
  exact k

lemma single_law (hc : c.Law) : c.single.Law where
  inf h k := hc.inf h k
  sup h k := hc.sup h k
  bot := hc.bot trivial
  deg_bot := hc.deg_bot trivial
  supermod h k := hc.supermod h k

namespace Pencil

private lemma Double.gain_aux {m : Mask V} (g : Double m)
    (hc : c.Law) (h : ∀ b, Integral c (g.i b))
    {X} (hx : c.single.Reg X) (hk : X ≤ m.space) :
    c.single.Reg (g.copy X) ∧ 2 * c.single.deg X ≤ c.single.deg (g.copy X) := by
  have hr (b) : c.single.Reg (act (g.i b) X) := (h b).map hc hx
  refine ⟨(single_law hc).sup (hr _) (hr _), ?_⟩
  have hd (b) : c.single.deg X ≤ c.single.deg (act (g.i b) X) := by
    refine act_deg_le hc (h b) hx fun Y hy he => ?_
    rw [← m.act_fixed (hy.trans hk), ← show g.r b * g.i b = m.p by simp [g.ri],
      act_mul, he, act_bot]
  rw [two_mul]
  exact (add_le_add (hd _) (hd _)).trans
    (add_le_deg_sup (single_law hc) (hr _) (hr _) (g.disjoint ..))

lemma Fork.gain (f : Fork V) (hc : c.Law) (hm : Integral c f.mᶜ.p)
    (hl : ∀ b, Integral c (f.lo.i b)) (hh : ∀ b, Integral c (f.hi.i b)) :
    f.Gain c.single (fun _ => c.single) := by
  have k := mask_positive hc hm
  have l {X} (hx : c.single.Reg X) :=
    f.lo.gain_aux hc hl (k.left hx) inf_le_right
  have r {X} (hx : c.single.Reg X) :=
    f.hi.gain_aux hc hh (k.right hx) (f.mᶜ.le_space _)
  simp only [Double.copy_act] at r
  constructor
  · intro X hx
    exact fun | false => (l hx).1 | true => (r hx).1
  · intro X hx
    refine (mul_le_mul_of_nonneg_left (k.le hx) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_add]
    exact add_le_add (l hx).2 (r hx).2
  · exact two_mul _

end Pencil
end Chart

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
