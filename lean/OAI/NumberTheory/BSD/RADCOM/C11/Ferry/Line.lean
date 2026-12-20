module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Gauge
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Window
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Pencil
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Eval
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Read

/-!
# Line actions from realized families
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Port

variable {C : Sheet} [C.Linear KB]
variable {S : Shell C} {W : C.Ob} {X : AG.Space KB} (p : Port S W X)
variable {L M N : AG.Line X} {s t : X.Fn}

theorem sect_one (L : AG.Line X) : p.sect L L 1 = W.id :=
  congrArg Ob.Hom.arr (p.op.val_one (p.op.lframe_spec L))

theorem sect_add (hs : s ∈ (M-L).sects) (ht : t ∈ (M-L).sects) :
    p.sect L M (s+t) = p.sect L M s + p.sect L M t :=
  congrArg Ob.Hom.arr
    (p.op.val_add (p.op.lframe_spec L) (p.op.lframe_spec M) hs ht)

theorem sect_comp (hs : s ∈ (M-L).sects) (ht : t ∈ (N-M).sects) :
    p.sect L N (t*s) = p.sect M N t ⊚ p.sect L M s :=
  congrArg Ob.Hom.arr
    (p.op.val_mul (p.op.lframe_spec L) (p.op.lframe_spec M)
      (p.op.lframe_spec N) hs ht)

theorem sect_sca (L : AG.Line X) (a : KB) :
    p.sect L L (algebraMap KB X.Fn a) = W.sca a := by
  have h : p.op.readVal (p.op.lframe L) (p.op.lframe L) (algebraMap KB X.Fn a) =
      algebraMap KB p.op.A a :=
    p.op.readVal_eq_of (p.op.lframe_spec L).unit (by simp [mul_comm])
  rw [sect, Op.val, h, AlgHom.commutes, Ob.Hom.arr_algebraMap]

variable [C.Ab] {p} {c : Chart S ℝ}

theorem Valid.sect_integral (h : p.Valid c) (hs : s ∈ (M-L).sects) :
    c.Integral (p.ev L) (p.ev M) (p.sect L M s) :=
  h.good.integral_val (p.op.lframe_spec L) (p.op.lframe_spec M) hs

theorem Valid.zero (h : p.Valid c) :
    ∃ f, c.Isom p.base (p.ev 0) f :=
  ⟨_, (h.good.isom_change_line p.op.lframe_one
    (p.op.lframe_spec 0)).comp h.law h.good.isom_zero⟩

theorem Acts.on {f} (h : p.Acts c f) (v : p.Valid c) : f :ₒ W ⟶ W :=
  v.eta ▸ h.integral.on

end Port

section Exact

variable {D : Coh} [D.Strict]

theorem lift_shortExact [Coh.ChartTheory] {A B C : D.C.Ob} {f g : D.G.Arr}
    (x : D.chart.Tight A B f) (y : D.chart.Tight B C g) (h : ShortExact f g) :
    ShortExact (D.lift A B f) (D.lift B C g) := by
  obtain ⟨hf, sf⟩ := (D.chart_tight).1 x
  obtain ⟨hg, sg⟩ := (D.chart_tight).1 y
  refine ⟨⟨by simp, ?_⟩, hf.mono_lift.mpr h.mono, ?_⟩
  · apply sf.eq_of_eta (hg.right.saturated_ker (D.lift_on ..))
    rw [Map.cut_imT, Map.cut_kerT, hf.eta_lift, hg.eta_lift, h.eq]
  · rw [Arr.Epi, D.tgt_lift]
    apply sg.eq_of_eta (D.saturated_full C)
    rw [Map.cut_imT, Map.cut_fullT, hg.eta_lift, h.epi.im, hg.on.tgt]

variable {S : Shell D.G} {c : Chart S ℝ} {d : S.F → D.C.Ob}

theorem Realized.shortExact [Coh.ChartTheory] {F : D.G.Map D.G} [F.ExactOn]
    {l m n : F.Link} {A B C : S.F} {X Y Z : D.C.Ob} {f g : D.G.Arr}
    (x : Realized d A X l) (y : Realized d B Y m) (z : Realized d C Z n)
    (h : Direct F c d)
    (hf : c.Tight A B f) (hg : c.Tight B C g) (e : ShortExact f g) :
    ShortExact (D.lift X Y (l.arr m f)) (D.lift Y Z (m.arr n g)) := by
  apply lift_shortExact (x.tight y h hf) (y.tight z h hg)
  apply Map.Link.shortExact_arr _ _ _ _ _ e
  · rw [← x.src, ← y.src]; exact hf.on
  · rw [← y.src, ← z.src]; exact hg.on

end Exact

variable {D : Coh} [D.Strict] [D.Linear KB]
variable {S : Shell D.G} {c : Chart S ℝ} {d : S.F → D.C.Ob}
variable {Q W V : D.G.Ob} {X : AG.Space KB} {p : Port S W X}

def line (p : Port S W X) (g : Gauge Q.tensorLeft W V)
    (e : AG.Line X → D.C.Ob) : D.LineAction X where
  obj := e
  map L M s := D.lift (e L) (e M) (g.dag (p.sect L M s))
  map_on _ _ _ := D.lift_on ..

/-- Valid realization, with bundles e. -/
structure Realizes (p : Port S W X) (c : Chart S ℝ) (d : S.F → D.C.Ob)
    (g : Gauge Q.tensorLeft W V)
    (e : AG.Line X → D.C.Ob) : Prop where
  valid : p.Valid c
  display : Display Q c d
  at_ev (L) : Realized d (p.ev L) (e L) g.link

namespace Realizes

variable {g : Gauge Q.tensorLeft W V} {e : AG.Line X → D.C.Ob} (r : Realizes p c d g e)
include r

theorem form (L) : D.Form (e L) V := (r.at_ev L).form

theorem over : (line p g e).Over V := fun L => (r.form L).eta

theorem neutral {B} (b : Realized d p.base B g.link) (n : D.Neutral B) :
    D.Neutral (e 0) :=
  let ⟨_, hf⟩ := r.valid.zero
  n.of_iso (D.lift_on ..) (b.map_isom (r.at_ev _) r.display hf).iso_lift

theorem linear : (line p g e).Linear := by
  constructor
  intro L a
  change D.lift (e L) (e L) _ = (e L).sca a
  rw [Port.sect_sca, g.dag_sca]
  apply D.lift_eq (r.form _).bundle (r.form _).bundle (by constructor <;> simp)
  rw [D.η.arr_sca (D.η.dom_all _), (r.form _).eta]

variable {L M N : AG.Line X} {s t : X.Fn}

theorem sect (hs : s ∈ (M-L).sects) :
    D.Integral (e L) (e M) (g.dag (p.sect L M s)) :=
  (r.at_ev L).integral (r.at_ev M) r.display.direct (r.valid.sect_integral hs)

theorem eta_map (hs : s ∈ (M-L).sects) :
    D.η.arr ((line p g e).map L M s) = g.dag (p.sect L M s) :=
  (r.sect hs).eta_lift

theorem acts {f} (hf : p.Acts c f) :
    (line p g e).Acts (g.dag f) where
  integral L := (r.at_ev L).integral (r.at_ev L) r.display.direct (r.valid.ev_integral hf L)
  comm L M s hs := by
    rw [r.eta_map hs]
    exact g.comm (p.sect_on ..) (hf.on r.valid) (hf.comm _)

theorem pencil [Coh.ChartTheory] (L J : AG.Line X)
    (hs : s ∈ J.sects) (ht : t ∈ J.sects) (bpf : AG.Bpf s t) :
    ShortExact ((line p g e).col L J s t) ((line p g e).row L J s t) := by
  let M := L + J
  let N := M + J
  obtain ⟨hf, hg, h⟩ := r.valid.good.pencil
    (p.op.lframe_spec L) (p.op.lframe_spec M) (p.op.lframe_spec N) hs ht bpf
  have h' := (r.at_ev L).shortExact ((r.at_ev M).plus (r.at_ev M) r.display)
    (r.at_ev N) r.display.direct hf hg h
  change ShortExact
    (D.lift (e L) (e M ⊞ e M) (g.link.arr (g.link ⊞ g.link)
      ((p.sect L M s).pair (p.sect L M t))))
    (D.lift (e M ⊞ e M) (e N) ((g.link ⊞ g.link).arr g.link
      ((-p.sect M N t).copair (p.sect M N s)))) at h'
  rw [g.link.arr_pair _ _ (p.sect_on ..) (p.sect_on ..),
      g.link.arr_copair _ _ (p.sect_on ..).neg (p.sect_on ..),
      g.link.arr_neg _ (p.sect_on ..)] at h'
  change ShortExact
    (D.lift _ _ ((g.dag _).pair (g.dag _)))
    (D.lift _ _ ((-g.dag _).copair (g.dag _))) at h'
  have mem {s : X.Fn} (K : AG.Line X) (hs : s ∈ J.sects) :
      s ∈ (K + J - K).sects := by simpa
  rw [(r.sect (mem L hs)).lift_pair (r.sect (mem L ht)),
      (r.sect (mem M ht)).neg.lift_copair (r.sect (mem M hs)),
      (r.sect (mem M ht)).lift_neg] at h'
  exact h'

theorem ex [Coh.ChartTheory] : (line p g e).Ex where
  bundle L := (r.form L).bundle
  map_one L := by
    change D.lift (e L) (e L) _ = (e L).id
    rw [Port.sect_one, g.dag_id, ← (r.form L).eta]
    exact D.lift_id (r.form L).bundle
  map_add L M s t hs ht := by
    change D.lift (e L) (e M) _ = _
    rw [p.sect_add hs ht, g.dag_add (p.sect_on ..) (p.sect_on ..)]
    exact (r.sect hs).lift_add (r.sect ht)
  map_comp L M N s t hs ht := by
    change _ = D.lift (e L) (e N) _
    rw [p.sect_comp hs ht, g.dag_comp (p.sect_on ..) (p.sect_on ..)]
    exact ((r.sect ht).lift_comp (r.sect hs)).symm
  shortExact L J _ _ := r.pencil L J

end Realizes
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
