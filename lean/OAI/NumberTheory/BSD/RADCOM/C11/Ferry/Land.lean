module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Unload
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Cal

/-!
# Calibrate after landing at a palette
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open C12 CategoryTheory
open scoped Quaternion
open Diag

namespace Land

variable [UPTheory]
variable {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear KB]
variable {ι : Type 1} {U : Ultrafilter ι}
variable {F : W.Strong V} {L : Joint U V D}
variable {G : QGroup} {Φ : CoreAction W G} {M : Rig F L Φ}
variable {S T : Shell D.G}
variable {a : ℕ} {I : Type} [Fintype I]
variable (p : Palette G F L S T) (k : Chest S T a I)

abbrev paint : Paint S T a I (Dial G ι) :=
  ⟨k, p.Q, p.unary, p.pair⟩

abbrev cal : CalBase D a I (ZSeq G ι) :=
  (paint p k).cal .blank Setting.dial

def packs : (cal p k).Packs F L where
  P := p.pack .blank k.one.base
  H q l := p.pack (.H q) (k.one.ev l)
  shift := p.shift

structure Valid (M : Rig F L Φ) (c : ℍ → Chart S ℝ) (d : ℍ → ℍ → Chart T ℝ) (B : S.Box S T) : Prop where
  palette : p.Valid M c d B
  chest : k.Valid c d B

namespace Valid

variable {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {b : S.Box S T}
variable {p k} (h : Valid p k M c d b)
include h

theorem painted : (paint p k).Valid c d b (fun m => m.val U) :=
  ⟨h.chest, h.palette.unary, h.palette.pair, h.palette.pairs⟩

/-- At blank, identity gives an isometry between each eval and base.
All rational morphisms are integral, because all degrees are zero. -/
theorem blank_isom (l) : (c 0).Isom (k.one.ev l) k.one.base k.W.id := by
  have t := h.chest.one 0
  have r := t.robust.rational_objL (k.one.op.lframe_spec l)
  have d0 : (c 0).d (k.one.ev l) = 0 := h.chest.blank (t.law.full (t.ev_ok l))
  have d1 : (c 0).d k.one.base = 0 := h.chest.blank (t.law.full t.ok)
  have i : (c 0).Integral (k.one.ev l) k.one.base k.W.id :=
    ⟨r, sub_eq_zero.mpr (d0.trans (h.chest.blank r.reg).symm)⟩
  exact i.isom t.law k.W.iso_id (d1.trans d0.symm).le

variable {m : Dial G ι}

theorem blank_same [Pack.Same.Laws F L] (l) :
    (p.pack .blank (k.one.ev l)).Same (packs p k).P := by
  have i := (h.palette.pack .blank trivial).isom (h.blank_isom l)
  rw [← Ob.id_mul] at i
  have e : (p.pack .blank (k.one.ev l)).base = p.Q * k.W :=
    i.graph.on.src.symm.trans rfl
  apply Pack.Same.of_isom
  rw [e]
  exact i

theorem Y (hm : m.IsH) (E) (A)
    (i : (c (m.val U)).Integral A A (k.Y.proj E)) :
    (p.pack m A).Graph (p.pack m A) ((cal p k).Y.proj E) := by
  change (p.pack m A).Graph _ ((k.Y.tensorLeft p.Q).proj E)
  rw [Label.proj_tensorLeft]
  exact (h.palette.pack m hm).graph i

theorem R [Pack.Graph.Laws F L] [Pack.Isom.Laws F L]
    (hm : m.IsH) (E) {A} (o : S.Ok A) (e : S.η A = k.W)
    (i : (d (m.val U) 0).Integral (b.box A k.one.base) (b.box A k.one.base) (k.R.proj E)) :
    (p.pack m A * (packs p k).P).Graph (p.pack m A * (packs p k).P)
      ((cal p k).R.proj E) := by
  have a := (h.palette.pairPack m .blank hm trivial).graph i
  have g := h.palette.packPairs m .blank hm trivial o (h.chest.one 0).ok
  rw [e, (h.chest.one 0).eta] at g
  change Pack.Graph _ _ ((paint p k).R.proj E)
  rw [Paint.R_proj]
  exact g.graph.comp (a.comp g.inv.graph)

theorem sect (hm : m.IsH) {l n : AG.Line k.X} {s} (hs : s ∈ (n-l).sects) :
    (p.pack m (k.one.ev l)).Graph (p.pack m (k.one.ev n))
      ((paint p k).g.dag (k.one.sect l n s)) := by
  rw [(paint p k).dag _ (k.one.sect_on ..)]
  exact (h.palette.pack m hm).graph ((h.chest.one _).sect_integral hs)

theorem prefix_proof [Pack.Same.Laws F L] : (cal p k).Prefix (packs p k).P.Wit := by
  intro x
  apply Dense.mono _ (h.palette.dense_prefix ((h.chest.one 0).ev_ok (k.unaryLine x)))
  intro t ht
  apply h.painted.prefixAt .blank Setting.dial rfl
  exact ⟨ht.lhs, ht.rhs, fun hx => ht.call ((h.blank_same _).symm.wit hx)⟩

theorem packs_valid [Pack.Same.Laws F L] [Pack.Graph.Laws F L]
    [Pack.Isom.Laws F L] [Rig.Ready.Laws M] :
    (packs p k).Valid M where
  nl := h.palette.nl (h.chest.one 0).ok
  tgt := (h.palette.pack .blank trivial).tgt (h.chest.one 0).ok
  Y E := h.Y (m := .blank) trivial E _ (h.chest.unary_acts _ E).integral
  R E := h.R (m := .blank) trivial E (h.chest.one 0).ok (h.chest.one 0).eta
    (h.chest.integral_box_base (h.painted.R_acts 0 0 E))
  tgt_hor q l := (h.palette.pack (.H q) trivial).tgt ((h.chest.one 0).ev_ok l)
  Y_hor q l E := h.Y (m := .H q) trivial E _
    ((h.chest.one _).ev_integral (h.chest.unary_acts _ E) l)
  R_hor q l E := h.R (m := .H q) trivial E ((h.chest.one 0).ev_ok l)
    ((h.chest.one 0).ev_eta l)
    (h.chest.integral_box_left (h.painted.R_acts q.val 0 E) l)
  map_hor q _ _ _ hs :=
    Eq.mpr (congrArg (Pack.Graph _ _) ((h.painted.one (.H q)).eta_map hs))
      (h.sect (m := .H q) trivial hs)
  ready q l := (h.palette.ready ((h.chest.one 0).ev_ok l) q).same
    (h.palette.nl (h.chest.one 0).ok) (h.blank_same l)
  map_vert q l n _ hs :=
    ⟨_, (h.blank_same l).graph_congr (h.blank_same n) (h.sect (m := .blank) trivial hs),
      fun z => (h.painted.one (.V q z)).eta_map hs⟩

theorem result [Coh.ChartTheory] [Pack.Same.Laws F L] [Pack.Graph.Laws F L]
    [Pack.Isom.Laws F L] [Rig.Ready.Laws M] (hn : p.Neutral k.one.base) :
    (cal p k).Valid M where
  good := h.painted.good .blank Setting.dial _ (fun ρ => ρ.val_dial _) hn
  linear := h.painted.linear .blank Setting.dial
  witnesses := ⟨_, h.packs_valid, h.prefix_proof⟩

end Valid
end Land

public theorem land [Coh.ChartTheory] [BareTheory.{1}] : Unload where
  realize hp _ _ _ _ hk hn :=
    ⟨_, (Land.Valid.mk hp hk).result hn⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
