module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TestFacts
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Restrict
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Axis transport

Relabeling and freezing axes are special cases of an extension
changing widths and ray rows. At PD widths the spans are preserved;
the selected axes on a diagonal width become a subset of axes on
a diagonal width. This ensures the axioms all descend by precomposition:
including grid estimates (thanks to indexing axes flexibly).
-/

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open WallDom Sheet

noncomputable section

def wall (ray : QRow ℕ → QRow ℕ) (p : Wall ℤ) : Wall ℤ :=
  {p with v := ray p.v}

structure Extension (s t : Finset ℕ) where
  width : HMat ℕ → HMat ℕ
  ray : QRow ℕ → QRow ℕ
  axis : ℕ → ℕ
  valid {A} : (rat s).Valid A → (rat t).Valid (width A)
  pd {A} : (rat s).Valid A → A.PosDefOn s → (width A).PosDefOn t
  diag {A} : (rat s).Valid A → A.Diagonal → (width A).Diagonal
  row {v} : PacketRow s v → PacketRow t (ray v)
  step {p : Wall ℤ} : (rat s).Step p → (rat t).Step (wall ray p)
  add (A) (p : Wall ℤ) : width (A + p.wt) = width A + (wall ray p).wt
  span {A v} : (rat s).Valid A → A.PosDefOn s → PacketRow s v →
    (width A).span t (ray v) = A.span s v
  maps : Set.MapsTo axis s t
  inj : Set.InjOn axis s
  unit (i) : ray (QMat.unitRow i) = QMat.unitRow (axis i)
  pair (i j) (z : ℤ) : ray (QMat.unitRow i + z • QMat.unitRow j) =
    QMat.unitRow (axis i) + z • QMat.unitRow (axis j)

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {s t : Finset ℕ} {c c' K : ℝ} {q : PacketRF W P E}

namespace Extension
variable (e : Extension s t)

def pre (q : PacketRF W P E) : PacketRF W P E where
  X A := q.X (e.width A)
  d p A := q.d (wall e.ray p) (e.width A)
  cut A B w v := q.cut (e.width A) B w (e.ray v)

lemma cut (q : PacketRF W P E) (A B w v) :
    (e.pre q).cut A B w v = q.cut (e.width A) B w (e.ray v) := rfl

lemma into (q : PacketRF W P E) (p A) :
    (e.pre q).into p A = q.into (wall e.ray p) (e.width A) := by
  have eq := e.add (A - p.wt) p
  rw [sub_add_cancel] at eq
  unfold WallRep.into
  rw [eq, add_sub_cancel_right]
  rfl

lemma diagonal {A i} (a : (rat s).Valid A) (pd : A.PosDefOn s)
    (d : A.Diagonal) (hi : i ∈ s) :
    A.diagonal i = (e.width A).diagonal (e.axis i) := by
  rw [← pd.span_unitRow (fun _ hij => d hij) hi, ← e.span a pd (.axis hi), e.unit]
  exact (e.pd a pd).span_unitRow (fun _ hij => e.diag a d hij) (e.maps hi)

lemma basic (h : q.Basic t c) (hw : (e.pre q).toWallRep.IsRat s c') :
    (e.pre q).Basic s c' where
  wall := hw
  le a v := h.le (e.valid a) (e.row v)
  packet a pd v := by
    rw [← e.span a pd v]
    exact h.packet (e.valid a) (e.pd a pd) (e.row v)
  map_wall a step v B w g b := by
    rw [e.cut, e.cut, e.add]
    exact h.map_wall (e.valid a) (e.step step) (e.row v) ..
  inf a pd v rt nt le B w g := by
    rw [← e.span a pd v] at le ⊢
    rw [e.into]
    exact h.inf (e.valid a) (e.pd a pd) (e.row v) rt nt le ..
  inf_spec a pd v rt nt le _ _ hp hd B w g := by
    rw [← e.span a pd v] at le ⊢
    rw [e.into]
    exact h.inf_spec (e.valid a) (e.pd a pd) (e.row v) rt nt le hp hd ..
  fam a pd d B w := by
    have f := h.fam (e.valid a) (e.pd a pd) (e.diag a d) B w
    simp only [axes, packet, e.cut, e.unit]
    refine ⟨bot_le, fun hi => ?_, fun hi hj n => ?_⟩
    · rw [e.diagonal a pd d hi]
      exact f.fan (e.maps hi)
    · rw [e.diagonal a pd d hi]
      exact f.stable (e.maps hi) (e.maps hj) (n ∘ e.inj hi hj)
  pair a pd d hi hj n hz B w g g' b b' nb nb' := by
    simp only [e.cut, e.unit, e.pair]
    exact h.pair (e.valid a) (e.pd a pd) (e.diag a d) (e.maps hi) (e.maps hj)
      (n ∘ e.inj hi hj) hz B w g g' nb nb'
  reg a v := h.reg (e.valid a) (e.row v)

def grid (r : GridTest E) : GridTest E :=
  {r with A := e.width r.A, v := e.ray ∘ r.v}

lemma grid_valid {r : GridTest E} (hr : r.Valid s) : (e.grid r).Valid t where
  valid := e.valid hr.valid
  pd := e.pd hr.valid hr.pd
  row _ hi := e.row (hr.row _ hi)
  shape := by
    rcases hr.shape with m | ⟨d, f, maps, inj, eq⟩
    · exact .inl m
    · refine .inr ⟨e.diag hr.valid d, e.axis ∘ f, e.maps.comp maps, e.inj.comp inj maps,
        fun i hi => ?_⟩
      exact (congrArg e.ray (eq i hi)).trans (e.unit _)
  pos := hr.pos

lemma full (h : q.Full t c K) (hw : (e.pre q).toWallRep.IsRat s c') :
    (e.pre q).Full s c' K := by
  have b := e.basic h.toBasic hw
  refine ⟨b, h.K_nonneg, b.priceBound_iff'.mpr ⟨?_, ?_⟩⟩
  · intro r hr
    have eq (i) (hi : i ∈ r.I) : (e.grid r).a t i = r.a s i :=
      e.span hr.valid hr.pd (hr.row _ hi)
    have ker : (e.pre q).gridCut s r = q.gridCut t (e.grid r) := by
      apply PacketGrid.ker_congr
      intro i hi g
      rw [eq i hi]
      rfl
    have bd : PacketGrid.bound r.B K (r.a s) r.I r.n =
        PacketGrid.bound r.B K ((e.grid r).a t) r.I r.n := by
      unfold PacketGrid.bound
      congr 2
      exact Finset.sum_congr rfl (fun i hi => by rw [eq i hi])
    rw [gridPrice, ker, bd]
    exact (h.priceBound_iff'.mp h.priceBound).1 (e.grid_valid hr)
  · intro A v a pd hv
    rw [← e.span a pd hv]
    exact (h.priceBound_iff'.mp h.priceBound).2 (e.valid a) (e.pd a pd) (e.row hv)

end Extension

section Rename
variable {f : ℕ → ℕ}

lemma image_eq (b : Set.BijOn f s t) : s.image f = t :=
  Finset.coe_injective ((Finset.coe_image ..).trans b.image_eq)

def rename (b : Set.BijOn f s t) : Extension s t where
  width A := A.ren f
  ray v := v.renR f
  axis := f
  valid := (axes_ren false b.mapsTo b.injOn).valid
  pd a p := by
    rw [← image_eq b]
    exact (a.1.posDefOn_ren b.injOn).mpr p
  diag a d i j ne := by
    by_contra n
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((a.1.ren f).1 n)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ((a.1.ren f).2 n)
    exact n ((a.1.ren_apply b.injOn hi hj).trans (d (ne ∘ congrArg f)))
  row h := h.ren b
  step := (axes_ren false b.mapsTo b.injOn).step
  add A p := by
    rw [HMat.ren_add, ← Wall.wt_ren]
    rfl
  span a _ v := by
    rw [← image_eq b]
    exact a.1.span_ren v.cols b.injOn
  maps := b.mapsTo
  inj := b.injOn
  unit _ := QMat.renR_unitRow ..
  pair i j z := by
    rw [QMat.renR_add, QMat.renR_unitRow, ← Int.cast_smul_eq_zsmul ℝ, QMat.renR_smul,
      QMat.renR_unitRow, Int.cast_smul_eq_zsmul]

public lemma basic_preRen (h : q.Basic t c) (b : Set.BijOn f s t) :
    (q.preRen f).Basic s c :=
  (rename b).basic h (h.wall.preRen b)

public lemma full_preRen (h : q.Full t c K) (b : Set.BijOn f s t) :
    (q.preRen f).Full s c K :=
  (rename b).full h (h.wall.preRen b)

end Rename

section Pad
variable {B : HMat ℕ}

lemma pad_shift (sub : s ⊆ t) (b : (rat (t \ s)).Valid B) :
    (rat s).Shift (rat t) B :=
  axes_shift (axes_mono false sub) (b.mono Finset.sdiff_subset)

def pad (sub : s ⊆ t) (b : (rat (t \ s)).Valid B)
    (p : B.PosDefOn (t \ s)) (d : B.Diagonal) : Extension s t where
  width A := B + A
  ray v := v
  axis := id
  valid := (pad_shift sub b).valid
  pd a h := by
    rw [add_comm, ← Finset.union_sdiff_of_subset sub]
    exact (a.1.posDefOn_add_union b.1 Finset.disjoint_sdiff).mpr ⟨h, p⟩
  diag _ da := d.add da
  row h := h.mono sub
  step k := k.mono sub
  add A p := (add_assoc B A p.wt).symm
  span a pd v := by
    rw [add_comm, ← Finset.union_sdiff_of_subset sub]
    exact pd.span_add_union p a.1 b.1 Finset.disjoint_sdiff v.cols
  maps _ hi := sub hi
  inj := Set.injOn_id _
  unit _ := rfl
  pair _ _ _ := rfl

lemma pad_wall (h : q.Basic t c) (sub : s ⊆ t) (b : (rat (t \ s)).Valid B) :
    (q.toWallRep.shift B).IsRat s (c * (B.restr (t \ s)).detP) where
  laws := h.wall.laws.shift (pad_shift sub b)
  cover := h.wall.cover.shift (pad_shift sub b)
  rk a := by
    have eq := b.1.detP_restr_add_union a.1 Finset.disjoint_sdiff.symm
    rw [Finset.union_comm, Finset.union_sdiff_of_subset sub] at eq
    rw [WallRep.shift_X, h.wall.rk ((pad_shift sub b).valid a), eq, mul_assoc]

public lemma basic_pad (h : q.Basic t c) (sub : s ⊆ t) (b : (rat (t \ s)).Valid B)
    (p : B.PosDefOn (t \ s)) (d : B.Diagonal) :
    (q.shift B).Basic s (c * (B.restr (t \ s)).detP) :=
  (pad sub b p d).basic h (pad_wall h sub b)

public lemma full_pad (h : q.Full t c K) (sub : s ⊆ t) (b : (rat (t \ s)).Valid B)
    (p : B.PosDefOn (t \ s)) (d : B.Diagonal) :
    (q.shift B).Full s (c * (B.restr (t \ s)).detP) K :=
  (pad sub b p d).full h (pad_wall h.toBasic sub b)

public lemma marked_pad {T : Tower} {m : MarkMap T (W.R P)}
    (h : q.Marked t m) (sub : s ⊆ t) (b : (rat (t \ s)).Valid B) :
    (q.shift B).Marked s (m.shift B) where
  laws := (h.laws.shift (pad_shift sub b)).restrict le_rfl (fun _ x => x.mono sub)
  cover := (h.cover.shift (pad_shift sub b)).restrict le_rfl (fun _ x => x.mono sub)
  linear := h.linear.shift (pad_shift sub b)
  map_cut {A H _ v} a grade mem hv _ C w g r := by
    change _ ≤ q.cut (B + (A + H)) C w v g r
    rw [← add_assoc]
    exact h.map_cut ((pad_shift sub b).valid a) (grade.mono sub) mem (hv.mono sub) trivial ..

end Pad

end
end OAI.NumberTheory.BSD.RADCOM.PacketRF
