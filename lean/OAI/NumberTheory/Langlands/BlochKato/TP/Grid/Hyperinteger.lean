module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Algebra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Assemble

/-!
# Gauges: hyperinteger action
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio Scale
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X} {I J : ℕ → Type}

namespace Hyper

/-! Same action as in `Scale.Transfer`; we repeat its construction
here for general weights, definitionally equal in the overlap. -/

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {s : ℕ → ℝ≥0∞}
  (T : Point.Transfer src uf.ultra s κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]

def zlin (a : HZ) : Module.End T.target.R (T.Obj V) :=
  T.lin fun i => a.rep i • LinearMap.id

private theorem rep_zlin {a : HZ} {d : ℕ → ℤ} (h : uf.cls d = a)
    (x : T.Obj V) :
    ∀ᶠ ω in T.env, T.rep (zlin T a x) ω = d (T.idx ω) • T.rep x ω := by
  filter_upwards [T.rep_lin (fun i => a.rep i • LinearMap.id) x, T.eventually (uf_read h)]
    with ω hx ha
  exact hx.trans (congrArg (· • T.rep x ω) ha)

variable (V) in
def hz : HZ →+* Module.End T.target.R (T.Obj V) where
  toFun := zlin T
  map_zero' := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun _ => (0:ℤ)) = 0 by ultra; simp) x,
      T.rep_zero (X := V)] with ω h h'
    exact h.trans ((zero_smul ..).trans h'.symm)
  map_add' a b := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun i => a.rep i + b.rep i) = a+b by ultra; simp) x,
      rep_zlin T a.cls_rep x, rep_zlin T b.cls_rep x,
      T.rep_add (zlin T a x) (zlin T b x)] with ω h ha hb he
    rw [ha, hb, ← add_smul] at he
    exact h.trans he.symm
  map_one' := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun _ => (1:ℤ)) = 1 by ultra; simp) x] with ω h
    exact h.trans (one_smul ..)
  map_mul' a b := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun i => a.rep i * b.rep i) = a*b by ultra; simp) x,
      rep_zlin T a.cls_rep (zlin T b x), rep_zlin T b.cls_rep x] with ω h ha hb
    rw [hb, ← mul_smul] at ha
    exact h.trans ha.symm


end Hyper

namespace System

abbrev hz (A : System X) {I : ℕ → Type} :
    HZ →+* Module.End X.T.target.R (A.ambient I) := Hyper.hz X.T _

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem rep_hz (a : HZ) (z : A.ambient I) :
    ∀ᶠ ω in X.T.env, ∀ i, X.T.rep (A.hz a z) ω i = a.rep (X.T.idx ω) • X.T.rep z ω i := by
  filter_upwards [Hyper.rep_zlin X.T a.cls_rep z] with ω h
  exact congrFun h

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem hz_mem {d : Plan P S I} (a : HZ) {z : A.ambient I}
    (hz : z ∈ A.w d) : A.hz a z ∈ A.w d := by
  rw [mem_w] at hz ⊢
  filter_upwards [hz, rep_hz a z] with ω h ha i
  rw [ha]
  exact zsmul_mem (h i) _

def hzW (A : System X) (a : HZ) (d : Plan P S I) : Module.End X.T.target.R (A.w d) :=
  (A.hz a).restrict (fun _ ↦ hz_mem a)

omit [PartialOrder S] [Turn S] in
theorem Read.hz {x d e C} {z : A.ambient I} {w : A.ambient J} (h : A.Read x d e C z w)
    (a : HZ) : A.Read x d e C (A.hz a z) (A.hz a w) := by
  filter_upwards [h, rep_hz a z, rep_hz a w] with ω h hz hw j m hm
  have t := zsmul_mem (h j m hm) (a.rep (X.T.idx ω))
  rw [smul_sub, ← hw] at t
  unfold Card.pick at *
  cases hc : (C _ j).src m <;> simpa [hc, hz] using t

end System

omit [Lattice P] in
theorem Chart.hz {d : Plan P S I} (c : Chart A d) (a : HZ) (z : A.w d) :
    c.iso (A.hzW a d z) = A.hzW a _ (c.iso z) := by
  refine Subtype.ext (X.T.ext ?_)
  filter_upwards [c.integers (fun n _ ↦ a.rep n) z (A.hzW a d z) (System.rep_hz a z.1),
    System.rep_hz a (c.iso z).1] with ω h h'
  exact funext fun i ↦ (h i).trans (h' i).symm

namespace Gauge

def image (g : Gauge A) (a : HZ) : Gauge A :=
  ⟨fun d ↦ (g.val d).map (A.hz a)⟩

def preimage (g : Gauge A) (a : HZ) : Gauge A :=
  ⟨fun d ↦ A.w d ⊓ (g.val d).comap (A.hz a)⟩

variable {g : Gauge A}

theorem preimage_rectRule (hg : g.RectRule) (a : HZ) : (g.preimage a).RectRule where
  le _ := inf_le_left
  read hd he _ _ hc _ _ hz hw hr :=
    ⟨hw, hg.read hd he hc hz.2 (System.hz_mem a hw) (hr.hz a)⟩

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (ok : A.OK)
include ok

theorem image_rectRule (hg : g.RectRule) (a : HZ) : (g.image a).RectRule where
  le hd := Submodule.map_le_iff_le_comap.mpr ((hg.le hd).trans (fun _ ↦ System.hz_mem a))
  read hd he _ _ hc _ _ hz hw hr := by
    obtain ⟨f, hf⟩ := ok.assemble hd.1.high he.1.high hc
    obtain ⟨z, hz, rfl⟩ := hz
    let y : A.w _ := ⟨z, hg.le hd hz⟩
    have hy := (hf y (f y)).mpr rfl
    refine ⟨_, hg.read hd he hc hz (f y).2 hy, ?_⟩
    let x := A.hzW a _ y
    let v := A.hzW a _ (f y)
    exact congrArg Subtype.val (((hf x v).mp (hy.hz a)).symm.trans
      ((hf x ⟨_, hw⟩).mp hr))

variable [Theory] {d : Plan P S I}

theorem preimage_lift (hg : g.RectRule) (a : HZ) (hd : X.s.Good d) :
    (g.preimage a).lift.val d = A.w d ⊓ (g.lift.val d).comap (A.hz a) := by
  have hp := preimage_rectRule hg a
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  apply le_antisymm
  · intro z hz
    let x : A.w d := ⟨z, lift_le ok hp hd hz⟩
    refine ⟨x.2, (hc g hg (A.hzW a d x)).mpr ?_⟩
    rw [c.hz]
    exact ((hc _ hp x).mp hz).2
  · rintro z ⟨hz, ha⟩
    have t := (hc g hg (A.hzW a d ⟨z, hz⟩)).mp ha
    rw [c.hz] at t
    exact (hc _ hp ⟨z, hz⟩).mpr ⟨(c.iso _).2, t⟩

theorem image_lift (hg : g.RectRule) (a : HZ) (hd : X.s.Good d) :
    (g.image a).lift.val d = (g.lift.val d).map (A.hz a) := by
  have hp := image_rectRule ok hg a
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  apply le_antisymm
  · intro z hz
    let x : A.w d := ⟨z, lift_le ok hp hd hz⟩
    obtain ⟨y, hy, hy'⟩ := (hc _ hp x).mp hz
    obtain ⟨v, hv⟩ := c.iso.surjective ⟨y, hg.le ⟨c.good, c.rect⟩ hy⟩
    refine ⟨_, (hc _ hg v).mpr (hv.symm ▸ hy), ?_⟩
    have : A.hzW a d v = x := c.iso.injective <| by
      rw [c.hz, hv]; exact Subtype.ext hy'
    exact congrArg Subtype.val this
  · rintro _ ⟨z, hz, rfl⟩
    let x : A.w d := ⟨z, lift_le ok hg hd hz⟩
    refine (hc _ hp (A.hzW a d x)).mpr ?_
    rw [c.hz]
    exact ⟨_, (hc _ hg x).mp hz, rfl⟩

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
