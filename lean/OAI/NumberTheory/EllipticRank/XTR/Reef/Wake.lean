module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Zoom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

@[scoped simp] theorem ne_mem {A : NSA.Obj.{0}} (i : A) : i ∉ (∅ : HFinset A) := by
  standardize; simp

namespace Winner
variable {f : File} (w : Winner V f)

theorem zoom_bound (S x) : (w.zoom S x).Within (-w.gain) w.gain := by
  exact ((w.raw.unit S x).scale _ w.mg).mono (by trop [w.high]) (by trop [w.high])

theorem zoom_reads (S x y) (h : ∀ r i, i ∈ S → x r i = y r i) :
    w.zoom S x = w.zoom S y := by unfold zoom; rw [w.raw.reads S x y h]

theorem zoom_d2 (S T) (p : Vertex → Vertex) (l : Legal p := by legal) :
    d2 (w.zoom S) (fun x => w.zoom T (p x)) =
        w.ampR^2 * d2 (w.Z S) (fun x => w.Z T (p x)) := by
  have lz : Legal w.Z := w.raw.legal
  have n : 0 ≤ G.res w.gain := zero_le_one.trans w.size.1
  unfold zoom d2; focus_sum; intro i
  simp only [e, Flag.d_def, Flag.finePt_scale,Arena.Pt.d_smul,
    max_eq_left n,mul_pow,ampR]

theorem zoom_perm {S} (m : S ⊆ deck) (p) (h : Local p deck) :
    Small water w.mass (d2 (w.zoom S) (fun x => w.zoom (himage p S) (ren p x))) := by
  have lz : Legal w.Z := w.raw.legal
  rw [zoom_d2 _ _ _ (ren p)]; exact w.damp d2_nn (w.raw.perm S m p h)

theorem zoom_gate {S} (m : S ⊆ deck) (c) (h : Focus (f c) S) :
    Small water w.mass (cost (w.zoom S) (align (f c))) := by
  have lz : Legal w.Z := w.raw.legal
  change Small _ _ (d2 _ _)
  rw [zoom_d2 _ _ _ (align (f c))]
  exact w.damp d2_nn (w.raw.gate S m c h)

theorem zoom_rect {a b c d} (da : a ⊆ deck) (db : b ⊆ deck) (dc : c ⊆ deck) (dd : d ⊆ deck)
    (h : Rect a b c d) :
    Small water w.mass (gap (w.zoom a) (w.zoom b) (w.zoom c) (w.zoom d)) := by
  have lz : Legal w.Z := w.raw.legal
  have m := w.damp gap_nn (w.raw.rect a b c d da db dc dd h)
  unfold gap at *
  simpa only [w.zoom_d2 _ _ (fun x => x),mul_sub,mul_add] using m

theorem zoom_loud {S} (m : S ⊆ deck) (k : HFinset.card S = HFinset.card w.S) :
    ¬ Small (QS 0) w.mass (ex (w.zoom S) (w.zoom ∅) 1) := by
  obtain ⟨p,e,_,l⟩ := Kayak.shift w.S ∅ S ∅ (by intro; simp) (by intro; simp) k.symm rfl
  have s := w.zoom_perm w.subset p (by
    intro i n; exact l i (fun h => n (w.subset h)) (by simp) (fun h => n (m h)) (by simp))
  rw [e] at s
  have lz : Legal w.zoom := w.legal_zoom
  have b := ex_tri (w.zoom w.S) (fun x => w.zoom S (ren p x)) (w.zoom ∅) 0 1
  have q : ex (fun x => w.zoom S (ren p x)) (w.zoom ∅) 1 = ex (w.zoom S) (w.zoom ∅) 1 := by
    unfold ex; conv_rhs => rw [← ravg_equiv (ren p) _]
    focus_sum; intro i; rw [w.zoom_reads ∅ i (ren p i) (by simp)]
  rw [q,zero_add,zoom_win,ex_zero] at b
  unfold Small water at *
  rtrop only [s,b,w.size,w.coarse]
