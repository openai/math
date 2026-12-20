module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Freeze
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Width
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Rotation
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Herm.Det
import OAI.NumberTheory.BSD.C04.Wall.Lexact
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# Associating splits

Compatibility of joins and of freezing under associating splits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness

section

variable {a b c d e f : Bool → Type}
variable [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Finite (c i)]
variable [∀ i, Finite (d i)] [∀ i, Finite (e i)] [∀ i, Finite (f i)]

private lemma thick_lift_join (s : DSplit a b d) (i : DEmb d f)
    (A : DFace a) (B : DFace b) (w : DWall f) :
    ((s.joinFace A B).lift i).thick w =
      (A.lift (i.comp s.left)).thick w + (B.lift (i.comp s.right)).thick w := by
  rw [← DFace.lift_lift, ← DFace.lift_lift]
  by_cases h : w ∈ Set.range (DWall.pushEmb i)
  · obtain ⟨v,hv⟩ := h
    change v.push i = w at hv
    rw [← hv, DFace.thick_lift, DFace.thick_lift, DFace.thick_lift,
      DIso.thick_joinFace, add_mul]
  · rw [DFace.thick_lift_out _ h, DFace.thick_lift_out _ h, DFace.thick_lift_out _ h, add_zero]

variable {s : DSplit a b d} {t : DSplit d c f}
    {u : DSplit b c e} {v : DSplit a e f}

lemma Assoc.face (h : Assoc s t u v) (A : DFace a) (B : DFace b) (C : DFace c) :
    t.joinFace (s.joinFace A B) C = v.joinFace A (u.joinFace B C) := by
  apply DFace.ext
  intro w
  rw [DIso.thick_joinFace t, DIso.thick_joinFace v, thick_lift_join, thick_lift_join,
    h.first, h.middle, h.last, add_assoc]

lemma Assoc.freeze (h : Assoc s t u v) {M : MarkAlg} {C : Stage} (g : GDiag M f C)
    {p : DFace b} (hp : p.Point) (V : DWidth b) {q : DFace c} (hq : q.Point) (W : DWidth c) :
    (g.freeze t hq W).freeze s hp V =
      g.freeze v (u.point_joinFace.mpr ⟨hp,hq⟩) (u.joinWidth V W) := by
  apply Rep.reframe_reframe
  · exact h.first
  · intro i; apply Subtype.ext; exact h.face i.val p q
  · intro U; exact h.width U V W

end

/-!
## Joined widths and rotation

Here is the comparison step for the rotation bound. It asks for a cut
provided by conditioning along a marker pencil on a single pair.
`Ramp` means that it contains images of that pencil, and that we can
test membership by both operators of any pencil on the other block.
-/

open ShaFiniteness.Stage HeckeWeil.AR

variable {M : MarkAlg} {ι κ σ : Bool → Type}
variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage}

namespace Nib

variable (x : Nib M (ι true))

def deg (x : Nib M (ι true)) : DWidth ι := DWidth.single true (x.wt.cast ℝ)

lemma deg_label (b) : (x.label (ι := ι) b).deg = x.deg := by
  rw [label, FLbl.deg_ofMark, wt_lbl]; rfl

lemma pencil : (x.label (ι := ι) false).Pencil (x.label true) :=
  FLbl.Pencil.mark x.ok

lemma label_lift (e : DEmb ι κ) (b) :
    (x.lift (e true)).label b = (x.label b).lift e := by
  rw [label, label, FLbl.lift_ofMark]
  rfl

lemma deg_lift (e : DEmb ι κ) :
    (x.lift (e true)).deg = (x.deg).lift e := by
  rw [← deg_label _ false, label_lift, FLbl.deg_lift, deg_label]

lemma len_spread {ok : DFace ι → Prop} {d : Diagram M ι ok C} (hd : d.Pencils) (f)
    {U V W} (hu : U + x.deg = V) (hv : V + x.deg = W) :
    len (x.spread d f W) = 2 * (d.cell f V).vol - (d.cell f U).vol := by
  rw [two_mul]
  apply (hd f x.pencil).len_sup_range <;> rwa [Rep.deg_op, deg_label]

lemma thin_step {x : Nib M Unit} {δ : ℚ} (hx : x.wt = δ • 1) (s : ℚ) :
    thin (s-δ) + x.deg = thin s := by
  have h : x.wt.cast ℝ = (δ : ℝ) • 1 := by
    ext ⟨⟩ ⟨⟩
    simp [hx, Herm.cast_apply]
  rw [thin_sub, deg, h, sub_add_cancel]

lemma thin_step' {x : Nib M Unit} {δ : ℚ} (hx : x.wt = δ • 1) (s : ℚ) :
    thin (s-2*δ) + x.deg = thin (s-δ) := by
  rw [two_mul, ← sub_sub, thin_step hx]

lemma right_step (t : DSplit κ ι σ) (U : DWidth κ)
    {V W} (h : V + x.deg = W) :
    t.joinWidth U V + (x.lift (t.right true)).deg = t.joinWidth U W := by
  rw [deg_lift, ← DIso.joinWidth_add_right, h]

end Nib

lemma thin_convex {ok : DFace (Ax Unit) → Prop} {d : Diagram M (Ax Unit) ok C}
    (hm : M.Rich) (hp : d.Pencils) (f) (s : ℚ) {δ : ℚ} (hd : 0 < δ) :
    2 * (d.cell f (thin (s-δ))).vol ≤
      (d.cell f (thin (s-2*δ))).vol + (d.cell f (thin s)).vol := by
  obtain ⟨x,hx⟩ := Nib.exists_single hm hd
  rw [two_mul]
  apply (hp f x.pencil).vol_le <;>
    rw [Rep.deg_op, Nib.deg_label]
  · exact Nib.thin_step' hx s
  · exact Nib.thin_step' hx s
  · exact Nib.thin_step hx s

variable {ok : DFace σ → Prop}

structure Ramp (d : Diagram M σ ok C) (f)
    (t : DSplit ι κ σ) (x : Nib M (κ true)) (V : DWidth κ) where
  cut (U : DWidth ι) : (d.cell f (t.joinWidth U V)).Cut
  le (U) : (x.lift (t.right true)).spread d f (t.joinWidth U V) ≤ cut U
  detects (y : Nib M (ι true)) {U U'} (h : U + y.deg = U') :
    (y.lift (t.left true)).Detects d f (cut U) (cut U')

namespace Ramp

variable {d : Diagram M σ ok C} {f : {f // ok f}}
variable {t : DSplit ι κ σ} {x : Nib M (κ true)} {V : DWidth κ}

lemma protector (H : Ramp d f t x V) (y : Nib M (ι true)) (U) :
    (x.lift (t.right true)).Protector (y.lift (t.left true)) d f (H.cut U) :=
  ⟨H.le U, _, _, H.le _, H.detects y rfl⟩

end Ramp

private lemma spin_one :
    (1 : Herm Two ℝ).lift spin.toQEmb = 1 := by
  have h : (spin.M ℝ).transpose = spin.symm.M ℝ := by
    conv => lhs; rw [← spin_dual]
    ext
    simp [QEmb.M_apply, QIso.mat_dual]
  apply Herm.mat_injective
  rw [Herm.mat_lift, Herm.mat_one, Matrix.mul_one, h, ← QEmb.M_comp,
    ← QIso.comp_toQEmb, QIso.comp_symm, QIso.id_toQEmb, QEmb.M_id]

lemma spin_width (r : ℚ) :
    (frame (.id Two)).joinWidth (thin r) (thin r) = (frame spin).joinWidth (thin r) (thin r) := by
  apply dpair_ext <;>
    simp only [DIso.joinWidth_apply, frame_false, frame_true, thin_false, thin_true,
      QIso.id_dual, spin_dual, QIso.join_eq, QIso.id_toQEmb, Herm.lift_id]
  · rw [Herm.block_one, spin_one]
  · rw [← Herm.smul_block, Herm.block_one, Herm.lift_smul, spin_one]

section

-- Parenthesize tail + y + x.
variable {s : DSplit ι (Ax Unit) κ} {t : DSplit κ (Ax Unit) σ}
variable {u : DSplit (Ax Unit) (Ax Unit) (Ax Two)}
variable {v : DSplit ι (Ax Two) σ}

lemma Assoc.lift_right (h : Assoc s t u v) (x : Nib M Unit) :
    x.lift (t.right true) = (x.lift (u.right true)).lift (v.right true) := by
  rw [Nib.lift_lift, h.last]; rfl

lemma Assoc.lift_middle (h : Assoc s t u v) (y : Nib M Unit) :
    (y.lift (s.right true)).lift (t.left true) = (y.lift (u.left true)).lift (v.right true) := by
  rw [Nib.lift_lift, Nib.lift_lift]
  exact congrArg y.lift (congrFun h.middle true)

variable {t' : DSplit κ (Ax Unit) σ}

private lemma lift_covers
    (a : Assoc s t (frame (.id Two)) v) (a' : Assoc s t' (frame spin) v)
    (hm : M.Rich) {δ : ℚ} (hd : 0 < δ) {x y x' y' : Nib M Unit}
    (hx : x.wt = δ • 1) (hy : y.wt = (40*δ) • 1)
    (hx' : x'.wt = (5*δ) • 1) (hy' : y'.wt = (100*δ) • 1) :
    (x.lift (t.right true)).Covers (x'.lift (t'.right true))
      ((y.lift (s.right true)).lift (t.left true)) ∧
    (x'.lift (t'.right true)).Covers ((y.lift (s.right true)).lift (t.left true))
      ((y'.lift (s.right true)).lift (t'.left true)) := by
  rw [a.lift_right, a'.lift_right, a.lift_middle, a'.lift_middle]
  simp only [DIso.left_apply, DIso.right_apply, frame_true, QIso.id_dual, spin_dual]
  obtain ⟨h,h'⟩ := rotation hm hd hx hy hx' hy'
  exact ⟨h.lift _,h'.lift _⟩

variable {d : Diagram M σ ok C} {f : {f // ok f}} {k : C.Scalars Kalg}

/-- Full length at split width on tail + y + x. -/
def room (d : Diagram M σ ok C) (f : {f // ok f})
    (s : DSplit ι (Ax Unit) κ) (t : DSplit κ (Ax Unit) σ)
    (U : DWidth ι) (y x : ℚ) : ℝ :=
  (d.cell f (t.joinWidth (s.joinWidth U (thin y)) (thin x))).vol

lemma len_spread_room (hp : d.Pencils)
    {δ : ℚ} {x : Nib M Unit} (hx : x.wt = δ • 1)
    (s : DSplit ι (Ax Unit) κ) (t : DSplit κ (Ax Unit) σ) (U : DWidth ι) (y r : ℚ) :
    len ((x.lift (t.right true)).spread d f (t.joinWidth (s.joinWidth U (thin y)) (thin r))) =
      2 * room d f s t U y (r-δ) - room d f s t U y (r-2*δ) :=
  Nib.len_spread _ hp f
    (Nib.right_step _ _ _ (Nib.thin_step' hx r)) (Nib.right_step _ _ _ (Nib.thin_step hx r))

lemma turn
    (hr : d.Rels k) (hp : d.Pencils)
    (a : Assoc s t (frame (.id Two)) v) (a' : Assoc s t' (frame spin) v)
    (hm : M.Rich) {δ : ℚ} (hd : 0 < δ) {x x' : Nib M Unit}
    (hx : x.wt = δ • 1) (hx' : x'.wt = (5*δ) • 1)
    {r : ℚ} (H : Ramp d f t x (thin r)) (H' : Ramp d f t' x' (thin r))
    (U : DWidth ι) :
    room d f s t U (r-40*δ) r - len (H.cut (s.joinWidth U (thin (r-40*δ)))) ≤
      2 * (len (H'.cut (s.joinWidth U (thin r))) -
        (2 * room d f s t' U r (r-5*δ) - room d f s t' U r (r-2*(5*δ)))) := by
  obtain ⟨y,hy⟩ := Nib.exists_single hm (show 0 < 40*δ by positivity)
  obtain ⟨y',hy'⟩ := Nib.exists_single hm (show 0 < 100*δ by positivity)
  obtain ⟨h,h'⟩ := lift_covers a a' hm hd hx hy hx' hy'
  have he := H.detects _ (Nib.right_step _ s U (Nib.thin_step hy r))
  have eq : t.joinWidth (s.joinWidth U (thin r)) (thin r) =
      t'.joinWidth (s.joinWidth U (thin r)) (thin r) := by
    rw [a.width, a'.width, spin_width]
  rw [← len_spread_room hp hx']
  exact Nib.compare hr h h' eq he (H.protector _ _) (H'.protector _ _)

end

end OAI.NumberTheory.BSD.C05.Vol

/-!
## Tail estimates and finite rotation bound

We will have estimates for `room` and the conditioned volumes,
relative to tail determinant and mass, as both widths on the tail axes
grow. This section combines such estimates with the length comparison
in `turn`.
-/

namespace OAI.NumberTheory.BSD.C05.Vol

open Filter Topology
open scoped BSD.CashRat

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

def Estimate (m : ℝ) (v : DWidth ι → ℝ) (a err : ℝ) : Prop :=
  ∃ z, Tendsto (fun U => v U / (m * U.det)) (ceiling ι) (𝓝 z) ∧ |z - a| ≤ err

namespace Estimate

variable {m : ℝ} {v w : DWidth ι → ℝ} {a b e f : ℝ}

lemma sub (hv : Estimate m v a e) (hw : Estimate m w b f) :
    Estimate m (fun U => v U - w U) (a-b) (e+f) := by
  obtain ⟨x,hx,hxa⟩ := hv
  obtain ⟨y,hy,hyb⟩ := hw
  refine ⟨x-y,?_,by cash only [hxa,hyb]⟩
  simp only [sub_div]
  exact hx.sub hy

lemma twice (hv : Estimate m v a e) :
    Estimate m (fun U => 2 * v U) (2*a) (2*e) := by
  obtain ⟨x,hx,hxa⟩ := hv
  refine ⟨2*x,?_,by cash only [hxa]⟩
  simp only [mul_div_assoc]
  exact hx.const_mul _

lemma bound (hv : Estimate m v a e) {z : ℝ}
    (h : Tendsto (fun U => v U / (m * U.det)) (ceiling ι) (𝓝 z)) :
    |z - a| ≤ e := by
  obtain ⟨x,hx,hxa⟩ := hv
  rw [tendsto_nhds_unique h hx]
  exact hxa

lemma compare (hv : Estimate m v a e) (hw : Estimate m w b f)
    (hm : 0 < m) (h : ∀ U, v U ≤ w U) :
    a-b ≤ e+f := by
  obtain ⟨x,hx,hxa⟩ := hv
  obtain ⟨y,hy,hyb⟩ := hw
  have hxy : x ≤ y := by
    apply le_of_tendsto_of_tendsto hx hy
    filter_upwards [ceiling_pd] with U hU
    exact div_le_div_of_nonneg_right (h U)
      (mul_pos hm (mul_pos (hU false).det_pos (hU true).det_pos)).le
  cash only [hxa,hyb,hxy]

end Estimate

open ShaFiniteness HeckeWeil.AR

variable {κ σ : Bool → Type} [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {M : MarkAlg} {C : Stage} {ok : DFace σ → Prop}

def pencilPart (p : ℚ → ℝ) (x d : ℚ) : ℝ := 2 * p (x-d) - p (x-2*d)

structure TurnData (d : Diagram M σ ok C) (f) (m : ℝ)
    (p : ℚ → ℝ) (S : Finset ℚ) (η : ℝ)
    (s : DSplit ι (Ax Unit) κ) (t : DSplit κ (Ax Unit) σ) : Prop where
  volume {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (h : y ∈ S) :
    Estimate m (fun U => room d f s t U y x) (p x * p y) ((x : ℝ)*y*η)
  pencil {δ x y : ℚ} (a : Nib M Unit) (ha : a.wt = δ • 1)
    (hd : 0 < δ) (hx : 2*δ < x) (hy : 0 < y) (h : y ∈ S) :
    ∃ H : Ramp d f t a (thin x),
      Estimate m (fun U => len (H.cut (s.joinWidth U (thin y))))
        (pencilPart p x δ * p y) ((x : ℝ)*y*η)

lemma turn_bound {d : Diagram M σ ok C} {f : {f // ok f}} {k : C.Scalars Kalg}
    {m : ℝ} {p : ℚ → ℝ} {S : Finset ℚ} {η : ℝ}
    {s : DSplit ι (Ax Unit) κ} {t t' : DSplit κ (Ax Unit) σ}
    {v : DSplit ι (Ax Two) σ}
    (hr : d.Rels k) (hp : d.Pencils) (hm : 0 < m) (hη : 0 ≤ η) (rich : M.Rich)
    (a : Assoc s t (frame (.id Two)) v) (a' : Assoc s t' (frame spin) v)
    (h : TurnData d f m p S η s t) (h' : TurnData d f m p S η s t')
    {δ r : ℚ} (hd : 0 < δ) (hδr : 40*δ < r)
    (hs : r ∈ S) (hy : r-40*δ ∈ S) :
    (p r - 2*p (r-δ) + p (r-2*δ)) * p (r-40*δ) ≤ 10 * (r:ℝ)^2 * η := by
  have hr0 : 0 < r := by cash only [hd,hδr]
  have hy0 := sub_pos.mpr hδr
  have hd' : 0 < 5*δ := by cash only [hd]
  have h5 : 0 < r - 5*δ := by cash only [hd,hδr]
  have h10 : 2*(5*δ) < r := by cash only [hd,hδr]
  obtain ⟨x,hx⟩ := Nib.exists_single rich hd
  obtain ⟨x',hx'⟩ := Nib.exists_single rich hd'
  obtain ⟨H,hH⟩ := h.pencil x hx hd (show 2*δ < r by cash only [hd,hδr]) hy0 hy
  obtain ⟨H',hH'⟩ := h'.pencil x' hx' hd' h10 hr0 hs
  have hle := ((h.volume hr0 hy0 hy).sub hH).compare
    (hH'.sub ((h'.volume h5 hr0 hs).twice.sub
      (h'.volume (sub_pos.mpr h10) hr0 hs))).twice hm
    (turn hr hp a a' rich hd hx hx' H H')
  cash only [hle, hr0, hd, hη] unfold [pencilPart]

end OAI.NumberTheory.BSD.C05.Vol
