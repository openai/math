module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Pane
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Batch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Lift
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {x : X}

variable {X₀ : ℕ → Type} [Model X X₀]

/-! ## Land charges -/

namespace Pane

/-- A family of holomorphic functions on the pane, with a land charge
on bottom. Families need only be jointly NI there. -/
structure Note (p : Pane) (S : MovingDomain.Sheet X) (F : X → 𝓒 → 𝓒) (A : ℝ) : Prop where
  ok : p.OK
  hol : ∀ x ∈ S.dom, MovingDomain.Hol (F x) p.dom
  ni : NearlyInternalOn (fun q => F q.1 (MovingDomain.zz q.2 p.bot)) (S.dom ×ˢ uIcc p.a p.b)
  fee : ∀ t ∈ uIcc p.a p.b, MovingDomain.LineExtensionBound S
    (fun x => F x (MovingDomain.zz t p.bot)) A

/-- A note with support control: off at sides/top, and vanishing
on muted labels. -/
structure Tone (p : Pane) (S : MovingDomain.Sheet X) (mute : X → Prop) (F : X → 𝓒 → 𝓒) (A : ℝ) : Prop
    extends Note p S F A where
  off : ∀ x ∈ S.dom, ∀ z ∈ p.dom, mute x ∨ z ∈ p.inactive → F x z = 0

variable {p : Pane} {S : MovingDomain.Sheet X} {F G : X → 𝓒 → 𝓒} {A B : ℝ}

lemma OK.footer {t} (h : p.OK) (ht : t ∈ uIcc p.a p.b) : MovingDomain.zz t p.bot ∈ p.dom :=
  mem_dom (h.times ht) h.bottom

namespace Note
variable (f : p.Note S F A)
include f

lemma nonneg : 0 ≤ A := (f.fee _ left_mem_uIcc).nonneg

lemma mono (h : A ≤ B) : p.Note S F B :=
  { f with fee := fun t ht => (f.fee t ht).mono h }

lemma congr (e : ∀ x ∈ S.dom, EqOn (G x) (F x) p.dom) : p.Note S G A :=
  ⟨f.ok, fun x hx => (f.hol x hx).congr f.ok.opens (e x hx),
    f.ni.congr (fun _ h => e _ h.1 (f.ok.footer h.2)),
    fun t ht => (f.fee t ht).congr (fun _ hx => e _ hx (f.ok.footer ht))⟩

section

omit f

lemma land (h : p.OK) {g} (hg : MovingDomain.LineExtensionBound S g A) :
    p.Note S (fun x _ => g x) A :=
  ⟨h, fun _ _ => .const .., hg.ni.liftLeft, fun _ _ => hg⟩

lemma const (h : p.OK) (S : MovingDomain.Sheet X) (w) :
    p.Note S (fun _ _ => w) ‖w‖ :=
  land h (.const _ _)

lemma fixed (h : p.OK) (S : MovingDomain.Sheet X) {g : 𝓒 → 𝓒} (hg : MovingDomain.Hol g p.dom)
    (hb : ∀ t ∈ uIcc p.a p.b, ‖g (MovingDomain.zz t p.bot)‖ ≤ A) :
    p.Note S (fun _ => g) A :=
  ⟨h, fun _ _ => hg,
    hg.reg.ni.comp (by unfold MovingDomain.zz; fun_prop) (fun _ hq => h.footer hq.2),
    fun t ht => (LineExtensionBound.const _ _).mono (hb t ht)⟩

end

lemma add (g : p.Note S G B) :
    p.Note S (fun x z => F x z + G x z) (max A B) :=
  ⟨f.ok, fun x hx => (f.hol x hx).add (g.hol x hx) f.ok.opens,
    f.ni.add g.ni, fun t ht => (f.fee t ht).add (g.fee t ht)⟩

lemma mul (g : p.Note S G B) :
    p.Note S (fun x z => F x z * G x z) (A * B) :=
  ⟨f.ok, fun x hx => (f.hol x hx).mul (g.hol x hx) f.ok.opens,
    f.ni.mul g.ni, fun t ht => (f.fee t ht).mul (g.fee t ht)⟩

end Note

namespace Tone
variable {mute : X → Prop} (f : p.Tone S mute F A)
include f

lemma mono (h : A ≤ B) : p.Tone S mute F B :=
  ⟨f.toNote.mono h, f.off⟩

lemma flash (x) (hx : x ∈ S.dom) : p.Flash (F x) :=
  ⟨f.ok, f.hol x hx, fun z hz e => f.off x hx z hz (.inr e)⟩

lemma add (g : p.Tone S mute G B) : p.Tone S mute (fun x z => F x z + G x z) (max A B) :=
  ⟨f.toNote.add g.toNote, fun x hx z hz e => by
    rw [f.off x hx z hz e, g.off x hx z hz e, add_zero]⟩

lemma mul (g : p.Note S G B) : p.Tone S mute (fun x z => F x z * G x z) (A * B) :=
  ⟨f.toNote.mul g, fun x hx z hz e => by
    rw [f.off x hx z hz e, zero_mul]⟩

lemma derive (d : p.Note S (fun x => MovingDomain.cz (F x)) B) :
    p.Tone S mute (fun x => MovingDomain.cz (F x)) B :=
  ⟨d, fun x hx z hz e => by
    have ho : IsOpen {w | mute x ∨ w ∈ p.inactive} := by
      by_cases h : mute x
      · simp [h]
      · simpa [h] using (open_inactive (p := p))
    exact cz_zero (f.ok.opens.inter ho) ⟨hz, e⟩ (fun w hw => f.off x hx w hw.1 hw.2)⟩

lemma sum_ni :
    NearlyInternalOn (fun q => p.sum (F q.1) (MovingDomain.zz q.2 p.bot))
      (S.dom ×ˢ uIcc p.a p.b) := by
  have n : NearlyInternalOn (fun q => p.swept (F q.1) q.2) (S.dom ×ˢ uIcc p.a p.b) :=
    f.ni.intervalIntegral_joint ordConnected_uIcc left_mem_uIcc
  exact n.congr (fun _ h => (f.flash _ h.1).bottom (f.ok.times h.2))

variable [ModelVectorSpace X X₀]

lemma primitive (diam : ‖p.b - p.a‖ ≤ 1) :
    p.Tone S mute (fun x => p.sum (F x)) A where
  ok := f.ok
  hol x hx := (f.flash x hx).sum_hol
  ni := f.sum_ni
  fee t ht := by
    have sub : uIcc p.a t ⊆ uIcc p.a p.b := uIcc_subset_uIcc_left ht
    have n := LineExtensionBound.ci (S := S)
      (f := fun x u => F x (MovingDomain.zz u p.bot))
      (f.ni.mono (prod_mono_right sub)) (fun u hu => f.fee u (sub hu))
    have dist : ‖t - p.a‖ ≤ 1 := by
      rw [uIcc_of_le f.ok.ab.le] at ht
      exact (norm_mono (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _)).trans diam
    exact (n.mono (mul_le_of_le_one_left f.nonneg dist)).congr (fun _ hx =>
      (f.flash _ hx).bottom (f.ok.times ht))
  off x hx z hz e := by
    rcases e with e | e
    · apply intervalIntegral_eq_zero_of_uIcc
      intro t ht
      rw [f.off x hx _ (Hol.line_mem f.ok.convex f.ok.origin hz ht) (.inl e), mul_zero]
    · exact (f.flash x hx).primitive.off z hz e

end Tone

end Pane

/-! ## Chart -/

lemma lineExtensionBound_cre {S : MovingDomain.Sheet X}
    {f A} (hf : MovingDomain.LineExtensionBound S f A) :
    MovingDomain.LineExtensionBound S (fun x => cre (f x)) A :=
  hf.linear_of cre.isLinear (fun _ h => (norm_cre_le _).trans h)

namespace Veer
variable {f : 𝓡 → 𝓒} {A} (hf : Veer f A)

lemma cast {g : 𝓡 → 𝓡} (hg : Veer g A) : Veer (fun t => (g t : 𝓒)) A :=
  (loanReal hg).congr fun _ _ => (map_sub _ _ _).symm

include hf

lemma mirror (hs : A < ‖f 0‖) :
    Fare (fun t => (f t)⁻¹) ‖f 0‖⁻¹ := by
  change Fare _ A at hf
  let w z := MovingDomain.carc (fun t => f t - f 0) z + f 0
  have h : MovingDomain.Hol w MovingDomain.disk := hf.chol.add (.const ..) MovingDomain.isOpen_disk
  have gap z (hz : z ∈ MovingDomain.disk) : ‖w z‖ = ‖f 0‖ := um_eq_of_near (by
    rw [show w z - f 0 = _ from add_sub_cancel_right ..]
    exact (hf.norm_carc hz).trans_lt hs)
  exact (h.inv MovingDomain.isOpen_disk (fun z hz => norm_pos_iff.mp
    ((hf.nonneg.trans_lt hs).trans_eq (gap z hz).symm))).cfare
      (fun t ht => by rw [show w t = f t by simp [w, hf.carc_real ht]])
      (fun z hz => by rw [norm_inv, gap z hz])

end Veer

namespace Pane

/-- Real address profile at a label. -/
def coast (p : Pane) (Z F : X → 𝓒 → 𝓒) (x : X) (y : 𝓡) :=
  cre (p.chart (Z x) (F x) y)

/-- Paid Cauchy chart data. -/
structure Receipt (p : Pane) (S : MovingDomain.Sheet X) (mute : X → Prop) (m : 𝓡)
    (Z F : X → 𝓒 → 𝓒) (A B : ℝ) : Prop where
  diam : ‖p.b - p.a‖ ≤ 1
  margin : 0 < m
  route : ∀ x ∈ S.dom, p.Route m (Z x)
  path : p.Note S Z A
  dir : p.Note S (fun x => MovingDomain.cz (Z x)) A
  signal : p.Tone S mute F B

namespace Receipt
variable {p : Pane} {S : MovingDomain.Sheet X} {mute : X → Prop} {m : 𝓡}
  {Z F : X → 𝓒 → 𝓒} {A B : ℝ}
variable (h : p.Receipt S mute m Z F A B)
include h

lemma gap (hx : x ∈ S.dom) {t} (ht : t ∈ uIcc p.a p.b) (y : 𝓡) :
    ‖m‖ ≤ ‖Z x (MovingDomain.zz t p.bot) - y‖ := by
  rw [uIcc_of_le h.path.ok.ab.le] at ht
  have e : cim (Z x (MovingDomain.zz t p.bot)) ≤ -m := le_of_not_gt ((h.route x hx).low t ht)
  apply le_trans _ (norm_cim_le _)
  rw [map_sub, cim_ofReal, sub_zero, ← norm_neg (cim _)]
  exact norm_mono h.margin.le (by linarith)

lemma mute_profile (hx : x ∈ S.dom) (e : mute x) (y) :
    p.coast Z F x y = 0 := by
  unfold coast chart swept
  rw [intervalIntegral_eq_zero_of_uIcc, mul_zero, map_zero]
  intro t ht
  simp [lens, h.signal.off x hx _ (h.path.ok.footer ht) (.inl e)]

lemma lens_ni :
    NearlyInternalOn (fun q => lens (F q.1.1) (Z q.1.1) (q.1.2 : 𝓡) (MovingDomain.zz q.2 p.bot))
      ((S.dom ×ˢ (univ : Set 𝓡)) ×ˢ uIcc p.a p.b) := by
  have mr : MapsTo (fun q => (q.1.1, q.2))
      ((S.dom ×ˢ (univ : Set 𝓡)) ×ˢ uIcc p.a p.b) (S.dom ×ˢ uIcc p.a p.b) :=
    fun _ hq => ⟨hq.1.1, hq.2⟩
  have prod := (h.signal.ni.mul h.dir.ni).comp (by fun_prop) mr
  exact prod.div ((h.path.ni.comp (by fun_prop) mr).sub NearlyInternalOn.id.fst.snd.ofReal)
    (fun _ hq => norm_pos_iff.mp ((norm_pos_iff.mpr h.margin.ne').trans_le (h.gap hq.1.1 hq.2 _)))

lemma ni : NearlyInternalOn (fun q => p.coast Z F q.1 q.2) (S.dom ×ˢ univ) := by
  have integ := NearlyInternalOn.intervalIntegral_const
    (F := fun (q : X × 𝓡) t => lens (F q.1) (Z q.1) (q.2 : 𝓡) (MovingDomain.zz t p.bot))
    h.lens_ni
  exact ((NearlyInternalOn.const _).mul integ).cre

variable [ModelVectorSpace X X₀]

/-- To charge the chart along a ray we need only pay for the Cauchy
kernel along the ray, at each fixed bottom point. -/
lemma fare {v} (hr : MovingDomain.Ray S x v) {y : 𝓡 → 𝓡} (yn : NearlyInternalOn y MovingDomain.slit)
    (gap : ∀ t ∈ uIcc p.a p.b,
      Fare (fun z => (Z (x + z • v) (MovingDomain.zz t p.bot) - y z)⁻¹) ‖m‖⁻¹) :
    Fare (fun z => p.coast Z F (x + z • v) (y z)) (B * A * ‖m‖⁻¹) := by
  have n := h.lens_ni.comp (S := MovingDomain.slit ×ˢ uIcc p.a p.b)
    ((((NearlyInternalOn.const x).add (NearlyInternalOn.id.fst.smul (.const v))).prod
      yn.liftLeft).prod NearlyInternalOn.id.snd)
    (fun _ hq => ⟨⟨hr.stays _ hq.1, trivial⟩, hq.2⟩)
  have slice t (ht : t ∈ uIcc p.a p.b) :
      Fare (fun z => lens (F (x + z • v)) (Z (x + z • v))
        (y z) (MovingDomain.zz t p.bot)) (B * A * ‖m‖⁻¹) :=
    ((((h.signal.fee t ht).fare hr).mul ((h.dir.fee t ht).fare hr)).mul
      (gap t ht)).congr (fun _ _ => div_eq_mul_inv ..)
  have bill := LineExtensionBound.ci (S := MovingDomain.solo)
    (f := fun z t => lens (F (x + z • v)) (Z (x + z • v)) (y z) (MovingDomain.zz t p.bot)) n slice
  exact (lineExtensionBound_cre ((LineExtensionBound.const _ _).mul bill)).mono
    (by trop [h.diam, h.path.nonneg, h.signal.nonneg, tau_norm])

/-- Resolution for the coast at fixed label. -/
lemma glide (hx : x ∈ S.dom) : Glide ‖m‖ (p.coast Z F x) (B * A * ‖m‖⁻¹) := by
  have n := h.ni.holdLeft hx
  refine Glide.mk (norm_pos_iff.mpr h.margin.ne') n (fun y u hu => ?_)
  suffices fare :
      Fare (fun z => p.coast Z F (x + z • (0 : X)) (y + z * u)) (B * A * ‖m‖⁻¹) by simpa using fare
  refine h.fare (Ray.zero hx) (by fun_prop) (fun t ht => ?_)
  simp only [smul_zero, add_zero]
  have veer := (Veer.const (Z x (MovingDomain.zz t p.bot))).sub (Veer.affine y u).cast
  have g := h.gap hx ht (y + 0 * u)
  exact (veer.mirror ((by trop [hu] : max 0 ‖u‖ < ‖m‖).trans_le g)).mono
    (inv_anti₀ (norm_pos_iff.mpr h.margin.ne') g)

/-- Price at an address y in land. Test gap *in physical slope scale*:
this avoids having to move a distant address at small cost. -/
lemma address {y : X → 𝓡} (yn : NearlyInternalOn y S.dom)
    (L : X → 𝓡) {W : ℝ}
    (cost : ∀ x v, MovingDomain.Ray S x v → Fare (fun z => L (x + z • v)) ‖L x‖)
    (bound : ∀ x ∈ S.dom, W < ‖L x‖ * ‖m‖)
    (motion : ∀ t ∈ uIcc p.a p.b, ∀ x v, MovingDomain.Ray S x v →
      Veer (fun z => (L (x + z • v) : 𝓒) *
        (Z (x + z • v) (MovingDomain.zz t p.bot) - (y (x + z • v) : 𝓒))) W) :
    MovingDomain.LineExtensionBound S (fun x => p.coast Z F x (y x)) (B * A * ‖m‖⁻¹) := by
  have n := h.ni.comp (NearlyInternalOn.id.prod yn) (fun _ hx => ⟨hx, trivial⟩)
  refine LineExtensionBound.mk'
    (by trop [h.signal.nonneg, h.path.nonneg]) n (fun x v hr =>
    h.fare hr (yn.comp (by fun_prop) hr.stays) (fun t ht => ?_))
  let g (z : 𝓡) := Z (x + z • v) (MovingDomain.zz t p.bot) - (y (x + z • v) : 𝓒)
  let absGap z := (L (x + z • v) : 𝓒) * g z
  have size : ‖L x‖ * ‖m‖ ≤ ‖absGap 0‖ := by
    simp only [absGap, g, zero_smul, add_zero]
    trop [h.gap hr.mem ht (y x)]
  have e := (bound x hr.mem).trans_le size
  have turn : Veer absGap W := motion t ht x v hr
  have pos := turn.nonneg.trans_lt e
  have fee : ‖L x‖ * ‖absGap 0‖⁻¹ ≤ ‖m‖⁻¹ := by
    trop [size, pos, norm_pos_iff.mpr h.margin.ne']
  refine (((loanReal (cost x v hr)).mul (turn.mirror e)).mono fee).congr fun z hz => ?_
  have nz := norm_pos_iff.mp (pos.trans_eq (turn.norm_eq e hz).symm)
  dsimp only [absGap]
  rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul nz)]

end Receipt

end Pane

/-! ## Lift from a run -/

namespace Pane

variable {k : Run X} {t : 𝓡}

/-- Geometry service: a width v tested globally; the pane's heights are
shorter even in valuation. -/
structure Mast (p : Pane) (k : Run X) (v : 𝓡) : Prop where
  ok : p.OK
  run : k.Good
  active : p.time ⊆ k.time.dom
  tall : ∀ t ∈ k.time.dom, v ∈ k.time.dir t
  high : ∀ y ∈ p.high, ‖y‖ < ‖v‖

/-- Lift from each row to the pane using the tall width. -/
def soar (v : 𝓡) (f : 𝓡 × X → 𝓡) (x : X) :=
  reach v (fun t => f (t, x))

namespace Mast
variable {p : Pane} {v : 𝓡} (h : p.Mast k v)
variable {y : 𝓡} {z : 𝓒}

def q (v y : 𝓡) := cI * ((y / v : 𝓡) : 𝓒)

lemma row (f : 𝓡 × X → 𝓡) (z : 𝓒) (x : X) :
    soar v f x z = deck (v, 0) f (cre z, x) (q v (cim z)) := by
  simp [soar, reach, deck, q]

lemma norm_q (v y) : ‖q v y‖ = ‖y‖ / ‖v‖ := by simp [q]

include h

lemma pos : 0 < ‖v‖ := lt_of_le_of_lt (norm_nonneg _) (h.high _ h.ok.zero)
lemma ne : v ≠ 0 := norm_pos_iff.mp h.pos

lemma small (hy : y ∈ p.high) : ‖q v y‖ < 1 := by
  rw [norm_q]; trop [h.high _ hy]

lemma sub (hz : z ∈ p.dom) : z ∈ strip v k.time.dom :=
  ⟨h.active hz.1, MovingDomain.slit_of_norm_lt (by trop [h.high _ hz.2])⟩

variable {f : 𝓡 × X → 𝓡} {A} (hf : MovingDomain.LineExtensionBound k.sheet f A)
include hf

lemma mast : Tall k.sheet (v, 0) f A :=
  ⟨h.run.ok, fun _ hp => .inl ⟨rfl, h.tall _ hp.1⟩, hf⟩

lemma slice (hx : x ∈ k.land.dom) :
    Tall k.time v (fun t => f (t, x)) A :=
  ⟨h.run.time, h.tall, hf.comp (k.row hx)⟩

lemma real (hx : x ∈ k.land.dom) (ht : t ∈ p.time) :
    soar v f x t = f (t, x) :=
  (h.slice hf hx).ground (h.active ht)

lemma zero (hx : x ∈ k.land.dom) (he : ∀ t ∈ k.time.dom, f (t, x) = 0)
    (hz : z ∈ p.dom) : soar v f x z = 0 :=
  (h.slice hf hx).reach_zero (h.sub hz) (fun t ht =>
    he _ (((h.slice hf hx).ray (h.active hz.1)).stays t ht))

lemma hol (hx : x ∈ k.land.dom) : MovingDomain.Hol (soar v f x) p.dom :=
  ((h.slice hf hx).reach_hol h.ne).mono (fun _ => h.sub)

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma fee (hz : z ∈ p.dom) : MovingDomain.LineExtensionBound k.land (fun x => soar v f x z) A :=
  (((h.mast hf).fee (h.small hz.2)).comp (k.atTime (h.active hz.1))).congr
    (fun _ _ => row ..)

lemma note : p.Note k.land (soar v f) A where
  ok := h.ok
  hol _ hx := h.hol hf hx
  ni := by
    have bill := ((h.mast hf).fee (h.small h.ok.bottom)).ni.comp
      (S := k.land.dom ×ˢ uIcc p.a p.b) (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      (fun _ hq => ⟨h.active (h.ok.times hq.2), hq.1⟩)
    exact bill.congr (fun _ _ => by rw [row, MovingDomain.cim_zz, MovingDomain.cre_zz])
  fee _ ht := h.fee hf (h.ok.footer ht)

lemma delta (hz : z ∈ p.dom) :
    MovingDomain.LineExtensionBound k.land
      (fun x => soar v f x z - f (cre z, x)) (‖cim z‖ / ‖v‖ * A) := by
  rw [← norm_q]
  exact (((h.mast hf).delta (h.small hz.2)).comp (k.atTime (h.active hz.1))).congr
    (fun _ _ => by rw [row])

/-- Derivatives of the lifts are themselves lifts (up to scale). -/
lemma wind (hx : x ∈ k.land.dom) (hz : z ∈ p.dom) :
    MovingDomain.cz (soar v f x) z = soar v (dirDerivWithin univ (v, 0) f) x z * (v : 𝓒)⁻¹ := by
  rw [MovingDomain.cz, soar, ((h.slice hf hx).reach_dirDerivWithin h.ne (h.sub hz) 1).eqn, one_div]
  congr 1
  have d := (h.slice hf hx).next
  have b := h.slice (h.mast hf).next.loan hx
  have time := h.active hz.1
  refine (d.hol time).unique_disk (b.hol time) ?_ (MovingDomain.disk_of_norm_lt (h.small hz.2))
  intro t ht
  rw [d.real time ht, b.real time ht]
  have mem := (d.ray time).stays t ht
  exact congrArg _ (((h.run.regAt (p := (cre z + t • v, x)) ⟨mem, hx⟩ hf).cdat _).comp
    (f := fun u => (u, x)) (HasRegularDerivAlongAt.id.prod (.const x))).eqn

/-- Land prices even for the quadratic error of linearization. -/
lemma delta2 (hz : z ∈ p.dom) :
    MovingDomain.LineExtensionBound k.land (fun x => soar v f x z - f (cre z, x) -
      cI * cim z * MovingDomain.cz (soar v f x) (cre z)) ((‖cim z‖ / ‖v‖) ^ 2 * A) := by
  rw [← norm_q]
  refine (((h.mast hf).delta2 (h.small hz.2)).comp (k.atTime (h.active hz.1))).congr
    (fun x hx => ?_)
  dsimp only
  rw [row, q, map_div₀, h.wind hf hx (h.ok.real hz.1),
    h.real (h.mast hf).next.loan hx hz.1]
  ring

lemma slope :
    p.Note k.land (fun x => MovingDomain.cz (soar v f x)) (A / ‖v‖) := by
  have d := h.note (h.mast hf).next.loan
  exact ((d.mul (.const h.ok _ (v : 𝓒)⁻¹)).mono (by simp [div_eq_mul_inv])).congr
    (fun _ hx _ hz => h.wind hf hx hz)

lemma wind_bound (hx : x ∈ k.land.dom) (hz : z ∈ p.dom) :
    ‖MovingDomain.cz (soar v f x) z‖ ≤ A / ‖v‖ := by
  rw [h.wind hf hx hz]
  trop [(h.fee (h.mast hf).next.loan hz).bound hx, hf.nonneg]

lemma wind_delta (hx : x ∈ k.land.dom) (hz : z ∈ p.dom) :
    ‖MovingDomain.cz (soar v f x) z - MovingDomain.cz (soar v f x) (cre z)‖ ≤
      ‖cim z‖ / ‖v‖ * A / ‖v‖ := by
  rw [h.wind hf hx hz, h.wind hf hx (h.ok.real hz.1),
    h.real (h.mast hf).next.loan hx hz.1, ← sub_mul]
  trop [(h.delta (h.mast hf).next.loan hz).bound hx, hf.nonneg]

end Mast

end Pane

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
