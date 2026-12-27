module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SubOpt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Poly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

variable {F : Level}

namespace Rx

structure Mixed (F : Level) (P : Rx) : Prop where
  nonneg : 0 ≤ P
  pinned : P.Pinned
  reg : P.seam.Regular F

variable {P Q : Rx}

lemma Reg.mixed (h : P.Reg F) : P.Mixed F :=
  ⟨h.nonneg, ⟨h.pin, by simp [h.y]⟩, h.reg⟩

namespace Mixed

lemma x (h : P.Mixed F) : 0 ≤ P.x := h.nonneg.2.1

lemma y (h : P.Mixed F) : 0 ≤ P.y := h.nonneg.2.2

lemma zero : Mixed F 0 := Reg.zero.mixed

lemma ofSeam {p : Profile} (h : p.Regular F) : (ofSeam p).Mixed F :=
  (Reg.ofSeam h).mixed

lemma ofY {V : Pole} (h : 0 ≤ V) (p : V.IsPin) : (ofY V).Mixed F :=
  ⟨⟨le_rfl, le_rfl, h⟩, by simpa, .zero⟩

lemma add (h : P.Mixed F) (k : Q.Mixed F) : (P + Q).Mixed F :=
  ⟨add_nonneg h.nonneg k.nonneg, h.pinned.add k.pinned, h.reg.add k.reg⟩

lemma inf (h : P.Mixed F) (k : Q.Mixed F) : (P ⊓ Q).Mixed F :=
  ⟨le_inf h.nonneg k.nonneg, h.pinned.inf k.pinned, h.reg.inf k.reg⟩

lemma sup (h : P.Mixed F) (k : Q.Mixed F) : (P ⊔ Q).Mixed F :=
  ⟨h.nonneg.trans le_sup_left, h.pinned.sup k.pinned, h.reg.sup k.reg⟩

lemma transpose (h : P.Mixed F) : P.transpose.Mixed F :=
  ⟨(transpose_nonneg _).mpr h.nonneg, h.pinned.transpose, h.reg.transpose⟩

end Mixed
end Rx

namespace Tape

variable (T : Tape A) {P Q : Rx} {w v : ℝ}

/-- Generic cut for the prescription P. -/
def latCut (w : ℝ) (P : Rx) : Cut (T.obj w) :=
  T.kernel w P.seam ⊓ T.cut w P.x

/-- Coefficient lattice \( L_w(P) \). -/
def lat [Shifts A] (w : ℝ) (P : Rx) : Subobject (T.obj w) :=
  (A.depth P.y).onSub (sat (T.latCut w P))

/-- Paired section cut \( Z_{a,b}(P) \). Horizontal tape second. -/
def pairCut (a b : ℝ) (P : Rx) : Cut (T.obj b ⊗ T.obj a) :=
  T.diag b a P.seam ⊓ (T.cut b P.y ⊗ₖ T.cut a P.x)

section Base
variable [T.Base]

@[simp] theorem latCut_zero (w : ℝ) : T.latCut w 0 = ⊤ := by simp [latCut]

@[simp] theorem latCut_ofSeam (w : ℝ) (x : Profile) :
    T.latCut w (Rx.ofSeam x) = T.kernel w x := by simp [latCut]

@[simp] theorem latCut_ofX (w : ℝ) (x : Pole) :
    T.latCut w (Rx.ofX x) = T.cut w x := by simp [latCut]

theorem latCut_sup (w : ℝ) (h : 0 ≤ P) (k : 0 ≤ Q) :
    T.latCut w (P ⊔ Q) = T.latCut w P ⊓ T.latCut w Q := by
  rw [Rx.nonneg_iff] at h k
  simp only [latCut, Rx.seam_sup, Rx.x_sup, T.kernel_sup w h.1 k.1, T.cut_sup w h.2.1 k.2.1]
  ac_rfl

theorem latCut_antitone (w : ℝ) (h : 0 ≤ P) (le : P ≤ Q) :
    T.latCut w Q ≤ T.latCut w P :=
  inf_le_inf (T.kernel_antitone w h.1 le.1) (T.cut_antitone w h.2.1 le.2.1)

variable [Shifts A]

@[simp] theorem lat_zero (w : ℝ) : T.lat w 0 = ⊤ := by simp [lat]

@[simp] theorem lat_ofSeam (w : ℝ) (x : Profile) :
    T.lat w (Rx.ofSeam x) = sat (T.kernel w x) := by simp [lat]

@[simp] theorem lat_ofX (w : ℝ) (x : Pole) :
    T.lat w (Rx.ofX x) = sat (T.cut w x) := by simp [lat]

end Base

section Lattice
variable [Shifts A]

theorem lat_reg (w : ℝ) (h : P.Reg F) :
    T.lat w P = sat (T.latCut w P) := by simp [lat, h.y]

theorem saturated_lat [T.Base] (w : ℝ) (h : P.Reg F) :
    Saturated (T.lat w P) :=
  (T.lat_reg w h).symm ▸ saturated_sat _

theorem lat_eq [T.Base] (w : ℝ) (P : Rx) :
    T.lat w P = (A.depth P.y).down (T.obj w) ⊓ sat (T.latCut w P) :=
  Depth.onSub_of_saturated _ _ (saturated_sat _)

variable [H.Good A] [T.Good]

theorem rational_latCut (w : ℝ) (h : P.Mixed F) : Rational (T.latCut w P) :=
  (T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv).inf (T.rational_cut _ h.x)

theorem liftCut_lat (w : ℝ) (h : P.Mixed F) : liftCut (T.lat w P) = T.latCut w P := by
  rw [lat, Depth.liftCut_onSub, (T.rational_latCut w h).liftCut_sat]

theorem lat_sup (w : ℝ) (h : P.Mixed F) (k : Q.Mixed F) :
    T.lat w (P ⊔ Q) = T.lat w P ⊓ T.lat w Q := by
  rw [T.lat_eq, T.lat_eq, T.lat_eq, T.latCut_sup w h.nonneg k.nonneg,
    (T.rational_latCut w h).sat_inf (T.rational_latCut w k), Rx.y_sup]
  rw [Depth.down_eq, A.depth_sup h.y h.pinned.y k.y k.pinned.y,
    Subobject.fmap_inf, Subobject.push_inf, ← Depth.down_eq, ← Depth.down_eq]
  ac_rfl

theorem lat_antitone (w : ℝ) (h : P.Mixed F) (k : Q.Mixed F) (le : P ≤ Q) :
    T.lat w Q ≤ T.lat w P := by
  rw [← inf_eq_right, ← T.lat_sup w h k, sup_eq_right.mpr le]

end Lattice

variable [Shifts A] [H.Good A] [T.Good]

section Pair

theorem diag_zero (a b : ℝ) : T.diag a b 0 = ⊤ := by
  simp [diag, T.Γ_of_clear (clear_top _), cylR]

omit [H.Good A] in
@[simp] theorem pairCut_ofSeam (a b : ℝ) (p : Profile) :
    T.pairCut a b (Rx.ofSeam p) = T.diag b a p := by simp [pairCut]

theorem clear_pairCut (h : P.Mixed F) (a b : ℝ) : Clear (T.pairCut a b P) :=
  (T.clear_diag b a h.reg.nonneg).inf
    ((T.clear_cut_pin b h.y h.pinned.y).tensor (T.clear_cut_pin a h.x h.pinned.x))

theorem pairCut_sup (a b : ℝ) (h : 0 ≤ P) (k : 0 ≤ Q) :
    T.pairCut a b (P ⊔ Q) = T.pairCut a b P ⊓ T.pairCut a b Q := by
  unfold pairCut
  rw [Rx.nonneg_iff] at h k
  rw [Rx.seam_sup, T.diag_sup _ _ h.1 k.1,
    Rx.x_sup, Rx.y_sup, T.cut_sup _ h.2.1 k.2.1, T.cut_sup _ h.2.2 k.2.2,
    tensorCut_inf_inf]
  ac_rfl

theorem transpose_pairCut (h : P.Mixed F) (a b : ℝ) :
    pushCut (β_ _ _).hom (T.pairCut a b P) = T.pairCut b a P.transpose := by
  unfold pairCut
  rw [pushCut_inf, pushCut_braiding, T.transpose_diag _ _ h.reg.lsc]
  rfl

theorem size_pairCut_transpose (h : P.Mixed F) (a b : ℝ) :
    size (T.pairCut b a P.transpose) = size (T.pairCut a b P) := by
  rw [← T.transpose_pairCut h, size_pushCut_mono]

theorem weave_pairCut (h : P.Mixed F) (a b : ℝ) :
    T.Weave b (T.lat a P) (T.pairCut a b P) := by
  have x := T.clear_cut_pin a h.x h.pinned.x
  have u := T.core_kernel a h.reg.nonneg h.reg.atLevel
  have v := T.core_clear F x
  have e : T.pairCut a b P =
      cylL (T.cut b P.y) (T.obj a) ⊓ T.Γ b (T.latCut a P) := by
    rw [pairCut, latCut, u.Γ_inf v, T.Γ_of_clear x, inf_left_comm, cylL,
      cylR, ← tensorCut_inf_inf, inf_top_eq, top_inf_eq]
    rfl
  rw [e, T.lat_eq]
  exact (T.weave_pin b a h.y h.pinned.y).inf
    ((u.inf v).weave (T.rational_latCut a h) b)

variable [T.Detection]

theorem size_pairCut (h : P.Mixed F) (a b : ℝ) :
    size (T.pairCut a b P) = H0 (T.lat a P : A.C) b :=
  (T.weave_pairCut h a b).rank

/-- Subtract vertical pins by the shift law. -/
theorem size_pairCut_unshift (h : P.Mixed F) (a b : ℝ) :
    size (T.pairCut a b P) =
      H0 (sat (T.latCut a P) : A.C) (b - P.y.width) := by
  rw [T.size_pairCut h, lat, Depth.H0_onSub, A.depth_cost h.y h.pinned.y]

end Pair

variable [T.Detection]


/-- Section transform after scalar vanishing. The pins on the coefficient
tape are treated by viewing them as vertical pins after transposing. -/
theorem H0_latCut (h : P.Mixed F) (a b : ℝ) :
    H0 (sat (T.latCut a P) : A.C) b =
      H0 (sat (T.kernel (a - P.x.width) P.seam) : A.C) b := by
  let R : Rx := ⟨P.seam, P.x, 0⟩
  have k : R.Mixed F := ⟨⟨h.reg.nonneg, h.x, le_rfl⟩,
    ⟨h.pinned.x, fun _ => rfl⟩, h.reg⟩
  have u := T.size_pairCut_transpose k a b
  have v := T.size_pairCut_transpose (.ofSeam h.reg) (a - P.x.width) b
  rw [T.size_pairCut_unshift k.transpose, T.size_pairCut_unshift k,
    show R.y = 0 from rfl, Pole.width_zero, sub_zero] at u
  rw [T.size_pairCut_unshift (.transpose (.ofSeam h.reg)),
    T.size_pairCut_unshift (.ofSeam h.reg), Rx.y_transpose, Rx.x_ofSeam,
    Rx.y_ofSeam, Pole.width_zero, sub_zero, sub_zero, T.latCut_ofSeam] at v
  exact u.symm.trans v

theorem sigma_latCut (h : P.Mixed F) (a : ℝ) :
    sigma (sat (T.latCut a P) : A.C) =
      sigma (sat (T.kernel (a - P.x.width) P.seam) : A.C) :=
  sigma_eq_of_H0_eq (T.H0_latCut h a)

theorem size_latCut (w : ℝ) (h : P.Mixed F) :
    size (T.latCut w P) = (w - P.mu)⁺ := by
  rw [← (T.rational_latCut w h).liftCut_sat, size_liftCut, ← sigma_univ,
    T.sigma_latCut h, sigma_univ, ← size_liftCut,
    (T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv).liftCut_sat,
    T.size_kernel _ h.reg.nonneg, sub_sub, Rx.mu, add_comm]

theorem size_latCut_of_le (h : P.Mixed F) (hw : P.mu ≤ w) :
    size (T.latCut w P) = w - P.mu := by
  rw [T.size_latCut _ h, posPart_eq_self.mpr (sub_nonneg.mpr hw)]

theorem cutDeg_latCut (h : P.Mixed F) (a : ℝ) :
    cutDeg (T.latCut a P) = cutDeg (T.kernel (a - P.x.width) P.seam) := by
  change deg _ = deg _
  rw [deg_eq_integral, deg_eq_integral, T.sigma_latCut h]


theorem subdeg_lat (h : P.Mixed F) (hw : P.mu < w) :
    subdeg (T.lat w P) = P.predLen w 0 := by
  rw [lat, Depth.subdeg_onSub, ← size_liftCut, (T.rational_latCut _ h).liftCut_sat,
    T.size_latCut_of_le h hw.le, A.depth_cost h.y h.pinned.y]
  change cutDeg _ - _ = _
  have ha : P.seam.mu < w - P.x.width := lt_sub_iff_add_lt.mpr hw
  rw [T.cutDeg_latCut h, ← neg_neg (cutDeg _),
    T.cutDeg_kernel h.reg.nonneg h.reg.compact h.reg.bv ha,
    Rx.predLen, Rx.mu, Rx.nu]
  ring

theorem subchi_lat (h : P.Mixed F) (hw : P.mu < w) (b : ℝ) :
    subchi (T.lat w P) b = P.predLen w b := by
  change subdeg _ + b * mass _ = _
  rw [T.subdeg_lat h hw, ← size_liftCut, T.liftCut_lat _ h,
    T.size_latCut_of_le h hw.le]
  unfold Rx.predLen
  ring

theorem latCut_inf (h : P.Mixed F) (k : Q.Mixed F) (hw : (P ⊔ Q).mu ≤ w) :
    T.latCut w (P ⊓ Q) = T.latCut w P ⊔ T.latCut w Q := by
  have hw₁ : P.mu ≤ w := (Rx.mu_mono le_sup_left).trans hw
  have hw₂ : Q.mu ≤ w := (Rx.mu_mono le_sup_right).trans hw
  symm
  refine eq_of_le_of_size_eq (sup_le (T.latCut_antitone w (h.inf k).nonneg inf_le_left)
    (T.latCut_antitone w (h.inf k).nonneg inf_le_right)) ?_
  have hsize := size_inf_add_size_sup (T.latCut w P) (T.latCut w Q)
  rw [← T.latCut_sup w h.nonneg k.nonneg, T.size_latCut_of_le (h.sup k) hw,
    T.size_latCut_of_le h hw₁, T.size_latCut_of_le k hw₂] at hsize
  rw [T.size_latCut_of_le (h.inf k) ((Rx.mu_mono inf_le_left).trans hw₁)]
  have hmu := congrArg Rx.mu (inf_add_sup P Q)
  rw [Rx.mu_add, Rx.mu_add] at hmu
  linarith

variable {D : Rx}

/-- Length of contact. -/
theorem lat_contact (hd : D.Mixed F) (h : P.Mixed F) (k : Q.Mixed F)
    (disj : P ⊓ Q = 0) (hw : (D + P + Q).mu < w) :
    liftCut (T.lat w (D + P) ⊔ T.lat w (D + Q)) = T.latCut w D ∧
      subdeg (T.lat w D) - subdeg (T.lat w (D + P) ⊔ T.lat w (D + Q)) = P.contact Q := by
  have join : (D + P) ⊔ (D + Q) = D + P + Q := by
    rw [← add_sup, add_assoc, ← inf_add_sup P Q, disj, zero_add]
  have meet : (D + P) ⊓ (D + Q) = D := by rw [← add_inf, disj, add_zero]
  rw [liftCut_sup, T.liftCut_lat w (hd.add h), T.liftCut_lat w (hd.add k)]
  have hw' := hw
  rw [← join] at hw'
  constructor
  · rw [← T.latCut_inf (hd.add h) (hd.add k) hw'.le, meet]
  · have hw₁ := (Rx.mu_mono le_sup_left).trans_lt hw'
    have hw₂ := (Rx.mu_mono le_sup_right).trans_lt hw'
    have hw₀ := (Rx.mu_mono (le_add_of_nonneg_right h.nonneg)).trans_lt hw₁
    rw [T.subdeg_lat hd hw₀,
      eq_sub_of_add_eq (subdeg_modular _ _), ← T.lat_sup w (hd.add h) (hd.add k), join,
      T.subdeg_lat (hd.add h) hw₁, T.subdeg_lat (hd.add k) hw₂,
      T.subdeg_lat ((hd.add h).add k) hw]
    simp only [Rx.predLen_add, Rx.contact_add_left hd.reg.bv h.reg.bv k.reg.bv]
    ring

/-- The exact reduced-width rule. -/
theorem size_pairCut_reduced (h : P.Mixed F) (a b : ℝ) :
    size (T.pairCut a b P) =
      size (T.diag (b - P.y.width) (a - P.x.width) P.seam) := by
  rw [T.size_pairCut_unshift h, T.H0_latCut h, ← T.pairCut_ofSeam,
    T.size_pairCut (.ofSeam h.reg), T.lat_ofSeam]

theorem lower_pairCut (h : P.Mixed F) (ha : P.mu < w) (b : ℝ) :
    P.predLen w b ≤ size (T.pairCut w b P) := by
  rw [T.size_pairCut h, ← T.subchi_lat h ha]
  exact chi_le_H0 _ _

theorem excess_pairCut (h : P.Mixed F) (ha : P.mu < w) (b : ℝ) :
    size (T.pairCut w b P) - P.predLen w b = H1 (T.lat w P : A.C) b := by
  rw [T.size_pairCut h, ← T.subchi_lat h ha]; rfl

theorem lat_bot (h : P.Mixed F) (ha : w ≤ P.mu) : T.lat w P = ⊥ := by
  have u : T.latCut w P = ⊥ := by
    rw [← size_eq_zero, T.size_latCut _ h, posPart_eq_zero]
    exact sub_nonpos.mpr ha
  rw [lat, u, sat_bot, Depth.onSub_bot]

theorem pairCut_bot (h : P.Mixed F) (ha : w ≤ P.mu) (b : ℝ) :
    T.pairCut w b P = ⊥ := by
  rw [← size_eq_zero, T.size_pairCut h, T.lat_bot h ha,
    ← sat_bot, (rational_bot _).H0_sat, Hcut_bot]

theorem size_pairCut_zero (h : P.Mixed F) {b : ℝ} (hb : b ≤ P.nu) (a : ℝ) :
    size (T.pairCut a b P) = 0 := by
  rw [← T.size_pairCut_transpose h,
    T.pairCut_bot h.transpose (by rwa [Rx.mu_transpose]), size_bot]

theorem upper_pairCut (h : P.Mixed F) (a b : ℝ) :
    size (T.pairCut a b P) ≤ (a - P.mu)⁺ * (b - P.nu)⁺ := by
  rcases le_or_gt a P.mu with ha|ha
  · rw [T.pairCut_bot h ha, size_bot]
    exact mul_nonneg (posPart_nonneg _) (posPart_nonneg _)
  rcases le_or_gt b P.nu with hb|hb
  · rw [T.size_pairCut_zero h hb]
    exact mul_nonneg (posPart_nonneg _) (posPart_nonneg _)
  have z := antitone_H1 (T.lat a P : A.C) hb.le
  rw [← T.excess_pairCut h ha, ← T.excess_pairCut h ha,
    T.size_pairCut_zero h le_rfl] at z
  rw [posPart_eq_self.mpr (sub_nonneg.mpr ha.le), posPart_eq_self.mpr (sub_nonneg.mpr hb.le)]
  unfold Rx.predLen at z
  linarith only [z]

theorem excess_uniform (h : P.Mixed F) (ha : P.mu < w)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in atTop, ∀ a ≥ w, size (T.pairCut a b P) - P.predLen a b < ε := by
  filter_upwards [eventually_gt_atTop P.transpose.mu,
    (lim_H1 (T.lat w P : A.C)).eventually (gt_mem_nhds he)] with b hb hv a ha'
  rw [← T.excess_pairCut h ha] at hv
  refine lt_of_le_of_lt ?_ hv
  simp only [← T.size_pairCut_transpose h, ← Rx.predLen_transpose P,
    T.excess_pairCut h.transpose hb]
  exact antitone_H1 _ ha'

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
