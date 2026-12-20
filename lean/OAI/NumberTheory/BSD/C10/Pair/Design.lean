module
public import OAI.NumberTheory.BSD.C10.Pair.Matrix
public import OAI.NumberTheory.BSD.C09.Center.Properties
public import OAI.NumberTheory.BSD.C10.Sec.Palette
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair

open C09 QHerm Function Filter
open scoped Quaternion Matrix

variable (N : Numerics)

abbrev Vertex := Sites4 × Fin N.a

def cluster : Sites4 → Bool := Sum.elim id id
def locale (v : Vertex N) := cluster v.1
def Passive (v : Vertex N) : Prop := v.1.isRight

def initial : QHerm (Vertex N) := diagonal fun v => design.diag v.1

/-- The *additional* matrix prescribed through background centering. -/
def extra : QHerm (Vertex N) :=
  design.submatrix Prod.fst - initial N

def number : Vertex N ↪ ℕ := (Fintype.equivFin (Vertex N)).toEmbedding.trans
  ⟨_, Fin.val_injective⟩

def background (n : ℕ) : WGraph (Vertex N) :=
  Numerics.canon (number N) (extra N) n

theorem centering : N.Centering atTop (number N) (background N) 0 (extra N) := by
  have h := N.canon_spec (extra N) (number N).injective
  have hw : N.width (extra N) = 0 := by
    funext i
    simp [Numerics.width, extra, initial, QHerm.diag]
  rwa [hw] at h

theorem passive_of_cross (n : ℕ) (v w : Vertex N) (h : locale N v ≠ locale N w)
    (hne : background N n v w ≠ 0) : Passive N v := by
  rcases v with ⟨(i|i),k⟩
  · apply False.elim
    have h0 := design_local i w.1 h
    have hvw : (Sum.inl i,k) ≠ w := fun heq => h (heq ▸ rfl)
    apply hne
    apply Numerics.canon_eq_zero
    rw [← star_apply]
    simp [extra, initial, h0, hvw]
  · rfl

/-- Matrix querying the displayed anchor of each site. -/
def asks : Matrix (Vertex N) Bool ℍ :=
  active.submatrix Prod.fst id

theorem design_diag_pos (i : Sites4) : 0 < design.diag i := design_pd.diag_pos i

@[implicit_reducible] def merged (n : ℕ) : OrdGroup where
  supp := .of Bool
  I := .of (Vertex N)
  query i v := .const ((asks N)ᴴ i v)
  bg := background N n
  diag v := design.diag v.1
  pos v := design_diag_pos v.1

theorem query_cross_zero (n : ℕ) (v : Vertex N) (i : Bool) (h : locale N v ≠ i) :
    (merged N n).query i v = 0 := by
  rcases v with ⟨(j|j),k⟩
  · change j ≠ i at h; simp [merged, asks, active, h]
  · simp [merged, asks, active]

theorem query_passive_zero (n : ℕ) (v : Vertex N) (h : Passive N v) (i : Bool) :
    (merged N n).query i v = 0 := by
  rcases v with ⟨(_|j),k⟩
  · cases h
  · simp [merged, asks, active]

abbrev Here (b : Bool) := {v : Vertex N // locale N v = b}

variable (n : ℕ)

theorem mass_site_le (b : Bool) (v : Here N b) :
    ((background N n).sub (Subtype.val : Here N b → _)).mass v ≤
      (background N n).mass v.val := by
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map
      (show Here N b ↪ _ from ⟨Subtype.val, Subtype.val_injective⟩)))
    (fun j _ _ => EdgeMass.nonneg (background N n j v.val)))
  rw [Finset.sum_map]
  rfl

def allowance (b : Bool) (v : Here N b) : ℝ :=
  ((background N n).mass v.val -
    ((background N n).sub (Subtype.val : Here N b → _)).mass v) / N.a

theorem allowance_nonneg (b : Bool) (v : Here N b) : 0 ≤ allowance N n b v :=
  div_nonneg (sub_nonneg.mpr (mass_site_le N n b v)) N.a_pos.le

@[implicit_reducible] def half (b : Bool) : OrdGroup where
  supp := .unit
  I := .of (Here N b)
  query _ v := (merged N n).query b v.val
  bg := (background N n).sub Subtype.val
  diag v := (merged N n).diag v.val + allowance N n b v
  pos v := add_pos_of_pos_of_nonneg ((merged N n).pos _) (allowance_nonneg N n b v)

theorem half_width (b : Bool) (v : Here N b) :
    N.a * (half N n b).diag v + (half N n b).bg.mass v =
      N.a * (merged N n).diag v.val + (merged N n).bg.mass v.val := by
  change N.a * ((merged N n).diag v.val + allowance N n b v) +
    ((background N n).sub Subtype.val).mass v = _
  rw [mul_add, allowance, mul_div_cancel₀ _ N.a_pos.ne', add_assoc, sub_add_cancel]
  rfl

/-! ## Residual volumes on the merged group -/

open scoped Topology Matrix.Norms.Frobenius
variable {S : QHerm Bool}

/-- Residual matrix when low-anchor block is U. -/
def diagram (U : QHerm Bool) : QHerm (Vertex N) :=
  initial N - U.cong (asks N)

/-- Installed residual matrix. -/
def fixed : QHerm (Vertex N) := diagram N ((10:ℝ) • 1)

/-- Residual without permanent. -/
def free (S : QHerm Bool) : QHerm (Vertex N) :=
  diagram N ((10:ℝ) • 1 - S⁻¹)

/-- Shortened residual matrix on both query and group, at
cutoff given by the target form. -/
def short (S : QHerm Bool) (x : QCol Bool) : QHerm (Unit ⊕ Vertex N) :=
  block (scalar ((S⁻¹).eval x - (resolvent S).eval x))
    (asks N * ((S⁻¹).m * x))ᴴ (free N S)

def fixedVol := N.V (background N n) (fixed N)
def freeVol (S : QHerm Bool) := N.V (background N n) (free N S)
def shortVol (S : QHerm Bool) (x : QCol Bool) :=
  N.V ((0 : WGraph Unit).join (background N n)) (short N S x)

theorem extra_diagram (U : QHerm Bool) :
    extra N + diagram N U = (design - U.cong active).submatrix Prod.fst := by
  rw [extra, diagram, ← add_sub_assoc, sub_add_cancel]
  rfl

theorem extra_fixed :
    extra N + fixed N = installed.submatrix Prod.fst := by
  rw [fixed, extra_diagram, design, add_sub_cancel_right]

theorem extra_free (S : QHerm Bool) :
    extra N + free N S = (residual S).submatrix Prod.fst := by
  rw [free, extra_diagram, design, cong_sub, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right]
  rfl

def test (S : QHerm Bool) (x : QCol Bool) : QHerm (Unit ⊕ Sites4) :=
  block (scalar ((S⁻¹).eval x - (resolvent S).eval x))
    (active * ((S⁻¹).m * x))ᴴ (residual S)

theorem extra_short (S : QHerm Bool) (x : QCol Bool) :
    block 0 0 (extra N) + short N S x =
      (test S x).submatrix (Sum.map id Prod.fst) := by
  rw [short, ← block_add, zero_add, zero_add, extra_free]
  ext (i|i) (j|j) : 2 <;> rfl

theorem not_pd_test (h : S.PD) (x : QCol Bool) : ¬ (test S x).PD := by
  rw [test, block_pd_iff_right, cong_col, query_pivot h, sub_self]
  exact fun hz => (show ¬(0:ℝ) < 0 from lt_irrefl _) (hz.2.diag_pos ())

variable {α : Type} {l : Filter α} {s : α → QHerm Bool}

theorem tendsto_free (h : S.PD) (hs : Tendsto s l (𝓝 S)) :
    Tendsto (fun x => free N (s x)) l (𝓝 (free N S)) := by
  have hc : Continuous (diagram N) := by unfold diagram; fun_prop
  exact (hc.tendsto _).comp (tendsto_const_nhds.sub (h.continuousAt_inv.tendsto.comp hs))

theorem tendsto_short (h : S.PD) (hs : Tendsto s l (𝓝 S)) {x : QCol Bool}
    {y : α → QCol Bool} (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun z => short N (s z) (y z)) l (𝓝 (short N S x)) := by
  have hi := h.continuousAt_inv.tendsto.comp hs
  have hr : Tendsto (fun z => resolvent (s z)) l (𝓝 (resolvent S)) :=
    (h.add A_pd.inv).continuousAt_inv.tendsto.comp (hs.add tendsto_const_nhds)
  unfold short
  have hl := (continuous_scalar.tendsto _).comp
    (((QHerm.continuous_eval.tendsto _).comp (hi.prodMk_nhds hx)).sub
      ((QHerm.continuous_eval.tendsto _).comp (hr.prodMk_nhds hx)))
  have hc : Continuous (fun p : QHerm Bool × QCol Bool => (asks N * (p.1.m * p.2))ᴴ) :=
    (continuous_const.matrix_mul
      ((continuous_m.comp continuous_fst).matrix_mul continuous_snd)).matrix_conjTranspose
  have hm := (hc.tendsto _).comp (hi.prodMk_nhds hx)
  exact (continuous_block.tendsto _).comp
    (hl.prodMk_nhds (hm.prodMk_nhds (tendsto_free N h hs)))

end OAI.NumberTheory.BSD.C10.Pair
