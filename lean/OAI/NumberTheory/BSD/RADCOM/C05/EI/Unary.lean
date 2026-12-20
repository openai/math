module
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Q

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Energy

/-- The single-block parameter (often the reciprocal of a positive integer). -/
@[ext] structure Beta where
  val : ℝ
  pos : 0 < val
  le : val ≤ 1

namespace Beta

instance : Coe Beta ℝ := ⟨val⟩
instance : One Beta := ⟨⟨1, one_pos, le_rfl⟩⟩
@[simp] theorem val_one : ((1 : Beta) : ℝ) = 1 := rfl

variable (β : Beta)

theorem ne : (β : ℝ) ≠ 0 := β.pos.ne'
theorem nonneg : 0 ≤ (β : ℝ) := β.pos.le

abbrev blocks : Blocks where
  idx := Unit
  κ _ := β.val
  pos _ := β.pos
  le _ := β.le

@[simp] theorem blocks_κ (i : β.blocks) : β.blocks.κ i = β.val := rfl

variable (R S : Type) [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

abbrev dims : Dims β.blocks where
  dim _ := R

abbrev Form := Energy.Form (β.dims R)
abbrev Euler := Energy.Euler (β.dims R)
abbrev Subst := Energy.Subst (β.dims R) (β.dims S)

variable {R}

def form : SymMat R ≃ₗ[ℝ] β.Form R where
  toFun M := ⟨fun _ => M⟩
  invFun M := M ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def xy : (R → ℝ) →ₗ[ℝ] (R → ℝ) →ₗ[ℝ] β.Form R :=
  Energy.Form.xy (β.dims R) ()

def sq (x : R → ℝ) : β.Form R :=
  Energy.Form.sq (β.dims R) () x

def probe (x : R → ℝ) : Probe (β.dims R) := ⟨(), x⟩

@[simp] theorem form_apply (M : SymMat R) (i : β.blocks) : β.form M i = M := rfl
@[simp] theorem form_block (g : β.Form R) (i : β.blocks) : β.form (g i) = g := rfl
@[simp] theorem xy_self (x : R → ℝ) : β.xy x x = β.sq x := rfl
@[simp] theorem probe_sq (x : R → ℝ) : (β.probe x).sq = β.sq x := rfl

@[simp] theorem probe_xy (x y : R → ℝ) : (β.probe x).xy (β.probe y) = β.xy x y :=
  Probe.mk_xy (v := β.dims R) () x y

@[simp] theorem probe_k (p q : Probe (β.dims R)) : p.k q = β.val :=
  Probe.mk_k (v := β.dims R) () p.vec q.vec

theorem sq_nonneg (x : R → ℝ) : 0 ≤ β.sq x :=
  Energy.Form.sq_nonneg (v := β.dims R) () x

theorem xy_comm (x y : R → ℝ) : β.xy x y = β.xy y x :=
  Energy.Form.xy_comm (v := β.dims R) () x y

@[simp] theorem xy_apply (x y : R → ℝ) (i : β.blocks) :
    β.xy x y i = SymMat.xy x y :=
  Energy.Form.single_same (v := β.dims R) () _

@[simp] theorem sq_apply (x : R → ℝ) (i : β.blocks) :
    β.sq x i = SymMat.sq x := β.xy_apply x x i

end Beta

namespace Energy

variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {β : Beta}

namespace Form

def bilin : β.Form R →ₗ[ℝ] (R → ℝ) →ₗ[ℝ] (R → ℝ) →ₗ[ℝ] ℝ := ev (v := β.dims R) ()

def quad (g : β.Form R) (x : R → ℝ) : ℝ := g.bilin x x

@[simp] theorem bilin_self (g : β.Form R) (x : R → ℝ) : g.bilin x x = g.quad x := rfl
theorem bilin_eq (g : β.Form R) : g.bilin = (g ()).ev := rfl

theorem bilin_comm (g : β.Form R) (x y : R → ℝ) : g.bilin x y = g.bilin y x :=
  g.ev_comm () x y

theorem ext_quad {g h : β.Form R} (H : ∀ x, g.quad x = h.quad x) : g = h :=
  ext_ev fun _ => H

theorem le_iff_quad {g h : β.Form R} : g ≤ h ↔ ∀ x, g.quad x ≤ h.quad x :=
  ⟨fun h => SymMat.le_iff.mp (le_iff.mp h ()), fun h => le_iff.mpr fun _ => SymMat.le_iff.mpr h⟩

theorem nonneg_iff_quad {g : β.Form R} : 0 ≤ g ↔ ∀ x, 0 ≤ g.quad x :=
  nonneg_iff_ev.trans ⟨fun h => h (), fun h _ => h⟩

theorem pd_iff_quad {g : β.Form R} : g.PD ↔ ∀ x, x ≠ 0 → 0 < g.quad x :=
  ⟨fun h => h (), fun h _ => h⟩

theorem dot_block (g h : β.Form R) : g.dot h = (g ()).dot (h ()) := by
  rw [dot_eq, Fintype.sum_unique]

end Form

namespace Subst

def ofLinear (β : Beta) (L : (S → ℝ) →ₗ[ℝ] (R → ℝ)) : β.Subst R S :=
  ⟨fun _ => L.toMatrix'⟩

def act (s : β.Subst R S) : (S → ℝ) →ₗ[ℝ] (R → ℝ) :=
  s.vec ()

theorem act_eq (s : β.Subst R S) : s.act = (s.mat ()).toLin' := rfl

@[simp] theorem act_ofLinear (β : Beta) (L : (S → ℝ) →ₗ[ℝ] (R → ℝ)) :
    (ofLinear β L).act = L :=
  Matrix.toLin'_toMatrix' _

@[simp] theorem ofLinear_act (s : β.Subst R S) : ofLinear β s.act = s :=
  Subst.ext (funext fun _ => LinearMap.toMatrix'_toLin' _)

theorem ext_act {s t : β.Subst R S} (h : ∀ x, s.act x = t.act x) : s = t := by
  have : s.act = t.act := LinearMap.ext h
  rw [← ofLinear_act s, ← ofLinear_act t, this]

theorem bilin_pull (s : β.Subst R S) (g : β.Form R) (x y : S → ℝ) :
    (s.pull g).bilin x y = g.bilin (s.act x) (s.act y) :=
  SymMat.ev_pull (s.mat ()) (g ()) x y

theorem quad_pull (s : β.Subst R S) (g : β.Form R) (x : S → ℝ) :
    (s.pull g).quad x = g.quad (s.act x) :=
  s.bilin_pull g x x

end Subst
end Energy

namespace Beta

variable {R : Type} [Fintype R] [DecidableEq R] (β : Beta)

theorem xy_dot (x y : R → ℝ) (g : β.Form R) : (β.xy x y).dot g = g.bilin x y := by
  unfold xy Energy.Form.bilin
  rw [Energy.Form.xy_dot]

theorem sq_dot (x : R → ℝ) (g : β.Form R) : (β.sq x).dot g = g.quad x :=
  β.xy_dot x x g

theorem dot_xy (g : β.Form R) (x y : R → ℝ) : g.dot (β.xy x y) = g.bilin x y :=
  Energy.Form.dot_xy g () x y

theorem dot_sq (g : β.Form R) (x : R → ℝ) : g.dot (β.sq x) = g.quad x :=
  β.dot_xy g x x

theorem Q_sq_self (g : β.Form R) (x y : R → ℝ) :
    g.Q g (β.sq x) (β.sq y) =
      g.quad x * g.quad y - β.val * g.bilin x y ^ 2 := by
  rw [← β.probe_sq, ← β.probe_sq, Energy.Form.Q_probe_self, probe_k,
    probe_xy, probe_sq, probe_sq, xy_dot, sq_dot, sq_dot]

end Beta

end OAI.NumberTheory.BSD.RADCOM
