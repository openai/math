module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Warren
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Counter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap

/-!
# Pulling vertex columns

For a sufficiently large constant, input columns in the Wing coefficients
admit peek-coordinate readings in the widened cap. We show these are given
by DC matrices and have the desired unique naturality and block form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local BKF Fabric DC Shader

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {g : Gleam p X (tack K)}
  {x : ℕ} {m n : ℕ}

def padHom (k : Kit p I) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) :
    AbsGal ℚ →* Matrix k.Wide k.Wide ℤ_[p] where
  toFun := pad k ρ
  map_one' := by simp [pad]
  map_mul' _ _ := by simp [pad, Matrix.fromBlocks_multiply]

local notation "e" => timer p (tack K x)
local notation "cold(" m ")" => Lit.capOne (Gleam.lit g m x)

namespace Counter

variable {S : Shader p I} (c : Counter S ρ g)
  {a r : ℝ} {L : Set (Paint K)}
  {d t v : Paint K}

include c

theorem read_down (h : (X.F m).RadReg e L)
    (s : m ≤ n) (i : d ≤ t) (j : t ≤ v) {u w z}
    (hn : S.Tech ρ a r n (cold(n) L v)
      (across ((X.F n).capUp [e] L (i.trans j)) u) w)
    (hm : S.Tech ρ a r m (cold(m) L t)
      (across ((X.F m).capUp [e] L i) (across ((X.cap [e] L d).down s) u)) z) :
    across ((X.cap [e] L v).down s) w = across ((X.F m).capUp [e] L j) z := by
  let φ := cold(m) L v
  have hn' := hn.map_lower φ s c.cont ((X.cap [e] L v).down s)
    (fun b => (Hom.ext_apply ((g.capOne x L v b).down_f s)).symm)
    (c.flat.cap_kills _)
  have hm' := hm.map φ ((X.F m).capUp [e] L j)
    (fun b => (Hom.ext_apply ((g.lit m x).cap_up _ _ j b)).symm)
  apply c.steep_inj h a v
  change glide φ _ _ = glide φ _ _
  rw [hn',hm']
  refine congrArg _ (funext fun l => ?_)
  simp only [across_apply,capUp_up]
  exact (X.capUp [e] L (i.trans j)).down_f s (u l)


theorem pull (h : (X.F m).RadReg e L)
    {b : ℝ} (large : S.budget ≤ b) (i : d ≤ t) (j : d + e (S.cost b a r m) ≤ t) :
    ∃ P, ∀ u, S.Tech ρ a r m (cold(m) L t)
      (across ((X.F m).capUp [e] L i) u) (matVec P u) := by
  obtain ⟨f,hf⟩ := c.B_div h large i j
  exact c.good.tech_matrix c.cont inv (c.flat.cap_kills _) _ _ f hf

end Counter

variable {k : Kit p I} {W : k.Wing} (w : W.Sound.{0})
  (cw : Counter (ofKit W.over) (padHom k ρ) g) (hc : Continuous ρ)
  {T : Staff X I} {O : Coat (ofKit k) T} {r : ℝ}

local notation "over" => ofKit W.over
local notation "fee" => Coat.due O x r r

include w

theorem wing_radius (a r) : (ofKit W.over).radius a r = (ofKit k).radius a r := by
  by_cases h : k.n = 0 <;> simp [ofKit,radius,w.n,h]

include cw hc

variable (x r) in
theorem exists_vertex (large : (over).budget ≤ O.c) :
    ∃ P : VertexPull O x r, PullLaw W ρ g P := by
  have nn (m) : 0 ≤ fee m :=
    O.due_nonneg ((over).budget_nonneg.trans large) ..
  have cost (m) : 0 + e ((over).cost O.c r r m) ≤ fee m := by
    rw [zero_add,Shader.cost,wing_radius w]
    exact le_rfl
  choose P hp using fun m => cw.pull (radReg_empty _ _) large (nn m) (cost m)
  refine ⟨P,⟨fun m _ => hp m,?_,?_⟩⟩
  · exact fun m _ u => Shader.Tech.right w hc (cw.flat.cap_kills _) (hp m u)
      (cw.red_inj (radReg_empty _ _) ((ofKit k).red_Q_ne_zero r) _)
  · exact fun s j u => cw.read_down (radReg_empty _ _) s (nn _) j (hp _ u) (hp _ _)

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
