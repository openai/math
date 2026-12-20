module
public import OAI.NumberTheory.BSD.C10.Loss.Batch
public import OAI.NumberTheory.BSD.C10.Stage.Supply
public import OAI.NumberTheory.BSD.C10.DSL.Rank
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo
public import OAI.NumberTheory.BSD.C10.Decouple.Seed

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Decoupling

/-- The installation diagram. Edges correspond to adding groups;
exit maps point the opposite way.

```
c
 │ base
 ▼   early
pre ───────→ bothPre
 │ ins          │ joint
 ▼    late      ▼
post ──────→ bothPost
```
-/
structure Roof (c : Cfg) (o a : Pack palette) where
  pre : Cfg
  post : Cfg
  bothPre : Cfg
  bothPost : Cfg
  base : c.Hom pre
  early : Face pre bothPre o
  late : Face post bothPost o
  ins : Face pre post a
  joint : Face bothPre bothPost a
  square : early.Square late ins joint

/-- Three exits: early, late, and joint. -/
structure Paths (o a : Pack palette) where
  long : Exit o
  short : Exit o
  aux : Exit a

namespace Roof

variable {c : Cfg} {o a : Pack palette} (d : Roof c o a) (x : Paths o a)

/-- Embedding through installation. -/
def mid : c.Hom d.post :=
  d.base.trans d.ins.toHom

def spread : c.Hom d.bothPost :=
  d.mid.trans d.late.toHom

theorem spread_eq :
    d.spread = (d.base.trans d.early.toHom).trans d.joint.toHom :=
  congrArg (fun k => d.base.trans k) d.square.comm.symm

variable {e : Engine} {E : e.External}

/-- Recovered syntax before the final scalar normalization. -/
def j (V : Formula e c E) : Formula e d.post (E ⊗ₓ e.out x.short) :=
  (V.tr d.mid).cyl (e.out x.short) ⊔
    (((V.tr d.base).exitPull d.early x.long).exitPull d.joint x.aux).exitMap d.late x.short

theorem le_j (V : Formula e c E) : (V.tr d.mid).cyl (e.out x.short) ≤ d.j x V :=
  le_sup_left

theorem j_mono [FormulaLaws] [e.Coherent] : Monotone (d.j (e := e) (E := E) x) := by
  intro U V h
  refine sup_le_sup ?_ (Formula.exitMap_mono _ _ <| Formula.exitPull_mono _ _ <|
    Formula.exitPull_mono _ _ (Formula.tr_mono d.base h))
  intro b f i
  exact Obj.Cut.incR_mono _ (h (d.mid.trans f) i)

def yCut (V : Formula e c E) : ((e.sec d.bothPre).lim ⊗ₒ E.lim).Cut :=
  e.pull d.early x.long (V.eval d.base).lim

def pCut (V : Formula e c E) : ((e.sec d.bothPost).lim ⊗ₒ E.lim).Cut :=
  e.pull d.joint x.aux (d.yCut x V)

def tCut (V : Formula e c E) : ((e.sec d.bothPost).lim ⊗ₒ E.lim).Cut :=
  (V.eval d.spread).lim

def jCut (V : Formula e c E) : ((e.sec d.post).lim ⊗ₒ E.lim ⊗ₒ (e.out x.short).lim).Cut :=
  (V.eval d.mid).lim.incR (e.out x.short).lim ⊔
    (e.exitRLim d.late x.short E.lim).map (d.pCut x V)

theorem eval_j [FormulaLaws] [e.Coherent] {d d' : Roof c o a}
    {f : d.pre.Hom d'.pre} {g : d.post.Hom d'.post}
    {i : d.bothPre.Hom d'.bothPre} {k : d.bothPost.Hom d'.bothPost}
    (base : d.base.trans f = d'.base)
    (early : d.early.Sq d'.early f i) (late : d.late.Sq d'.late g k)
    (ins : d.ins.Sq d'.ins f g) (joint : d.joint.Sq d'.joint i k)
    (V : Formula e c E) :
    ((d.j x V).eval g).lim = d'.jCut x V := by
  have mid : d.mid.trans g = d'.mid := by
    rw [Roof.mid, Config.Hom.trans_assoc, ins.comm, ← Config.Hom.trans_assoc, base]
    rfl
  rw [j, Formula.eval_sup, Formula.eval_cyl, Formula.eval_exitMap late, Formula.eval_exitPull joint,
    Formula.eval_exitPull early, Formula.eval_tr, mid, Formula.eval_tr, base]
  rfl

theorem yCut_mono : Monotone (d.yCut (e := e) (E := E) x) :=
  fun _ _ h => e.pull_mono _ _ (External.Cut.lim_mono (h d.base))

theorem pCut_mono : Monotone (d.pCut (e := e) (E := E) x) :=
  fun _ _ h => e.pull_mono _ _ (d.yCut_mono x h)

theorem tCut_le_pCut [FormulaLaws] [e.Coherent] (V : Formula e c E) :
    d.tCut V ≤ d.pCut x V := by
  rw [tCut, spread_eq]
  exact (V.eval_le_pull _ d.joint x.aux).trans
    (e.pull_mono _ _ (V.eval_le_pull _ d.early x.long))

theorem y_upper [e.Coherent] (V : Formula e c E) {y : Exit o} (h : y ≤ x.long) :
    len (d.yCut x V) ≤
      len (V.eval d.base).lim * (e.out y).lim.vol +
      len (e.exit d.early y).lim.ker * E.lim.vol :=
  (len_mono (e.pull_le _ h _)).trans (e.len_pull_le _ _ _)

theorem p_upper (V : Formula e c E) :
    len (d.pCut x V) ≤ len (d.yCut x V) * (e.out x.aux).lim.vol +
      len (e.exit d.joint x.aux).lim.ker * E.lim.vol :=
  e.len_pull_le _ _ _

theorem p_sub {V K : Formula e c E} (h : K ≤ V) :
    len (d.pCut x V) - len (d.pCut x K) ≤
      (len (d.yCut x V) - len (d.yCut x K)) * (e.out x.aux).lim.vol := by
  rw [← gap_of_ge (d.pCut_mono x h), ← gap_of_ge (d.yCut_mono x h)]
  exact e.gap_pull_le _ _ _ _

private theorem j_upper_aux {A B : e.L.Obj} (f : A ⟶ₒ B) {p t : A.Cut} {z : B.Cut}
    (h : t ≤ p) (k : t ≤ f.comap z) :
    len (z ⊔ f.map p) - len z ≤ len p - len t := by
  rw [sup_comm, ← gap_eq_sup, ← gap_of_ge h]
  exact (gap_anti_right _ ((f.gc _ _).mpr k)).trans (f.gap_map_le_map p t)

theorem j_upper [FormulaLaws] [e.Coherent] (V : Formula e c E) :
    len (d.jCut x V) - len (V.eval d.mid).lim * (e.out x.short).lim.vol ≤
      len (d.pCut x V) - len (d.tCut V) := by
  rw [jCut, ← Obj.Cut.len_incR]
  apply j_upper_aux (e := e) _ (d.tCut_le_pCut x V)
  exact V.eval_le_pull d.mid d.late x.short

private theorem j_lower_aux {A B : e.L.Obj} (f : A ⟶ₒ B) (p : A.Cut) (z : B.Cut) :
    len p ≤ len (z ⊔ f.map p) + len f.ker :=
  sub_le_iff_le_add.mp <|
    calc
      _ ≤ len p - len (p ⊓ f.ker) := sub_le_sub le_rfl (len_mono inf_le_right)
      _ = len (f.map p) := (f.len_map p).symm
      _ ≤ _ := len_mono le_sup_right

theorem j_lower (V : Formula e c E) :
    len (d.pCut x V) ≤
      len (d.jCut x V) + len (e.exit d.late x.short).lim.ker * E.lim.vol := by
  rw [← e.len_ker_exitRLim]
  exact j_lower_aux (e := e) _ _ _

/-!
## Omission of old groups

Suppose `w` is an exit on `L`, an old face; we also have
corresponding faces in the realized roof. Their target after
dropping the groups looks like a barred roof; we only need
its early and joint portions.
-/

variable {c₀ : Cfg} {b : Pack palette} {L : Face c₀ c b}
  {pre bothPre bothPost : Cfg}
  {g : c₀.Hom pre}
  {bEarly : Face pre bothPre o}
  {bJoint : Face bothPre bothPost a}
  {L₀ : Face pre d.pre b}
  {L₁ : Face bothPre d.bothPre b}
  {L₂ : Face bothPost d.bothPost b}
  (s : L.Sq L₀ g d.base)
  (s₁ : bEarly.Square d.early L₀ L₁)
  (s₂ : bJoint.Square d.joint L₁ L₂)
  (w : Exit b)

include s s₁ s₂
private theorem through :
    L.Sq L₂ ((g.trans bEarly.toHom).trans bJoint.toHom) d.spread := by
  rw [spread_eq]
  exact (s.trans s₁.flip.toSq).trans s₂.flip.toSq

variable [FormulaLaws] [e.Coherent]

private theorem tCut_kernel (V : Formula e c E) :
    d.tCut (V ⊓ Formula.exitPull L w ⊥) =
    d.tCut V ⊓ e.pull L₂ w ⊥ := by
  rw [tCut, Formula.eval_inf, Formula.eval_exitPull (d.through s s₁ s₂)]
  rfl

private theorem pCut_kernel
    (inj : Function.Injective (e.exit bEarly x.long).lim) :
    d.pCut x (Formula.exitPull L w (⊥ : Formula e c₀ E)) =
    e.pull L₂ w (e.pull bJoint x.aux ⊥) := by
  rw [pCut, yCut, Formula.eval_exitPull s]
  change e.pull _ _ (e.pull _ _ (e.pull L₀ w ⊥)) = _
  rw [e.pull_comm s₁, e.pull_comm s₂, e.pull_bot,
    Obj.Hom.ker_eq_bot.mpr (e.exitRLim_injective _ _ inj _)]

/-- Control the rank jump on transport by that on pullback,
up to the small kernel in the omitted system. -/
theorem bar
    (inj : Function.Injective (e.exit bEarly x.long).lim)
    (V : Formula e c E) :
    let K := V ⊓ Formula.exitPull L w ⊥
    len (d.tCut V) - len (d.tCut K) ≤
      len (d.pCut x V) - len (d.pCut x K) +
      len (e.exit bJoint x.aux).lim.ker * (e.out w).lim.vol * E.lim.vol := by
  let K := V ⊓ Formula.exitPull L w ⊥
  have h : K ≤ V := inf_le_left
  have h' : K ≤ Formula.exitPull L w ⊥ := inf_le_right
  dsimp only
  rw [d.tCut_kernel s s₁ s₂, ← gap_eq, ← gap_of_ge (d.pCut_mono x h)]
  refine (gap_mono_left (d.tCut_le_pCut x V) _).trans ?_
  refine (gap_triangle ..).trans (add_le_add le_rfl ?_)
  refine (gap_mono_left (d.pCut_mono x h') _).trans ?_
  rw [d.pCut_kernel x s s₁ s₂ w inj]
  refine (e.gap_pull_le ..).trans_eq ?_
  rw [gap_eq, inf_bot_eq, Obj.Cut.len_bot, sub_zero, e.len_pull_bot, mul_right_comm]

end Roof

namespace Roof

variable {c : Cfg} {o a : Pack palette}

/-- Conditions on divisors and kernels for a favorable comparison. -/
structure Health (e : Engine) (d : Roof c o a) (x : Paths o a) (S : Seed)
    (D D' σ : ℝ) : Prop where
  pos : 0 < D
  pos' : 0 < D'
  slack : σ ∈ Set.Icc 1 (1 + S.h)
  shift : D * (e.out x.aux).lim.vol = σ * D'
  lower : (1 - S.h) * D' ≤ (e.sec d.bothPost).lim.vol
  early : ∃ y ≤ x.long,
    (e.sec d.pre).lim.vol * (e.out y).lim.vol = D ∧
    len (e.exit d.early y).lim.ker ≤ S.h * D
  late_div : (e.sec d.post).lim.vol * (e.out x.short).lim.vol = D'
  late : len (e.exit d.late x.short).lim.ker ≤ S.h * D'
  joint : len (e.exit d.joint x.aux).lim.ker ≤ S.h * D'

variable {e : Engine} (d : Roof c o a) (x : Paths o a) {E : e.External}

def yRank (D : ℝ) (V : Formula e c E) := len (d.yCut x V) / D
def pRank (D' : ℝ) (V : Formula e c E) := len (d.pCut x V) / D'
def tRank (D' : ℝ) (V : Formula e c E) := len (d.tCut V) / D'
def jRank (D' : ℝ) (V : Formula e c E) := len (d.jCut x V) / D'

namespace Health
variable {d x} {S : Seed} {D D' σ : ℝ} (h : d.Health e x S D D' σ)

private theorem error {k D : ℝ} (hk : k ≤ S.h * D) :
    k * E.lim.vol ≤ S.h * E.lim.vol * D := by
  rw [mul_right_comm S.h]
  exact mul_le_mul_of_nonneg_right hk E.lim.vol_nonneg

include h

private theorem jump (z : ℝ) :
    z * (e.out x.aux).lim.vol = σ * (z / D) * D' := by
  rw [mul_comm σ, mul_assoc _ σ, ← h.shift, ← mul_assoc, div_mul_cancel₀ _ h.pos.ne']

theorem compare [FormulaLaws] [e.Coherent] {ρ ρ' : Formula e c E → ℝ}
    (le : ∀ V, ρ V ≤ E.lim.vol) (nn : ∀ V, 0 ≤ ρ' V)
    (mono : Monotone ρ') (top : ρ' ⊤ = E.lim.vol)
    (pre : ∀ V : Formula e c E, len (V.eval d.base).lim = ρ V * (e.sec d.pre).lim.vol)
    (post : ∀ V : Formula e c E, len (V.eval d.mid).lim = ρ' V * (e.sec d.post).lim.vol)
    (both : ∀ V : Formula e c E, len (V.eval d.spread).lim = ρ' V * (e.sec d.bothPost).lim.vol) :
    Comparison S E.lim.vol σ ((e.sec d.bothPost).lim.vol / D') ρ ρ'
      (d.yRank x D) (d.pRank x D') (d.tRank D') (d.jRank x D') where
  E_nn := E.lim.vol_nonneg
  ρ_le := le
  ρ'_nn := nn
  ρ'_mono := mono
  ρ'_top := top
  σ_ok := h.slack
  z_low := (le_div_iff₀ h.pos').mpr h.lower
  t_eq V := by rw [tRank, tCut, both, mul_div_assoc, mul_comm]
  f_nn _ := div_nonneg (Obj.Cut.len_nonneg _) h.pos.le
  f_upper V := by
    obtain ⟨y, hy, hyD, hk⟩ := h.early
    rw [yRank, div_le_iff₀ h.pos, add_mul]
    exact (d.y_upper x V hy).trans (add_le_add
      (by rw [pre, mul_assoc, hyD]) (error hk))
  tp V := div_le_div_of_nonneg_right (len_mono (d.tCut_le_pCut x V)) h.pos'.le
  p_upper V := by
    rw [pRank, yRank, div_le_iff₀ h.pos', add_mul, ← h.jump]
    exact (d.p_upper x V).trans (add_le_add le_rfl (error h.joint))
  p_sub hUV := by
    unfold pRank yRank
    rw [← sub_div, ← sub_div, div_le_iff₀ h.pos', ← h.jump]
    exact d.p_sub x hUV
  J_upper V := by
    rw [jRank, pRank, tRank, ← sub_div, le_div_iff₀ h.pos',
      sub_mul, div_mul_cancel₀ _ h.pos'.ne']
    simpa only [post, mul_assoc, h.late_div] using d.j_upper x V
  J_lower V := by
    rw [pRank, jRank, div_le_iff₀ h.pos', add_mul, div_mul_cancel₀ _ h.pos'.ne']
    exact (d.j_lower x V).trans (add_le_add le_rfl (error h.late))

/-- Normalized relative inequality. -/
theorem excess {V K : Formula e c E} {w : ℝ}
    (hw : w ≤ S.h * D')
    (bar : len (d.tCut V) - len (d.tCut K) ≤ len (d.pCut x V) - len (d.pCut x K) + w * E.lim.vol) :
    d.tRank D' V - d.tRank D' K ≤ d.pRank x D' V - d.pRank x D' K + S.h * E.lim.vol := by
  unfold pRank tRank
  rw [← sub_div, ← sub_div, div_le_iff₀ h.pos', add_mul, div_mul_cancel₀ _ h.pos'.ne']
  exact bar.trans (add_le_add le_rfl (error hw))

end Health
end Roof

/-!
## Concrete diagrams

Add one ordinary batch and one auxiliary list.
-/

namespace Roof

variable {c : Cfg} (b : Cfg) (f : c.Hom b) (i : Idx) (u : i ↪ b.A) (D : ℝ) (s : AuxList b.A)

@[implicit_reducible] def bridge :
    Roof c (Batch.pack i D) s.pack where
  pre := b
  post := b.addAux s.aux s.emb
  bothPre := Batch.add b i u D
  bothPost := Batch.add (b.addAux s.aux s.emb) i u D
  base := f
  early := Batch.face b i u D
  late := Batch.face (b.addAux s.aux s.emb) i u D
  ins := b.addAuxFace s.aux s.emb
  joint := (Batch.add b i u D).addAuxFace s.aux s.emb
  square := Batch.square_addAux b i u D s.aux s.emb

variable [FormulaLaws] {e : Engine} [e.Coherent] {E : e.External}
  (x : Paths (Batch.pack i D) s.pack)

theorem bridge_eval_j {m : Cfg} (g : b.Hom m) (V : Formula e c E) :
    (((bridge b f i u D s).j x V).eval (g.addAux s.aux s.emb)).lim =
    (bridge m (f.trans g) i (u.trans g.anc) D (s.push m.A g.anc)).jCut x V :=
  eval_j x (d := bridge b f i u D s)
    (d' := bridge m (f.trans g) i (u.trans g.anc) D (s.push m.A g.anc))
    (f := g) (g := g.addAux s.aux s.emb)
    (i := Batch.addHom g i u D)
    (k := Batch.addHom (g.addAux s.aux s.emb) i u D)
    rfl (Batch.face_sq g i u D)
    (Batch.face_sq (g.addAux s.aux s.emb) i u D)
    (g.addAux_sq s.aux s.emb)
    ((Batch.addHom g i u D).addAux_sq s.aux s.emb) V

theorem bridge_bar {c₀ : Cfg} {a : Pack palette} (L : Face c₀ c a) (w : Exit a)
    (inj : Function.Injective (e.exit (Batch.face (L.pullCfg f) i u D) x.long).lim)
    (V : Formula e c E) :
    let d := bridge b f i u D s
    let barJoint := (Batch.add (L.pullCfg f) i u D).addAuxFace s.aux s.emb
    let K := V ⊓ Formula.exitPull L w ⊥
    len (d.tCut V) - len (d.tCut K) ≤ len (d.pCut x V) - len (d.pCut x K) +
      len (e.exit barJoint x.aux).lim.ker * (e.out w).lim.vol * E.lim.vol := by
  have s₁ := Batch.face_square (L.pullBack f) i u D
  have s₂ := (Batch.addFace (L.pullBack f) i u D).toHom.addAux_sq s.aux s.emb
  exact bar (bridge b f i u D s) x (L.pull_sq f) s₁ s₂.square_right w inj V

end Roof

/-!
## Scalar normalization on recovered syntax

Tensor on a scalar of volume reciprocal to the amplifier volume.
-/

variable (e : Engine) {E : e.External} (G : e.External) {c : Cfg}

def scalar : e.External := e.weight G.lim.vol⁻¹
@[implicit_reducible] def amp : e.External := G ⊗ₓ scalar e G

def normalize (V : Formula e c (E ⊗ₓ G)) : Formula e c (E ⊗ₓ amp e G) :=
  (V.cyl (scalar e G)).map (E.assoc G _).hom

theorem normalize_mono :
    Monotone (normalize (c := c) e (E := E) G) := by
  intro U V h b f i
  exact Obj.Hom.map_mono _ (Obj.Cut.incR_mono _ (h f i))

theorem normalize_cyl (V : Formula e c E) :
    normalize e G (V.cyl G) = V.cyl (amp e G) :=
  Formula.ext fun f => External.Cut.ext fun i =>
    Obj.Cut.incR_incR (G.fin i) ((scalar e G).fin i) ((V.eval f).fin i)

theorem amp_supply (s : Supply e) (h : s.Has G) : s.Has (amp e G) :=
  h.tens (s.weight _)

variable [e.Coherent]

theorem scalar_vol : (scalar e G).lim.vol = G.lim.vol⁻¹ :=
  e.weight_lim_vol_of_nonneg (inv_nonneg.mpr G.lim.vol_nonneg)

theorem amp_vol (h : 0 < G.lim.vol) : (amp e G).lim.vol = 1 :=
  (TensorVol.vol_tens G.lim (scalar e G).lim).trans (by rw [scalar_vol, mul_inv_cancel₀ h.ne'])

theorem normalize_rank (p : PConfig) (X : QHerm p.A) (V : Formula e p.cfg (E ⊗ₓ G)) :
    p.rank X (normalize e G V) = p.rank X V / G.lim.vol := by
  rw [normalize, PConfig.rank_iso, PConfig.rank_cyl, scalar_vol, div_eq_mul_inv]

end OAI.NumberTheory.BSD.C10.Decoupling
