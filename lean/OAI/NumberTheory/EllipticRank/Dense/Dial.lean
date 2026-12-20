module
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.EllipticRank.Dense.Seam

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Small shift that gives `tower j` when followed by a suitable digit shift. -/
@[internal] def tinyNotch (j : ℕˢ) : ℕˢ :=
  2 ^ ((2 ^ j : ℕˢ) % logUnit z.n)

lemma logUnit_pos : 0 < logUnit z.n := by
  have n : (1:ℝˢ) ≤ z.n := by trop
  standardize with n
  apply Nat.floor_pos.mpr
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),one_mul]
  exact (show Real.log 2 ≤ 1 by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]).trans n

lemma notch_pass {w} (hw : z.Width w) (wide : 2 ≤ w) (j) :
    z.Pass 1 w (z.natMat (z.tinyNotch j)) := by
  have p := z.logUnit_pos
  have b : z.logSize (z.tinyNotch j) ≤ z.logSize (base z.n) := by
    standardize with p
    push_cast
    gcongr
    · norm_num
    exact (Nat.mod_lt _ p).le
  exact z.pass_nat (by trop) hw (by trop [z.base_size])

lemma notch_decomp (j) : ∃ a : ℕˢ, Turnstile.tower j = base z.n ^ a * z.tinyNotch j := by
  refine ⟨(2^j : ℕˢ) / logUnit z.n, ?_⟩
  standardize; push_cast; rw [← pow_mul,← pow_add,Nat.div_add_mod]

end Params

namespace Params
variable (z : Params)

/-- Generous integer width used in guards and probes. -/
@[internal] def ports : ℕˢ := ★[x := z.loft](⌈x^2⌉₊ + 2)

lemma ports_bounds :
    z.loft^2 + 2 ≤ z.ports ∧ (z.ports : ℝˢ) ≤ z.loft^2 + 1 + 2 := by
  standardize; push_cast
  exact ⟨add_le_add (Nat.le_ceil _) le_rfl,
    add_le_add (Nat.ceil_lt_add_one (sq_nonneg _)).le le_rfl⟩

abbrev Ports := HFin z.ports

instance : (no_index z.G).Small z.Ports :=
  Scale.small_hFin (by trop [z.ports_bounds])

lemma ports_width (r : z.roomy = true) : z.Width z.ports := by
  unfold Width; rw [z.d_roomy r]; trop [z.ports_bounds]

end Params
namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

include m in
lemma stage : z.Width z.ports := z.ports_width m.roomy

variable [SectionPage z]

/-- Unpack digits. -/
def unsay := (z.parcel z.ports).inv (m.parcel_fill m.stage)

/-- Extract the `i`-th row in digit coordinates. -/
def peel (f : z.V 1 ⟶ₕ z.V z.ports) (i : z.Ports) :=
  (Hom.eval _ i).comp (m.unsay.comp f)

@[legal] lemma legal_peel : Legal m.peel := by unfold peel; legal

variable (U : (z.V 1).Sub)

/-- Success test for all rows. -/
def Cue (f : z.V 1 ⟶ₕ z.V z.ports) := ∀ i, (m.peel f i).image U ≤ U

lemma Cue.play {m : Marquee z} {U} {f} (h : m.Cue U f) :
    f.image U ≤ m.reach U z.ports := by
  rw [← m.parcel_image U m.stage,Hom.image_le_iff]
  intro a ha
  refine Hom.mem_image.mpr ⟨m.unsay (f a),?_,Hom.apply_inv ..⟩
  rw [Sub.mem_pi]
  intro i
  have := h i (Hom.mem_image_of_mem _ ha)
  simpa [peel] using this

omit [SectionPage z] in
lemma paddle_desc (i) :
    Descends (z.V 1) (z.V z.ports) (m.grid.strut (z.paddle i)) :=
  ⟨m.grid.image_strut (z.paddle_guard i) (by trop) m.stage (by trop [z.toParams.ports_bounds]),m.grid.den_img _⟩

/-- Action of a paddle matrix (partial permutation). -/
def ad (i) := (m.paddle_desc i).hom
omit [SectionPage z] in
@[legal] lemma legal_ad : Legal m.ad := by unfold ad; legal

/-- Cue suffices for stability of spread, since the action commutes with digit shifts. -/
lemma echo (M) (g : z.V 1 ⟶ₕ z.V z.ports)
    (eq : ∀ a : (z.V 1).El ⊤, m.paddle.act M (m.enter 1 a) = m.enter _ (g a))
    (cue : m.Cue U g) :
    m.paddle.Stores (m.spread U) M := by
  apply m.act_stable
  intro i _
  rw [Hom.image_le_iff]
  intro a ha
  have good := cue.play (Hom.mem_image_of_mem g ha)
  rw [mem_reach] at good
  rw [Hom.comp_apply,bar,move,Hom.comp_apply, ← Hom.comp_apply, ← wheel_comm,
    Hom.comp_apply,eq]
  exact m.move_stable U i (Hom.mem_image_of_mem _ good)

lemma ad_stable (i) (cue : m.Cue U (m.ad i)) :
    m.paddle.Stores (m.spread U) (z.paddle i) :=
  m.echo U _ _ (fun a => by rw [← El.raw_inj,raw_act,raw_enter,raw_enter,ad,El.raw_hom]) cue

lemma notch_stable (j)
    (cue : m.Cue U (z.vx 1 z.ports (z.natMat (z.tinyNotch j)))) :
    (m.paddle.wheel.act (Turnstile.tower j)).image (m.spread U) ≤ m.spread U := by
  obtain ⟨a,e⟩ := z.notch_decomp j
  rw [wheel_nat,e,wheel_mul,Hom.image_comp]

  refine ((m.move a).image_mono ?_).trans (m.move_stable U a)
  exact m.echo U _ _ (fun _ =>
    (m.enter_nat (z.notch_pass m.stage (by trop [z.toParams.ports_bounds]) j) _).symm) cue

/-- Numeric conditions for dial guards. -/
structure Dial (k : ℕˢ) : Prop where
  span : logUnit z.n * m.W ≤ 2 ^ k
  test : Polar.Ready z.G k
  grid : Runner.Ready z.G z.depth

/-- Notches + paddles suffice for stability under the entire grid! -/
lemma full {k} (d : m.Dial k)
    (tinyNotch : ∀ i : HFin k, m.Cue U (z.vx 1 z.ports (z.natMat (z.tinyNotch (hval i)))))
    (ad : ∀ i, m.Cue U (m.ad i)) :
    m.Full U := by
  refine Paddle.Loaded.store_all (p:=m.paddle)
    ⟨fun i => m.ad_stable U i (ad i),?_⟩ d.grid
  refine m.paddle.wheel.stable d.test _ ?_ (N := base z.n ^ m.W)
    (by standardize; positivity) ?_ (by rw [wheel_nat]; exact m.killed)
  · intro j hj
    obtain ⟨i,rfl⟩ : ∃ i : HFin k, hval i = j := by
      standardize with hj; exact ⟨⟨j,hj⟩,rfl⟩
    exact m.notch_stable U _ (tinyNotch i)
  · have h := d.span
    standardize with h
    push_cast at *
    rw [← pow_mul]; gcongr

end Marquee
end OAI.NumberTheory.RankCircuits.Square
