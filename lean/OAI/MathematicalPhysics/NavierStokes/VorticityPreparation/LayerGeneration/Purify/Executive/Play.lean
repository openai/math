module

public import OAI.Analysis.VectorCalculus.Pullback
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Executive.Port

/-!
# Through a stage of operations

## Air at communication time

To pass from cell fields to a Raw LP record on the talk tapes,
we have to know the physical structure of the observed velocity.
This file verifies the div-curl data. The truncation of Biot–Savart
at the period scale is harmless: physical observations include a
nearly vorticity-free collar there, so we get accurate curl recovery.

Divergence here is for the self-induced velocity part.

-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Executive

open Set Metric Filter LocalizedVorticity Lens
open scoped Topology ContDiff FastVector

variable {p : TierBudgets}

section

/-- Talk dynamics on a parametrix tape. -/
abbrev TalkReady (s : Setting p) (A : Set R3) (d : Tape) (c : ℝ) (F : Motion) : Prop :=
  Amp.Channel s A d.a c d.b d.Z d.u F

namespace Run

variable (r : Run p) (F : Motion) (t : ℝ)

lemma place_smooth : ContDiff ℝ ∞ (r.C.place F t) :=
  (F.smooth_at t).comp (contDiff_id.const_smul _)

lemma curl_Y {u : R3 → R3} (hu : ContDiff ℝ 1 u) {X} (hx : X ∈ r.C.dom) :
    curl (fun x => transp (r.C.Y p F t x).inverse ((p.V / r.s.N0) • u (r.C.place F t x))) X =
      p.a⁻¹ • (r.C.D F t X).inverse (curl u (r.C.place F t X)) := by
  have he : (fun x => transp (r.C.Y p F t x).inverse ((p.V / r.s.N0) • u (r.C.place F t x))) =
      ((p.V / r.s.N0) * p.V) • pullOne (r.C.place F t) u := by
    funext x
    have hd : (jacobian (r.C.place F t) x).IsInvertible := by
      rw [jacobian_eq_fderiv, mat_isInvertible]
      exact (Screen.regular_cart_aux r.pos isOpen_univ).det_ne F t (mem_univ x)
    rw [map_smul, Screen.Y, mat_inverse_smul, Screen.D, ← jacobian_eq_fderiv,
      hd.inverse_inverse, inv_inv, transp_smul, smul_apply, smul_smul, Pi.smul_apply,
      pullOne, ofRealMat_real]
  rw [he, curl_op.const_smul_pi, Pi.smul_apply,
    curl_pullOne ((r.place_smooth F t).of_le (by decide)).contDiffAt
      (hu.differentiable one_ne_zero _),
    r.regular.pullTwo_eq F t _ hx, smul_smul]
  have hi : (p.V / r.s.N0 * p.V) * r.d.h ^ 3 = p.a⁻¹ := by
    have hp : 0 < p.V := by payfund []
    have ha : 0 < p.a := by payfund []
    have hh := r.pos
    rw [show r.s.N0 = p.a * p.V ^ 2 * r.d.h ^ 3 from rfl]
    field_simp
  rw [hi]

lemma place_cost {c : Card} (h : c.Valid r.s r.C r.b r.G) (ho : c.o = .talk)
    {X} (hx : X ∈ r.C.dom) : ‖r.C.place c.F t X‖ ≤ r.b.L / 10 := by
  have hc : c.o.seat p = p.tierBudget 45000 := by rw [ho]; rfl
  have hb := h.screen.size hx
  have hb' : ‖r.C.label X‖ < r.b.L / 2 := by
    payfund [r.ap.length, r.ap.support, hc, hb]
  have hm : r.C.label X ∈ perBox r.b.L := ball_subset_perBox _ (mem_ball_zero_iff.mpr hb')
  apply (h.radial hm t).trans
  payfund [r.ap.length, r.ap.support, r.ap.radial, hc, hb]

lemma inverse_cost {c : Card} (h : c.Valid r.s r.C r.b r.G) (ht : t ∈ c.I)
    {X} (hx : X ∈ r.C.dom) : ‖(r.C.D c.F t X).inverse‖ ≤ p.V ^ 2 := by
  obtain ⟨q, v, a⟩ := h.view ht
  have hb := a.bleach_le
  rw [bleach] at hb
  apply (v.norm_inv_D r.pos hx).trans
  payfund [hb, v.ordered.pos]

variable [KernelTheory]

lemma air {c : Card} {m : ℝ → R3 → R3}
    (h : c.Valid r.s r.C r.b r.G) (ho : c.o = .talk)
    (obs : Observation (c.rig r.C r.b.L m) r.s .talk false)
    {A} (ha : A ⊆ r.C.dom) :
    TalkReady r.s A ((c.rig r.C r.b.L m).tape r.s) ((c.a + c.z) / 2) c.F := by
  let q := c.rig r.C r.b.L m
  have pose := h.pose
  rw [ho] at pose
  obtain ⟨_, rep⟩ := r.pm r.legal obs.valid
  refine ⟨?_, ha, fun | false => pose.1 | true => pose.2, ?_⟩
  · have hz : c.a ≤ c.z := rep.order
    change c.a ≤ _ ∧ _ ≤ c.z
    constructor <;> linear_combination hz / 2
  intro t ht d hv
  have hm : ContDiff ℝ 2 (m t) := (obs.valid.reg.contDiff ht).of_le (by decide)
  have hc : ContDiff ℝ 1 (curl (m t)) := contDiff_curl hm (by decide)
  have hu : ContDiff ℝ 1 (q.vel t) :=
    contDiff_biotSavart (k := 1) hc (.inl r.length_pos)
  let w := q.vel t ∘ r.C.place c.F t
  have hw : ContDiff ℝ 1 w := hu.comp ((r.place_smooth c.F t).of_le (by decide))
  have hd : coordDivergence (q.vel t) = 0 := coordDivergence_biotSavart hc (.inl r.length_pos)
  have no : Op.talk ≠ .finish := by decide
  refine ⟨(p.V / r.s.N0) • w, rep.global_u no ht,
    (rep.global no ht true).of_le (by decide), hw.const_smul (p.V / r.s.N0), ?_,
    (fun _ hx => (r.regular.divg_pull c.F t (ha hx)
      (hu.differentiable one_ne_zero _)).trans (congrFun hd _)), ?_, ?_, ?_⟩
  · intro X hx
    have hb : ‖w X‖ + ‖fderiv ℝ w X‖ ≤ _ := obs.watts rfl ht hv (ha hx)
    rw [Pi.smul_apply,
      ((hw.differentiable one_ne_zero X).hasFDerivAt.const_smul _).fderiv]
    unfold bleach at *
    payfund [hb, hv.ordered.pos]
  · intro X hx
    apply (rep.bound ht true (ha hx)).trans
    show p.D ^ (-0.08 : ℝ) ≤ _
    payfund []
  · intro X _
    change (r.C.D c.F t X).inverse (w X) =
      r.s.N0 • r.C.Y p c.F t X ((p.V / r.s.N0) • w X)
    have hn : 0 < r.s.N0 := by payfund []
    have hp : 0 < p.V := by payfund []
    rw [map_smul, Screen.Y, smul_apply, smul_smul, smul_smul,
      show r.s.N0 * (p.V / r.s.N0) * p.V⁻¹ = 1 by field_simp, one_smul]
  · intro X hx
    change ‖curl (fun y => transp (r.C.Y p c.F t y).inverse
        ((p.V / r.s.N0) • q.vel t (r.C.place c.F t y))) X -
      p.a⁻¹ • (r.C.D c.F t X).inverse (curl (m t) (r.C.place c.F t X))‖ ≤ _
    have he : curl (q.vel t) = curl (m t) - newtonErrorOp r.b.L (curl (m t)) :=
      curl_biotSavart_pos hc (funext fun _ => coordDivergence_curl hm.contDiffAt) r.length_pos
    rw [r.curl_Y c.F t hu (ha hx), he, Pi.sub_apply, ← smul_sub, ← map_sub, sub_sub_cancel_left,
      map_neg, smul_neg, norm_neg]
    have hb := collar_error hc.continuous r.length_pos (by payfund [])
      (fun y => obs.collar rfl ht (x := y)) (r.place_cost t h ho (ha hx))
    payfund [hb, r.inverse_cost t h ht (ha hx), r.paid, newtonC_pos]

end Run
end

/-!
## Continuing through operations

PM provides ample control of the pair through each stage. Here
we play one loop or shear and advance a simple price.
Replaying many stages depends also on gauges and tracking, later.

Recall always working simultaneously on the whole party.

-/

variable {g : Stage} {k : ℕ} {v t : Phase} {n : ℕ}

lemma PairBound.mono {A B : Set R3} {M N} {z : Pair} (h : PairBound z A M)
    (ha : B ⊆ A) (hm : M ≤ N) : PairBound z B N :=
  fun j x hx => (h j x (ha hx)).trans hm

/-- At stage boundaries. -/
abbrev soft (p : TierBudgets) := p.D ^ (-0.05 : ℝ)
/-- Sharper bound for m. -/
abbrev softM (p : TierBudgets) := p.D ^ (-0.01 : ℝ)

/-- Price for op boundaries. -/
def price (p : TierBudgets) (g : Stage) (k : ℕ) :=
  (if g = .finish then soft p else softM p) * p.tierBudget 211000 ^ k

lemma price_succ (p : TierBudgets) (g k) :
    price p g (k + 1) = price p g k * p.tierBudget 211000 := by
  rw [price, price, pow_succ, mul_assoc]

lemma price_one (p : TierBudgets) (g k) : 1 ≤ price p g k := by
  rw [price]
  apply one_le_mul_of_one_le_of_one_le
  · split <;> payfund []
  exact one_le_pow₀ (by payfund [])

attribute [scoped trop_rule] warmup.eq_1

lemma price_bounds (p : TierBudgets) (hk : k ≤ g.ops.length) :
    price p g k ≤ warmup p ∧ (g ≠ .finish → price p g k ≤ soft p) := by
  have hc : p.tierBudget 211000 ^ k ≤ p.tierBudget 211000 ^ 6 :=
    pow_le_pow_right₀ (by payfund []) (hk.trans g.length_le)
  have hp : 1 ≤ p.tierBudget 211000 ^ k := one_le_pow₀ (by payfund [])
  rw [price]
  constructor
  · split <;> payfund [hc, hp]
  intro hg
  rw [ite_eq_right hg]
  payfund [hc, hp]

lemma Scheduled.restart {o} (h : Scheduled p g k o) (he : g ≠ .finish)
    (hz : k = 0) : o = .scrub := by
  subst k
  refine Option.some.inj (h.op.symm.trans ?_)
  cases g <;> first | rfl | exact (he rfl).elim

namespace Run
variable (r : Run p)

/-- Paid with home placement and current edge bound. -/
def Home (n : ℕ) (a : ℝ) (v : Phase) : Prop :=
  r.P.Paid n a (r.sites v n) r.C.label ∧
  ∀ i, PairBound (r.home a i) (r.C.dom \ r.sites v n) (cold p)

/-- At the end of stage `n-1`. -/
structure End (n : ℕ) (v : Phase) : Prop where
  home : r.Home (20 * n) (tick p n) v
  size (i) : PairBound (r.home (tick p n) i) r.C.dom (soft p)

/-- When entering a stage (sort, amp or exit). -/
structure Start (n : ℕ) (v : Phase) : Prop extends r.End n v where
  m (i) (x) (hx : x ∈ r.C.dom) : ‖(r.home (tick p n) i).m x‖ ≤ softM p

abbrev atOp (g : Stage) (k : ℕ) := r.home (g.time p k)

/-- Between operations.

Absolute cutoff for playing, plus the bill for the current stage.
Outside the exit stage we can begin billing from just m, because
first operation a scrub. -/
structure InStep (g : Stage) (k : ℕ) (v : Phase) : Prop where
  valid : g.Valid p
  home : r.Home (spent p g k) (g.time p k) v
  warm (i) : PairBound (r.atOp g k i) r.C.dom (warmup p)
  bill (j : Bool) (hj : g ≠ .finish → k = 0 → j = false) (i) (x) (hx : x ∈ r.C.dom) :
    ‖(r.atOp g k i).get j x‖ ≤ price p g k

variable {r}

lemma Start.first (h : r.Start (g.index p) v) (hg : g.Valid p) :
    r.InStep g 0 v where
  valid := hg
  home := by
    rw [spent_zero, Stage.time_zero]; exact h.home
  warm i := by
    rw [atOp, Stage.time_zero]; exact (h.size i).mono .rfl (by payfund [])
  bill j hj i x hx := by
    rw [atOp, Stage.time_zero, price, pow_zero, mul_one]
    split
    · exact h.size i j x hx
    · rename_i he
      rw [hj he rfl]
      exact h.m i x hx

lemma InStep.last (h : r.InStep g g.ops.length v) (he : g ≠ .finish) :
    r.End (g.index p + 1) v where
  home := by
    have := h.home
    rw [spent_end, Stage.time_end] at this
    exact this
  size i j x hx := by
    have hb := h.bill j (fun _ hz => (g.length_pos.ne' hz).elim) i x hx
    rw [atOp, Stage.time_end] at hb
    exact hb.trans ((price_bounds p le_rfl).2 he)

/-! ## Cartesian cards -/

variable (r)
abbrev zed (F : Motion) (a : ℝ) (i) := r.C.pair r.s F (r.P.body i) a

lemma zed_rest {F : Motion} {a : ℝ} (ha : F a = id) (i) :
    r.zed F a i = r.home a i :=
  pair_rest ha _ _ _

lemma begin {c : Card} (h : c.Valid r.s r.C r.b r.G)
    (hz : c.z ≤ split p) (ho : c.o ≠ .finish) (ha : c.F c.a = id)
    (hp : r.P.Paid c.i c.a (r.sites v c.i) r.C.label)
    (hw : c.loading = false → ∀ i, PairBound (r.home c.a i) r.C.dom (warmup p)) :
    r.P.Reply r.s r.b c (r.sites v c.j) := by
  have hd := r.site_dom (v := v) (h.lt.le.trans h.limit)
  apply r.ready.cartesian h hz ho (r.warm v h.lt h.limit) hp
  · change Handoff _ _ _ (r.C.place _ _) _
    rw [place_rest ha]
    intro x hx
    have hm : (fderiv ℝ r.C.label x).det ≠ 0 :=
      (r.regular.det (hd hx)).trans_ne (pow_ne_zero _ r.pos.ne')
    refine ⟨x, hx, rfl, ?_, ?_⟩ <;> rw [mat_inverse_mul hm, norm_one] <;> payfund []
  · intro he i
    rw [pair_rest ha]
    exact (hw he i).mono hd le_rfl

variable {r} {a z : ℝ} {m n : ℕ} {o : Op} {F : Motion} {l : Bool}

lemma close (h : r.P.Reply r.s r.b ⟨a, z, F, o, l, m, n⟩ (r.sites v n))
    (hz : F z = id) :
    r.Home n z v := by
  constructor
  · rw [← place_rest hz]
    exact h.paid
  · intro i
    rw [← r.zed_rest hz i]
    exact h.edge i

lemma reported {S : Set R3} (h : r.P.Reply r.s r.b ⟨a, z, F, o, false, m, n⟩ S)
    (i) : Tape.Good p (Projector.tape ⟨r.C, F, r.b.L, a, z, r.P.body i⟩ r.s) o false :=
  r.pm r.legal (h.sees i).valid

/-- Allow one loss (either one card or one handoff). -/
def up (p : TierBudgets) (M : ℝ) := p.tierBudget 210001 * M

attribute [scoped trop_rule] up.eq_1

lemma step (h : r.P.Reply r.s r.b ⟨a, z, F, o, false, m, n⟩ (r.sites v n))
    (hn : n ≤ points p) {M} (hp : 1 ≤ M)
    (hb : ∀ i j, (o = .scrub → j = false) →
      ∀ x ∈ r.hallSet, ‖(r.zed F a i).get j x‖ ≤ M)
    (i) : PairBound (r.zed F z i) r.C.dom (up p M) := by
  intro j x hx
  by_cases hw : x ∈ r.sites v n
  · obtain ⟨_, hr⟩ := reported h i
    have hball := r.ball_site hn hw
    have room := hball.trans r.hall_dom
    have h1 : ball x 1 ⊆ r.hallSet := (ball_subset_ball (by norm_num)).trans hball
    by_cases hs : o = .scrub
    · apply (hr.bound_scrub hs room (fun y hy => hb i false (fun _ => rfl) y (h1 hy)) j).trans
      payfund [hp]
    · apply (hr.bound_step room j (fun y hy => hb i j (fun e => (hs e).elim) y (h1 hy))).trans
      payfund [hp]
  payfund [h.edge i j x ⟨hx, hw⟩, hp]

lemma InStep.out (s : r.InStep g k v) (sched : Scheduled p g k o)
    (h : Card.Valid ⟨g.time p k, z, F, o, false, spent p g k, n⟩ r.s r.C r.b r.G)
    (hz : z ≤ g.time p (k + 1)) (ho : o ≠ .finish) (ha : F (g.time p k) = id) :
    r.P.Reply r.s r.b ⟨g.time p k, z, F, o, false, spent p g k, n⟩ (r.sites v n) ∧
    ∀ i, PairBound (r.zed F z i) r.C.dom (up p (price p g k)) := by
  have hr := r.begin h (hz.trans (sched.split_le ho)) ho ha s.home.1 (fun _ => s.warm)
  refine ⟨hr, step hr h.limit (price_one ..) ?_⟩
  intro i j hj x hx
  rw [r.zed_rest ha]
  exact s.bill j (fun he he' => hj (sched.restart he he')) i x (r.hall_dom hx)

lemma InStep.collect (s : r.InStep g k v) (hk : k < g.ops.length)
    (h : r.P.Reply r.s r.b ⟨a, g.time p (k + 1), F, o, false, m, spent p g (k + 1)⟩
      (r.sites t (spent p g (k + 1))))
    (hz : F (g.time p (k + 1)) = id) {M}
    (hb : ∀ i, PairBound (r.zed F (g.time p (k + 1)) i) r.C.dom M)
    (hm : M ≤ price p g (k + 1)) :
    r.InStep g (k + 1) t where
  valid := s.valid
  home := close h hz
  warm i := by
    rw [atOp, ← r.zed_rest hz]
    exact (hb i).mono .rfl (hm.trans ((price_bounds p hk).1))
  bill j _ i x hx := by
    rw [atOp, ← r.zed_rest hz]
    exact (hb i j x hx).trans hm

variable {G : Motion} {w : Shear}

/-- Step through the second half of a shear, given we played through
the first half. Two losses: handoff, then return card.

At cut in the new frame, we need size for playing the card (on the
new sites) *and* to exploit the resulting parametrix estimate (near
the outgoing sites). Thus transfer even off sites, using edge, to
get size on a large domain including hall. -/
lemma Elbow.next (e : r.Elbow w m n a z F G) (hw : Switch w v t) (hz : z ≤ split p)
    (h : r.P.Reply r.s r.b ⟨a, cut a z, F, .shear w, false, m, m + 1⟩ (r.sites v (m + 1)))
    {M} (hb : ∀ i, PairBound (r.zed F (cut a z) i) r.C.dom M)
    (hp : 1 ≤ M) (hm : up p M ≤ warmup p) :
    r.P.Reply r.s r.b ⟨cut a z, z, G, .shear w, false, m + 1, n⟩ (r.sites t n) ∧
    ∀ i, PairBound (r.zed G z i) r.C.dom (up p (up p M)) := by
  have hd := r.site_dom (v := v) e.out.limit
  have hi (i) :
      PairBound (r.zed G (cut a z) i) (w.back r.s ⁻¹' r.C.dom) (up p M) := by
    intro j x hx
    rw [zed, e.swap hx]
    by_cases hs : w.back r.s x ∈ r.sites v (m + 1)
    · payfund [r.norm_mat_site e.out.limit hs j, hb i j _ hx, hp]
    · payfund [r.norm_mat w x j, h.edge i j _ ⟨hx, hs⟩, hp]
  have hr := r.ready.cartesian e.back hz (by simp)
    (r.warm_switch hw e.back.lt e.back.limit) h.paid
    (e.handoff hd (fun _ hs => r.norm_mat_site e.out.limit hs))
    (fun _ i => (hi i).mono (preimage_mono hd) hm)
  exact ⟨hr, step hr e.back.limit (by payfund [hp])
    (fun i j _ x hx => hi i j x (r.hall_back w hx))⟩

/-! ## Play an op and get its log(s) -/

variable (r)

structure Wind (g : Stage) (k : ℕ) (o : Op) (i : r.ι) (l : Log) : Prop where
  good : l.Good p o r.hallSet
  start : l.start = r.atOp g k i
  stop : l.stop = r.atOp g (k + 1) i
  talk : o = .talk → ∀ {A}, A ⊆ r.C.dom → ∃ c F, TalkReady r.s A l.tape c F

structure Reel (g : Stage) (k : ℕ) (v : Phase) (w : Shear) (i : r.ι) (l l' : Log) : Prop where
  out : l.Good p (.shear w) r.hallSet
  back : l'.Good p (.shear w) r.hallSet
  start : l.start = r.atOp g k i
  stop : l'.stop = r.atOp g (k + 1) i
  swap : l.Swap l' r.s w r.hallSet
  edge : ∃ n ≤ points p, PairBound l.stop (r.C.dom \ r.sites v n) (cold p)

variable {r}

lemma InStep.loop [KernelTheory] (s : r.InStep g k v) (o : Op)
    (hs : g.ops[k]? = some o) (ho : o ≠ .finish) (hl : ∀ w, o ≠ .shear w) :
    r.InStep g (k + 1) v ∧ ∀ i, ∃ l, r.Wind g k o i l := by
  have sched : Scheduled p g k o := ⟨s.valid, hs⟩
  obtain ⟨F, h, ha, hz⟩ := r.loop_card sched hl
    (show r.C = _ by rw [Op.screen, ite_eq_right ho])
    (load := false) (by simp)
  obtain ⟨hr, hb⟩ := s.out sched h le_rfl ho ha
  refine ⟨s.collect sched.index hr hz hb ?_, fun i => ?_⟩
  · rw [price_succ]
    payfund [price_one p g k]
  obtain ⟨fog, hf⟩ := reported hr i
  refine ⟨⟨_, fog⟩, ⟨hf, r.hall_dom⟩, r.zed_rest ha i, r.zed_rest hz i, ?_⟩
  rintro rfl A ha
  exact ⟨_, _, r.air h rfl (hr.sees i) ha⟩

lemma InStep.shear (s : r.InStep g k v) (hw : Switch w v t)
    (hs : g.ops[k]? = some (.shear w)) :
    r.InStep g (k + 1) t ∧ ∀ i, ∃ l l', r.Reel g k v w i l l' := by
  have sched : Scheduled p g k (.shear w) := ⟨s.valid, hs⟩
  obtain ⟨F, G, e⟩ := r.shear_cards sched
  obtain ⟨ho, hb⟩ := s.out sched e.out
    (sub_nonneg.mp ((show 0 ≤ (p.tierBudget 97000)⁻¹ by payfund []).trans e.back.time.1))
    (by simp) e.start
  have hp := price_one p g k
  have warm := (price_bounds p sched.index).1
  rw [price_succ] at warm
  obtain ⟨hr, hc⟩ := e.next hw (sched.split_le (by simp)) ho hb
    (by payfund [hp]) (by payfund [hp, warm])
  refine ⟨s.collect sched.index hr e.stop hc ?_, fun i => ?_⟩
  · rw [price_succ]
    payfund [hp]
  obtain ⟨fg, hf⟩ := reported ho i
  obtain ⟨fg', hf'⟩ := reported hr i
  exact ⟨⟨_, fg⟩, ⟨_, fg'⟩, ⟨hf, r.hall_dom⟩, ⟨hf', r.hall_dom⟩,
    r.zed_rest e.start i, r.zed_rest e.stop i,
    fun _ hx b => e.swap (r.hall_back w hx) _ b, _, e.out.limit, ho.edge i⟩

lemma continuous_stop {l : Log} {o : Op} {b : Bool}
    (h : l.tape.Report p o b l.fog) (ho : o ≠ .finish) : Continuous l.stop.m :=
  (h.global ho h.right false).continuous

lemma load_card (r : Run p) :
    r.Home (20 * 1) (tick p 1) .flat ∧
    ∀ i, Continuous (r.home (tick p 1) i).m ∧
      Lit r.d r.Λ (r.M i 0 p.modules) r.main r.quiet (r.home (tick p 1) i) := by
  have sched : Scheduled p .load 0 .scrub := ⟨trivial, rfl⟩
  have ht : Stage.load.time p 0 = start := by rw [Stage.time_zero]; exact tick_zero p
  have ht' : Stage.load.time p 1 = tick p 1 := Stage.load.time_end p
  obtain ⟨F, h, ha, hz⟩ := r.loop_card sched (by simp) (S := r.C) rfl
    (load := true) (fun _ => ⟨ht, rfl⟩)
  have hp : r.P.Paid (spent p .load 0) (Stage.load.time p 0) (r.sites .flat (spent p .load 0))
      r.C.label := by
    rw [ht, show spent p .load 0 = 0 from spent_zero p .load, r.sites_zero]
    exact r.ready.start_paid
  have hr := r.begin h (sched.split_le (by simp)) (by simp) ha hp (by simp)
  rw [← ht']
  refine ⟨close hr hz, fun i => ?_⟩
  obtain ⟨fog, rep⟩ := r.pm r.legal (hr.sees i).valid
  rw [← r.zed_rest hz]
  refine ⟨continuous_stop (l := ⟨_, fog⟩) rep (by simp), ?_⟩
  apply r.load i ⟨_, fog⟩ r.hall_dom rep
  rw [← ht]
  exact r.zed_rest ha i

lemma InStep.launch (s : r.InStep .finish 2 .parking) :
    r.P.Released ∧ ∀ i, ∃ l : Log,
      (∀ X ∈ r.d.inside, l.Good p .finish (closedBall X (p.V ^ (0.66 : ℝ)))) ∧
      r.Link l.start (r.atOp .finish 2 i) ∧ l.stop = r.P.out r.s r.d i := by
  have sched : Scheduled p .finish 2 .finish := ⟨trivial, rfl⟩
  have ht : Stage.finish.time p (2 + 1) = release :=
    (Stage.finish.time_end p).trans (tick_count p)
  obtain ⟨F, h, ha, hz⟩ := r.loop_card sched (by simp) (S := r.H) rfl (load := false) (by simp)
  obtain ⟨_, _, seat⟩ := r.seat (h.lt.le.trans h.limit)
  have hr := r.ready.launch h rfl ht rfl ha hz seat s.home.1 s.warm
  refine ⟨hr.released, fun i => ?_⟩
  obtain ⟨fog, rep⟩ := r.pm r.legal (hr.sees i).valid
  refine ⟨⟨_, fog⟩, fun _ hx => ⟨rep, r.inside_room hx⟩, ?_, ?_⟩
  · change r.Link (r.H.pair r.s F (r.P.post i) (Stage.finish.time p 2)) _
    rw [pair_rest ha]
    exact r.link (hr.join i)
  · change r.H.pair r.s F (r.P.post i) (Stage.finish.time p _) = _
    rw [pair_rest hz, ht]
    rfl

end Run

/-! ## Play whole stages -/

namespace Run

def phase (j : ℕ) : Phase := if oddFlag j then .tilt else .flat

lemma switch (j) : Switch (.tilt (oddFlag j)) (phase j) (phase (j + 1)) := by
  rw [phase, phase, odd_step]
  cases oddFlag j
  · exact .tilt
  · exact .untilt

abbrev state (r : Run p) (n : ℕ) := r.home (tick p n)

lemma then_eq {l l' : Log} {z : Pair} {S : Set R3}
    (ha : l.stop = z) (hb : l'.start = z) : l.Then l' S :=
  fun _ _ _ => by rw [ha, hb]

variable {r : Run p} {i : r.ι}

lemma initial {l : Pair} (h : l = r.atOp g 0 i) : l = r.state (g.index p) i := by
  rw [h, atOp, Stage.time_zero]; rfl

lemma final {l : Pair} (h : l = r.atOp g g.ops.length i) : l = r.state (g.index p + 1) i := by
  rw [h, atOp, Stage.time_end]; rfl

variable [KernelTheory]

lemma Start.sort {j} (hj : j < p.rounds)
    (h : r.Start ((Stage.sort j).index p) (phase j)) :
    let n := (Stage.sort j).index p
    r.End (n + 1) (phase (j + 1)) ∧ ∀ i, ∃ d : SortLog,
      d.Good r.s j r.hallSet ∧ d.start = r.state n i ∧ d.stop = r.state (n + 1) i ∧
      ∀ {A}, A ⊆ r.C.dom → ∃ c F, TalkReady r.s A d.talk.tape c F := by
  obtain ⟨s₁, h₁⟩ := (h.first hj).loop .scrub rfl (by simp) (by simp)
  obtain ⟨s₂, h₂⟩ := s₁.shear .mask rfl
  obtain ⟨s₃, h₃⟩ := s₂.loop .heat rfl (by simp) (by simp)
  obtain ⟨s₄, h₄⟩ := s₃.shear (switch j) rfl
  obtain ⟨s₅, h₅⟩ := s₄.loop .talk rfl (by simp) (by simp)
  obtain ⟨s₆, h₆⟩ := s₅.loop .heat rfl (by simp) (by simp)
  refine ⟨s₆.last (by simp), fun i => ?_⟩
  obtain ⟨l₁, h₁⟩ := h₁ i
  obtain ⟨l₂, l₂', h₂⟩ := h₂ i
  obtain ⟨l₃, h₃⟩ := h₃ i
  obtain ⟨l₄, l₄', h₄⟩ := h₄ i
  obtain ⟨l₅, h₅⟩ := h₅ i
  obtain ⟨l₆, h₆⟩ := h₆ i
  exact ⟨⟨l₁, l₂, l₂', l₃, l₄, l₄', l₅, l₆⟩,
    ⟨h₁.good, h₂.out, h₂.back, h₃.good, h₄.out, h₄.back, h₅.good, h₆.good,
      then_eq h₁.stop h₂.start, h₂.swap, then_eq h₂.stop h₃.start,
      then_eq h₃.stop h₄.start, h₄.swap, then_eq h₄.stop h₅.start, then_eq h₅.stop h₆.start⟩,
    initial h₁.start, final h₆.stop, h₅.talk rfl⟩

lemma Start.amp {j k} (hj : j < p.rounds) (hk : k < p.modules)
    (h : r.Start ((Stage.amp j k).index p) v) :
    let n := (Stage.amp j k).index p
    r.End (n + 1) v ∧ ∀ i, ∃ d : AmpLog,
      d.Good r.s k r.hallSet ∧ d.start = r.state n i ∧ d.stop = r.state (n + 1) i := by
  obtain ⟨s₁, h₁⟩ := (h.first ⟨hj, hk⟩).loop .scrub rfl (by simp) (by simp)
  obtain ⟨s₂, h₂⟩ := s₁.shear (.amp (b := oddFlag k)) rfl
  obtain ⟨s₃, h₃⟩ := s₂.loop .scrub rfl (by simp) (by simp)
  refine ⟨s₃.last (by simp), fun i => ?_⟩
  obtain ⟨l₁, h₁⟩ := h₁ i
  obtain ⟨l₂, l₂', h₂⟩ := h₂ i
  obtain ⟨l₃, h₃⟩ := h₃ i
  exact ⟨⟨l₁, l₂, l₂', l₃⟩, ⟨h₁.good, h₂.out, h₂.back, h₃.good,
    then_eq h₁.stop h₂.start, h₂.swap, then_eq h₂.stop h₃.start⟩,
    initial h₁.start, final h₃.stop⟩

lemma Start.exit (h : r.Start (Stage.finish.index p) .flat)
    (hs : ∀ i x, r.d.h * ‖x‖ ≤ p.tierBudget 36000 →
      r.main.HeadAt p.rounds x (r.state (Stage.finish.index p) i) ∧
      (2.1 * r.d.e ≤ r.d.h * x 0 → r.quiet.HeadAt p.rounds x (r.state (Stage.finish.index p) i)))
    (hf : ∀ i x, r.d.h * ‖x‖ ≤ p.tierBudget 36000 → Off p x →
      ‖(r.state (Stage.finish.index p) i).m x - r.v i x‖ ≤ p.D ^ (1.87 : ℝ)) :
    r.P.Released ∧ ∀ i, RawPortrait p r.d r.Λ (r.f i) (r.P.out r.s r.d i) := by
  obtain ⟨s₁, h₁⟩ := (h.first trivial).shear .slide rfl
  obtain ⟨s₂, h₂⟩ := s₁.loop .scrub rfl (by simp) (by simp)
  obtain ⟨hr, h₃⟩ := s₂.launch
  refine ⟨hr, fun i => ?_⟩
  obtain ⟨l₁, l₁', h₁⟩ := h₁ i
  obtain ⟨l₂, h₂⟩ := h₂ i
  obtain ⟨l₃, h₃, link, ho⟩ := h₃ i
  rw [← h₂.stop] at link
  rw [← ho]
  refine r.exit i ⟨l₁, l₁', l₂, l₃⟩
    ⟨h₁.out, h₁.back, h₂.good, h₂.start.trans h₁.stop.symm, h₃,
      ?_, ?_, fun _ hx _ => link.slices hx, fun _ hx => ?_⟩
  · exact (initial h₁.start).symm ▸ hs i
  · obtain ⟨k, hk, he⟩ := h₁.edge
    exact fun _ hx => r.across hk h₁.swap he ((initial h₁.start).symm ▸ hf i) hx
  · have sched : Scheduled p .finish 1 .scrub := ⟨trivial, rfl⟩
    exact link.window sched.limit (h₂.stop.symm ▸ s₂.home.2 i) hx

end Run
end VorticityPreparation.LayerGeneration.Purify.Executive

end

end OAI.MathematicalPhysics.NavierStokes
