module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Prefix
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression.Spec
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.Three.Prediction
import OAI.MathematicalPhysics.NewtonianGravity.NC.Cheap
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Three.Split
import OAI.MathematicalPhysics.NewtonianGravity.Algebra

/-!
# Staging batch factors and prediction

## Assemble the batch of factors for one tick

Matching the interface of CF compression. Throughout, factors are ordered as
in the product, so *reversed* chronological order; index zero is the comparison
(midpoint) Hamiltonian.

We also treat support of that first Hamiltonian: midpoint drives by construction
let us vary the radix input. So we can interpolate segment erasures with
no protected segments at all. For the other drives, we interpolate
erasures via the key as explained below. This is the input for the
exact-locality step of compression.

For prediction we need joint access over the segment settings, machine
states and slot indices, at power precision and bit space roughly
a small multiple of the size parameter `n` (see the `NC` library on rate).
This is proved below using the late-parameter calculus. The key trick
is again useful: the actual slot drive has a formula directly in terms
of the reduced prefix readout, which we know how to predict from CE.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Stage

open Filter Asymptotics Topology
open CE Mask NC Cal Compression
open scoped FastCore

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}
variable {ι κ : Type} {l : Filter ι} {m : Filter κ}

variable (I : Rig E k)

/-- Deliverable: a batch for the product of the midpoint and slot flows. -/
@[expose] public def Stages : Prop :=
  ∀ (d : Drive D (Call D)), Mid.Good I d →
    ∃ b : Batch D (Tick.Row D), b.Good I.C I.code I.M ∧
      b.flow I.Mc = d.flow I.Mc * LMap.vprod I.len (I.slot.flow I.Ms)

abbrev slotCtx := I.ctx.widen (Fin ∘ I.len) (fun _ q => q.val)

/-- Prediction requirements for individual slots and the overall count. -/
structure Fast : Prop where
  len : Runs (.rate (k.lo 26800)) I.ctx I.len
  slot : GPred (slotCtx I) (k.lo 26800) (k.hi 26800) I.slot.germ

theorem aest_cases {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : ι → X} {w : ι → ℝ} {f g h : ι → X → Y}
    (hf : AEst l x 1 f w) (hg : AEst l x 1 g w)
    (eq : ∀ i, h i = f i ∨ h i = g i) :
    AEst l x 1 h w := by
  refine .ultra fun v hv => ?_
  rcases v.eventually_or.mp (.of_forall eq) with a | a
  · exact (hf.filter_mono hv).congr ((tendsto_fst_near.eventually a).mono fun _ e => congrFun e _)
  · exact (hg.filter_mono hv).congr ((tendsto_fst_near.eventually a).mono fun _ e => congrFun e _)

/-! ### Erasing at a state -/

/-- Interpolate values on all segment erasures avoiding `u`. -/
def Matches {k : Knobs} (l : Filter ι) (x : D.NB)
    (u : ι → Finset (CC.Seg k)) (δ W : ι → ℝ)
    (f : ι → Finset (CC.Seg k) → D.NB → ℝ) : Prop :=
  ∃ g : ι → (CC.Seg k → ℝ) × D.NB → ℝ,
    AEst l (fun _ => (0, x)) 1 g W ∧
    ∀ᶠ z in near l (fun _ => x) 1, ∀ s, Disjoint (u z.1) s →
      f z.1 s z.2 = g z.1 (Mask.mute (δ z.1) s, z.2)

section

variable {x : D.NB} {u : ι → Finset (CC.Seg k)} {δ W : ι → ℝ}
  {f g : ι → Finset (CC.Seg k) → D.NB → ℝ}

theorem Matches.reindex (h : Matches l x u δ W f) {p : κ → ι} (hp : Tendsto p m l) :
    Matches m x (u ∘ p) (δ ∘ p) (W ∘ p) (f ∘ p) := by
  obtain ⟨g, he, hm⟩ := h
  have ht := tendsto_reindex_near (x := fun _ => x) (r := 1) hp
  have h := ht.eventually hm
  exact ⟨_, he.reindex hp, h⟩

theorem Matches.cases {f' : ι → Finset (CC.Seg k) → D.NB → ℝ}
    (h : Matches l x u δ W f) (h' : Matches l x u δ W g)
    (eqn : ∀ i, f' i = f i ∨ f' i = g i) :
    Matches l x u δ W f' := by
  classical
  obtain ⟨F, e, a⟩ := h
  obtain ⟨G, e', a'⟩ := h'
  refine ⟨fun i => if f' i = f i then F i else G i,
    aest_cases e e' (fun i => by split <;> simp), (a.and a').mono ?_⟩
  intro z h s hs
  dsimp only
  split
  · next e => rw [e]; exact h.1 _ hs
  · next e => rw [(eqn z.1).resolve_left e]; exact h.2 _ hs

theorem Matches.mono (h : Matches l x (fun _ => ∅) δ W f) :
    Matches l x u δ W f := by
  obtain ⟨g, e, a⟩ := h
  exact ⟨g, e, a.mono fun _ h s _ => h _ (Finset.disjoint_empty_left _)⟩

end

def deleteCall (k : Knobs) (c : Call D) (s : Finset (CC.Seg k)) : Call D :=
  (c.1, CC.deletion k c.1.1 s c.2)

def delete {n : Tick.Row D → ℕ} (k : Knobs)
    (w : Factors n) (s : Finset (CC.Seg k)) : Factors n :=
  ⟨deleteCall k w.1 s, w.2⟩

theorem deletion_empty {c : Call D} (hv : (I.code c.1).Valid c.2) :
    CC.deletion k c.1.1 ∅ c.2 = c.2 := by
  rw [CC.deletion, Finset.compl_empty]
  exact Prod.ext rfl (retain_univ hv.2)

/-! ### Erasures for the midpoint drive -/

theorem value_extension :
    ∃ G : Call D → (CC.Seg k → ℝ) → ℝ,
      AEst I.calls (fun _ => 0) 1 G 1 ∧ (∀ c, G c 0 = 0) ∧
      ∀ᶠ c in I.calls, ∀ s,
        (I.ticks c.1).value (deleteCall k c s).2 =
          (I.ticks c.1).value c.2 + G c (Mask.mute (CC.δ k c.1.1) s) := by
  obtain ⟨g, hg⟩ := Filter.skolem.mp
    ((I.calls_row.eventually I.sound).mono (fun c hc => hc.erasable c.2))
  have pos : ∀ᶠ _ in I.calls, (0 : ℝ) < 1 := .of_forall fun _ => one_pos
  have he : AEst I.calls (fun _ => 0) 1 g 1 := by
    refine .of_bound pos zero_lt_one (isBigO_refl ..) ?_
    exact hg.mono fun _ h => by rw [one_mul]; exact h.1

  have δ : (fun c => CC.δ k c.1.1) =O[I.calls] (fun _ => (1 : ℝ)) := by
    have := I.strong
    rates (I.large.comp I.calls_row)
  have sc : AEst I.calls (fun _ => 0) 1 (fun c (x : CC.Seg k → ℝ) => CC.δ k c.1.1 • x) 1 := by
    simpa only [one_mul] using! (AEst.const pos δ).smul (est_id (0 : CC.Seg k → ℝ))
  refine ⟨fun c x => g c (CC.δ k c.1.1 • x) - g c 0,
    sc.post (g := fun i y => g i y - g i 0) ?_,
    fun _ => by simp, ?_⟩
  · simp only [smul_zero]
    exact he.mov.est
  filter_upwards [hg, calls_valid] with c h hv s
  have e := h.2 ∅
  rw [deletion_empty I hv, Mask.mute_empty] at e
  rw [e, add_sub_cancel]
  simpa only [Mask.mute_square] using! h.2 s

theorem mid_matches {d : Drive D (Call D)}
    (h : Mid.Good I d) (a : ℚ) (z : D.Z) (x : D.NB) (hx : x ∈ D.nbDom) :
    Matches I.calls x (fun _ => ∅) (fun c => CC.δ k c.1.1) (I.Mc.w 1)
      (fun c s => d.freeze I.Mc a z (deleteCall k c s)) := by
  obtain ⟨G, hG, h0, he⟩ := value_extension I
  obtain ⟨f, hf, hf'⟩ := h.extension
  let X : (CC.Seg k → ℝ) × D.NB := (0, x)
  let T (c : Call D) := (a : ℝ) * τ I.Mc c
  let p (c) (v : (CC.Seg k → ℝ) × D.NB) := (G c v.1, T c, v.2, z)
  have ht : Tendsto T I.calls (𝓝 0) := by
    simpa only [mul_zero] using! (tendsto_τ I.Mc).const_mul (a : ℝ)
  have hp : AEst I.calls (fun _ => X) 1 p 1 := by
    have hx := est_id (l := I.calls) X
    have pos : ∀ᶠ _ in I.calls, (0 : ℝ) < 1 := .of_forall fun _ => one_pos
    exact (hx.fst.post hG).prodMk ((AEst.const pos ((isLittleO_one_iff ℝ).mpr ht).isBigO).prodMk
      (hx.snd.prodMk (AEst.const pos (isBigO_const_one ℝ z _))))

  have lim : Tendsto (fun c => p c X) I.calls (𝓝 (0, 0, x, z)) := by
    simp only [p, X, h0]
    exact tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds)
  have e0 := lim.sub_const (0, 0, x, z)
  rw [sub_self] at e0
  have e := (hf' (0, 0, x, z) ⟨rfl, rfl, hx, trivial⟩).move ((isLittleO_one_iff ℝ).mpr e0)
  refine ⟨_, hp.post e, (tendsto_fst_near.eventually he).mono ?_⟩
  intro w h s _
  dsimp only [Drive.freeze, p]
  rw [hf, ← h]
  rfl

/-! ### Erasures for slot drives

Use the erasure interpolation of the nominal readout from CE. Perturb
the **key**, not the lift. Its variation bound, different for compact
and parabolic slots, still fits within the slot's room, so the query
estimate applies directly.
-/

def reset (w : I.Step) (mem : ℕ) : I.Step :=
  ⟨(w.1.1, w.1.2.1, mem), w.2⟩

def erase (w : I.Step) (s : Finset (CC.Seg k)) : I.Step :=
  ⟨deleteCall k w.1 s, w.2⟩

/-- Interpolation, simultaneously for all erasures at a slot, keeping
a protected segment set independent of memory. -/
def Spread : Prop :=
  ∃ u : I.Step → Finset (CC.Seg k),
    (∀ᶠ w in I.steps, (u w).card ≤ 6 * k.K) ∧
    (∀ w mem, u (reset I w mem) = u w) ∧
    ∀ (a : ℚ) (z : D.Z) (x : D.NB), x ∈ D.nbDom →
      Matches I.steps x u (fun w => CC.δ k w.1.1.1) (I.Ms.w 1)
        (fun w s => I.slot.freeze I.Ms a z (erase I w s))

section

open Two.Final

abbrev rowOf (w : I.Step) := w.1.1
abbrev L (w : I.Step) := scaleL w.1.1.1
abbrev δ (w : I.Step) := CC.δ k w.1.1.1

abbrev Protects (i : Tick.Row D) (j ptr : ℕ) (u : Finset (CC.Seg k)) : Prop :=
  u.card ≤ 6 * k.K ∧
    ∀ x, (I.code i).Valid x → x.1 = ptr →
      Tick.Interpolates (I.book i) k (scaleL i.1) (I.lab.track true i.1) (I.nb i).center
        j u (CC.δ k i.1)
        (fun s => (I.ticks i).trail (CC.deletion k i.1 s x))

def protect (w : I.Step) :=
  Classical.epsilon (Protects I w.1.1 (I.index w) w.1.2.1)

theorem protects :
    ∀ᶠ w in I.steps, Protects I w.1.1 (I.index w) w.1.2.1 (protect I w) := by
  filter_upwards [I.steps_row.eventually I.sound, I.steps_fst.eventually I.len_eq] with w hs he
  exact Classical.epsilon_spec (hs.localizes _ _ ((I.index_lt _).trans_eq he))

abbrev seat (w : I.Step) := I.seat (rowOf I w) (I.before w)
abbrev box (w : I.Step) := Tick.box (D := D) k (L I w) (I.nb (rowOf I w)).center
abbrev slack (w : I.Step) :=
  L I w ^ (-(if I.index w = (I.book (rowOf I w)).long then k.lo 30200 else k.lo 39500))

abbrev Surface (D : Dim) (k : Knobs) :=
  (CC.Seg k → ℝ) × Loc D.d → Key D.d

structure Interpolant (w : I.Step) (f : Surface D k) : Prop where
  delta : ABound 1 (fun x => f x - seat I w) 0 (slack I w)
  tag : ∀ s, Disjoint (protect I w) s → I.tag (erase I w s) = I.tag w
  read : ∀ s, Disjoint (protect I w) s → ∀ x, ‖x‖ < 1 →
    readout (I.lab.g w.1.1.1) (I.before (erase I w s)) (box I w x) =
      f (Mask.mute (δ I w) s, x)

theorem interpolants :
    ∃ f : I.Step → Surface D k, ∀ᶠ w in I.steps, Interpolant I w (f w) := by
  apply Filter.skolem.mp
  filter_upwards [protects I, I.steps_fst.eventually calls_valid] with w h hv
  obtain ⟨tag, f, -, df, read⟩ := h.2 _ hv rfl
  dsimp only at read tag
  have zero := read ∅ (Finset.disjoint_empty_right _) 0 (by simp)
  rw [deletion_empty I hv, Mask.mute_empty, Tick.box, smul_zero, add_zero] at zero
  have hz : seat I w = f 0 := zero
  refine ⟨f, ?_, ?_, read⟩
  · rw [hz]
    exact df
  · intro s hs
    have := tag s hs
    rw [deletion_empty I hv] at this
    exact this

variable (z : D.Z) (x : D.NB)

/-- Unbox the nominal level argument for readout interpolation. -/
def unbox (w : I.Step) (p : D.NB) :=
  ((L I w ^ (-0.95675 * k.A))⁻¹) •
    (I.level (rowOf I w) p.alpha z - I.origin (rowOf I w))

theorem box_unbox (w : I.Step) (p : D.NB) :
    box I w (unbox I z w p) = I.level (rowOf I w) p.alpha z := by
  unfold box unbox Tick.box
  rw [smul_inv_smul₀ (Real.rpow_pos_of_pos (scaleL.pos _) _).ne', Rig.origin, add_sub_cancel]

theorem unbox_small (hx : x ∈ D.nbDom) :
    AEst I.steps (fun _ => x) 1 (unbox I z) 1 ∧
    Tendsto (unbox I z · x) I.steps (𝓝 0) ∧
    ∀ᶠ y in near I.steps (fun _ => x) 1, ‖unbox I z y.1 y.2‖ < 1 := by
  have := I.strong
  let T : Test I I.Step D.NB := ⟨I.steps, x, rowOf I, I.steps_row⟩
  have b : T.Based (fun _ p => p) := ⟨est_id _, .of_tendsto tendsto_const_nhds hx⟩
  have f : T.Focus (fun _ p => p.alpha) (fun _ _ => z) :=
    ⟨b.alpha, (.const (.of_forall fun _ => one_pos)
      ((isBigO_const_one ℝ z _).trans (by rates T.large)))⟩

  let inv (w) := ((L I w ^ (-0.95675 * k.A))⁻¹)
  have h : T.Est (T.w (-0.003)) (unbox I z) :=
    ((est_index inv).smul f.delta).mono (by rates T.large)
  have small : Tendsto (T.w (-0.003)) T.l (𝓝 0) := by rates T.large
  refine ⟨h.mono (by rates T.large), h.isBigO.trans_tendsto small, ?_⟩
  have t := h.near.isBigO.trans_tendsto (small.comp tendsto_fst_near)
  exact t.norm.eventually (gt_mem_nhds (norm_zero.trans_lt one_pos))

def eraseTest : Test I I.Step ((CC.Seg k → ℝ) × D.NB) :=
  ⟨I.steps, (0, x), rowOf I, I.steps_row⟩

theorem slack_le : slack I =O[I.steps] (eraseTest I x).room I.tag := by
  have := I.strong
  refine big_of_le (I.special.mono fun w h => ?_)
  change _ ∧ _ ≤ L I w ^ (-2 * Lab.cost k (I.tag w))
  unfold slack
  refine ⟨(Real.rpow_pos_of_pos (scaleL.pos _) _).le,
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) ?_⟩
  simp only [cost_eq, h, rowOf]
  split <;> cost

/-- Key with segment interpolation parameters, for use against `Rig.body`. -/
def replacement (f : I.Step → Surface D k) (w : I.Step)
    (y : (CC.Seg k → ℝ) × D.NB) : Key D.d :=
  I.fixKey (rowOf I w) (I.level (rowOf I w) y.2.alpha z) +
    f w (y.1, unbox I z w y.2)

/-- The interpolated slot Hamiltonian. -/
def extension (a : ℚ) (f : I.Step → Surface D k)
    (w : I.Step) (y : (CC.Seg k → ℝ) × D.NB) : ℝ :=
  I.body (rowOf I w) (I.tag w) y.2 a (replacement I z f w y)

theorem extension_est (hx : x ∈ D.nbDom)
    {f : I.Step → Surface D k} (a : ℚ) (hf : ∀ᶠ w in I.steps, Interpolant I w (f w)) :
    (eraseTest I x).Est (I.Ms.w 1) (extension I z a f) := by
  let T := eraseTest I x
  have := I.strong
  have pos : ∀ᶠ _ in I.steps, (0 : ℝ) < 1 := .of_forall fun _ => one_pos
  have id' := est_id (l := T.l) T.x
  have b : T.Based (fun _ y => y.2) := ⟨id'.snd, .of_tendsto tendsto_const_nhds hx⟩
  have h : T.Focus (fun _ y => y.2.alpha) (fun _ _ => z) :=
    ⟨b.alpha, .const pos ((isBigO_const_one ℝ z _).trans (by rates T.large))⟩
  -- For the interpolation the key variation fits in the room margin.
  have hf0 := AEst.of_bound pos zero_lt_one (slack_le I x)
    (hf.mono fun w hw => by rw [mul_one]; exact hw.delta)

  obtain ⟨ue, ulim, -⟩ := unbox_small I z x hx
  have p : T.Est 1 (fun w y => (y.1, unbox I z w y.2)) :=
    id'.fst.prodMk (id'.snd.post ue)
  have flim : Tendsto (fun w => (T.x.1, unbox I z w T.x.2)) T.l (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds ulim
  have delta := p.post (hf0.move (by simpa using! ((isLittleO_one_iff ℝ).mpr flim)))
  have fix' := h.correction.mono
    (IsBigO.trans (by rates T.large) (T.room_lower I.tag))
  have slim := h.slim (m := I.before) (I.carries.mono fun _ h => h.1)
  have stays : T.Stays true I.tag (replacement I z f) := by
    refine ⟨seat I, ⟨slim.base, ?_⟩, I.carries.mono fun _ h => h.2⟩
    simpa only [replacement, add_sub_assoc] using! fix'.add delta
  have ht : T.Est (T.w 0.001) (fun _ _ => (a : ℝ)) :=
    .const pos ((isBigO_const_one ℝ _ _).trans (by rates T.large))
  exact (b.body ht stays).mono (by rates T.large)

theorem slot_freeze (a : ℚ) (w : I.Step) (p : D.NB) :
    I.slot.freeze I.Ms a z w p =
      I.body (rowOf I w) (I.tag w) p a (I.key (rowOf I w) (I.before w) p.alpha z) := by
  dsimp only [Drive.freeze, Rig.slot]
  rw [mul_div_cancel_right₀ _ (τ_pos _ _).ne']

theorem spread : Spread I := by
  obtain ⟨f, hf⟩ := interpolants I
  refine ⟨protect I, (protects I).mono fun _ h => h.1, fun _ _ => rfl, ?_⟩
  intro a z x hx
  refine ⟨_, extension_est I z x hx a hf, ?_⟩
  filter_upwards [tendsto_fst_near.eventually hf, (unbox_small I z x hx).2.2] with y hw hy s hs
  dsimp only [extension, replacement]
  rw [slot_freeze, hw.tag s hs,
    ← hw.read s hs (unbox I z y.1 y.2) hy, box_unbox]
  rfl

end

/-! ### Branching between drives -/

section

variable {M : Model D l} {d m t : Drive D ι}
variable {N c r e s : ι → ℝ} (p : ι → Prop) [DecidablePred p]

theorem good_congr {N' : ι → ℝ} (h : d.Good M N c r)
    (hN : N =ᶠ[l] N') (hc : c =ᶠ[l] e) (hr : r =ᶠ[l] s) :
    d.Good M N' e s :=
  ⟨h.enlarged, h.field, fun a => by rw [← AGerm.const_congr hN]; exact (h.quality a).congr hc hr⟩

theorem good_ite (hd : d.Good M N c r) (hm : m.Good M N e s)
    (h : ∀ i, t.h i = if p i then d.h i else m.h i) :
    t.Good M N (fun i => if p i then c i else e i) (fun i => if p i then r i else s i) := by
  have he : LocEst l (BCH.slow D.phaseDom) (M.w 1) (t.enlarge M) := by
    intro x hx
    refine aest_cases (hd.enlarged x hx) (hm.enlarged x hx) fun i => ?_
    unfold Drive.enlarge
    rw [h]
    split <;> simp
  refine ⟨he, ?_, ?_⟩
  · intro x hx
    refine aest_cases (hd.field x hx) (hm.field x hx) fun i => ?_
    unfold Drive.rawField
    rw [h]
    split <;> simp
  intro a
  let u : ι → ℝ := fun i => if p i then 1 else 0
  let v : ι → ℝ := fun i => if p i then 0 else 1

  have hu : u =O[l] (1 : ι → ℝ) := .of_bound' (.of_forall fun i => by unfold u; split <;> simp)
  have hv : v =O[l] (1 : ι → ℝ) := .of_bound' (.of_forall fun i => by unfold v; split <;> simp)
  have join (x y : ι → ℝ) : (fun i => if p i then x i else y i) = u * x + v * y := by
    funext i; by_cases hi : p i <;> simp [u, v, hi]
  rw [join, join]
  have q := ((hd.quality a).scale hu).add ((hm.quality a).scale hv)
  refine (congrArg (Model.Quality M _ _) ?_).mp q
  funext z
  let rep (b : Drive D ι) (hb : LocEst l _ (M.w 1) b.h) :=
    (AGerm.const_rep N).mul (Drive.sample_rep M hb a z)
  refine (((AGerm.const_rep u).mul (rep d hd.each_h)).add
      ((AGerm.const_rep v).mul (rep m hm.each_h))).eq (rep t (Drive.each_h he)) ?_
  refine .of_forall fun w => ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, Drive.freeze]
  rw [h]
  by_cases hw : p w.1 <;> simp [u, v, hw]

end

/-! ### Form the batch -/

def len (i : Tick.Row D) : ℕ := I.len (i, 0, 0)
def n (i : Tick.Row D) : ℕ := len I i + 1

abbrev F := Factors (n I)
abbrev base := widenFin I.calls (n I ∘ Prod.fst)
abbrev MF : Model D (base I) := I.Mc.reindex tendsto_widen_fst

def pred (w : F I) : I.Step := ⟨w.1, w.2.val - 1, by
  have h : 1 ≤ I.len w.1 := le_max_left ..
  have h' : w.2.val < I.len w.1 + 1 := w.2.isLt
  omega⟩

variable (d : Drive D (Call D))

def batch : Batch D (Tick.Row D) where
  n := n I
  cmp _ := 0
  amp i := len I i - (I.book i).long
  drive := ⟨fun w => if w.2.val = 0 then d.h w.1 else I.slot.h (pred I w)⟩

theorem fst : Tendsto Sigma.fst (base I) I.calls := tendsto_widen_fst
theorem row : Tendsto (fun w => w.1.1) (base I) I.l := calls_fst.comp (fst I)
theorem toSlot : Tendsto (pred I) (base I) I.steps := by
  exact tendsto_widen_iff.mpr (fst I)

theorem long : ∀ᶠ i in I.l, (I.book i).long < len I i ∧ len I i = (I.book i).len := by
  filter_upwards [I.sound] with i h
  have h' : (I.book i).long < (I.book i).len := h.book.long_lt
  have e : len I i = (I.book i).len := max_eq_right (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h'))
  rw [e]
  exact ⟨h', rfl⟩

theorem length : ∀ᶠ i in I.l, (n I i : ℝ) ≤ 1 + scaleL i.1 ^ k.lo 31400 := by
  filter_upwards [long I, I.sound] with i h hs
  rw [n, h.2, Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add le_rfl hs.book.short

theorem designated : ∀ᶠ i in I.l,
    (batch I d).cmp i < n I i ∧ (batch I d).amp i < n I i :=
  .of_forall fun _ => ⟨Nat.zero_lt_succ _, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

abbrev Driven : Prop :=
  let b := batch I d
  b.drive.Good (MF I) b.N (b.count b.cmp) (b.count b.amp)

theorem driven (h : Mid.Good I d) (hs : I.SlotGood) : Driven I d := by
  let b := batch I d
  have merge := good_ite (fun w : F I => w.2.val = 0) (h.drive.reindex (fst I))
    (hs.reindex (toSlot I)) (t := b.drive) (fun _ => rfl)
  have he : ∀ᶠ w in base I, (I.N w.1.1 : ℝ) = b.N w := by
    filter_upwards [(row I).eventually (long I)] with w h
    exact congrArg (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) h.2.symm
  refine good_congr merge he (he.mono ?_) ?_
  · intro w hw
    change (if w.2.val = 0 then (I.N w.1.1 : ℝ) else 0) = _
    rw [hw]
    rfl
  filter_upwards [he, (row I).eventually (long I)] with w hw h
  change (if w.2.val = 0 then 0
      else if len I w.1.1 - (w.2.val - 1 + 1) = (I.book w.1.1).long
        then (I.N w.1.1 : ℝ) else 0) =
    if w.2.val = len I w.1.1 - (I.book w.1.1).long then b.N w else 0
  have : w.2.val < len I w.1.1 + 1 := w.2.isLt
  rw [hw]
  split_ifs <;> first | rfl | omega

theorem flow (hb : Driven I d) :
    (batch I d).flow I.Mc = d.flow I.Mc * LMap.vprod I.len (I.slot.flow I.Ms) := by
  have hl : (fun c => (n I c.1 : ℝ)) =O[I.calls] (fun c => 1 + scaleL c.1.1 ^ k.lo 31400) :=
    big_of_le ((I.calls_row.eventually (length I)).mono fun _ h => ⟨Nat.cast_nonneg _, h⟩)
  have := I.strong
  have short : LMap.Short (fun c => I.len c + 1) (τ I.Mc) ((batch I d).drive.flow (MF I)) :=
    ⟨Drive.flow_near hb.field,
      (hl.mul (isBigO_refl ..)).trans_tendsto (by rates (I.large.comp I.calls_row))⟩
  refine short.vprod_cons.trans
    (congrArg₂ _ ?_ (congrArg (LMap.vprod I.len) ?_))
  · exact (Drive.flow_reindex hb.field _).symm
  · exact (Drive.flow_reindex hb.field _).symm

theorem locality (h : Mid.Good I d) :
    (batch I d).Erasures I.C I.code I.M := by
  obtain ⟨u, hu, hu', hs⟩ := spread I
  let b := batch I d
  let U := u ∘ pred I
  refine ⟨U, (toSlot I).eventually hu, ?_⟩
  intro a z x hx y hy
  have match0 : Matches (base I) x U (fun w => CC.δ k w.1.1.1) ((MF I).w 1)
      (fun w s => b.drive.freeze (MF I) a z (delete k w s)) := by
    refine Matches.cases ((mid_matches I h a z x hx).reindex (fst I)).mono
      ((hs a z x hx).reindex (toSlot I)) ?_
    intro w
    rcases w with ⟨c, j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · left; rfl
    · right; rfl
  let p (w : F I) : F I := b.reset w (y w)
  have t : Tendsto p (base I) (base I) := by
    refine tendsto_widen_iff.mpr (tendsto_calls.mpr ⟨row I, ?_⟩)
    exact (((fst I).eventually calls_valid).and hy).mono fun _ h => ⟨h.1.1, h.2⟩
  have hu'' : U ∘ p = U := funext fun w => hu' (pred I w) (y w)
  have e := match0.reindex t
  erw [hu''] at e
  exact e

theorem mux {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    {S : Set X} {C : Ctx ι} {f g h : LGerm C.l S ℝ} {r p : ℝ}
    {P : ι → Prop} [DecidablePred P] (hp : Runs .nc C P)
    (hf : GPred C r p f) (hg : GPred C r p g)
    (eqn : ∀ᶠ z in (ADom.local C.l S).filter,
      h.rep z.1 z.2 = if P z.1 then f.rep z.1 z.2 else g.rep z.1 z.2) :
    GPred C r p h := by
  intro t
  have bp := hp.lift t.ext
  obtain ⟨a, ha, da⟩ := hf t
  obtain ⟨b, hb, db⟩ := hg t
  have eq := (t.lands.tendsto_local t.tends).eventually eqn
  refine ⟨_, bp.up.ite ha hb, ?_⟩
  filter_upwards [eq, da, db] with j e da db
  rw [e]
  split <;> assumption

theorem len_unclipped : ∀ᶠ x in I.calls, I.len x ≤ 2 ^ (I.ctx.n x ^ 2) := by
  have := I.strong
  have low : ∀ᶠ i in I.l, 1 + scaleL i.1 ^ k.lo 31400 ≤ scaleL i.1 := by rates I.large
  filter_upwards [I.calls_row.eventually low, I.calls_row.eventually (length I)] with x hlo hlen
  have h : n I x.1 ≤ 2 ^ x.1.1 := by
    exact_mod_cast (hlen.trans hlo : (n I x.1 : ℝ) ≤ 2 ^ x.1.1)
  exact (Nat.le_succ _).trans
    (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)))

/-- Supply the compression input for the tick. -/
theorem batch_exists (hs : I.SlotGood) (hf : Fast I) : Stages I := by
  intro d h
  let b := batch I d
  have hb := driven I d h hs
  refine ⟨b, ⟨length I, designated I d, hf.len.add (.const 1), hb, locality I d h, ?_⟩,
    flow I d hb⟩
  have := I.strong
  have ha : Runs .nc (b.ctx I.ctx) (fun w => w.2.val) :=
    Runs.widen ((len_unclipped I).mono fun _ hi j => (Nat.le_of_lt_succ j.isLt).trans hi)
  have e : Ext I.ctx (b.ctx I.ctx) Sigma.fst := Ext.widen ..
  have es : Ext (slotCtx I) (b.ctx I.ctx) (pred I) :=
    Ext.of_widen e (ha.sub (.const 1))
  refine mux (ha.eq (.const 0))
    ((h.pred.reidx e).mono (by cost) (by cost))
    (hf.slot.reidx es) ?_
  filter_upwards [(Drive.germ_rep hb.each_h).rep_eq,
    ((Drive.germ_rep h.drive.each_h).reidx e.tendsto).rep_eq,
    ((Drive.germ_rep hs.each_h).reidx es.tendsto).rep_eq] with z ez em es
  erw [ez, em, es]
  exact ite_apply ..

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Stage

/-!
## Small-rate prediction of slot Hamiltonians
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF

namespace Stage

open Filter Asymptotics CE NC Two Final
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

section
variable (I : Rig E k)

theorem valid_calls : ∀ᶠ x in I.calls,
    Tick.Valid k I.setup I.code x.1.1 (x.1.2, x.2) ∧ I.len x = (I.trail x).len := by
  filter_upwards [I.calls_row.eventually I.settings, Mask.calls_valid,
    I.len_eq, I.trail_good] with x h v e t
  exact ⟨⟨h, v⟩, e.trans t.length.symm⟩

theorem runs_len : Runs (.rate (k.lo 28000)) I.ctx I.len :=
  I.family.predict.trail.len (I.n_top.comp Mask.calls_fst) I.runs_call (valid_calls I)

end

/-! ### Tests for prediction

Take the tests from the `GPred` spec; as usual, input sizes agree definitionally.
-/

structure Trial (E : CB.Engine A) (k : Knobs) where
  I : Rig E k
  e : GermTrial (slotCtx I) (BCH.slow D.phaseDom)

namespace Trial
variable (t : Trial E k)

def value (a : t.e.β) : ℝ := t.I.slot.h (t.e.i a) (t.e.x a)

def Success : Prop := Approx (.rate (k.lo 26800)) t.e.T (k.hi 26800) t.value

theorem fast_of_success (h : ∀ t : Trial E k, t.Success)
    (I : Rig E k) (hs : I.SlotGood) : Fast I where
  len := (runs_len I).rate_mono (by have := I.strong; cost)
  slot := by
    intro q
    refine Approx.congr (h ⟨I, q⟩) ?_
    have e := (q.lands.tendsto_local q.tends).eventually (Drive.germ_rep hs.each_h).rep_eq
    exact e.mono fun _ => Eq.symm

/-! ### The values to be evaluated -/

def row (i : t.e.β) := (t.e.i i).1.1
def call (i : t.e.β) := ((t.row i).2, (t.e.i i).1.2)
def b (i : t.e.β) := t.I.nb (t.row i)
def p (i : t.e.β) := (t.e.x i).2.1
def z (i : t.e.β) := (t.e.x i).2.2
def time (i : t.e.β) := (t.e.x i).1 / τ t.I.Ms (t.e.i i)
def field (i : t.e.β) := CF.field (t.b i) (t.p i) (t.time i)
def env (i : t.e.β) := (pre (t.b i) (t.p i) (t.field i), (t.b i).base (t.p i))
def level (i : t.e.β) := t.I.level (t.row i) (t.p i).alpha (t.z i)
def index (i : t.e.β) := t.I.index (t.e.i i)
def tag (i : t.e.β) := t.I.tag (t.e.i i)
def correction (i : t.e.β) := t.I.fixKey (t.row i) (t.level i)
def loc (i : t.e.β) :=
  readout (t.I.lab.g (t.e.T.n i)) (t.I.before (t.e.i i)) (t.level i)
def key (i : t.e.β) := t.correction i + t.loc i
def clock (i : t.e.β) := CF.clock (t.b i) (t.p i) (t.key i)
def visit (i : t.e.β) := CF.visit (t.b i) (t.p i) (t.time i) (t.key i)

theorem call_ext : Ext t.I.ctx t.e.T (fun i => (t.e.i i).1) :=
  (Ext.widen ..).trans t.e.ext

theorem runs_call : Runs .nc t.e.T t.call :=
  t.I.runs_call.lift t.call_ext

theorem runs_rev : Runs .nc t.e.T (fun i => (t.e.i i).2.val) := by
  have h : Runs .nc (slotCtx t.I) (fun z => z.2.val) :=
    Runs.widen ((len_unclipped t.I).mono fun _ hi j => j.isLt.le.trans hi)
  exact h.lift t.e.ext

theorem runs_index : Runs (.rate (k.lo 28000)) t.e.T t.index :=
  ((runs_len t.I).lift t.call_ext).sub (t.runs_rev.up.add (.const 1))

/-! ### Local estimates and prediction domains

Test at each argument as a constant analytic family. In particular
the nominal readout-domain estimate and the slot-domain estimate
follow from the same local API used to construct the slot germs.
-/

def T : Test t.I t.e.β ℝ where
  l := t.e.l
  x := 0
  row := t.row
  tends := t.I.steps_row.comp t.e.tends

theorem big : Tendsto t.e.T.n t.e.l atTop := t.T.n_top

theorem argument_est : t.T.Est 1 (fun i _ => t.e.x i) :=
  .const (.of_forall fun _ => zero_lt_one) t.e.lands.isBigO_one

theorem based : t.T.Based (fun i _ => t.p i) :=
  ⟨t.argument_est.snd.fst, t.e.lands.map (f := fun y => y.2.1)
    (fun _ _ => continuousAt_snd.fst) (fun _ h => h.2.1)⟩

theorem focus : t.T.Focus (fun i _ => (t.p i).alpha) (fun i _ => t.z i) :=
  ⟨t.based.alpha, t.argument_est.snd.snd.mono (by have := t.I.strong; rates t.T.large)⟩

theorem time_est : t.T.Est (t.T.w 0.001) (fun i _ => t.time i) := by
  have := t.I.strong
  simp only [time, div_eq_mul_inv]
  refine (t.argument_est.fst.mul (est_index (fun i => (τ t.I.Ms (t.e.i i))⁻¹))).mono ?_
  rates t.T.large

theorem stays : t.T.Stays true t.tag (fun i _ => t.key i) :=
  t.focus.stays (m := fun i => t.I.before (t.e.i i)) (t.e.tends.eventually t.I.carries)

theorem admits : t.I.Admits true t.e.l t.e.T.n t.tag t.visit :=
  (t.based.visit_query t.time_est t.stays).admits.reindex t.T.center

theorem field_small : t.field =O[t.e.l] t.T.w (-9) :=
  (t.based.field_est t.time_est).isBigO

theorem field_limit : Tendsto t.field t.e.l (𝓝 0) :=
  t.field_small.trans_tendsto (by have := t.I.strong; rates t.T.large)

theorem valid : ∀ᶠ i in t.e.l,
    Tick.Valid k t.I.setup t.I.code (t.e.T.n i) (t.call i) ∧
    t.index i < (t.I.trail (t.e.i i).1).len ∧
    t.level i ∈ Tick.domain t.I.lab k (t.e.T.n i) (t.call i) := by
  filter_upwards [t.T.center.eventually t.focus.mem, t.call_ext.tendsto.eventually (valid_calls t.I)]
    with i h v
  exact ⟨v.1, (t.I.index_lt _).trans_eq v.2, Metric.ball_subset_closedBall h⟩

theorem level_limit : Tendsto t.level t.e.l (𝓝 (t.I.lab.ref, 0)) := by
  let x := fun i => t.I.origin (t.row i)
  have hd : Tendsto (fun i => t.level i - x i) t.e.l (𝓝 0) :=
    t.focus.delta.isBigO.trans_tendsto (by have := t.I.strong; rates t.T.large)
  have ho : Tendsto x t.e.l (𝓝 (t.I.lab.ref, 0)) :=
    (t.I.center_tendsto.comp t.T.tends).prodMk_nhds tendsto_const_nhds
  simpa only [zero_add, sub_add_cancel] using! hd.add ho

/-! ### NC operands for the readout and visit -/

theorem precise : NBScale.Precise t.e.T t.b :=
  t.I.setup.nb_precise k t.I.good.j_rat t.runs_call.fst

theorem runs_p : RunsR .nc t.e.T t.p := t.e.arg.snd.fst

theorem runs_level : RunsR .nc t.e.T t.level := by
  have h : RunsR .nc t.e.T t.z := t.e.arg.snd.snd
  exact (t.precise.runs_raw t.runs_p.fst.snd.fst).pair ((Rig.runs_h t.e.T k).smul h.pairsPC)

theorem runs_field : RunsR .nc t.e.T t.field := by
  have hc : RunsR .nc t.e.T (fun i => (t.b i).record) := t.precise
  have h : RunsR .nc t.e.T (fun i => (t.b i).lam (t.p i)) :=
    hc.snd.snd.snd.mul t.runs_p.fst.fst
  have ht : RunsR .nc t.e.T t.time := (t.e.arg.fst.mul (t.I.runs_time.lift t.call_ext)).congr
    (.of_forall fun _ => (div_eq_mul_inv ..).symm)
  exact h.pair ((h.smul .clm_one).pair ((RunsR.one.sub ht).mul h))

theorem runs_env : RunsR .nc t.e.T t.env := by
  let cf := fun i => (t.b i).cf (t.p i)
  have hc : RunsR .nc t.e.T cf := t.runs_level.fst.pair t.runs_p.fst.snd.snd
  have gc := t.based.cf_lands.comp t.T.center
  have gs := t.based.spin_lands.comp t.T.center
  have hl := gc.prodMk ((Lands.of_tendsto t.field_limit (Set.mem_singleton _)).prodMk gs)
  have hb := t.precise.runs_base (t.I.nb_valid.reindex t.T.tends) t.based.lands t.runs_p
  exact (hl.runsR (fun _ h => Dim.CF.Good.ncAt_inputs h.1 t.I.setup.idx _ h.2.2)
    (hc.pair (t.runs_field.pair t.runs_p.snd))).pair hb

theorem bounded_env : Lands t.env t.e.l (Dim.region t.I.setup.idx) := by
  have := t.I.strong
  exact (t.based.ambient ((t.based.field_est t.time_est).mono (by rates t.T.large))).lands

theorem short : Tendsto (fun i => (t.env i).1.lam * t.clock i) t.e.l (𝓝 0) := by
  have := t.I.strong
  obtain ⟨_, hv, -⟩ := t.stays
  have hk := (hv.mono (t.T.room_upper _)).est
  have hc : t.T.Est (t.T.w 0.0001) (fun i _ => t.clock i) :=
    hk.snd.fst.add ((t.based.cf_est.fst.fst.mul hk.snd.snd).mono (by rates t.T.large))
  exact (t.based.lam.mul hc).isBigO.trans_tendsto (by rates t.T.large)

end Trial

/-! ### Families across a split in the hierarchy

Test even a different rig and trial at every knob. Assemble with a
Sigma type; while knobs vary, the dimension and alphabet are fixed.
The length and tags are free; the reduced readout, visit and slot
value are cheap.
-/

abbrev Trials (E : CB.Engine A) := SplitBatch 26801 (Trial E)

variable {κ : Type}

namespace Trials
variable (f : Trials E κ)

def J : Late.Family κ where
  α j := (f.t j).e.β
  C j := (f.t j).e.T
  outer := f.o.l
  big j := (f.t j).big
  diag := f.o.diag

abbrev S := f.J.late

theorem small (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ j in f.S.outer, (f.k j).lo 28000 ≤ ε * f.S.rate j :=
  (f.low (by decide)).eventually (ge_mem_nhds (mul_pos h one_pos))

theorem free_call : Free f.S (fun i => (f.t i.1).call i.2) :=
  .of_nc (.of_forall fun j => f.J.runs_iff.mpr (f.t j).runs_call)

theorem free_index : Free f.S (fun i => (f.t i.1).index i.2) :=
  fun ε h => (f.small ε h).mono fun j hj =>
    f.J.runs_iff.mpr ((f.t j).runs_index.rate_mono hj)

theorem free_tag : Free f.S (fun i => (f.t i.1).tag i.2) :=
  free_of_predictD (.of_forall fun j => (f.t j).I.family.predict.trail.tag)
    f.small (f.free_call.pair f.free_index) (f.J.eventually_l.mpr
      (.of_forall fun j => (f.t j).valid.mono fun _ h => ⟨h.1, h.2.1, rfl⟩))

theorem cheap_level : Cheap f.S (fun i => (f.t i.1).level i.2) :=
  Late.Family.cheap_bounded fun j => ⟨(f.t j).runs_level, (f.t j).level_limit.isBigO_one ℝ⟩

theorem cheap_env : Cheap f.S (fun i => (f.t i.1).env i.2) := by
  exact Late.Family.cheap_bounded fun j => ⟨(f.t j).runs_env, (f.t j).bounded_env.isBigO_one⟩

theorem cheap_loc : Cheap f.S (fun i => (f.t i.1).loc i.2) :=
  cheap_of_predict (.of_forall fun j => (f.t j).I.family.predict.trail.loc)
    f.small (f.high (by decide)) (f.free_call.pair f.free_index) f.cheap_level
    (f.J.eventually_l.mpr (.of_forall fun j =>
      (f.t j).valid.mono fun _ h => ⟨h.1, h.2.1.le, h.2.2, rfl⟩))

theorem cheap_correction : Cheap f.S (fun i => (f.t i.1).correction i.2) := by
  have h := f.cheap_level.fst.scale (.of_forall fun j => (f.t j).I.good)
  obtain ⟨hs, hj⟩ := h (f.J.eventually_l.mpr (.of_forall fun j =>
    (f.t j).level_limit.fst_nhds.eventually
      (Metric.closedBall_mem_nhds _ (half_pos (f.t j).I.good.rad))))
  have hp := f.cheap_level.snd.pau
  exact Cheap.pair .zero ((hs.mul hp).pair (hj.neg.mul hp))

theorem cheap_key : Cheap f.S (fun i => (f.t i.1).key i.2) :=
  f.cheap_correction.add f.cheap_loc

theorem cheap_lam : Cheap f.S (fun i => ((f.t i.1).env i.2).1.lam) :=
  f.cheap_env.fst.fst.fst

theorem cheap_visit : Cheap f.S (fun i => (f.t i.1).visit i.2) := by
  have hy := f.cheap_key.snd.snd
  have hc : Cheap f.S (fun i => (f.t i.1).clock i.2) :=
    f.cheap_key.snd.fst.add (f.cheap_level.fst.fst.mul hy)
  have he := f.cheap_env.fst
  have ha := he.advance (D := D) (S := f.S)
    (T := fun i => (f.t i.1).clock i.2)
    (I := fun i => (f.t i).I.setup.idx)
    f.cheap_env.snd (f.cheap_lam.mul hc) hy
  refine (he.pair ((ha ?_ ?_).pair f.cheap_key.fst.pairsPC_symm) :)
  · refine .of_forall fun j => ?_
    obtain ⟨_, hb, hm⟩ := (f.t j).bounded_env.env
    exact hb.lands (eventually_map.mpr hm)
  · exact .of_forall fun j => tendsto_map'_iff.mpr (f.t j).short

theorem compute : Cheap f.S (fun i => (f.t i.1).value i.2) := by
  have h := f.cheap_visit.slot (l := fun j => (f.t j).I.lab) (c := true)
    (.of_forall fun j => ⟨_, (f.t j).I.installed⟩) rfl (f.high (by decide)) f.free_tag
  refine f.cheap_lam.mul (h ?_).snd
  refine .of_forall fun j => ?_
  obtain ⟨_, hb, hv⟩ := (f.t j).admits.valid
  exact ⟨_, hb, eventually_map.mpr hv⟩

theorem works : ∀ᶠ j in f.o.l, (f.t j).Success :=
  (f.compute.approx _ (f.early.lo_pos 26800) (f.early.hi 26800)).mono fun _ h =>
    (f.J.approx_iff.mp h).rate_mono (mul_one _).le

end Trials

variable (E)

/-- On fixing the hierarchy through 26800, the requested precision
is fixed, whereas both prediction oracles (trail at 28000, slot
at 28500) reach any precision with arbitrarily small positive rate.
-/
theorem success : ∀ᶠ k in hierarchy, ∀ t : Trial E k, t.Success := by
  exact hierarchy_test 26801 fun _ f => Trials.works f

theorem fast : ∀ᶠ k in hierarchy, ∀ I : Rig E k, I.SlotGood → Fast I :=
  (success E).mono fun _ h => Trial.fast_of_success h

end Stage

variable {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A)
open Filter Stage

/-- Supply the input batch for compression. -/
public theorem staging :
    ∀ᶠ k in hierarchy, ∀ I : Rig E k, I.SlotGood → Stages I :=
  (fast E).mono fun _ h I hs => batch_exists I hs (h I hs)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
