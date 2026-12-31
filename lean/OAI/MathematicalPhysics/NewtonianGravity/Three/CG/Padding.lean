module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CG.Layer
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic

/-!
# Padding and cutting the hatch

## Padding and shared letters

We can pick a single log per symbol at the top level due to
high-accuracy agreement. A letter uses that log and flanking
blanks. The resulting BCH is still economical: the planner does
not have to unroll the flanks, only scale a blank log by the count.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Filter Cal PolyHam Mask
open LMap (Near)
open scoped FastCore

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {D : Dim}
  {p : ℝ} {M : Model D l}

/-! ### Repeated log -/

section
open Poisson

variable {R : Type} [CommRing R] [Poisson R]

private theorem nest_diag (x : R) (k : ℕ) :
    pbNest (k + 2) (fun _ => x) = 0 := by
  induction k with
  | zero => exact pb_self _
  | succ k ih =>
    rw [pbNest_succ (n := k + 2) (Nat.succ_pos _)]
    change pb x (pbNest (k + 2) fun _ => x) = 0
    rw [ih, pb_zero]

variable [Module ℚ R]

private theorem term_diag (x : R) (n k : ℕ) :
    pbTerm (k + 2) (List.ofFn fun _ : Fin n => x) = 0 := by
  refine (BCH.term_ofFn (L := AsLie R) ..).trans (Finset.sum_eq_zero fun i _ => ?_)
  change BCH.coeff i • pbNest (k + 2) (fun _ => x) = (0 : R)
  rw [nest_diag, smul_zero]

private theorem trunc_diag (x : R) (n : ℕ) {k} (hk : 0 < k) :
    pbTrunc k (List.ofFn fun _ : Fin n => x) = n • x := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k =>
    clear hk
    induction k with
    | zero =>
      change pbTrunc 1 _ = _
      rw [pbTrunc_def, Finset.sum_range_succ, Finset.sum_range_one, pbTerm_zero,
        zero_add, pbTerm_one, List.sum_ofFn, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
    | succ k ih => rw [pbTrunc_succ, term_diag, add_zero, ih]

end

def copies (w : ι → ℕ) (H : NHam D l) : NHam D (cols l w) :=
  H.reidx tendsto_widen_fst

variable {w : ι → ℕ}

private theorem vtrunc_copies (M : Model D l) (w : ι → ℕ)
    (H : NHam D l) {k} (hk : 0 < k) :
    vtrunc M.tensor k w (copies w H) = H.scale (mass w) := by
  refine pt_ext ?_
  have h : Realizes (copies w H) (fun j x => pt j.1 x H) := pt_reidx _ _
  filter_upwards [pt_vtrunc M.tensor k w (copies w H),
    ADom.eventually_local_widen.mp h, pt_scale (mass w) H] with z hv hj hs
  let := (M.tensor.pt z.1 z.2).poisson
  rw [hv, funext hj, trunc_diag _ _ hk, hs, mass, Nat.cast_smul_eq_nsmul]

theorem Light.copies {H} (h : Light M H) (w) :
    Light (stretched M w) (copies w H) :=
  h.reidx tendsto_widen_fst

theorem Light.near_copies (B : BCH.Results) {H} (h : Light M H) (hw : Few M w)
    {trunc} (ht : 0 < trunc) (he : -0.0007 * ((trunc + 1 : ℕ) : ℝ) ≤ p) :
    Near (M.w p) (runFlows M (CG.copies w H)) (drift M (H.scale (mass w))) := by
  rw [← vtrunc_copies M w H ht]
  exact (h.copies w).bch B hw he

def Len.single (ι : Type) : Len ι := ⟨fun _ => 1, fun _ => Nat.zero_lt_one⟩

private theorem collect_single (M : Model D l) (H : NHam D l) :
    collect (copies (Len.single ι).val H) = H := by
  have em : mass (Len.single ι).val = 1 := funext fun _ => Nat.cast_one
  have e := vtrunc_copies M (Len.single ι).val H Nat.zero_lt_one
  rw [vtrunc_one, em, one_scale] at e
  exact e

/-! ### Padded log -/

namespace Kit
variable (k : Kit D l)

def padSheet (a : ι → Cmd D.d) (H E : NHam D l) : Sheet D l (Len.single ι) where
  pre := E
  post := k.turn a E
  mid := copies (Len.single ι).val H

/-- Log for a tick with padding before and after. -/
def pad (a : ι → Cmd D.d) (H E : NHam D l) :=
  (k.padSheet a H E).fuse k

theorem reidx_pad {ρ : κ → ι} (t : Tendsto ρ u l) (a : ι → Cmd D.d)
    (H E : NHam D l) :
    (k.pad a H E).reidx t = (k.reindex t).pad (a ∘ ρ) (H.reidx t) (E.reidx t) := by
  rw [pad, Sheet.reidx_fuse]
  have h :
      ((k.padSheet a H E).reindex t : Sheet D u (Len.single κ)) =
      (k.reindex t).padSheet (a ∘ ρ) (H.reidx t) (E.reidx t) := by
    simp only [padSheet, Sheet.reindex, copies, reidx_turn]
    congr 1
    exact (reidx_comp tendsto_widen_fst (cols_map (Len.single ι).val t) H).trans
      (reidx_comp t tendsto_widen_fst H).symm
  exact congrArg (fun s : Sheet D u (Len.single κ) => s.fuse (k.reindex t)) h

variable {H E : NHam D l} (a : ι → Cmd D.d) {d : ℕ}

theorem degree_pad (h : Degree d H) (e : Degree d E) :
    Degree (k.trunc * (k.depth * 3 + d)) (k.pad a H E) :=
  Sheet.degree (s := k.padSheet a H E)
    (e.mono (Nat.le_add_left ..)) (e.turn k a)
    ((h.reidx tendsto_widen_fst).mono (Nat.le_add_left ..)) k

private theorem pad_small (h : Light k.M H) (e : Light k.M E) :
    (k.padSheet a H E).Small k.M :=
  ⟨e, k.weight_turn e a, h.copies _⟩

theorem beat_pad {b : Prop} {n m}
    (hn : Few k.M n) (hm : Few k.M m)
    (h : Beat k.M n b H) (e : Beat k.M m b E)
    (ha : b → ∀ᶠ i in l, a i = .blank) :
    Beat k.M (m + n + m) b (k.pad a H E) := by
  have le : (-0.0009 : ℝ) ≤ light := by norm_num [light]
  refine Sheet.Small.beat (k.pad_small a ((h.weight hn).mono le) ((e.weight hm).mono le))
    (Few.const _ 1) ?_
  rw [Sheet.linear]
  simp only [padSheet, collect_single k.M]
  exact ((Beat.turn (k := k) e a ha).add h).add e

theorem near_pad (B : BCH.Results) (r : k.Room d p)
    (h : Light k.M H) (e : Light k.M E) (de : Degree d E) :
    Near (k.M.w p) (drift k.M E * act k.M k.η a H * drift k.M E)
      (act k.M k.η a (k.pad a H E)) := by
  have hn : Few k.M (Len.single ι).val := .const _ 1
  have em : mass (Len.single ι).val = 1 := funext fun _ => Nat.cast_one
  have hd := h.near_copies B hn k.pos r.bch
  rw [em, one_scale] at hd
  refine Near.trans ?_ (k.wrap B r (k.pad_small a h e) hn a e de rfl)
  exact ((Near.refl _ _).mul ((Near.refl _ _).mul hd.symm)).mul (.refl _ _)

end Kit

/-! ### The top program -/

def topMachine (D : Dim) (K : ℕ) (R : ι → Recurrent (Cmd D.d))
    (width : ι → ℕ) : Machine D K ι :=
  fun i => (R i).toMealy K (width i)

/-- The top program with calibrated deck and flank length. -/
structure Crown (D : Dim) (K : ℕ) (l : Filter ι) where
  k : Kit D l
  degree : ℕ
  p : ℝ
  room : k.Room degree p
  q : ι → ℝ
  c : ι → ℝ
  R : ι → Recurrent (Cmd D.d)
  width : ι → ℕ
  ok : ∀ᶠ i in l, (R i).OK (K * width i)
  m : ι → ℕ
  base : Ports D (ι × State)
  deck : Deck l (topMachine D K R width)
  grade : Grade k.M m degree p deck.H
  rides : Rides k.M k.η q c p base m deck.H deck.F
  w : ι → ℕ
  positive : ∀ᶠ i in l, 0 < w i
  flank : Few k.M w
  count : Few k.M (w * m)

namespace Crown
variable {K : ℕ} (t : Crown D K l)

abbrev P := topMachine D K t.R t.width

def sample (a : Cmd D.d) (v : View l u) : Visit t.P v where
  state j := (0, (t.R (v.map j)).sample a)
  valid := (v.tend.eventually t.ok).mono fun _ h => ⟨Nat.zero_lt_one, h.size_sample a⟩

theorem sample_emit (a : Cmd D.d) (v : View l u) :
    ∀ᶠ j in u, (t.sample a v).emit j = a :=
  (v.tend.eventually t.ok).mono fun _ h => h.emit_sample a

def share (a : Cmd D.d) := (t.sample a (.id _)).log t.deck.H

private theorem pull_share (a : Cmd D.d) (v : View l u) :
    (t.share a).reidx v.tend = (t.sample a v).log t.deck.H :=
  reidx_comp ..

/-- Log for a flank. -/
def pad := (t.share .blank).scale (mass t.w)

/-- Sized, padded letters. -/
def letters : Letters D l where
  m := t.w * t.m + t.m + t.w * t.m
  H a := t.k.pad (fun _ => .letter a) (t.share (.letter a)) t.pad

theorem deg_share (a : Cmd D.d) : Degree t.degree (t.share a) :=
  t.grade.deg.reidx _

theorem beat_share (a : Cmd D.d) : Beat t.k.M t.m (a = .blank) (t.share a) :=
  (t.grade.beat _).mono fun h => (t.sample_emit a (.id _)).mono fun _ e => e.trans h

theorem deg_pad : Degree t.degree t.pad :=
  (t.deg_share _).scale _

theorem beat_pad (b : Prop) : Beat t.k.M (t.w * t.m) b t.pad :=
  ((t.beat_share .blank).mono fun _ => rfl).multiple t.positive

theorem deg_letters (a : Letter D.d) :
    Degree (t.k.trunc * (t.k.depth * 3 + t.degree)) (t.letters.H a) :=
  t.k.degree_pad _ (t.deg_share _) t.deg_pad

theorem few : Few t.k.M t.letters.m := (t.count.add t.grade.few).add t.count

theorem beat_letters (a : Letter D.d) : Beat t.k.M t.letters.m (a = .blank) (t.letters.H a) :=
  t.k.beat_pad _ t.grade.few t.count
    ((t.beat_share _).mono (congrArg Cmd.letter))
    (t.beat_pad _) (fun h => Eventually.of_forall fun _ => congrArg Cmd.letter h)

private theorem beat_light {n : ι → ℕ} {b : Prop} {H}
    (h : Beat M n b H) (hn : Few M n) : Light M H :=
  (h.weight hn).mono (by norm_num [light])

theorem share_light (a : Cmd D.d) : Light t.k.M (t.share a) :=
  beat_light (t.beat_share a) t.grade.few

theorem pad_light : Light t.k.M t.pad :=
  beat_light (t.beat_pad True) t.count

theorem letters_light (a : Letter D.d) : Light t.k.M (t.letters.H a) :=
  beat_light (t.beat_letters a) t.few

/-! ### Execution -/

def port (i : ι) (x : ℕ) := framed t.base t.deck.F (i, (0, x))

variable (v : View l u)

def Run (n : ι → ℕ) (x y : κ → ℕ) (f : Motion D u) : Prop :=
  Reach (t.k.pull v).M (t.q ∘ v.map) (t.c ∘ v.map) t.p (n ∘ v.map)
    (fun j => t.port (v.map j) (x j))
    (fun j => t.port (v.map j) (y j)) f

def Valid (i : ι) (x : ℕ) := x.size ≤ K * t.width i

theorem single (a : Cmd D.d) (nh : a ≠ .hatch)
    {x y : κ → ℕ}
    (h : ∀ᶠ j in u, t.Valid (v.map j) (x j) ∧
      (t.R (v.map j)).emit (x j) = a ∧ (t.R (v.map j)).fwd (x j) = y j) :
    t.Run v t.m x y (act (t.k.pull v).M (t.k.pull v).η (fun _ => a)
      ((t.share a).reidx v.tend)) := by
  let z : Visit t.P v := ⟨fun j => (0, x j), h.mono fun _ e => ⟨Nat.zero_lt_one, e.1⟩⟩
  have he : z.emit =ᶠ[u] (fun _ => a) := h.mono fun _ e => e.2.1
  have hs : z.emit =ᶠ[u] (t.sample a v).emit :=
    (he.and (t.sample_emit a v)).mono fun _ e => e.1.trans e.2.symm
  have hy : z.next =ᶠ[u] (fun j => (v.map j, (0, y j))) :=
    h.mono fun j e => congrArg (fun r => (v.map j, (0, r))) e.2.2
  have hl (z : Visit t.P v) := beat_light (t.grade.beat z) (t.grade.few.reindex v.tend)
  have hr := t.rides.reach z (he.mono fun _ e hn => nh (e.symm.trans hn))
  rw [pull_share, ← act_congr _ _ he]
  have e := (hl z).close (hl (t.sample a v)) (t.grade.gap hs)
  exact (hr.replace ((Near.refl _ _).mul e)).ports .refl
    (.eventually (hy.mono fun _ he => congrArg (framed t.base t.deck.F) he))

private theorem replicate {A : Type} {R : Recurrent A} {c} (h : R.OK c)
    {a n x y} (tr : R.Trace x (List.replicate n a) y) (hv : x.size ≤ c) :
    R.fwd^[n] x = y ∧ ∀ j < n, (R.fwd^[j] x).size ≤ c ∧ R.emit (R.fwd^[j] x) = a := by
  induction n generalizing x with
  | zero => exact ⟨Recurrent.trace_nil.mp tr, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    rw [List.replicate_succ, Recurrent.trace_cons] at tr
    have e := ih tr.2 (h.size_fwd hv)
    refine ⟨e.1, ?_⟩
    rintro (_ | j) hj
    · exact ⟨hv, tr.1⟩
    · exact e.2 j (Nat.lt_of_succ_lt_succ hj)

/-- A block of blanks. -/
private theorem blanks (B : BCH.Results) {x y : κ → ℕ}
    (h : ∀ᶠ j in u, t.Valid (v.map j) (x j) ∧
      (t.R (v.map j)).Trace (x j) (List.replicate (t.w (v.map j)) Cmd.blank) (y j)) :
    t.Run v (t.w * t.m) x y (drift (t.k.pull v).M (t.pad.reidx v.tend)) := by
  let M' := (t.k.pull v).M
  let w' := t.w ∘ v.map
  let u' := cols u w'
  let path j r := (t.R (v.map j)).fwd^[r] (x j)
  let port' j r := t.port (v.map j) (path j r)
  let H := (t.share .blank).reidx v.tend
  have hp := (h.and (v.tend.eventually t.ok)).mono fun j e => replicate e.2 e.1.2 e.1.1
  have he (j : κ) (r) : (t.R (v.map j)).fwd (path j r) = path j (r + 1) :=
    (Function.iterate_succ_apply' ..).symm
  have hj : ∀ᶠ z in u', t.Valid (v.map z.1) (path z.1 (now z)) ∧
      (t.R (v.map z.1)).emit (path z.1 (now z)) = .blank ∧
      (t.R (v.map z.1)).fwd (path z.1 (now z)) = path z.1 (now z + 1) :=
    eventually_widen.mpr <| hp.mono fun j e r =>
      let hr := e.2 _ r.rev.isLt
      ⟨hr.1, hr.2, he _ _⟩
  have hs : Across M' (t.q ∘ v.map) (t.c ∘ v.map) t.p (t.m ∘ v.map)
      port' (lifts M' (copies w' H)) := by
    have hr := t.single (v.wide w') .blank symbols_ok.ne
      (x := fun z => path z.1 (now z)) (y := fun z => path z.1 (now z + 1)) hj
    rw [act, Model.nom_blank _ _ (Eventually.of_forall (fun _ => rfl)),
      Units.val_one, one_mul] at hr
    have eh : copies w' H = (t.share .blank).reidx (v.wide w').tend := reidx_comp ..
    rw [eh]
    exact hr
  have hl : Light M' H := (t.share_light _).reidx v.tend
  have hf := t.flank.reindex v.tend
  have rr := hs.chain t.room.p_le (v.tend.eventually t.grade.pos)
    (v.tend.eventually t.positive) (t.grade.few.reindex v.tend) ((hl.copies w').short hf)
  have rc := rr.replace (hl.near_copies B hf t.k.pos t.room.bch)
  rw [pad, reidx_scale]
  exact rc.ports .refl (.eventually (hp.mono fun j e => congrArg (t.port _) e.1))

/-- A full padded word. -/
def word (i : ι) (a : Letter D.d) :=
  List.replicate (t.w i) Cmd.blank ++ [Cmd.letter a] ++ List.replicate (t.w i) Cmd.blank

private theorem split {i : ι} (ok : (t.R i).OK (K * t.width i))
    {x y} (hv : t.Valid i x) (a : Letter D.d)
    (h : (t.R i).Trace x (t.word i a) y) :
    let z := (t.R i).fwd^[t.w i] x
    let r := (t.R i).fwd z
    (t.R i).Trace x (List.replicate (t.w i) Cmd.blank) z ∧
      t.Valid i z ∧ (t.R i).emit z = .letter a ∧ t.Valid i r ∧
      (t.R i).Trace r (List.replicate (t.w i) Cmd.blank) y := by
  rw [word, List.append_assoc, Recurrent.trace_append] at h
  obtain ⟨_, h, h'⟩ := h
  obtain rfl := (replicate ok h hv).1
  have hz := h.valid ok hv
  rw [List.singleton_append, Recurrent.trace_cons] at h'
  exact ⟨h, hz, h'.1, ok.size_fwd hz, h'.2⟩

private theorem map_reidx (a : Letter D.d) :
    (t.letters.map t.k.M t.k.η a).reidx v.tend =
      act (t.k.pull v).M (t.k.pull v).η (fun _ => .letter a)
        ((t.k.pull v).pad (fun _ => .letter a)
          ((t.share (.letter a)).reidx v.tend) (t.pad.reidx v.tend)) := by
  let b : ι → Cmd D.d := fun _ => .letter a
  have e : t.letters.map t.k.M t.k.η a =
      act t.k.M t.k.η b (t.letters.H a) := by
    rw [act, Model.nom, Model.gen_eq_fixed _ _ (a := b)
      (Eventually.of_forall (fun _ => rfl))]
    rfl
  rw [e, (t.letters_light a).reidx_act t.k.bounded]
  exact congrArg (act _ _ _) (t.k.reidx_pad v.tend ..)

/-- Letter execution. -/
theorem run (B : BCH.Results) (a : Letter D.d) {x y : κ → ℕ}
    (h : ∀ᶠ j in u, t.Valid (v.map j) (x j) ∧
      (t.R (v.map j)).Trace (x j) (t.word (v.map j) a) (y j)) :
    t.Run v t.letters.m x y ((t.letters.map t.k.M t.k.η a).reidx v.tend) := by
  let z j := (t.R (v.map j)).fwd^[t.w (v.map j)] (x j)
  let r j := (t.R (v.map j)).fwd (z j)
  have s := (h.and (v.tend.eventually t.ok)).mono fun _ e =>
    t.split e.2 e.1.1 a e.1.2
  have pre := t.blanks v B (x := x) (y := z)
    ((h.and s).mono fun _ e => ⟨e.1.1, e.2.1⟩)
  have mid := t.single v (.letter a) (fun h => nomatch h) (x := z) (y := r)
    (s.mono fun _ e => ⟨e.2.1, e.2.2.1, rfl⟩)
  have post := t.blanks v B (x := r) (y := y) (s.mono fun _ e => e.2.2.2)
  have hp := (Reach.trans pre mid).trans post
  rw [← mul_assoc] at hp
  rw [map_reidx]
  have e := (t.k.pull v).near_pad (fun _ => .letter a) B t.room
    ((t.share_light (.letter a)).reidx v.tend) (t.pad_light.reidx v.tend)
    (t.deg_pad.reidx v.tend)
  exact hp.replace e

end Crown
end OAI.MathematicalPhysics.NewtonianGravity.Three.CG

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Filter Mask Cal PolyHam Mech
open scoped FastCore

variable {ι : Type} {l : Filter ι} {D : Dim} {K : ℕ}

/-!
## Cutting the hatch

The reset emission expands to a journal of bottom calls. We cut at
its first and last hatch. Ingress traverses the suffix starting
at the last hatch (using the special departure port there); egress
traverses the prefix up to the first hatch, possibly empty.

The commands on these legs have nominal zero. We can predict their
effect directly by short BCH, providing the gauges for framing
the endpoint ports.
-/

private theorem idle (k : Kit D l) {a : ι → Cmd D.d}
    (h : ∀ᶠ i in l, a i = .blank ∨ a i = .hatch) :
    k.M.nom k.η a = 1 := by
  have h₁ : k.ad a = 0 := by
    refine pt_ext ?_
    filter_upwards [k.realizes_ad (.id l) a,
      ADom.tendsto_local_fst.eventually h] with z he hz
    refine he.trans ?_
    have e : k.M.fixed k.η (a z.1) = 0 :=
      hz.elim (fun e => e.symm ▸ k.M.fixed_blank k.η)
        (fun e => e.symm ▸ k.M.fixed_hatch k.η)
    rw [e, map_zero, map_zero, neg_zero]
  rw [Kit.ad, neg_eq_zero] at h₁
  rw [Model.nom, h₁, Model.exp_zero]

private theorem frame_leg
    {M : Model D l} {q c ε : ι → ℝ} {dir : ι → Bool}
    {X L R : Frame D l} {s u v d : Ports D ι}
    (h : Shadows (M.bench q) dir c u v ε X.val)
    (hl : Link s u L) (gl : M.Gauge L)
    (hr : Link d v R) (gr : M.Gauge R)
    (e : X * L = R) :
    Shadows (M.bench q) dir c s d ε (1 : Motion D l) := by
  subst R
  have hh := (((hl.tracks gl q).shadows ε).trans h).trans
    ((hr.inv.tracks gr.inv q).shadows ε)
  have hm : (X * L)⁻¹.val * (X.val * L.val) = 1 := (X * L).inv_val
  simp only [hm, Bool.false_or, Bool.or_false, zero_add, add_zero] at hh
  exact hh

/-- Journal for the reset, identifying endpoints at the top.
To cut, we only need these endpoint identifications, not all the
traversals in the hierarchy. -/
structure Cut (t : Crown D K l) {P : Machine D K ι} (b : Bottom D l P) where
  j : ι → Journal
  ground : Ground t.k.M t.k.η t.q t.p b
  ok : ∀ᶠ i in l, (j i).OK (P i) .blank .hatch
  len : ∀ᶠ i in l, (j i).len = t.m i
  endPort : ∀ᶠ i in l,
    t.base (i, 0, (t.R i).fwd 0) = b.arrived (i, (j i).snap (j i).len)
  startPort : ∀ᶠ i in l, t.base (i, 0, 0) = b.arrived (i, (j i).snap 0)

namespace Crown
variable (t : Crown D K l)

def enterSite : Visit t.P (.id l) where
  state i := (0, (t.R i).fwd 0)
  valid := t.ok.mono fun _ h => ⟨Nat.zero_lt_one, h.size_fwd (Nat.zero_le _)⟩

def leaveSite : Visit t.P (.id l) where
  state _ := (0, 0)
  valid := Eventually.of_forall fun _ => ⟨Nat.zero_lt_one, Nat.zero_le _⟩

def headFrame (x : Visit t.P (.id l)) : Frame D l :=
  pullFrame x.tend t.deck.F

theorem headGauge (x : Visit t.P (.id l)) : t.k.M.Gauge (t.headFrame x) :=
  t.rides.gauge.reindex x.tend

theorem pos : ∀ᶠ i in l, 0 < t.letters.m i :=
  (t.beat_letters .blank).pos

end Crown

namespace Cut
variable {t : Crown D K l} {P : Machine D K ι} {b : Bottom D l P}
  (a : Cut t b) (ing : Bool)

/-! ### The two legs -/

/-- Length of a leg. -/
def w (i : ι) := if ing then (a.j i).len - (a.j i).last else (a.j i).first

def start (i : ι) := if ing then (a.j i).last else 0

def site (i : ι) (n : ℕ) : ι × State :=
  (i, (a.j i).snap (a.start ing i + n))

def port (i : ι) (n : ℕ) :=
  (if ing ∧ n = 0 then b.src else b.arrived) (a.site ing i n)

theorem inside {i} (h : (a.j i).OK (P i) .blank .hatch)
    {n} (hn : n < a.w ing i) : a.start ing i + n < (a.j i).len := by
  cases ing
  · change 0 + n < _
    rw [zero_add]
    exact (hn.trans_le h.first_le).trans h.last_lt
  · exact Nat.lt_sub_iff_add_lt'.mp hn

private theorem in_pos : ∀ᶠ i in l, 0 < a.w true i :=
  a.ok.mono fun _ h => Nat.sub_pos_of_lt h.last_lt

private theorem le : a.w ing ≤ᶠ[l] t.letters.m := by
  refine (a.ok.and a.len).mono fun i h => le_trans (b := t.m i) ?_ ?_
  · rw [← h.2]
    cases ing
    · exact h.1.first_le.trans h.1.last_lt.le
    · exact Nat.sub_le ..
  · exact (Nat.le_add_left (t.m i) (t.w i * t.m i)).trans (Nat.le_add_right ..)

private theorem few : Few t.k.M (a.w ing) :=
  t.few.mono (a.le ing)

private theorem symbol {i} (h : (a.j i).OK (P i) .blank .hatch)
    {n} (hn : n < a.w ing i) :
    emits P (a.site ing i n) = if ing ∧ n = 0 then .hatch else .blank := by
  cases ing
  · change (P i).emit ((a.j i).snap (0 + n)) = _
    rw [zero_add, ite_eq_right (fun h => Bool.false_ne_true h.1)]
    exact h.before n hn
  · split
    · rename_i hz
      rw [hz.2]
      exact h.at_last
    · rename_i hz
      exact h.after _ (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (fun e => hz ⟨rfl, e⟩)))
        (a.inside true h hn)

def view : View l (cols l (a.w ing)) := (.id l : View l l).wide (a.w ing)

def scan : Visit P (a.view ing) where
  state z := (a.site ing z.1 (now z)).2
  valid := eventually_widen.mpr (a.ok.mono fun _ h r =>
    h.valid _ (a.inside ing h r.rev.isLt).le)

def H := (a.scan ing).log b.H

private theorem light : Light (stretched t.k.M (a.w ing)) (a.H ing) :=
  a.ground.light.reidx (a.scan ing).tend

private theorem symbol_scan :
    ∀ᶠ z in cols l (a.w ing), (a.scan ing).emit z =
      if ing ∧ now z = 0 then .hatch else .blank :=
  eventually_widen.mpr (a.ok.mono fun _ h r => a.symbol ing h r.rev.isLt)

private theorem port_next :
    b.arrived ∘ (a.scan ing).next =ᶠ[cols l (a.w ing)]
      (fun z => a.port ing z.1 (now z + 1)) := by
  refine eventually_widen.mpr (a.ok.mono fun i h r => ?_)
  simp only [port, Nat.succ_ne_zero, and_false, ↓reduceIte]
  exact congrArg (fun s => b.arrived (i, s))
    (h.next _ (a.inside ing h r.rev.isLt))

private theorem port_source :
    PortEq (cols l (a.w ing)) (b.src ∘ (a.scan ing).call) (fun z => a.port ing z.1 (now z)) := by
  filter_upwards [ADom.tendsto_local_fst.eventually (a.symbol_scan ing),
    (ADom.tendsto_local_reindex (a.scan ing).tend).eventually a.ground.glue] with z he h
  rw [port]
  split
  · rfl
  · rename_i hn
    rw [ite_eq_right hn] at he
    exact h (fun e => symbols_ok.ne (he.symm.trans e))

private theorem tick : Across t.k.M t.q b.cost t.p (fun _ => 1)
    (a.port ing) (lifts t.k.M (a.H ing)) := by
  have hi := idle (t.k.pull (a.view ing)) (a := (a.scan ing).emit)
    ((a.symbol_scan ing).mono fun z hz => by rw [hz]; split; exact .inr rfl; exact .inl rfl)
  have e := a.ground.pass (a.scan ing)
  change (t.k.M.reindex (a.view ing).tend).nom (t.k.η ∘ (a.view ing).map) _ = _ at hi
  rw [act, hi, Units.val_one, one_mul] at e
  exact e.ports (a.port_source ing) (.eventually (a.port_next ing))

private theorem trip :
    Shadows (t.k.M.bench t.q) (fun _ => ing) (bill t.letters.m b.cost)
      (fun i => a.port ing i 0) (fun i => a.port ing i (a.w ing i))
      (bill t.letters.m (t.k.M.w t.p)) (runFlows t.k.M (a.H ing)) := by
  have hs := (a.light ing).short (a.few ing)
  have he : t.k.M.w t.p =O[l] t.k.M.w CG.light :=
    t.k.M.big (t.room.p_le.trans (by norm_num [CG.light]))
  have ht := (a.tick ing).shadows
  change Shadows ((t.k.M.bench t.q) ∘ Sigma.fst) _
    (bill (fun _ => 1) _) _ _ (bill (fun _ => 1) _) _ at ht
  rw [bill_one, bill_one] at ht
  have hp := Shadows.product (B := t.k.M.bench t.q) (a := fun _ => true) (c := b.cost)
    hs he (fun i r => a.port ing i r.rev.val) (by
      simp only [Fin.rev_succ, Fin.rev_castSucc]
      exact ht)
  simp only [Fin.rev_last, Fin.rev_zero, Bool.true_and] at hp
  refine (hp.mono (bill_bound (a.le ing) _)).relax ?_ ?_
  · cases ing
    · exact Eventually.of_forall fun _ => Bool.false_le _
    · exact a.in_pos.mono fun _ hi => by simp [hi]
  · exact ((a.le ing).and a.ground.nonneg).mono fun _ h =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) h.2

def log := vtrunc t.k.M.tensor t.k.trunc (a.w ing) (a.H ing)

theorem weight_log : t.k.M.Weight (-0.0007) (a.log ing) := by
  have hl := (a.few ing).collect (a.light ing)
  have hd : t.k.M.Weight (-0.0013) (a.log ing - collect (a.H ing)) :=
    Model.Weight.vhigher (a.light ing) (a.few ing) t.k.pos
  rw [← sub_add_cancel (a.log ing) (collect (a.H ing))]
  exact (hd.mono (by norm_num)).add (hl.mono (by norm_num [CG.light]))

private theorem travel (B : BCH.Results) :
    Shadows (t.k.M.bench t.q) (fun _ => ing) (bill t.letters.m b.cost)
      (fun i => a.port ing i 0) (fun i => a.port ing i (a.w ing i))
      (bill t.letters.m (t.k.M.w t.p)) (t.k.M.exp (a.log ing)).val :=
  (a.trip ing).replace <|
    ((a.light ing).bch B (a.few ing) t.room.bch).mono (bill_lower t.pos _)

/-! ### Endpoint gauges -/

def enter : Frame D l :=
  t.k.M.exp (-(a.log true)) * t.headFrame t.enterSite

def leave : Frame D l :=
  t.k.M.exp (a.log false) * t.headFrame t.leaveSite

theorem gauge_enter : t.k.M.Gauge a.enter :=
  .mul (.exp ((a.weight_log true).neg.mono (by norm_num))) (t.headGauge _)

theorem gauge_leave : t.k.M.Gauge a.leave :=
  .mul (.exp ((a.weight_log false).mono (by norm_num))) (t.headGauge _)

private theorem enter_eq :
    t.k.M.exp (a.log true) * a.enter = t.headFrame t.enterSite := by
  have hs := (a.weight_log true).small (by norm_num)
  rw [enter, Model.exp_neg hs.complete, mul_inv_cancel_left]

private theorem final_port :
    (fun i => a.port true i (a.w true i)) =ᶠ[l] t.base ∘ t.enterSite.call := by
  filter_upwards [a.in_pos, a.ok, a.endPort] with i hi ho he
  simp only [port, hi.ne', and_false, ↓reduceIte]
  have endTime :
      a.start true i + a.w true i = (a.j i).len := Nat.add_sub_of_le ho.last_lt.le
  rw [site, endTime]
  exact he.symm

private theorem first_port :
    (fun i => a.port false i 0) =ᶠ[l] t.base ∘ t.leaveSite.call :=
  a.startPort.mono fun _ e => e.symm

/-- Run from a departure at last hatch to the state after reset. -/
theorem ingress (B : BCH.Results) :
    Shadows (t.k.M.bench t.q) (fun _ => true) (bill t.letters.m b.cost)
      (framed (fun i => b.src (i, (a.j i).snap (a.j i).last)) a.enter)
      (fun i => t.port i ((t.R i).fwd 0))
      (bill t.letters.m (t.k.M.w t.p)) (1 : Motion D l) := by
  have h := (a.travel true B).ports
    (p' := fun i => b.src (i, (a.j i).snap (a.j i).last)) (q' := t.base ∘ t.enterSite.call)
    (Eventually.of_forall fun _ => rfl) (PortEq.eventually a.final_port)
  exact frame_leg h (Eventually.of_forall fun _ => rfl) a.gauge_enter
    (framed_link t.base t.deck.F t.enterSite.tend) (t.headGauge t.enterSite) a.enter_eq

/-- Run from reset state to an arrival at first hatch. -/
theorem egress (B : BCH.Results) :
    Shadows (t.k.M.bench t.q) (fun _ => false) (bill t.letters.m b.cost)
      (fun i => t.port i 0)
      (framed (fun i => b.arrived (i, (a.j i).snap (a.j i).first)) a.leave)
      (bill t.letters.m (t.k.M.w t.p)) (1 : Motion D l) := by
  have he : ∀ i, a.port false i (a.w false i) = b.arrived (i, (a.j i).snap (a.j i).first) := by
    intro i
    change b.arrived (i, (a.j i).snap (0 + (a.j i).first)) = _
    rw [zero_add]
  have h := (a.travel false B).ports (p' := t.base ∘ t.leaveSite.call)
    (q' := fun i => b.arrived (i, (a.j i).snap (a.j i).first))
    (PortEq.eventually a.first_port) (Eventually.of_forall fun _ => congrFun (he _) _)
  exact frame_leg h (framed_link t.base t.deck.F t.leaveSite.tend) (t.headGauge t.leaveSite)
    (Eventually.of_forall fun _ => rfl) a.gauge_leave rfl

end Cut
end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
