module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Exec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NCReal

/-!
# From macros to strict paths

Compose on the slot level, and expand a macro into a slot path. The expansion
retains direct indexing into any scene, by a division into token number and slot
within token. One compares paths for variations of the inputs also by comparing
expansions of just a scene (a block within the macro), using determinism.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open CB

variable {d : ℕ} {A : Alphabet d} {E : Engine A} {dom dom' : Set (Pairs d ℂ)}
  {b : Boot} {lane : Bool} {off : ℕ}

namespace StrictPath

variable {p q : StrictPath E} {m n : ℕ} {x y z : Lift d ℂ}

protected theorem On.mono (h : p.On dom n x y) (hdom : dom' ⊆ dom) :
    p.On dom' n x y :=
  {h with
    mem := fun _ i _ hz => h.mem _ i _ (hdom hz)
    bound := fun _ i _ hz => h.bound _ i _ (hdom hz)}

theorem On.right (h : p.On dom n x y) (z : Lift d ℂ) (hz : Set.MapsTo z.f dom' dom) :
    (p.right z).On dom' n (x * z) (y * z) where
  length := h.length
  start := congrArg (· * z) h.start
  stop := congrArg (· * z) h.stop
  step _ hi := (congrArg (· * z) (h.step _ hi)).trans (mul_assoc ..)
  mem _ i _ hw := h.mem _ i _ (hz hw)
  bound _ i _ hw := h.bound _ i _ (hz hw)

@[simp] theorem len_append (p q : StrictPath E) : (p.append q).len = p.len + q.len := rfl

theorem loc_append_left (h : p.stop = q.start) {i} (hi : i ≤ p.len) :
    (p.append q).loc i = p.loc i := by
  rcases hi.lt_or_eq with hi | rfl
  · exact ite_eq_left hi
  simpa [append, start, stop] using h.symm

theorem On.append (h : p.On dom m x y) (h' : q.On dom n y z) :
    (p.append q).On dom (m + n) x z := by
  have e := h.stop.trans h'.start.symm
  refine ⟨by rw [len_append, h.length, h'.length],
    (loc_append_left e (Nat.zero_le _)).trans h.start, ?_, ?_, ?_, ?_⟩
  · simpa [StrictPath.stop, StrictPath.append] using h'.stop
  · intro i hi
    rw [len_append] at hi
    by_cases lt : i < p.len
    · rw [loc_append_left e lt]
      simpa only [StrictPath.append, ite_eq_left lt] using h.step i lt
    · simpa only [StrictPath.append, ite_eq_right lt, ite_eq_right (show ¬i + 1 < p.len by omega),
        show i + 1 - p.len = i - p.len + 1 by omega] using h'.step (i - p.len) (by omega)
  · intro i hi
    rw [len_append] at hi
    dsimp only [StrictPath.append]
    split
    · exact h.mem _ ‹_›
    · exact h'.mem _ (by omega)
  · intro i hi
    rw [len_append] at hi
    dsimp only [StrictPath.append]
    split
    · exact h.bound _ (by omega)
    · exact h'.bound _ (by omega)

end StrictPath

namespace Deck

variable {xs ys : List (Op A)}

theorem left (h : Deck E b lane off (xs ++ ys)) : Deck E b lane off xs where
  large := h.large
  fits := h.fits
  room := (show _ ≤ off + (xs ++ ys).length by simp).trans h.room
  decode i hi := by
    simpa only [List.getElem_append_left hi] using h.decode i (hi.trans_le (by simp))

theorem right (h : Deck E b lane off (xs ++ ys)) :
    Deck E b lane (off + xs.length) ys where
  large := h.large
  fits := h.fits
  room := by simpa only [List.length_append, Nat.add_assoc] using h.room
  decode i hi := by
    have he := h.decode (xs.length + i) (by simpa using hi)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at he
    simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using he

/-- Index within a concatenation of uniform blocks. -/
theorem flatMap {α : Type*} {l : List α} {f : α → List (Op A)} {k : ℕ}
    (h : Deck E b lane off (l.flatMap f)) (hf : NC.UniformBlocks l f k)
    (i : ℕ) (hi : i < l.length) :
    Deck E b lane (off + i * k) (f l[i]) := by
  rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi,
    List.flatMap_append, List.flatMap_cons] at h
  have len := (hf.subset (List.take_subset i l)).length
  rw [List.length_take_of_le hi.le] at len
  exact len ▸ h.right.left

end Deck

@[simp] theorem block_append (p q : Plan d) :
    block (A := A) (p ++ q) = block p ++ block q :=
  List.map_append

theorem wrap_lt (h : off < 2 ^ b.width) (lane mem) :
    wrap b lane off mem = ⟨lane, off⟩ := ite_eq_right h.ne

@[simp] theorem wrap_end (b lane mem) :
    wrap b lane (2 ^ b.width) mem = ⟨lane ^^ mem.testBit 0, 0⟩ := ite_eq_left rfl

@[simp] theorem seam_end (b lane) (s : State d) :
    seam E b lane (2 ^ b.width) s = seam E b (lane ^^ s.mem.testBit 0) 0 s := by
  rw [seam, seam, wrap_end, wrap_lt (Nat.two_pow_pos _)]

@[simp] theorem seam_frame (b lane off) (s : State d) (x : Lift d ℂ) :
    seam E b lane off (s.frame x) = seam E b lane off s * x := (mul_assoc ..).symm

@[simp] theorem mouth_frame (b lane off g) (s : State d) (x : Lift d ℂ) :
    mouth E b lane off g (s.frame x) = mouth E b lane off g s * x := (mul_assoc ..).symm

theorem seam_bound (h : E.Valid) (lane off) {s : State d}
    (hs : s.In (E.fmt b.width) dom) {z} (hz : z ∈ dom) :
    ‖(seam E b lane off s).f z‖ ≤ E.C + 1 := by
  let x := s.pose.f z
  have small i : ‖x i‖ ≤ (E.fmt b.width).eps :=
    (norm_le_pi_norm x i).trans (hs.2 _ hz)
  have cen := h.center b (wrap b lane off s.mem) s.mem
  have hc := (norm_nonneg _).trans cen
  rw [seam, Lift.f_mul, Equiv.Perm.mul_apply, Engine.head]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (i | i)
  · rw [place_f_q, add_comm E.C]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_real]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans
        ((small _).trans (Format.eps_le_one _)))
      ((norm_le_pi_norm _ _).trans cen)
  · rw [place_f_p, norm_mul, norm_pow, Complex.norm_ofNat]
    apply le_trans _ (le_add_of_nonneg_left hc)
    rw [← mul_inv_cancel₀ (show (2 : ℝ) ^ (E.a * b.width) ≠ 0 by positivity)]
    exact mul_le_mul
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (h.ecc i)))
      (small _) (norm_nonneg _) (by positivity)

/-! ## Expansion -/

/-- Path for one engine operation. -/
def micro (E : Engine A) (st : CB.Step A) (pose : Lift d ℂ) : StrictPath E where
  len := E.time st.w
  tag := E.tag st
  loc i := E.loc st i * pose

theorem micro_on (h : E.Valid) (hne : dom.Nonempty) {st : CB.Step A} {pose : Lift d ℂ}
    (ok : E.OK st) (valid : ∀ z ∈ dom, E.On st (pose.f z)) :
    (micro E st pose).On dom (E.time st.w) (E.src st * pose) (E.dst st * pose) := by
  have hr z (hz : z ∈ dom) := h.run _ _ ok (valid z hz)
  obtain ⟨z, hz⟩ := hne
  refine
    { length := rfl
      start := congrArg (· * pose) (hr z hz).start
      stop := congrArg (· * pose) (hr z hz).stop
      step := fun _ hi => (congrArg (· * pose) ((hr z hz).step _ hi)).trans (mul_assoc ..)
      mem := fun _ hi y hy => (hr y hy).mem _ hi
      bound := fun _ hi y hy => ((hr y hy).bound _ hi).trans (by simp) }

/-- Path for one gateway, in either physical direction. -/
def gateway (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ) (g : Gateway A)
    (s : State d) : StrictPath E :=
  micro E ⟨b, ⟨lane, off⟩, .inr g, s.mem, 0⟩ s.pose

@[simp] theorem len_gateway (b lane off g s) :
    (gateway E b lane off g s).len = E.time b.width := rfl

theorem gateway_on (h : E.Valid) (hne : dom.Nonempty) {g : Gateway A} {s : State d}
    (deck : Deck E b lane off [.inr g]) (fits : g.Fits (E.fmt b.width))
    (mem : s.mem.size ≤ b.width) (valid : ∀ z ∈ dom, g.Valid (E.fmt b.width) (s.pose.f z)) :
    (gateway E b lane off g s).On dom (E.time b.width)
      (bif A.out g.label then seam E b lane off s else mouth E b lane off g s)
      (bif A.out g.label then mouth E b lane off g s else seam E b lane (off + 1) s) := by
  have ok : E.OK ⟨b, ⟨lane, off⟩, .inr g, s.mem, 0⟩ :=
    ⟨deck.large, deck.fits, deck.room, mem, fits, deck.decode 0 (by simp)⟩
  have r := micro_on (pose := s.pose) h hne ok valid
  simp only [Engine.src, Engine.dst] at r
  cases ho : A.out g.label <;> rw [ho] at r
  · exact r
  · rw [Bool.cond_true, seam, wrap_lt (off := off) deck.room]
    exact r

/-- Path for one token within a tape. -/
def piece (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ)
    (p : Plan d) (t : Tape d) (i : ℕ) : StrictPath E :=
  micro E ⟨b, ⟨lane, off + i⟩, .inl (p[i]?.getD .skip), (t.state i).mem, t.wit i⟩
    (t.state i).pose

variable {p q : Plan d} {t u : Tape d} {s s' : State d}

theorem piece_on (h : E.Valid) (hne : dom.Nonempty)
    (deck : Deck E b lane off (block p))
    (ht : Valid (E.fmt b.width) p dom s s' t)
    (i : ℕ) (hi : i < p.length) :
    (piece E b lane off p t i).On dom (E.time b.width)
      (seam E b lane (off + i) (t.state i))
      (seam E b lane (off + (i + 1)) (t.state (i + 1))) := by
  have lt : off + i < 2 ^ b.width :=
    (Nat.add_lt_add_left hi _).trans_le (by simpa using deck.room)
  have ok : E.OK ⟨b, ⟨lane, off + i⟩, .inl p[i], (t.state i).mem, t.wit i⟩ :=
    ⟨deck.large, deck.fits, lt, (ht.ok i hi.le).1, (ht.step i hi).fits,
      by simpa [block] using deck.decode i (by simpa using hi)⟩
  have r := micro_on (pose := (t.state i).pose) h hne ok (ht.step i hi).valid
  simp only [Engine.src, Engine.dst, CB.Step.w] at r
  rw [mul_assoc, (ht.step i hi).mem, (ht.step i hi).pose] at r
  rw [piece, List.getElem?_eq_getElem hi, seam, wrap_lt lt]
  exact r

/-- Path for a macro with recorded execution. -/
def expand (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ)
    (p : Plan d) (t : Tape d) : StrictPath E where
  len := p.length * E.time b.width
  tag j := (piece E b lane off p t (j / E.time b.width)).tag (j % E.time b.width)
  loc := chain p.length (E.time b.width) (fun i => (piece E b lane off p t i).loc)
    (seam E b lane (off + p.length) (t.state p.length))

@[simp] theorem len_expand (b lane off p t) :
    (expand E b lane off p t).len = p.length * E.time b.width := rfl

theorem expand_on (h : E.Valid) (hne : dom.Nonempty)
    (deck : Deck E b lane off (block p))
    (ht : Valid (E.fmt b.width) p dom s s' t) :
    (expand E b lane off p t).On dom (p.length * E.time b.width)
      (seam E b lane off s)
      (seam E b lane (off + p.length) s') := by
  let boundary i := seam E b lane (off + i) (t.state i)
  let F i := (piece E b lane off p t i).loc
  have pie := piece_on h hne deck ht
  have link i (hi : i < p.length) :
      F i 0 = boundary i ∧ F i (E.time b.width) = boundary (i + 1) :=
    ⟨(pie i hi).start, (pie i hi).stop⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht.start]
    exact chain.start link
  · rw [← ht.stop]
    exact chain.boundary link _ le_rfl
  · intro j hj
    rw [len_expand] at hj
    obtain ⟨hi, hr⟩ := chain.range hj
    refine (chain.next link hj).trans ?_
    dsimp only [expand]
    rw [chain, ite_eq_left hj]
    exact (pie _ hi).step _ hr
  · intro j hj
    rw [len_expand] at hj
    obtain ⟨hi, hr⟩ := chain.range hj
    dsimp only [expand]
    rw [chain, ite_eq_left hj]
    exact (pie _ hi).mem _ hr
  · intro j _ z hz
    dsimp only [expand, chain]
    split
    · rename_i hj
      obtain ⟨hi, hr⟩ := chain.range hj
      exact (pie _ hi).bound _ hr.le z hz
    · exact seam_bound h _ _ (ht.ok _ le_rfl) hz

@[simp] theorem expand_frame (b lane off p t x) :
    expand E b lane off p (t.frame x) = (expand E b lane off p t).right x := by
  unfold StrictPath.right expand
  congr 1
  funext j
  dsimp only [chain]
  split
  · exact (mul_assoc ..).symm
  · exact seam_frame ..

/-- Path for a macro (taking 0 through the domain to select execution). -/
def path (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ)
    (p : Plan d) (s : State d) : StrictPath E :=
  expand E b lane off p (run (E.fmt b.width) p s 0)

@[simp] theorem len_path (b lane off p s) :
    (path E b lane off p s).len = p.length * E.time b.width := rfl

theorem path_on (h : E.Valid) (hzero : 0 ∈ dom)
    (deck : Deck E b lane off (block p))
    (ht : Valid (E.fmt b.width) p dom s s' t) :
    (path E b lane off p s).On dom (p.length * E.time b.width)
      (seam E b lane off s)
      (seam E b lane (off + p.length) s') :=
  expand_on h ⟨_, hzero⟩ deck (ht.run hzero)

/-- Interior slot data in a scene of an expanded macro can be read off from the
expansion of just that scene. This only requires compatibility of the scene's
tape with the full tape on **one common point**. The domain used elsewhere
for the full macro needn't be the domain used for the scene. -/
theorem expand_scene (E : Engine A) (b lane off)
    {f : Format} {r : Plan d} {a a' : State d} {v : Tape d} (hne : dom.Nonempty)
    (full : Valid f (p ++ q ++ r) dom s s' t)
    (pre : Valid f p dom s a u) (scene : Valid f q dom a a' v)
    (j : ℕ) (hj : j < q.length * E.time b.width) :
    let w := expand E b lane off (p ++ q ++ r) t
    let y := expand E b lane (off + p.length) q v
    let i := p.length * E.time b.width + j
    w.tag i = y.tag j ∧ w.loc i = y.loc j := by
  have agree : (t.shift p.length).Agree v q.length := by
    have left := full.left.left
    have right := full.left.right
    rw [left.dst_eq pre hne] at right
    exact right.agree scene hne
  have piece_eq i (hi : i < q.length) :
      piece E b lane off (p ++ q ++ r) t (p.length + i) =
        piece E b lane (off + p.length) q v i := by
    rw [piece, piece, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right p.length i),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi]
    have hs := agree.state i hi.le
    have hw := agree.wit i hi
    dsimp only [Tape.shift] at hs hw
    rw [hs, hw, Nat.add_assoc]
  have hi : p.length * E.time b.width + j < (p ++ q ++ r).length * E.time b.width := by
    simp only [List.length_append, Nat.add_mul]
    omega
  obtain ⟨hq, hr⟩ := chain.range hj
  have pos := Nat.zero_le _ |>.trans_lt hr
  dsimp only [expand, chain]
  rw [ite_eq_left hi, ite_eq_left hj, Nat.mul_comm p.length, Nat.mul_add_div pos,
    Nat.mul_add_mod, piece_eq _ hq]
  exact ⟨rfl, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

end
end

/-!
## Prediction of strict paths

`RunsPath` puts NC cost on path length; the path data proper may use
any mode. For macro paths we get the bound in rate mode, adding an
overhead proportional to the width when expanding from tokens to slots.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open Filter NC CB

variable {α β : Type} {C : Ctx α} {D : Ctx β} {k : β → α} {m m' : NC.Mode}
variable {d : ℕ} {A : Alphabet d} {E : Engine A}

@[nc] theorem index_block {p : α → Plan d} (h : Index m C p) :
    Index m C (fun a => block (A := A) (p a)) := by
  unfold block
  nc

namespace RunsPath

variable {p q : α → StrictPath E}

@[nc_forward] theorem lift (h : RunsPath m C p) (e : Ext C D k) :
    RunsPath m D (fun b => p (k b)) :=
  ⟨h.len.lift e, fun e' => h.tag (e.trans e'), fun e' => h.loc (e.trans e')⟩

theorem on (h : RunsPath m C p) (v : Set α) : RunsPath m (C.on v) p :=
  h.lift (Ext.on C v)

theorem mono (h : RunsPath m C p) (he : Below m m') :
    RunsPath m' C p :=
  ⟨h.len, fun e _ hi hb => he.runs (h.tag e hi hb),
    fun e _ hi hb => (h.loc e hi hb).mono he⟩

@[nc_via] theorem up (h : RunsPath .nc C p) :
    RunsPath m C p := h.mono (Below.nc _)

theorem congr (h : RunsPath m C p) (he : p =ᶠ[C.l] q) :
    RunsPath m C q where
  len := h.len.congr (he.mono fun _ => congrArg _)
  tag e i hi hb := by
    have he := e.tendsto.eventually he
    exact (h.tag e hi ((he.and hb).mono fun _ h =>
      h.2.trans_eq (congrArg _ h.1.symm))).congr
        (he.mono fun b => congrArg (fun x : StrictPath E => x.tag (i b)))
  loc e i hi hb := by
    have he := e.tendsto.eventually he
    exact (h.loc e hi ((he.and hb).mono fun _ h =>
      h.2.trans_eq (congrArg _ h.1.symm))).congr
        (he.mono fun b => congrArg (fun x : StrictPath E => x.loc (i b)))

@[nc] theorem tag_at (h : RunsPath m C p) {i} (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a < (p a).len) :
    Runs m C (fun a => (p a).tag (i a)) :=
  h.tag (Ext.refl C) hi hb

@[nc] theorem loc_at (h : RunsPath m C p) {i} (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a ≤ (p a).len) :
    RunsLift m C (fun a => (p a).loc (i a)) :=
  h.loc (Ext.refl C) hi hb

@[nc] theorem start (h : RunsPath m C p) :
    RunsLift m C (fun a => (p a).start) :=
  h.loc_at (Runs.const 0) (Eventually.of_forall fun _ => Nat.zero_le _)

@[nc] theorem stop (h : RunsPath m C p) :
    RunsLift m C (fun a => (p a).stop) :=
  h.loc_at h.len (Eventually.of_forall fun _ => le_rfl)

@[nc] theorem append (h : RunsPath m C p) (h' : RunsPath m C q) :
    RunsPath m C (fun a => (p a).append (q a)) where
  len := h.len.add h'.len
  tag := by
    intro β D k e i hi hb
    have hl := h.len.lift e
    dsimp only [StrictPath.append]
    refine Runs.ite_on (hi.lt hl).up
      (h.tag (e.trans (Ext.on D _)) (hi.on _) D.mem_on)
      (h'.tag (e.trans (Ext.on D _)) ((hi.sub hl).on _) ?_)
    exact D.eventually_on.mpr (hb.mono fun _ h h' =>
      Nat.sub_lt_left_of_lt_add (le_of_not_gt h') h)
  loc := by
    intro β D k e i hi hb
    have hl := h.len.lift e
    dsimp only [StrictPath.append]
    refine RunsLift.ite_on (hi.lt hl).up
      (h.loc (e.trans (Ext.on D _)) (hi.on _) (D.mem_on.mono fun _ h => h.le))
      (h'.loc (e.trans (Ext.on D _)) ((hi.sub hl).on _) ?_)
    exact D.eventually_on.mpr (hb.mono fun _ h _ => Nat.sub_le_iff_le_add'.mpr h)

@[nc] theorem right (h : RunsPath m C p) {x} (hx : RunsLift m C x) :
    RunsPath m C (fun a => (p a).right (x a)) :=
  ⟨h.len, h.tag, fun e _ hi hb => (h.loc e hi hb).mul (hx.lift e)⟩

theorem cases_mode {r : α → Prop} (hr : Runs m C r)
    (hl : Runs .nc C (fun a => (p a).len))
    (ht : RunsPath m (C.on {a | r a}) p)
    (hf : RunsPath m (C.on {a | ¬ r a}) p) :
    RunsPath m C p where
  len := hl
  tag e _ hi hb := Runs.cases (hr.lift e)
    (ht.tag (onPre e r) (hi.on _) (hb.filter_mono inf_le_left))
    (hf.tag (onPre e _) (hi.on _) (hb.filter_mono inf_le_left))
  loc e _ hi hb := RunsLift.cases (hr.lift e)
    (ht.loc (onPre e r) (hi.on _) (hb.filter_mono inf_le_left))
    (hf.loc (onPre e _) (hi.on _) (hb.filter_mono inf_le_left))

theorem cases {r : α → Prop} (hr : Runs .nc C r)
    (ht : RunsPath m (C.on {a | r a}) p)
    (hf : RunsPath m (C.on {a | ¬ r a}) p) :
    RunsPath m C p :=
  cases_mode hr.up (hr.cases ht.len hf.len) ht hf

@[nc] theorem ite {r : α → Prop} [DecidablePred r] (hr : Runs .nc C r)
    (ht : RunsPath m C p) (hf : RunsPath m C q) :
    RunsPath m C (fun a => if r a then p a else q a) :=
  cases hr ((ht.on _).congr (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    ((hf.on _).congr (C.mem_on.mono fun _ h => (ite_eq_right h).symm))

end RunsPath

variable {r ν : ℝ}

private theorem overhead (E : Engine A) (r : ℝ) (hν : 0 ≤ ν) :
    Below (.rate r) (.rate (r + E.K * ν)) :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hν)

theorem runs_micro (H : E.Spec) (hr : 0 ≤ r) (hν : 0 ≤ ν)
    {st : α → CB.Step A} (hs : Runs (.rate r) C st)
    (hw : Runs .nc C (fun a => (st a).w))
    (bw : RateBound C.l C.n ν (fun a => (st a).w))
    {pose} (hp : RunsLift (.rate r) C pose) :
    RunsPath (.rate (r + E.K * ν)) C (fun a => micro E (st a) (pose a)) :=
  ⟨H.runs_time hw bw.poly,
    fun e _ hi _ => (H.runs_loc hr hν (hs.lift e) hi.up (e.rate bw)).1,
    fun e _ hi _ => (H.runs_loc hr hν (hs.lift e) hi.up (e.rate bw)).2.mul
      ((hp.lift e).mono (overhead E r hν))⟩

variable {b : α → Boot} {lane : α → Bool} {off : α → ℕ} {s : α → State d}

theorem runs_gateway (H : E.Spec) (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hb : Runs .nc C b)
    (bw : RateBound C.l C.n ν (fun a => (b a).width))
    (hl : Runs (.rate r) C lane)
    (ho : Runs (.rate r) C off)
    {g} (hg : Runs (.rate r) C g)
    (hs : RunsState (.rate r) C s) :
    RunsPath (.rate (r + E.K * ν)) C
      (fun a => gateway E (b a) (lane a) (off a) (g a) (s a)) :=
  runs_micro H hr hν (by nc) (Boot.runs_width hb) bw hs.pose

@[nc] theorem runs_wrap (hb : Runs m C b)
    (hl : Runs m C lane) (ho : Runs m C off)
    {mem} (hm : Runs m C mem)
    (poly : C.Poly (fun a => (b a).width)) :
    Runs m C (fun a => wrap (b a) (lane a) (off a) (mem a)) := by
  unfold wrap
  nc

/-- Flatten a loop of paths, using a specified endpoint. -/
theorem RunsPath.chain {n k : α → ℕ} {piece : α → ℕ → StrictPath E}
    (hn : Runs .nc C n) (hk : Runs .nc C k)
    (hl : ∀ a i, (piece a i).len = k a)
    (hp : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ b in D.l, i b < n (p b)) →
      RunsPath m D (fun b => piece (p b) (i b)))
    {last} (hz : RunsLift m C last) :
    RunsPath m C (E := E) (fun a =>
      ⟨n a * k a, fun j => (piece a (j / k a)).tag (j % k a),
        chain (n a) (k a) (fun i => (piece a i).loc) (last a)⟩) where
  len := hn.mul hk
  tag e _ hj hb :=
    (hp e (hj.div (hk.lift e)) (hb.mono fun _ h => (Macro.chain.range h).1)).tag_at
      (hj.mod (hk.lift e)) (hb.mono fun _ h => (Macro.chain.range h).2.trans_eq (hl _ _).symm)
  loc := by
    intro β D p e j hj _
    have hk := hk.lift e
    let v := {b | j b < n (p b) * k (p b)}
    have hv : ∀ᶠ b in (D.on v).l, j b < n (p b) * k (p b) := D.mem_on
    have hi := hp (e.trans (Ext.on D v)) ((hj.div hk).on _)
      (hv.mono fun _ h => (Macro.chain.range h).1)
    exact RunsLift.ite_on (hj.lt ((hn.lift e).mul hk)).up
      (hi.loc_at ((hj.mod hk).on _)
        (hv.mono fun _ h => (Macro.chain.range h).2.le.trans_eq (hl _ _).symm))
      ((hz.lift e).on _)

variable {f : α → Format} {dom : α → Set (Pairs d ℂ)}
  {p : α → Plan d} {s' : α → State d} {t : α → Tape d}

/-- Expansion with endpoint pose available. -/
theorem runs_expand_of_stop (H : E.Spec) (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hb : Runs .nc C b)
    (bw : RateBound C.l C.n ν (fun a => (b a).width))
    (hl : Runs (.rate r) C lane)
    (ho : Runs (.rate r) C off)
    (hp : Index (.rate r) C p)
    (ht : Cert (.rate r) C f p dom s s' t)
    (hz : RunsLift (.rate r) C
      (fun a => seam E (b a) (lane a) (off a + (p a).length) ((t a).state (p a).length))) :
    RunsPath (.rate (r + E.K * ν)) C
      (fun a => expand E (b a) (lane a) (off a) (p a) (t a)) := by
  refine RunsPath.chain hp.length (H.runs_time (Boot.runs_width hb) bw.poly)
    (piece := fun a => piece E (b a) (lane a) (off a) (p a) (t a))
    (fun _ _ => rfl) ?_ (hz.mono (overhead E r hν))
  intro β D k e i hi hbnd
  have hs := ht.state e hi (hbnd.mono fun _ => Nat.le_of_lt)
  have hw := ht.wit e hi hbnd
  have hg := hp.query e hi
  exact runs_micro H hr hν (by nc) (Boot.runs_width (hb.lift e)) (e.rate bw) hs.pose

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

/-!
## Macro expansion theorem, prediction part

A plan executable at mode r (including prediction of its intermediates)
gives prediction throughout its expansion with a modest overhead,
proportional to header width and independent of plan length.

For the mathematical part (validity, placements) see `Macro.path_on`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open Filter NC CB

variable {α : Type} {C : Ctx α} {m : NC.Mode} {r ν : ℝ}
variable {d : ℕ} {A : Alphabet d} {E : Engine A}
variable {b : α → Boot} {lane : α → Bool} {off : α → ℕ} {s : α → State d}

@[nc] theorem runs_seam (H : E.Spec) (hb : Runs m C b)
    (bw : C.Poly (fun a => (b a).width))
    (hl : Runs m C lane) (ho : Runs m C off) (hs : RunsState m C s) :
    RunsLift m C (fun a => seam E (b a) (lane a) (off a) (s a)) := by
  unfold seam
  nc

@[nc] theorem runs_mouth {g : α → Gateway A}
    (H : E.Spec) (hb : Runs m C b) (bw : C.Poly (fun a => (b a).width))
    (hl : Runs m C lane) (ho : Runs m C off) (hg : Runs m C g)
    (bm : C.Poly (fun a => (g a).mag)) (bs : C.Poly (fun a => (g a).slide))
    (hs : RunsState m C s) :
    RunsLift m C (fun a => mouth E (b a) (lane a) (off a) (g a) (s a)) := by
  unfold mouth
  nc

variable {f : α → Format} {dom : α → Set (Pairs d ℂ)}
  {p : α → Plan d} {s' : α → State d} {t : α → Tape d}

section
variable (H : E.Spec) (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hb : Runs .nc C b) (bw : RateBound C.l C.n ν (fun a => (b a).width))
    (hl : Runs (.rate r) C lane) (ho : Runs (.rate r) C off)
    (hp : Index (.rate r) C p)
include H hr hν hb bw hl ho hp

theorem runs_expand (ht : Cert (.rate r) C f p dom s s' t) :
    RunsPath (.rate (r + E.K * ν)) C
      (fun a => expand E (b a) (lane a) (off a) (p a) (t a)) :=
  runs_expand_of_stop H hr hν hb bw hl ho hp ht
    (runs_seam H hb.up bw.poly hl (ho.add hp.length.up)
      (ht.state (Ext.refl C) ht.length (.of_forall fun _ => le_rfl)))

theorem runs_path (h : Exec (.rate r) C (fun a => E.fmt (b a).width) p dom s s')
    (hz : ∀ᶠ a in C.l, 0 ∈ dom a) :
    RunsPath (.rate (r + E.K * ν)) C
      (fun a => path E (b a) (lane a) (off a) (p a) (s a)) :=
  runs_expand H hr hν hb bw hl ho hp (h.run hz)

end

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro
