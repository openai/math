module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Route
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonRate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Universal
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Static tablet queries

The oracle supplied to `Assembler` interleaves public data, caller memory
(with the target blanked), and the readable stacks. We can present
any of its bits to the shuttle by a public plan. This will enable
both compilation and replay.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Query
open CB Macro NC Filter

abbrev Port (d : ℕ) := Bool ⊕ Axis d

variable {d : ℕ}

def payload (x t : ℕ) (l : Lens d) (mem : ℕ) (s : Stacks d) : Port d → ℕ
  | .inl false => code (x, t, l)
  | .inl true => mem
  | .inr a => s a

def oracle (x t : ℕ) (l : Lens d) (mem : ℕ) (s : Stacks d) :=
  code (payload x t l mem s)

def bits (K : Knobs) (n x t : ℕ) (l : Lens d) :=
  Nat.card (Port d) * max (code (x, t, l)).size (max (cap K n) (b * n))

def port (d i : ℕ) : Port d :=
  (Finite.equivFin (Port d)).symm ⟨_, Nat.mod_lt i Nat.card_pos⟩

lemma testBit (x t) (l : Lens d) (mem s i) :
    (oracle x t l mem s).testBit i =
      (payload x t l mem s (port d i)).testBit (i / Nat.card (Port d)) :=
  (testBit_weavePi ..).trans (dite_eq_left (Nat.mod_lt i Nat.card_pos))

variable {K : Knobs}

lemma oracle_fits {n t} {l : Lens d} {mem s}
    (h : ValidQ K n t l mem s) (x) :
    (oracle x t l (blank t mem) s).size ≤ bits K n x t l := by
  apply size_weavePi_le
  rintro ((_ | _) | a)
  · exact le_max_left ..
  · exact le_max_of_le_right (le_max_of_le_left ((size_blank ..).trans h.memory))
  · exact le_max_of_le_right (le_max_of_le_right
      ((h.fits a).trans (Nat.mul_le_mul_left _ (h.heights a))))

variable {α : Type} {C : Ctx α} {m : NC.Mode}
  {n x t init mem : α → ℕ} {l : α → Lens d} {s : α → Stacks d}

@[nc] lemma runs_oracle (hx : Runs m C x) (ht : Runs m C t) (hl : Runs m C l)
    (hm : Runs m C mem) (hs : Runs m C s) :
    Runs m C (fun a => oracle (x a) (t a) (l a) (mem a) (s a)) := by
  refine Runs.encode (Runs.pi ?_)
  rintro ((_ | _) | _) <;> simp only [payload] <;> nc

@[nc] lemma runs_port {i} (hi : Runs m C i) : Runs m C (fun a => port d (i a)) :=
  Runs.finite (Runs.finMk (hi.mod (.const _))) _

@[nc] lemma runs_bits (K : Knobs)
    (hn : Runs m C n) (hx : Runs m C x) (ht : Runs m C t) (hl : Runs m C l) :
    Runs m C (fun a => bits K (n a) (x a) (t a) (l a)) := by unfold bits; nc

lemma small_oracle {f : Filter α} (hx : IsPoly f n (fun a => (x a).size))
    (valid : ∀ᶠ a in f, ValidQ K (n a) (t a) (l a) (mem a) (s a)) :
    IsPoly f n (fun a => (oracle (x a) (t a) (l a) (blank (t a) (mem a)) (s a)).size) := by
  have ht : IsPoly f n t := (poly_cap K .self).mono (valid.mono fun _ h => h.target.le)
  have hl : IsPoly f n (fun a => (code (l a)).size) := IsPoly.pi fun i =>
    (IsPoly.self.mono (valid.mono fun _ h => h.heights i)).size
  have hp : IsPoly f n (fun a => (code (x a, t a, l a)).size) :=
    hx.weave (ht.size.weave hl)
  have hb : IsPoly f n (fun a => bits K (n a) (x a) (t a) (l a)) := by unfold bits; nc
  exact hb.mono (valid.mono fun _ h => oracle_fits h _)

/-! ## Read plans -/

def localGate (K : Knobs) (n x t : ℕ) (l : Lens d) (sh j : ℕ) (memory : Bool) : Rev.Gate :=
  ⟨sh, if memory then
      (if j < cap K n ∧ j ≠ t then .bit j else .const false)
    else .const ((code (x, t, l)).testBit j), .const true⟩

structure AtRead (K : Knobs) (n t : ℕ) (l : Lens d) (init : ℕ) (s : Stacks d)
    (sh mem : ℕ) : Prop where
  valid : ValidQ K n t l init s
  pos : cap K n ≤ sh
  room : sh < limit K n
  size : mem.size ≤ sh
  agree (i : ℕ) : i < cap K n → i ≠ t → mem.testBit i = init.testBit i

lemma local_fits {n sh} (x t) (l : Lens d) (h : sh < K.width n) (j flag) :
    (localGate K n x t l sh j flag).Fits (K.width n) := by
  refine ⟨h, ?_, trivial⟩
  dsimp only [localGate]
  split
  · split
    · rename_i hj
      exact hj.1.trans_le (cap_le_width ..)
    · trivial
  · trivial

lemma local_ctrl {n t} {l : Lens d} {init s sh mem}
    (h : AtRead K n t l init s sh mem) (x j flag) :
    (localGate K n x t l sh j flag).ctrl mem =
      (payload x t l (blank t init) s (.inl flag)).testBit j := by
  cases flag
  · simp [localGate, payload, Rev.Gate.ctrl, Rev.Wire.read]
  · rw [payload, testBit_blank, Rev.Gate.ctrl]
    simp only [localGate, ↓reduceIte]
    split
    · rename_i hj
      have : j ≠ sh := (hj.1.trans_le h.pos).ne
      simp [this, hj.2, Rev.Wire.read, h.agree _ hj.1 hj.2]
    · rename_i hj
      simp only [Rev.Wire.read, Bool.and_false, Bool.false_and]
      split
      · rfl
      · exact (testBit_of_size_le (h.valid.memory.trans (not_lt.mp (fun he =>
          hj ⟨he, by assumption⟩)))).symm

variable {A : Alphabet d} {E : Engine A} (T : Kit E K)

def pick (n x t : ℕ) (l : Lens d) (sh j : ℕ) : Port d → Plan d
  | .inl flag => [.gate (localGate K n x t l sh j flag)]
  | .inr a => if j < b * l a then T.readBit n a j sh else []

def read (n x t : ℕ) (l : Lens d) (sh i : ℕ) :=
  pick T n x t l sh (i / Nat.card (Port d)) (port d i)

lemma length_pick {n} (x t) {l : Lens d} (hl : ∀ a, l a ≤ n) (sh j p) :
    (pick T n x t l sh j p).length ≤ T.readLen n := by
  cases p
  · exact Nat.succ_pos _
  · rw [pick]
    split
    · rename_i hj
      exact T.length_readBit _ (hj.trans_le (Nat.mul_le_mul_left _ (hl _))) _
    · exact Nat.zero_le _

lemma length_read {n} (x t) {l : Lens d} (hl : ∀ a, l a ≤ n) (sh i) :
    (read T n x t l sh i).length ≤ T.readLen n :=
  length_pick T _ _ hl _ _ _

variable {sh i j : α → ℕ}

@[nc] lemma runs_localGate (K : Knobs)
    (hn : Runs m C n) (hx : Runs m C x) (ht : Runs m C t) (hl : Runs m C l)
    (hsh : Runs m C sh) (hj : Runs m C j) (flag) :
    Runs m C (fun a => localGate K (n a) (x a) (t a) (l a) (sh a) (j a) flag) := by
  unfold localGate; nc

variable (hn : Large C n) (hx : Runs .nc C x) (ht : Runs .nc C t)
  (hl : Runs .nc C l) (hsh : Runs .nc C sh)

include hn hx ht hl hsh in
@[nc] lemma index_read (hi : Runs .nc C i) :
    Index .nc C (fun a => read T (n a) (x a) (t a) (l a) (sh a) (i a)) := by
  apply Index.finite_bind (runs_port hi)
  rintro (_ | _) <;> simp only [pick] <;> nc

/-! ## Execution -/

include T hn in
lemma placed_in (ok : ∀ᶠ a in C.l, (mem a).size ≤ K.width (n a)) :
    ∀ᶠ a in C.l, State.In ⟨mem a, place K (n a) (l a) (s a)⟩
      (fmt E K (n a)) (box K (n a) (l a)) := by
  filter_upwards [ok, hn.eventually (T.ready.tablet_eps 1)] with a h he
  rw [one_mul] at he
  exact ⟨h, fun z hz => (place_le _ _ _ _ hz).trans he⟩

include hn hl in
lemma runs_placed (K : Knobs) (hm : Runs m C mem) (hs : Runs m C s)
    (short : ∀ᶠ a in C.l, ∀ c, l a c ≤ n a) :
    RunsState m C (fun a => ⟨mem a, place K (n a) (l a) (s a)⟩) :=
  ⟨hm, runs_place K hn.runs hn.poly hl.up
    (fun c => hn.poly.mono (short.mono fun _ h => h c)) hs⟩

variable (hm : Runs m C mem) (hs : Runs m C s)
  (ok : ∀ᶠ a in C.l, AtRead K (n a) (t a) (l a) (init a) (s a) (sh a) (mem a))

include hn hx ht hl hsh hm hs ok

lemma exec_pick (hj : Runs .nc C j) (p : Port d) :
    Exec m C (fun a => fmt E K (n a))
      (fun a => pick T (n a) (x a) (t a) (l a) (sh a) (j a) p)
      (fun a => box K (n a) (l a))
      (fun a => ⟨mem a, place K (n a) (l a) (s a)⟩)
      (fun a => State.toggle ⟨mem a, place K (n a) (l a) (s a)⟩ (sh a)
        ((payload (x a) (t a) (l a) (blank (t a) (init a)) (s a) p).testBit (j a))) := by
  have hrun := runs_placed hn hl K hm hs (ok.mono fun _ h => h.valid.heights)
  have hw := ok.mono fun _ h => h.room.trans_le limit_le
  have hin := placed_in T hn (s := s) (l := l)
    ((ok.and hw).mono fun _ h => h.1.size.trans h.2.le)
  cases p with
  | inl flag =>
    refine (Exec.gate hrun (runs_localGate _ hn.runs hx ht hl hsh hj flag).up
      (K.poly_width hn.poly) (hin.and (hw.mono fun _ h => local_fits _ _ _ h _ _))).dst ?_
    filter_upwards [ok] with a h
    rw [Rev.Gate.act, local_ctrl h]
    rfl
  | inr c =>
    simp only [pick, payload]
    apply Exec.ite_on (by nc)
    · refine T.exec_readBit (hn.lift (.on _ _)) (.const c) (hj.on _) (hsh.up.on _)
        (hl.up.on _) (hs.on _) (hm.on _) (C.eventually_on.mpr ?_)
      filter_upwards [ok] with a h hj'
      exact ⟨hj', h.valid.heights, h.size.trans h.room.le, h.room⟩
    · refine ((Exec.nil hrun hin).on _).dst (C.eventually_on.mpr ?_)
      filter_upwards [ok] with a h hj'
      rw [testBit_of_size_le ((h.valid.fits c).trans (not_lt.mp hj'))]
      rfl

lemma exec_read (hi : Runs .nc C i) :
    Exec m C (fun a => fmt E K (n a))
      (fun a => read T (n a) (x a) (t a) (l a) (sh a) (i a))
      (fun a => box K (n a) (l a))
      (fun a => ⟨mem a, place K (n a) (l a) (s a)⟩)
      (fun a => State.toggle ⟨mem a, place K (n a) (l a) (s a)⟩ (sh a)
        ((oracle (x a) (t a) (l a) (blank (t a) (init a)) (s a)).testBit (i a))) := by
  refine Exec.finite_cases (runs_port (d := d) hi) (fun p => ?_)
  refine ((exec_pick T hn hx ht hl hsh hm hs ok (hi.div (.const (Nat.card (Port d)))) p).on _).congr
    (C.eventually_on.mpr (.of_forall fun a (he : port d (i a) = p) => ?_))
  rw [testBit, ← he]
  exact ⟨rfl, rfl, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Query

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.RateBound

open Filter
variable {α : Type} {f : Filter α} {n x y : α → ℕ} {r s : ℝ}

lemma eventually_le_ceil_cd (h : RateBound f n r x)
    (hn : Tendsto n f atTop) (hrs : r < s) :
    ∀ᶠ a in f, x a ≤ ⌈s * n a⌉₊ :=
  (h.eventually_lt_mul hn hrs).mono fun _ ha =>
    Nat.cast_le.mp (ha.le.trans (Nat.le_ceil _))

lemma eventually_le_pow_cd (h : RateBound f n r (fun a => (x a).size))
    (hn : Tendsto n f atTop) (hrs : r < s) :
    ∀ᶠ a in f, x a ≤ 2 ^ ⌈s * n a⌉₊ :=
  (h.eventually_le_ceil_cd hn hrs).mono fun _ ha => (Nat.size_le.mp ha).le

lemma size_mul_poly_cd (h : RateBound f n r (fun a => (x a).size)) (hy : IsPoly f n y) :
    RateBound f n r (fun a => (x a * y a).size) := by
  simpa only [_root_.add_zero] using h.size_mul hy.size_polylog.rate

lemma size_poly_mul_cd (h : RateBound f n r (fun a => (y a).size)) (hx : IsPoly f n x) :
    RateBound f n r (fun a => (x a * y a).size) := by
  simpa only [zero_add] using hx.size_polylog.rate.size_mul h

lemma size_add_poly_cd (h : RateBound f n r (fun a => (x a).size)) (hy : IsPoly f n y)
    (hr : 0 ≤ r) : RateBound f n r (fun a => (x a + y a).size) :=
  h.size_add (hy.size_polylog.rate.of_le hr)

end OAI.MathematicalPhysics.NewtonianGravity.NC.RateBound

/-! ## Assembling queries -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Query
open CB Macro NC Filter

variable {d : ℕ} {A : Alphabet d} {E : Engine A}
  {K : Knobs} (T : Kit E K) {U : Machine} (R : Assembler U)

def alloc (K : Knobs) (n : ℕ) := ⌈K.lo 32990 * n⌉₊

def addr (K : Knobs) (n : ℕ) :=
  cap K n + R.K * (alloc K n + 1) + 1

def request (n p x t : ℕ) (l : Lens d) : Request :=
  ⟨alloc K n, n, 0, p, t, cap K n, bits K n x t l, T.readLen n⟩

def returns (U : Machine) (K : Knobs) (n p x t : ℕ) (l : Lens d)
    (mem : ℕ) (s : Stacks d) (bit : Bool) : Prop :=
  U.Halts (oracle x t l mem s).testBit (alloc K n) Set.univ (U.init n 0 p) bit

def query (n p x t : ℕ) (l : Lens d) : Plan d :=
  fit (qLen K n) .skip (R.asm (request T n p x t l) (read T n x t l (addr R K n)))

structure Rates (K : Knobs) : Prop where
  prog : ∃ c, U.Universal c ∧ c * K.lo 32995 < K.lo 32990
  room : 3 * (R.K * K.lo 32990) < K.ν
  time : R.K * K.lo 32990 < K.lo 32970
  cost : R.cost * K.lo 32990 ≤ K.lo 32900

lemma eventually_rates {c} (h : U.Universal c) :
    ∀ᶠ K in hierarchy, Rates R K := by
  have he : ∀ᶠ (K : Knobs) in hierarchy,
      c * K.lo 32995 < K.lo 32990 ∧
      3 * (R.K * K.lo 32990) < K.ν ∧
      R.K * K.lo 32990 < K.lo 32970 ∧
      R.cost * K.lo 32990 ≤ K.lo 32900 := by knobs
  filter_upwards [he] with K ⟨hp, hr, ht, hc⟩
  exact ⟨⟨c, h, hp⟩, hr, ht, hc⟩

variable {α : Type} {n : α → ℕ} {f : Filter α}

lemma rate_alloc (K : Knobs) :
    RateBound f n (K.lo 32990) (fun a => alloc K (n a)) :=
  RateBound.ceil_mul (by positivity)

lemma rate_work (K : Knobs) :
    RateBound f n (R.K * K.lo 32990) (fun a => R.K * (alloc K (n a) + 1)) :=
  ((rate_alloc K).add_zero (.const _)).nsmul _

variable {R} (rates : Rates R K)

include rates in
lemma addr_lt : ∀ᶠ i in atTop, addr R K i < limit K i := by
  have h := ((rate_work R K (f := atTop) (n := fun i => i)).add_zero (.const (b + 2))).nsmul 3
  rw [Nat.cast_ofNat] at h
  filter_upwards [h.eventually_le_ceil_cd tendsto_id rates.room] with i hi
  change _ ≤ K.width i at hi
  rw [addr, cap, limit]
  omega

include rates in
lemma length_le : ∀ᶠ i in atTop,
    2 ^ (R.K * (alloc K i + 1)) * (4 * T.readLen i + 7) ≤ qLen K i := by
  apply RateBound.eventually_le_pow_cd _ (n := fun i => i) tendsto_id rates.time
  exact (rate_work R K).size_two_pow.size_mul_poly_cd (by nc)

variable {p x t mem : α → ℕ} {l : α → Lens d} {s : α → Stacks d} {bit : α → Bool}

include rates in
lemma compile
    (hn : Tendsto n f atTop) (hx : IsPoly f n (fun i => (x i).size))
    (valid : ∀ᶠ i in f, ValidQ K (n i) (t i) (l i) (mem i) (s i))
    (easy : ∀ C : Ctx α, C.n = n → C.l = f →
      Runs .nc C x → Runs .nc C t → Runs .nc C l →
      Runs .nc C (fun i => blank (t i) (mem i)) → Runs .nc C s →
      Runs (.rate (K.lo 32995)) C bit) :
    ∃ p : ℕ, ∀ᶠ i in f, returns U K (n i) p (x i) (t i) (l i)
      (blank (t i) (mem i)) (s i) (bit i) := by
  let C : Ctx α := ⟨n, f, _, small_oracle hx valid⟩
  have hor : Runs .nc C
      (fun i => payload (x i) (t i) (l i) (blank (t i) (mem i)) (s i)) :=
    .of_encode .inp
  have hp : Runs .nc C (fun i => (x i, t i, l i)) :=
    .of_encode (hor.eval (.inl false))
  have hb := easy C rfl rfl hp.fst hp.snd.fst hp.snd.snd
    (hor.eval (.inl true)) (.pi fun a => hor.eval (.inr a))
  obtain ⟨c, hu, hc⟩ := rates.prog
  obtain ⟨p, _, _, hw, hh⟩ := hb.universal_pad hu (IsPoly.const 1)
  rw [max_eq_right (K.lo_pos _).le] at hw
  refine ⟨p, ?_⟩
  filter_upwards [hh, hw.eventually_le_ceil_cd hn hc] with i halt fit
  specialize halt 0 (Nat.zero_lt_succ _)
  rw [show (code (bit i)).testBit 0 = bit i by cases bit i <;> rfl] at halt
  exact halt.mono fit (Set.subset_univ _)

variable {C : Ctx α} (hn : Large C n)
  (hp : Runs .nc C p) (hx : Runs .nc C x) (ht : Runs .nc C t) (hl : Runs .nc C l)

include hn

lemma rate_ctx (K : Knobs) :
    RateBound C.l C.n (K.lo 32990) (fun a => alloc K (n a)) := by
  rw [← hn.eq]
  exact rate_alloc K

@[nc] lemma runs_alloc (K : Knobs) :
    Runs .nc C (fun a => alloc K (n a)) := by unfold alloc; nc

@[nc] lemma runs_addr (R : Assembler U) (K : Knobs) :
    Runs .nc C (fun a => addr R K (n a)) := by unfold addr; nc

include hp hx ht hl

lemma pub :
    Request.Public C (fun a => request T (n a) (p a) (x a) (t a) (l a)) := by
  constructor <;> dsimp only [request] <;> nc

lemma index (R : Assembler U) :
    Index .nc C (fun a => query T R (n a) (p a) (x a) (t a) (l a)) :=
  (R.index (pub T hn hp hx ht hl) (rate_ctx hn K).poly
    (fun _ _ _ _ => by nc)).fit (by nc) (.const _)

include rates

lemma exec {r r' : ℝ}
    (budget : r + K.lo 32900 ≤ r') (hr : 0 ≤ r)
    (hm : Runs (.rate r) C mem) (hs : Runs (.rate r) C s)
    (ok : ∀ᶠ a in C.l, ValidQ K (n a) (t a) (l a) (mem a) (s a) ∧
      returns U K (n a) (p a) (x a) (t a) (l a)
        (blank (t a) (mem a)) (s a) (bit a)) :
    Exec (.rate r') C (fun a => fmt E K (n a))
      (fun a => query T R (n a) (p a) (x a) (t a) (l a))
      (fun a => box K (n a) (l a))
      (fun a => ⟨mem a, place K (n a) (l a) (s a)⟩)
      (fun a => ⟨Rev.toggle (mem a) (t a) (bit a), place K (n a) (l a) (s a)⟩) := by
  have vr := ok.mono fun _ h => h.1
  have sh := hn.eventually (addr_lt rates)
  have le : Below (.rate r) (.rate r') :=
    (le_add_of_nonneg_right (K.lo_pos _).le).trans budget
  have run := runs_placed hn hl K hm hs (vr.mono fun _ v => v.heights)
  refine (R.exec (b := bit) (pub T hn hp hx ht hl) (poly_cap K hn.poly)
    (runs_oracle hx.up ht.up hl.up (runs_blank ht.up hm) hs)
    (rate_ctx hn K) hr (K.lo_pos _).le
    ((add_le_add_right rates.cost _).trans budget)
    (run.mono le) ?_ ?_).pad (by nc) ?_
  · apply Eventually.and (placed_in T hn (vr.mono fun _ v => v.memory.trans (cap_le_width ..)))
    filter_upwards [ok, sh] with a ⟨v, ret⟩ h
    exact ⟨v.target, v.memory, h.trans_le limit_le, oracle_fits v _, ret⟩
  · intro β F z e i hi _ w hw hwa
    have vr' := e.tendsto.eventually vr
    refine ⟨vr'.mono fun _ v => length_read T _ _ v.heights _ _,
      exec_read T (hn.lift e) (hx.lift e) (ht.lift e) (hl.lift e)
        ((runs_addr hn R K).lift e) hw ((le.runs hs).lift e) ?_ hi⟩
    filter_upwards [vr', e.tendsto.eventually sh, hwa] with a v h allow
    exact ⟨v, Nat.le_succ_of_le (Nat.le_add_right ..), h, allow.1, allow.2⟩
  · simp only [R.length]
    exact hn.eventually (length_le T rates)

omit hn hp hx ht hl

include T in
lemma reader : Nonempty (Reader E K) :=
  ⟨{ query := query T R
     returns := returns U K
     length := fun _ _ _ _ _ => length_fit ..
     index := fun hn hp hx ht hl => index T hn hp hx ht hl R
     compile := compile rates
     exec := fun budget hr hn hp hx ht hl => exec T rates hn hp hx ht hl budget hr }⟩

omit rates

lemma has_reader (has : Macro.AssemblerTheorem) (E : Engine A) :
    ∀ᶠ K in hierarchy, Kit E K → Nonempty (Reader E K) := by
  obtain ⟨U, c, hu⟩ := Machine.exists_universal
  obtain ⟨R⟩ := has U
  exact (eventually_rates R hu).mono fun _ h k => reader k h

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Query
