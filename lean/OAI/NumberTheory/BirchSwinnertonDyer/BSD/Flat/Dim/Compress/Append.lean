module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source.Addr

/-!
# Log append at independent positions

Given certified histories, suppose one makes independent choices at
a set X of positions (rows × lanes), extending the history type.
Each position stores a value determined by its choice, and can contribute
statistics; totals across each row become public.

The compatibility condition is *locality*: the set of possible
(value,stats) pairs depends only on lane and header (per row) and a
fixed number of reads from earlier private memory; value should also
distinguish the choices at given position. Headers and read addresses
need to be recoverable publicly.

Given feasibility bounds, we prove the log can be extended and certified;
in particular the values are *cached*, i.e. can be found in the new
memory by a static equivariant pointer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open Rows

/-- Independent choices at positions. J indexes stats. -/
structure Trial (Ω X A J : Type) where
  Choice : Ω → X → Type
  val (ω x) : Choice ω x → A
  stat (ω x) : Choice ω x → J → ℕ

variable {p : Params} {b : Board} {c t : ℕ} {Ω Θ X A J : Type}

namespace Trial
variable (r : Trial Ω X A J)

/-- Extended histories. -/
abbrev Next := (ω : Ω) × (∀ x, r.Choice ω x)

def value (n : r.Next) (x : X) := r.val n.1 x (n.2 x)

/-- Set of storable values (only needs local choices to be possible). -/
def range : Set A := {v | ∃ ω x a, r.val ω x a = v}

variable (p) [Rows p.Low X]
def totals (n : r.Next) (i : Row p.Low X) (j : J) :=
  ∑ l, r.stat n.1 (pair i l) (n.2 _) j

end Trial


/-- A set with a cardinality bound. -/
structure Support (s : Set A) (n : ℕ) : Prop where
  finite : s.Finite
  card : Nat.card s ≤ n

namespace Log
variable (m : Log p Ω)

def Cached [Rows p.Low X] (k : Ω → X → A) : Prop :=
  ∃ ptr : X → m.V × p.Low, ShiftEq p.Low ptr ∧
    (∀ ω ω' x x', m.mem ω (ptr x) = m.mem ω' (ptr x') → k ω x = k ω' x')

/-- All old caches preserved. -/
def Keeps (a : Θ → Ω) (n : Log p Θ) : Prop :=
  ∀ {X A : Type} [Rows p.Low X] {k : Ω → X → A},
    m.Cached k → n.Cached (fun θ => k (a θ))

lemma keeps_pull (a : Θ → Ω) : m.Keeps a (m.pull a) :=
  fun ⟨ptr,hptr,h⟩ => ⟨ptr,hptr,fun θ θ' => h (a θ) (a θ')⟩

namespace Extension
variable {m} {H W : Type} {a : Θ → Ω} [Finite H] [Finite W]

lemma keeps (r : m.Extension a H W) : m.Keeps a r.log := by
  rintro X A _ k ⟨ptr,hptr,h⟩
  refine ⟨fun x => (.inl (ptr x).1, (ptr x).2), ?_, fun θ θ' x x' he => ?_⟩
  · intro x u; dsimp only; rw [hptr]; rfl
  · apply h
    rw [← r.old, ← r.old]
    exact he
end Extension


/-- Queries for a trial. -/
structure Scan (X H I : Type) [Rows p.Low X] where
  tag : Ω → X → H
  addr : Ω → I → X → m.V × p.Low
  tag_shift (ω x) (u : p.Low) : tag ω (shift x u) = tag ω x
  addr_shift (ω i) : ShiftEq p.Low (addr ω i)

variable {m} {H I : Type} [Rows p.Low X]
namespace Scan
variable (s : m.Scan X H I)

def header (ω : Ω) (r : Row p.Low X) := s.tag ω (pair r 0)

lemma header_row (ω : Ω) (x : X) : s.header ω (row p.Low x) = s.tag ω x := by
  have := s.tag_shift ω (pair (row p.Low x) 0) (lane p.Low x)
  simpa [header, shift_pair] using this.symm

def get (ω : Ω) (x : X) (i : I) := m.mem ω (s.addr ω i x)

structure Readable (z : Source b Ω) (t : ℕ) : Prop where
  header : z.Reg t s.header
  addr (i : I) : z.Adr p.Low t (fun ω r => s.addr ω i (pair r (0 : p.Low)))

def Local (r : Trial Ω X A J) : Prop :=
  ∀ ω ω' x x',
    lane p.Low x = lane p.Low x' →
    s.tag ω x = s.tag ω' x' →
    (∀ i, s.get ω x i = s.get ω' x' i) →
    ∀ a, ∃ a', r.val ω x a = r.val ω' x' a' ∧ r.stat ω x a = r.stat ω' x' a'

end Scan


/-! ## Implementation of tasks -/

structure Kit (s : m.Scan X H I) (r : Trial Ω X A J) where
  loc : s.Local r
  inj (ω x) : Function.Injective (r.val ω x)
  stats (ω x a j) : r.stat ω x a j ≤ p.statMax
  slot : Option I ↪ p.Port
  counter : J ↪ p.Port
  code : A → Plate.Word
  size (v) : (code v).1 = memBits p
  reflects : r.range.InjOn code

variable {s : m.Scan X H I} {r : Trial Ω X A J}

namespace Kit
variable (k : Kit s r)

def word (ω : Ω) (x : X) (a : r.Choice ω x) := k.code (r.val ω x a)

lemma of_word_eq {ω ω' : Ω} {x x' : X} {a a'}
    (h : k.word ω x a = k.word ω' x' a') :
    r.val ω x a = r.val ω' x' a' :=
  k.reflects ⟨_,_,_,rfl⟩ ⟨_,_,_,rfl⟩ h

lemma word_inj (ω x) : Function.Injective (k.word ω x) :=
  fun _ _ h => k.inj _ _ (k.of_word_eq h)

local notation "W" => Row p.Low X

def target (ω : Ω) (w : W) (i : p.Port) : (m.V ⊕ W) × p.Low :=
  (Function.invFun k.slot i).elim (.inr w, 0) fun j =>
    let a := s.addr ω j (pair w 0)
    (.inl a.1, a.2)

def spec (ω : Ω) (w : W) : Spec p H (m.V ⊕ W) where
  tag := s.header ω w
  addr i := (k.target ω w i).1
  shift i := (k.target ω w i).2


def ReadsAt (h : H) (l : p.Low) (args : p.Port → Plate.Word) (ω : Ω) (x : X) : Prop :=
  lane p.Low x = l ∧ s.tag ω x = h ∧ ∀ i, s.get ω x i = args (k.slot (some i))

lemma spec_read (ω : Ω) (n : Memory p (m.V ⊕ W))
    (h : m.mem ω = (fun vl => n (.inl vl.1, vl.2))) (w : W) (l : p.Low) :
    k.ReadsAt (k.spec ω w).tag l ((k.spec ω w).args n l) ω (pair w l) := by
  refine ⟨lane_pair .., ?_, fun i => ?_⟩
  · rw [← s.header_row, row_pair]; rfl
  · unfold Scan.get Spec.args
    rw [h, apply_pair (s.addr_shift ω i)]
    dsimp only [spec,target]
    rw [Function.leftInverse_invFun k.slot.injective]
    rfl

lemma target_self (ω : Ω) (w : W) :
    k.target ω w (k.slot none) = (.inr w, 0) := by
  unfold target
  rw [Function.leftInverse_invFun k.slot.injective]
  rfl

lemma args_self (ω : Ω) (w : W) (l) (n) :
    (k.spec ω w).args n l (k.slot none) = n (.inr w, l) := by
  simp [Spec.args, spec, k.target_self]

def FitsStats (h : H) (l : p.Low) (args : p.Port → Plate.Word) (f : J → ℕ) : Prop :=
  ∃ ω x a, k.ReadsAt h l args ω x ∧ k.word ω x a = args (k.slot none) ∧ f = r.stat ω x a

def valid (h : H) (l : p.Low) (args : p.Port → Plate.Word) := ∃ f, k.FitsStats h l args f


/-- Local test: the row word here is an allowed choice. -/
def tab : Table p H := fun h l args => {
  ok := k.valid h l args
  stat := if v : k.valid h l args then
    (fun i => min (Function.extend k.counter v.choose (fun _ => 0) i) p.statMax)
    else fun _ => 0
  le := by intro i; split <;> simp
}

lemma valid_recover {h l args ω x}
    (v : k.valid h l args) (u : k.ReadsAt h l args ω x) :
    ∃ a, k.word ω x a = args (k.slot none) ∧
      ∀ j, (k.tab h l args).stat (k.counter j) = r.stat ω x a j := by
  obtain ⟨ω',x',a',u',hw,hf⟩ := v.choose_spec
  obtain ⟨a,hv,he⟩ := k.loc ω' ω x' x (u'.1.trans u.1.symm)
    (u'.2.1.trans u.2.1.symm) (fun i => (u'.2.2 i).trans (u.2.2 i).symm) a'
  refine ⟨a, (congrArg k.code hv.symm).trans hw, fun j => ?_⟩
  simp only [tab, _root_.dite_eq_left v, k.counter.injective.extend_apply, hf, he,
    min_eq_left (k.stats _ _ _ _)]

def mem (n : r.Next) : Memory p (m.V ⊕ W) := fun vl =>
  Sum.elim (fun v => m.mem n.1 (v,vl.2))
    (fun w => k.word n.1 (pair w vl.2) (n.2 _)) vl.1


lemma mem_x (n : r.Next) (x : X) :
    k.mem n (.inr (row p.Low x), lane p.Low x) = k.word n.1 x (n.2 x) := by
  simp [mem]
  rw [pair_eq]

def ext : m.Extension (fun n : r.Next => n.1) H W where
  tab := k.tab
  spec := k.spec
  mem := k.mem
  self_ref ω w := ⟨k.slot none,congrArg Prod.fst (k.target_self ω w)⟩
  size := by
    rintro n ⟨vl,l⟩
    cases vl
    · exact m.size _ _
    · exact k.size _
  old _ := rfl
  good n w l :=
    ⟨_, n.1, pair w l, n.2 _, k.spec_read _ _ rfl _ _, (k.args_self n.1 w l (k.mem n)).symm, rfl⟩
  unique := by
    rintro ⟨ω,a⟩ ⟨_,a'⟩ hω hm
    cases hω
    refine congrArg (fun z => (⟨ω,z⟩ : r.Next)) (funext fun x => k.word_inj _ _ ?_)
    exact (k.mem_x ⟨ω,a⟩ x).symm.trans ((congrFun hm _).trans (k.mem_x _ x))
  lift ω n ho hg := by
    have ex (x : X) : ∃ a, k.word ω x a = n (.inr (row p.Low x), lane p.Low x) := by
      obtain ⟨w,l,rfl⟩ : ∃ w : W, ∃ l, pair w l = x := ⟨_,_,pair_eq p.Low x⟩
      obtain ⟨a,h,_⟩ := k.valid_recover (hg w l) (k.spec_read _ _ ho w l)
      rw [row_pair, lane_pair]
      exact ⟨a,h.trans (k.args_self ..)⟩
    choose a ha using ex
    refine ⟨⟨ω,a⟩,rfl,funext ?_⟩
    rintro ⟨u,l⟩
    cases u with
    | inl v => exact congrFun ho (v,l)
    | inr w =>
      have h := ha (pair w l)
      rw [row_pair, lane_pair] at h
      exact h


lemma total (n : r.Next) (w : W) (j : J) :
    k.ext.total n w (k.counter j) = r.totals p n w j := by
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨a,hw,he⟩ := k.valid_recover (k.ext.good n w l)
    (k.spec_read n.1 (k.mem n) rfl w l)
  have : a = n.2 _ := k.word_inj _ _ (hw.trans (k.args_self ..))
  subst a
  exact he j

variable [Finite H] [Finite (Row p.Low X)]

lemma cached : k.ext.log.Cached r.value := by
  refine ⟨fun x => (.inr (row p.Low x), lane p.Low x), ?_, ?_⟩
  · intro x l; simp [shift_end]
  · intro n n' x x' h
    exact k.of_word_eq ((k.mem_x n x).symm.trans (h.trans (k.mem_x n' x')))

end Kit


end Log

namespace Source
variable {I D : Type} {z : Source b Ω}

/-- Inner index small. -/
lemma Got.inner [View A] [Finite D] {x : Ω → I → D → A}
    (h : ∀ d, z.Got t (fun ω i => x ω i d))
    (sD : Nat.card D ≤ b.W 127 := by board_size) :
    z.Got (t+1) x :=
  (Got.pi h sD).map (Wired.pi fun _ => Wired.pi fun _ => (Wired.id.app _).app _)

lemma Reg.number [Finite I] [Finite D] {x : Ω → I → D}
    (hx : z.Reg t x) (g : D → ℕ) (bound : ∀ d, g d ≤ b.L)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sD : Nat.card D ≤ b.L := by board_size) :
    z.Got (t+2) (fun ω i => g (x ω i)) :=
  hx.emit _ (Fits.nat fun d => (bound d).trans_lt b.wide_gt) hI sD
end Source

namespace Log
variable {m : Log p Ω} {H I : Type} [Rows p.Low X]
variable {s : m.Scan X H I} {r : Trial Ω X A J}

variable [Finite H] [Finite (Row p.Low X)]

lemma Kit.read (k : Kit s r)
    {z : Source b Ω} (h : s.Readable z t)
    (sH : Nat.card H ≤ b.L)
    (sW : Nat.card (Row p.Low X) ≤ b.L)
    (sV : Nat.card m.V ≤ b.L)
    (sL : Nat.card p.Low ≤ b.L)
    (sp : Nat.card p.Port ≤ b.W 127)
    (e : Coding p b H (m.V ⊕ Row p.Low X)) :
    z.Got (t+6) (fun ω w => (k.spec ω w).code e) := by
  have hd := h.header.number e.hdr e.hdr_le
  have addr : z.Got (t+3) (fun ω w i => e.var ((k.spec ω w).addr i)) := by
    apply Source.Got.inner (t := t+2) _ sp
    intro i
    dsimp only [Kit.spec, Kit.target]
    cases Function.invFun k.slot i with
    | none => exact (z.const (fun w => e.var (.inr w))).up
    | some j => exact (h.addr j).rows.number (fun v => e.var (.inl v)) (fun _ => e.var_le _)
  have sl : z.Got (t+3) (fun ω w i => e.lane ((k.spec ω w).shift i)) := by
    apply Source.Got.inner (t := t+2) _ sp
    intro i
    dsimp only [Kit.spec, Kit.target]
    cases Function.invFun k.slot i with
    | none => exact (z.const (fun _ => e.lane 0)).up
    | some j => exact (h.addr j).lanes.number _ e.lane_le
  exact (hd.zip (addr.zip sl)).up


variable {α : Type} [View α] {x : Ω → α} {j : Ω → p.InExp}

structure Feasible (s : m.Scan X H I) (z : Source b Ω) (t : ℕ) : Prop where
  read : s.Readable z t
  smallTag : Nat.card H ≤ b.L
  smallRow : Nat.card (Row p.Low X) ≤ b.L
  smallMem : Nat.card m.V ≤ b.L
  smallLow : Nat.card p.Low ≤ b.L
  smallPort : Nat.card p.Port ≤ b.W 127
  slots : Nat.card I + 1 ≤ p.portCount

/-- Cost and log accounting of this extension. -/
structure Added (m : Log p Ω) (a : Θ → Ω) (n : Log p Θ) (H W : Type) : Prop where
  tags : Nat.card n.H = Nat.card m.H + Nat.card H
  rows : Nat.card n.V = Nat.card m.V + Nat.card W
  keeps : m.Keeps a n

lemma Kit.append (k : Kit s r) (h : m.Cert b c j x) (g : Feasible s (Source.of b x) t) :
    ∃ n, Added m (fun w : r.Next => w.1) n H (Row p.Low X) ∧
      n.Cached r.value ∧
      n.Cert b (c+b.tier (t+6)) (fun w => j w.1) (fun w => (x w.1, r.totals p w)) := by
  refine ⟨_, ⟨Nat.card_sum, Nat.card_sum, k.ext.keeps⟩, k.cached, ?_⟩
  simp_rw [show r.totals p = _ from (funext fun w => funext fun i => funext fun j => (k.total w i j).symm)]
  exact (k.ext.cert h (k.read g.read g.smallTag g.smallRow g.smallMem g.smallLow g.smallPort)).map
    (Wired.id.fst.pair (Wired.pi fun _ => Wired.pi fun _ => (Wired.id.snd.app _).app _))


variable [Finite I] [Finite J]

private lemma encode {S : Set A} {d : ℕ} (h : Support S (2 ^ d)) :
    ∃ f : A → Plate.Word, (∀ v, (f v).1 = d) ∧ S.InjOn f := by
  let := h.finite.fintype
  have hs : Fintype.card S ≤ Fintype.card (BitVec d) := by
    rw [card_bitVec, ← Nat.card_eq_fintype_card]; exact h.card
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  refine ⟨fun v => ⟨d,if h : v ∈ S then e ⟨v,h⟩ else 0⟩, fun _ => rfl, ?_⟩
  intro a ha b hb h
  dsimp only at h
  rw [_root_.dite_eq_left ha, _root_.dite_eq_left hb] at h
  exact congrArg Subtype.val (e.injective (eq_of_heq (Sigma.mk.inj h).2))

theorem Cert.append (r : Trial Ω X A J)
    (h : m.Cert b c j x) (g : Feasible s (Source.of b x) t)
    (loc : s.Local r)
    (inj : ∀ ω x, Function.Injective (r.val ω x))
    (small : Support r.range (2 ^ memBits p))
    (stat : ∀ ω x a j, r.stat ω x a j ≤ p.statMax)
    (size : Nat.card J ≤ p.portCount) :
    ∃ n, Added m (fun w : r.Next => w.1) n H (Row p.Low X) ∧
      n.Cached r.value ∧
      n.Cert b (c+b.tier (t+6)) (fun w => j w.1) (fun w => (x w.1, r.totals p w)) := by
  obtain ⟨e,w,i⟩ := encode small
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have hs : Fintype.card (Option I) ≤ Fintype.card p.Port := by
    simpa [Params.Port,Nat.card_eq_fintype_card] using g.slots
  have hc : Fintype.card J ≤ Fintype.card p.Port := by
    simpa [Params.Port,Nat.card_eq_fintype_card] using size
  obtain ⟨slot⟩ := Function.Embedding.nonempty_of_card_le hs
  obtain ⟨counter⟩ := Function.Embedding.nonempty_of_card_le hc
  exact Kit.append ⟨loc,inj,stat,slot,counter,e,w,i⟩ h g


/-- Deterministic appendix: either cache values, or expose statistics, or both. -/
theorem Cert.append_det (h : m.Cert b c j x) (g : Feasible s (Source.of b x) t)
    (v : Ω → X → A) (stat : Ω → X → J → ℕ)
    (loc : ∀ ω ω' x x', lane p.Low x = lane p.Low x' → s.tag ω x = s.tag ω' x' →
      (∀ i, s.get ω x i = s.get ω' x' i) →
      v ω x = v ω' x' ∧ stat ω x = stat ω' x')
    (small : Support (Set.range (Function.uncurry v)) (2 ^ memBits p))
    (bound : ∀ ω x j, stat ω x j ≤ p.statMax)
    (size : Nat.card J ≤ p.portCount) :
    ∃ n, Added m id n H (Row p.Low X) ∧
      n.Cached v ∧
      n.Cert b (c+b.tier (t+6)) j
        (fun ω => (x ω, fun w : Row p.Low X => fun j => ∑ l, stat ω (pair w l) j)) := by
  let r : Trial Ω X A J := {
    Choice := fun _ _ => Unit
    val := fun ω x _ => v ω x
    stat := fun ω x _ => stat ω x
  }
  have local_r : s.Local r := fun _ _ _ _ l t q _ => ⟨(), loc _ _ _ _ l t q⟩
  have he : r.range = Set.range (Function.uncurry v) := by
    ext y
    exact ⟨fun ⟨ω,x,_,h⟩ => ⟨(ω,x),h⟩, fun ⟨_,h⟩ => ⟨_,_,(),h⟩⟩
  obtain ⟨n,added,cached,hcert⟩ := h.append r g local_r (fun _ _ _ _ _ => rfl)
    (by rw [he]; exact small) (fun _ _ _ => bound _ _) size
  let e : Ω ≃ r.Next := ⟨fun ω => ⟨ω,fun _ => ()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩
  exact ⟨n.pull e, ⟨added.tags, added.rows, fun hk => n.keeps_pull e (added.keeps hk)⟩,
    n.keeps_pull e cached, hcert.reindex e⟩


theorem Cert.append_stats (h : m.Cert b c j x) (g : Feasible s (Source.of b x) t)
    (stat : Ω → X → J → ℕ)
    (loc : ∀ ω ω' x x', lane p.Low x = lane p.Low x' → s.tag ω x = s.tag ω' x' →
      (∀ i, s.get ω x i = s.get ω' x' i) →
      stat ω x = stat ω' x')
    (bound : ∀ ω x j, stat ω x j ≤ p.statMax)
    (size : Nat.card J ≤ p.portCount) :
    ∃ n, Added m id n H (Row p.Low X) ∧
      n.Cert b (c+b.tier (t+6)) j
        (fun ω => (x ω, fun w : Row p.Low X => fun j => ∑ l, stat ω (pair w l) j)) := by
  have small (s : Set Unit) : Support s (2 ^ memBits p) := by
    refine ⟨Set.toFinite _, (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_⟩
    exact (show Nat.card Unit ≤ 1 by simp).trans (Nat.pow_pos (by decide))
  obtain ⟨n,a,_,cert⟩ := h.append_det g (fun _ _ => ()) stat
    (fun _ _ _ _ l t u => ⟨rfl,loc _ _ _ _ l t u⟩) (small _) bound size
  exact ⟨n,a,cert⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Log
