module
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.CompressTier

/-!
# Logs of compression histories

When expanding a contraction into a sum, each summand is a *history*.
The final compressed expression (plate mixture) should be able to count
the histories correctly, even with dependence between steps (geometry
at one step can depend on data widths from previous steps).

A log offloads some work to the plates; the rest is done by ternary
constraints at low cost. We use the fake semantics (see `Fake` and `Reads`).
No explicit program or RAM implementation is needed.
The "public" data are available in this low-cost part; the "private"
memory stores more detailed information such as per-lane choices.

* A log on a history type has memory variables (private at each lane)
  and plate tasks checking them; task specification (header, addresses)
  and totals fields are public. These tasks will appear (recoded) in a plate.
* Certification has a cost in ternary tests. A successfully tested fake
  that sees a particular root input and allows a particular private memory
  (per the log tasks) must come from an actual history; all fields
  and public data including any indicated signals match, and we have
  agreement on the tested signals.

This file has definitions and lemmas on changing the public data or
restricting histories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

/-- Private bits per log memory variable per lane. -/
def memBits (p : Params) := hpow p.n (1/100)

namespace Log

/-- Specifying a task (except totals). All references present, to memory variables. -/
structure Spec (p : Params) (H V : Type) where
  tag : H
  addr : p.Port → V
  shift : p.Port → p.Low

/-- Outcome of a local test. -/
structure Outcome (p : Params) where
  ok : Prop
  stat : p.Port → ℕ
  le (i) : stat i ≤ p.statMax

/-- Table. -/
abbrev Table (p : Params) (H : Type) :=
  H → p.Low → (p.Port → Plate.Word) → Outcome p

abbrev Memory (p : Params) (V : Type) := V × p.Low → Plate.Word


/-- Flexible scalar coding of fields. Allows logs to fit in larger
ones with cumulative header types and variable sets. -/
structure Coding (p : Params) (b : Board) (H V : Type) where
  hdr : H → ℕ
  var : V → ℕ
  lane : p.Low → ℕ
  hdr_le (h) : hdr h ≤ b.L
  var_le (v) : var v ≤ b.L
  lane_le (l) : lane l ≤ b.L

namespace Spec
variable {p : Params} {b : Board} {H V : Type}
variable (s : Spec p H V) (t : Table p H) (m : Memory p V)

def code (e : Coding p b H V) :=
  (e.hdr s.tag, fun i => e.var (s.addr i), fun i => e.lane (s.shift i))

def args (l : p.Low) (i : p.Port) := m (s.addr i, s.shift i + l)

def out (l : p.Low) := t s.tag l (s.args m l)

def Good := ∀ l, (s.out t m l).ok

def sum (i : p.Port) := ∑ l, (s.out t m l).stat i
end Spec

end Log

/-- Private storage and its accompanying tasks on histories Ω.
One task per variable; each always references (at least) itself. -/
structure Log (p : Params) (Ω : Type) where
  H : Type
  V : Type
  [fh : Finite H]
  [fv : Finite V]
  tab : Log.Table p H
  spec : Ω → V → Log.Spec p H V
  mem : Ω → Log.Memory p V
  self_ref (ω v) : ∃ i, (spec ω v).addr i = v
  size (ω vl) : (mem ω vl).1 = memBits p
  good (ω v) : (spec ω v).Good tab (mem ω)

attribute [instance] Log.fh Log.fv


namespace Log

variable {p : Params} {b : Board} {Ω Θ α β : Type} {c d t : ℕ}
variable [View α] [View β]
variable (m : Log p Ω)

def total (ω : Ω) (v : m.V) := (m.spec ω v).sum m.tab (m.mem ω)

abbrev Mem := Memory p m.V
abbrev Enc (b : Board) := Coding p b m.H m.V

variable (e : m.Enc b)

def desc (v : m.V) (ω : Ω) := (m.spec ω v).code e

/-- Private memory compatible with a fake. For each task, whenever
the fake sees a possible spec, the associated memory test passes
and the fake sees the resulting totals. -/
def Allows (f : Fake Ω) (mem : m.Mem) : Prop :=
  ∀ (v : m.V) (s : Spec p m.H m.V), f.Sees (m.desc e v) (s.code e) →
    s.Good m.tab mem ∧ f.Sees (fun ω => m.total ω v) (s.sum m.tab mem)

/-- Fake sees log descriptors (matching actual). -/
def Shows (f : Fake Ω) (ω : Ω) : Prop :=
  ∀ v, f.Sees (m.desc e v) (m.desc e v ω)

lemma totals_seen {f : Fake Ω} {ω : Ω} (ha : m.Allows e f (m.mem ω))
    (hs : m.Shows e f ω) (v : m.V) :
    f.Sees (fun w => m.total w v) (m.total ω v) :=
  (ha v _ (hs v)).2

def Sound (j : Ω → p.InExp) (x : Ω → α) (W : Fake Ω → Ω → Prop) (f : Fake Ω) : Prop :=
  ∀ i, f.Sees j i → ∀ mem, m.Allows e f mem →
    ∃ ω, j ω = i ∧ m.mem ω = mem ∧ m.Shows e f ω ∧ f.Sees x (x ω) ∧ W f ω


/-- Certification. j is the root input, x the public information.
Successful fakes which read a root value and allow some memory assignment
must witness an actual history. The existential W threads the test-agreement
condition; we get to choose a new W upon extending the log. -/
structure Cert (b : Board) (c : ℕ) (j : Ω → p.InExp) (x : Ω → α) : Prop where
  unique {ω ω'} : j ω = j ω' → m.mem ω = m.mem ω' → ω = ω'
  tests (e : m.Enc b) : ∃ W, Tests c (m.Sound e j x W) W

def start (p : Params) : Log p p.InExp where
  H := Empty
  V := Empty
  tab := Empty.elim
  spec _ := Empty.elim
  mem _ vl := vl.1.elim
  self_ref _ v := v.elim
  size _ vl := vl.1.elim
  good _ v := v.elim

lemma cert_start (p : Params) (b : Board) : (start p).Cert b 0 id id where
  unique h _ := h
  tests _ :=
    ⟨fun _ _ => True,
      Tests.free fun _ i hi _ _ =>
        ⟨i,rfl, funext (fun vl => Empty.elim vl.1), fun v => Empty.elim v, hi, trivial⟩⟩

@[instance_reducible] def pull (a : Θ → Ω) : Log p Θ where
  H := m.H
  V := m.V
  tab := m.tab
  spec θ := m.spec (a θ)
  mem θ := m.mem (a θ)
  self_ref _ := m.self_ref _
  size _ := m.size _
  good _ := m.good _


namespace Cert
variable {m} {j : Ω → p.InExp} {x : Ω → α}
variable (h : m.Cert b c j x)
include h

lemma mono (le : c ≤ d) : m.Cert b d j x where
  unique := h.unique
  tests e :=
    let ⟨W,hW⟩ := h.tests e; ⟨W,hW.mono le⟩

lemma then_read {y : Ω → β} (hy : Reads d x y) : m.Cert b (c+d) j y where
  unique := h.unique
  tests e := by
    obtain ⟨W,hW⟩ := h.tests e
    refine ⟨_,(hW.and hy).weaken fun _ ⟨hf,hread⟩ => ⟨?_, fun _ k => k⟩⟩
    intro i hi mem ha
    obtain ⟨ω,p₁,p₂,p₃,hx,w⟩ := hf i hi mem ha
    exact ⟨ω,p₁,p₂,p₃,hread ω hx,w,hx⟩

lemma then_got {y : Ω → β} (hy : (Source.of b x).Got t y) :
    m.Cert b (c+b.tier t) j y :=
  h.then_read hy

lemma map {g : α → β} (hg : Wired g) :
    m.Cert b c j (fun ω => g (x ω)) :=
  h.then_read (Reads.wired x hg)


lemma restrict (a : Θ → Ω) (hinj : Function.Injective a)
    (ensure : ∀ (f : Fake Θ) ω, (f.push a).Sees x (x ω) → ∃ θ, a θ = ω) :
    (m.pull a).Cert b c (fun θ => j (a θ)) (fun θ => x (a θ)) where
  unique h₁ h₂ := hinj (h.unique h₁ h₂)
  tests e := by
    obtain ⟨W,hW⟩ := h.tests e
    refine ⟨_,(hW.pull a).weaken fun f hf => ⟨?_, fun _ k => k⟩⟩
    intro i hi mem ha
    obtain ⟨ω,p₁,p₂,p₃,hx,w⟩ := hf i hi mem ha
    obtain ⟨θ,rfl⟩ := ensure f ω hx
    exact ⟨θ,p₁,p₂,p₃,hx,w⟩

lemma reindex (a : Θ ≃ Ω) :
    (m.pull a).Cert b c (fun θ => j (a θ)) (fun θ => x (a θ)) :=
  h.restrict _ a.injective fun _ ω _ => a.surjective ω

lemma cut (p : Ω → Prop) [DecidablePred p] (r : Reads d x (fun ω => decide (p ω))) :
    (m.pull (Subtype.val (p := p))).Cert b (c+d) (fun θ => j θ.1) (fun θ => x θ.1) := by
  refine ((h.then_read r.both).restrict _ Subtype.val_injective ?_).map Wired.id.fst
  intro f ω hx
  have ht : f (fun θ => decide (p θ.1)) = decide (p ω) :=
    ((Fake.sees_prod ..).mp hx).2 id rfl
  have pθ (θ : Subtype p) : p θ.1 := θ.2
  simp [pθ] at ht
  exact ⟨⟨ω, ht⟩,rfl⟩


private lemma key :
    ∃ f : Ω → p.InExp × (m.V × p.Low → BitVec (memBits p)), Function.Injective f := by
  have get (ω : Ω) (vl) : ∃ v : BitVec (memBits p), m.mem ω vl = ⟨_,v⟩ := by
    generalize hw : m.mem ω vl = w
    rcases w with ⟨n,v⟩
    have hs := m.size ω vl
    rw [hw] at hs
    change n = _ at hs
    subst n
    exact ⟨v,rfl⟩
  choose f hf using get
  refine ⟨fun ω => (j ω,f ω), fun ω ω' he => ?_⟩
  obtain ⟨hj,hf'⟩ := Prod.mk.inj he
  exact h.unique hj (funext fun vl => by rw [hf,hf,hf'])

lemma finite : Finite Ω :=
  let ⟨f,hf⟩ := h.key
  Finite.of_injective f hf

lemma card : Nat.card Ω ≤ Nat.card p.InExp * 2 ^ (memBits p * (Nat.card m.V * p.q)) := by
  obtain ⟨f,hf⟩ := h.key
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_prod,Nat.card_fun,Nat.card_prod,Nat.card_eq_fintype_card (α := p.Low),
    Nat.card_eq_fintype_card (α := BitVec _), Binary.card, card_bitVec, ← pow_mul]
  rfl

end Cert


/-! ## Adding memory tasks -/

section
variable {H H' V V' : Type}

def Spec.map (s : Spec p H V) (h : H → H') (v : V → V') : Spec p H' V' where
  tag := h s.tag
  addr := fun i => v (s.addr i)
  shift := s.shift

def Coding.comap (e : Coding p b H' V') (h : H → H') (v : V → V') : Coding p b H V where
  hdr := fun i => e.hdr (h i)
  var := fun i => e.var (v i)
  lane := e.lane
  hdr_le _ := e.hdr_le _
  var_le _ := e.var_le _
  lane_le := e.lane_le
end

/-- New tasks and their compatibility with the extension of histories. -/
structure Extension (a : Θ → Ω) (H W : Type) where
  tab : Table p H
  spec : Ω → W → Spec p H (m.V ⊕ W)
  mem : Θ → Memory p (m.V ⊕ W)
  self_ref (ω w) : ∃ i, (spec ω w).addr i = .inr w
  size (θ vl) : (mem θ vl).1 = memBits p
  old (θ) : (fun vl : m.V × p.Low => mem θ (.inl vl.1, vl.2)) = m.mem (a θ)
  good (θ w) : (spec (a θ) w).Good tab (mem θ)
  unique {θ θ'} : a θ = a θ' → mem θ = mem θ' → θ = θ'
  lift (ω) (n : Memory p (m.V ⊕ W)) :
    m.mem ω = (fun vl => n (.inl vl.1, vl.2)) →
    (∀ w, (spec ω w).Good tab n) →
    ∃ θ, a θ = ω ∧ mem θ = n


namespace Extension
variable {m} {a : Θ → Ω} {H W : Type}
variable (r : m.Extension a H W)

def total (θ : Θ) (w : W) := (r.spec (a θ) w).sum r.tab (r.mem θ)

variable [Finite H] [Finite W]

@[instance_reducible] def log : Log p Θ where
  H := m.H ⊕ H
  V := m.V ⊕ W
  tab := Sum.elim m.tab r.tab
  spec θ := Sum.elim
    (fun v => (m.spec (a θ) v).map Sum.inl Sum.inl)
    (fun w => (r.spec (a θ) w).map Sum.inr id)
  mem := r.mem
  self_ref := by
    rintro θ (v|w)
    · obtain ⟨i,h⟩ := m.self_ref (a θ) v
      exact ⟨i,congrArg Sum.inl h⟩
    · exact r.self_ref _ _
  size := r.size
  good := by
    rintro θ (v|w)
    · have h := m.good (a θ) v
      rw [← r.old] at h
      exact h
    · exact r.good _ _

lemma total_inl (θ : Θ) (v : m.V) :
    r.log.total θ (.inl v) = m.total (a θ) v := by
  unfold Log.total
  rw [← r.old]; rfl


private lemma allows_old (e : r.log.Enc b) (f : Fake Θ) (n : r.log.Mem)
    (h : r.log.Allows e f n) :
    m.Allows (e.comap Sum.inl Sum.inl) (f.push a) (fun vl => n (.inl vl.1, vl.2)) := by
  intro v s hs
  obtain ⟨g,t⟩ := h (.inl v) (s.map Sum.inl Sum.inl) hs
  simp_rw [total_inl] at t
  exact ⟨g,t⟩

lemma cert {j : Ω → p.InExp} {x : Ω → α} (h : m.Cert b c j x)
    (read : ∀ e : Coding p b H (m.V ⊕ W), Reads d x (fun ω w => (r.spec ω w).code e)) :
    r.log.Cert b (c+d) (fun θ => j (a θ)) (fun θ => (x (a θ), r.total θ)) where
  unique {θ θ'} hj hm := by
    change r.mem θ = r.mem θ' at hm
    exact r.unique (h.unique hj (by rw [← r.old, ← r.old, hm])) hm
  tests e := by
    obtain ⟨V,hV⟩ := h.tests (e.comap Sum.inl Sum.inl)
    have hh := (hV.and (read (e.comap Sum.inr id))).pull a
    refine ⟨_,hh.weaken fun f ⟨hf,rd⟩ => ⟨?_, fun _ k => k⟩⟩
    intro i hi n ha
    obtain ⟨ω,hj,ho,hs,hx,hv⟩ := hf i hi _ (r.allows_old e f n ha)
    have seen := rd ω hx
    obtain ⟨θ,rfl,rfl⟩ := r.lift ω n ho fun w =>
      (ha (.inr w) ((r.spec ω w).map Sum.inr id) (seen.app w)).1
    have shows : r.log.Shows e f θ := by
      rintro (v|w)
      · exact hs v
      · exact seen.app w
    refine ⟨θ,hj,rfl,shows,(Fake.sees_prod ..).mpr ⟨hx,?_⟩,hv,hx⟩
    exact (Fake.sees_pi ..).mpr fun w => r.log.totals_seen e ha shows (.inr w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Log.Extension
