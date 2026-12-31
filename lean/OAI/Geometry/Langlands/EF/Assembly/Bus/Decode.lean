module
public import OAI.Geometry.Langlands.EF.Assembly.Bus

/-!
# Page semantics on bus streams

The Page tensor as a product contraction via the bus. Each page summand
uses only local ports, decoding their chunks, and a segment of the unused
tail (checking it's zero).
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly.Bus
open Page Slot

variable {s : Scale} {B p : ℕ}
  (g : Desc s) (c : Codec s) (z : Fin p → Packet s) (b : Fin B → Chunk s)

def port : Source s p → Option (Row s → Cord)
  | .empty => some (fun _ => ⟨0, fun _ => false⟩)
  | .pin q => some (fun r => ⟨_, z q r⟩)
  | .tap e _ => (entry g c b e).map fun x r => ⟨(x r).1.val, (x r).2⟩

structure Tail (g : Desc s) (B : ℕ) where
  pad : Node s → ℕ
  sum_pad : total g + ∑ᶠ v, pad v = B

def Tail.begin {g : Desc s} (t : Tail g B) (v : Node s) :=
  total g + Strip.start t.pad v

def Pass (t : Tail g B) (v : Node s) : Prop :=
  (∀ i, port g c z b (g.src p v i) ≠ none) ∧
    ∀ j < t.pad v, get b (t.begin v + j) = zero s

open scoped Classical in
def part (t : Tail g B) (d : Dict s) (v : Node s) : ℤ :=
  if Pass g c z b t v then
    ∏ᶠ r, d.read (g.key v) r (fun i =>
      ((port g c z b (g.src p v i)).getD (fun _ => ⟨0, fun _ => false⟩)) (r + g.mask v i))
  else 0

variable {g c z b} {x : Entries s}

lemma Rel.port_eq (r : Rel g c b x) (u : Source s p) :
    port g c z b u = some (fun a => u.cord z x a) := by
  cases u with
  | empty | pin => rfl
  | tap e _ => rw [port, r.entry]; rfl

lemma Rel.pass (r : Rel g c b x) (t : Tail g B) (v : Node s) :
    Pass g c z b t v := by
  refine ⟨fun i => ?_, fun _ _ => r.zero _ (by unfold Tail.begin; omega)⟩
  rw [r.port_eq]
  simp

lemma exists_rel_of_pass {budget} (h : g.Valid p budget) {t : Tail g B}
    (all : ∀ v, Pass g c z b t v) : ∃ x, Rel g c b x := by
  have ent (e) : ∃ y, entry g c b e = some y := by
    by_cases he : g.len e = 0
    · rw [entry, ite_eq_left he]
      exact ⟨_,rfl⟩
    obtain ⟨⟨v,i⟩,hit,_⟩ := h.tap e false (Nat.pos_of_ne_zero he)
    have hi := (all v).1 i
    change g.src p v i = _ at hit
    rw [hit, port] at hi
    cases h : entry g c b e with
    | some => exact ⟨_,rfl⟩
    | none => rw [h] at hi; exact (hi rfl).elim
  choose x hx using ent
  refine ⟨x, ?_, hx⟩
  intro j hj
  by_cases h : j < B
  · obtain ⟨v,i,hi,q⟩ := Strip.cover t.pad (x := j - total g) (by have := t.sum_pad; omega)
    rw [show j = t.begin v + i from by unfold Tail.begin; omega]
    exact (all v).2 i hi
  · exact dite_eq_right h

/-- Sum over bus assignments equals the Page contraction. -/
lemma part_contract {budget} (h : g.Valid p budget) (c : Codec s)
    (z : Fin p → Packet s) (t : Tail g B) (d : Dict s) :
    (∑ᶠ b, ∏ᶠ v, part g c z b t d v) = g.contract d z := by
  refine contract_eq (c := c) (by have := t.sum_pad; omega) _ _ ?_ ?_
  · intro b x r
    exact finprod_congr fun v => by simp [part, r.pass, r.port_eq]
  · intro b n
    obtain ⟨v,hv⟩ := not_forall.mp (mt (exists_rel_of_pass (t := t) (z := z) h) n)
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

/-! ## Canonical slot metadata and buffers -/

variable (g)

def span : Source s p → ℕ
  | .empty | .pin _ => 0
  | .tap e _ => g.len e

def isPacket : Source s p → Bool
  | .pin _ => true
  | _ => false

def mode : Source s p → Mode
  | .empty => .empty
  | .pin _ => .packet
  | .tap e _ => if g.len e = 0 then .empty else .edge (g.len e)

def amt : Source s p → ℕ
  | .empty => 0
  | .pin _ => s.P * s.f / s.Q
  | .tap e _ => length g e

lemma used_mode (u : Source s p) : used s (mode g u) = amt g u := by
  cases u
  · rfl
  · rfl
  · rw [mode, amt, length]; split <;> rfl

def ficha (p : ℕ) (v : Node s) : Meta s :=
  (g.key v, fun i =>
    let src := g.src p v i
    (isPacket src, BitVec.ofNat _ (span g src), g.mask v i))

def vols (p : ℕ) (v : Node s) (i) := amt g (g.src p v i)
def raw (p : ℕ) (v : Node s) := ∑ᶠ i, vols g p v i

variable {g}

/-- Widths fit into metadata. -/
def Fits (g : Desc s) : Prop :=
  ∀ e, g.len e < 2^(s.n^5)

lemma Fits.mode_eq (h : Fits g) (p v i) :
    (ficha g p v).mode i = mode g (g.src p v i) := by
  simp only [Meta.mode, ficha, BitVec.toNat_ofNat]
  cases g.src p v i with
  | empty => simp [isPacket, span, mode]
  | pin => rfl
  | tap e => simp [isPacket, span, mode, Nat.mod_eq_of_lt (h e)]

lemma Fits.start_eq (h : Fits g) (p v i) :
    (ficha g p v).start i = Strip.start (vols g p v) i := by
  simp [Meta.start, h.mode_eq, used_mode, Strip.start, vols]

lemma Fits.total_eq (h : Fits g) (p v) : (ficha g p v).total = raw g p v := by
  simp [Meta.total, h.mode_eq, used_mode, raw, vols]

lemma valid {j} (a : Ask s j) {v} (hm : a.spec = ficha g p v)
    {budget} (h : g.Valid p budget) (f : Fits g) (sz : raw g p v ≤ size s j) :
    a.Valid := by
  rw [Ask.Valid, hm, f.total_eq]
  refine ⟨sz, ?_⟩
  intro i w
  rw [f.mode_eq]
  cases g.src p v i with
  | empty | pin => simp [mode]
  | tap e =>
    rw [mode]
    split
    · simp
    · rintro ⟨⟩
      exact h.small e


def grab (g : Desc s) (c : Codec s) (z : Fin p → Packet s)
    (b : Fin B → Chunk s) : Source s p → ℕ → Chunk s
  | .empty => fun _ => zero s
  | .pin q => fun i =>
    if h : i < s.P * s.f / s.Q then
      fun t =>
        let a := c.pkt.symm (⟨i,h⟩, t)
        z q a.1 a.2
    else zero s
  | .tap e _ => fun i => get b (start g e + i)

lemma codec_port (u : Source s p) {buf : ℕ → Chunk s}
    (h : ∀ i < amt g u, buf i = grab g c z b u i) :
    c.port buf (mode g u) = port g c z b u := by
  cases u with
  | empty => rfl
  | pin q =>
    simp only [mode, Codec.port, port, Option.some.injEq]
    funext r
    congr 1
    funext k
    rw [h _ (c.pkt (r,k)).1.isLt, grab]
    simp
  | tap e =>
    rw [mode, port, entry]
    split
    · rfl
    · rename_i ne
      rw [Codec.port]
      congr 2
      funext i
      exact h _ (by rw [amt, length, ite_eq_right ne]; exact i.isLt)

structure Payload (g : Desc s) (c : Codec s) (z : Fin p → Packet s)
    (b : Fin B → Chunk s) (t : Tail g B) (v : Node s)
    (buf : ℕ → Chunk s) : Prop where
  port (i) (k) (h : k < vols g p v i) :
    buf (Strip.start (vols g p v) i + k) = grab g c z b (g.src p v i) k
  pad (k) (h : k < t.pad v) : buf (raw g p v + k) = get b (t.begin v + k)
  unused (k) (h : raw g p v + t.pad v ≤ k) : buf k = zero s

lemma Payload.eval {v t j} {a : Ask s j} {file}
    (q : Payload g c z b t v (a.buffer file))
    (hm : a.spec = ficha g p v) (on : a.1 = true) (f : Fits g) (d : Dict s) :
    a.eval c d file = part g c z b t d v := by
  have hh (i) : a.port c file i = Bus.port g c z b (g.src p v i) := by
    rw [Ask.port, hm, f.start_eq, f.mode_eq]
    exact codec_port _ (q.port i)
  have check : a.Checks c file ↔ Pass g c z b t v := by
    simp only [Ask.Checks, hh, hm, f.total_eq, Pass]
    refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h k hk => ?_⟩
    · rw [← q.pad _ hj]
      exact funext (h _ (Nat.le_add_right ..))
    · suffices a.buffer file k = zero s from congrFun this
      by_cases hk' : raw g p v + t.pad v ≤ k
      · exact q.unused k hk'
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
        have hj : j < t.pad v := Nat.lt_of_add_lt_add_left (lt_of_not_ge hk')
        rw [q.pad _ hj, h _ hj]
  simp only [Ask.eval, on, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hh, hm, part]
  classical
  exact if_congr check rfl rfl

end OAI.Geometry.Langlands.EF.Assembly.Bus
