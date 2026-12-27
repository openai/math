module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Wall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init.Network
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Driver

/-!
# Starting the script

Initialize a stack on the ternary input, setting up its keys by one round
of deterministic tasks. With the assumed parameter regime and prepared
script, we can now prove the noncat theorem at this scale.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Init

open Clock
variable {p : Params} {b : Board} {τ K R M : ℕ} {P : Type}

section alphabet
variable (w : Wall p b τ K R M)
include w

lemma key_size : Nat.card (Key p) ≤ 2 ^ seed p := by
  have := Alphabet.finite p
  rw [Nat.card_prod,Nat.card_prod,Nat.card_sum,show Nat.card (Option Bool) = 3 by simp,
    Nat.card_eq_fintype_card (α:=p.Hi),Nat.card_eq_fintype_card (α:=p.Low),Binary.card,Binary.card]
  have mask : p.rHi + (p.rLo + p.rW) + 1 ≤ p.H := by have := w.bits.trans w.lanes; omega
  have slot : 2 ^ p.rHi * 2 ^ p.rLo ≤ p.H :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Headroom.word p))
  apply le_trans _ w.gates
  trop [w.big,w.seedBig,w.lanes,Alphabet.card p]

lemma support {s : Set (Key p)} : Support s (2 ^ seed p) := by
  have := Alphabet.finite p
  exact Support.all (key_size w)

lemma tag_size : Nat.card (Tag p) ≤ vault p := by
  have h := key_size w
  rw [Nat.card_prod] at h
  exact le_trans (Nat.le_mul_of_pos_right _ Nat.card_pos) (h.trans
    (Nat.pow_le_pow_right (by decide) (w.seedPeak.trans w.counter)))

end alphabet


namespace Seed
variable [Fintype P] (s : Seed p P)

def scan : (Log.start p).Scan s.shape.Cell (Tag p) Empty where
  tag _ := s.tag
  addr _ i := i.elim
  tag_shift _ _ _ := rfl
  addr_shift _ i := i.elim

def stack (m : Log p p.InExp) : Stack p (P × p.Hi) where
  shape := s.shape
  Z := Unit
  code := s.code
  Ω := p.InExp
  j := id
  n _ := s.network
  e j := j.1
  log := m

lemma stack_value (m : Log p p.InExp) (i y) :
    (s.stack m).value i (words p (p.pins y)) = 2^i.1 * s.n.val y := by
  rw [Stack.value]
  change (∑ j : p.InExp, if j = i then 2^j.1 * s.network.eval (wordPins y) else (0:ℚ)) = _
  simp [s.eval]

structure Input (b : Board) (τ K R M : ℕ) : Prop extends Wall p b τ K R M where
  degree : s.d ≤ τ
  verts : Fintype.card s.Base * p.H ≤ 128 * p.S
  pins : Fintype.card P * p.H ≤ p.S

lemma input (w : Wall p b τ K R M) {a : ℕ} (ha : a * p.H ≤ p.S)
    (pins : Fintype.card P * p.H ≤ p.S)
    (vars : Fintype.card s.n.V ≤ 4 * a + 2)
    (tasks : Fintype.card s.n.T ≤ a + 2)
    (d : s.d ≤ τ) : s.Input b τ K R M := by
  refine ⟨w,d,?_,pins⟩
  simp only [Base,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool]
  trop [w.fits]

namespace Input
variable {s} (h : s.Input b τ K R M)
include h

lemma volume : rowCount s.shape * p.Q ≤ 128 * τ * p.S := by
  rw [rowCount_eq]
  change s.d * (Fintype.card s.Base * 2 ^ p.rHi) * _ ≤ _
  rw [mul_assoc,mul_assoc,←Params.H]
  trop [h.degree,h.verts]

lemma energy (m) : (s.stack m).Met (.base s.d) (Clock.radius p (rounds p)) := by
  refine ⟨rfl,fun _ => Checkpoint.base_holds _ ?_⟩
  change Energy s.shape (fun _ => p.w) ≤ _
  simp only [Energy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Shape.a]
  have low : s.shape.a * p.w ≤ Clock.radius p (rounds p) := by
    rw [← rowCount_mul,mul_assoc]
    exact h.volume.trans h.radius
  trop

lemma packed_pin : Nat.card (P × p.Hi) ≤ length p := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Binary.card]
  exact (Nat.le_div_iff_mul_le (show 0 < p.Q by unfold Params.Q Params.q Params.w; positivity)).mpr
    (by rw [mul_assoc]; exact h.pins)

lemma rows : rowCount s.shape ≤ seed p * length p := by
  have hp : 0 < p.Q := by unfold Params.Q Params.q Params.w; positivity
  trop [h.volume,h.big,h.seedBig,h.packed]

lemma rows_board : Nat.card s.shape.CR ≤ b.L := by
  refine (cell_rows_le _).trans (h.rows.trans ?_)
  have := h.seedPeak.trans h.board_peak
  have := h.length_board
  board_size

lemma feasible : Log.Feasible s.scan (Source.of b (id : p.InExp → p.InExp)) 0 := by
  let z := Source.of b (id : p.InExp → p.InExp)
  exact {
    read := ⟨z.static (fun r => s.tag (Rows.pair r 0)), fun i => i.elim⟩
    smallTag := (tag_size h.toWall).trans h.vault_board
    smallRow := h.rows_board
    smallMem := by change Nat.card Empty ≤ _; simp
    smallLow := h.room.low.trans (by board_size)
    smallPort := h.room.port.trans (by board_size)
    slots := by rw [Nat.card_eq_fintype_card,Fintype.card_empty]; exact Nat.pow_pos (by decide)
  }

lemma play : ∃ m, (Log.start p).Added id m (Tag p) s.shape.CR ∧
    (s.stack m).Plays b (growth p τ 0 * toll b τ) := by
  have := Alphabet.finite p
  obtain ⟨m,added,cache,cert⟩ := (Log.cert_start p b).append_det h.feasible
    (fun _ => s.network.key) (fun _ _ (_ : Empty) => 0)
    (fun _ _ _ _ lane tag _ => ⟨Prod.ext tag lane,rfl⟩)
    ((support h.toWall).up (Nat.pow_le_pow_right (by decide) (h.seedPeak.trans h.counter)))
    (fun _ _ _ => Nat.zero_le _) (by simp)
  have sub : Wired (fun x : p.InExp => x.1) := fun _ q => .inl ⟨_,q,rfl⟩
  have brief : Wired (fun i : p.InExp => s.network.brief i.1) := sub.pair (.const _)
  refine ⟨m,added,(cert.map (brief.comp Wired.id.fst)).mono ?_,cache⟩
  rw [zero_add]
  exact le_trans (b.tier_mono (by omega : 0+6 ≤ τ+512))
    (Nat.le_mul_of_pos_left _ (by trop [h.big,h.zero.headroom.growth]))

theorem safe : ∃ m, Safe b τ 0 (s.stack m) := by
  obtain ⟨m,added,plays⟩ := h.play
  have start := h.seed_le 0
  have one : 1 ≤ growth p τ 0 := by trop [h.big,h.seedBig]
  refine ⟨m, ?_⟩
  exact {
    degree := h.degree
    possible := ⟨s.grid⟩
    high := le_rfl
    remaining := Nat.le_add_right _ _
    pins := h.packed_pin
    slots := by change Nat.card Unit ≤ _; simpa
    rows := h.rows.trans (Nat.mul_le_mul_right _ start)
    storage := by
      change Nat.card m.V ≤ _
      rw [added.rows,show Nat.card (Log.start p).V = 0 by change Nat.card Empty = _; simp,zero_add]
      exact (cell_rows_le _).trans (h.rows.trans (by trop))
    tags := by
      change Nat.card m.H ≤ _
      rw [added.tags,show Nat.card (Log.start p).H = 0 by change Nat.card Empty = _; simp,zero_add]
      exact (tag_size h.toWall).trans (Nat.le_mul_of_pos_left _ one)
    plays := plays
    widths := fun _ _ => Nat.le_mul_of_pos_left _ one
    keys := (support h.toWall).up (Nat.pow_le_pow_right (by decide) start)
    power := by
      change ∀ i : p.InExp, i.1.natAbs < _
      intro i
      have low := i.prop.1
      have high := i.prop.2
      exact lt_of_lt_of_le ((show i.1.natAbs ≤ p.S^2+1 by omega).trans_lt h.room.inExp)
        (b.cap_one.ge.trans (b.cap_mono (by decide)))
  }

end Input
end Seed


public theorem noncat {d : ℕ} {u : Checkpoint} (w : Wall p b τ K R M)
    (eight : 8 ≤ d) (small : d ≤ τ) (m : Script (.base d) u)
    (short : m.length ≤ τ) (ready : m.Ready τ R M)
    (goal : u.Goal d) : p.Noncat := by
  intro P _ pins x a sim ha
  obtain ⟨n,vars,tasks,rfl⟩ := sim.net
  let s : Seed p P := ⟨n,d,eight⟩
  have h := s.input w ha pins vars tasks small
  obtain ⟨l,safe⟩ := h.safe
  obtain ⟨t,near,A,V,fa,fv,lut,cf,f,g,e,eq⟩ :=
    w.compress m short ready goal safe (h.energy l)
  refine ⟨A,V,fa,fv,lut,cf,f,g,e,fun j y => ?_⟩
  have approx := near j (words p (p.pins y))
  rw [s.stack_value] at approx
  rw [← eq]
  exact approx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init
