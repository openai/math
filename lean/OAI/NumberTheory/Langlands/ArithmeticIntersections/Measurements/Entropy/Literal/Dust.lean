module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Blocks

/-!
# Entropy bounds; pricing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

open scoped Classical

variable [VerticalSystem] {V : Venue}

namespace Dust

private def back (o : Pole) : Rod V (Fin 1) Unit :=
  Rod.post ((-o.sign) • Dial.tick 0) ⊥

private def port : Rod V (Fin 1) Unit := Rod.post 0 ⊥

private abbrev line (V : Venue) (o : Pole) : File V where
  A := Frame.seq 1
  L := Unit
  q := {back o} + {port}
  cap := 0

private def bundle (V : Venue) (o : Pole) : Bundle V :=
  ⟨line V o,port,by simp [line],rfl⟩


private lemma response (o) : (line V o).Response port o 0 where
  mem := (bundle V o).mem
  axial := rfl
  free := rfl
  tends _ _ d := by
    simp only [line,File.pad,Quiver.moved,add_tsub_cancel_right]
    simp [port,back,axis]

private lemma behind (o rigid) :
    (line V o).Back rigid ((line V o).q - {port}) port o := by
  let y := (back (V := V) o).y
  have k : ((line V o).q - {port}).Holds y (port (V := V)).code := by
    intro a b _
    exact trivial
  have g (ρ : Fin 1 → ℕ) : Tendsto (fun σ : Scale =>
      ((port (V := V)).y (σ ∘ ρ) - y (σ ∘ ρ)) * o.sign) through atTop := by
    cases o <;> simpa [port,y,back,Dial.tick,Pole.sign] using Scale.tendsto_coord (ρ 0)
  exact ⟨fun ρ _ => ⟨y,k,g ρ⟩,fun _ => ⟨y,fun ρ _ => ⟨k,g ρ⟩⟩⟩

lemma exists_packet [SaveAPI] {r : Leaf} (hn : 0 < r.N) (P rigid) :
    ∃ x : Packet V P rigid r, x.n = 1 ∧ x.e = 0 ∧ x.u.file.cap = 0 := by
  refine ⟨⟨bundle V r.o,1,0,one_pos,?_,response _,behind _ _,?_⟩,rfl,rfl,rfl⟩
  · exact Generated.ordinary _ (Frame.total_seq _) (fun _ _ _ => rfl)
      (by simp [bundle,line,port,back,Quiver.cost])
  · refine ⟨fun _ _ => 0,by rw [iSup_unique,info_const]; rfl,
      fun _ _ _ => ⟨fun _ => ⟨0,fun _ => ?_⟩,fun w => ?_,fun _ => View.tag_const _⟩⟩
    · simpa
    · rw [info_const]
      exact w.typed_bot _ _ _


end Dust

variable [SaveAPI] {P : File V → Prop} {rigid : Bool}

private lemma deficit (funds : ∀ F, Generated P F → Funded F)
    {E : Finset Nat.Primes} (he : two ∈ E) {r : Request} (hr : r.Valid E)
    {i : r.idx} (x : Packet V P rigid (Horiz.task r i)) (h) :
    (x.report h).entropy ∈ Set.Icc 0 r.K := by
  obtain ⟨w⟩ := funds _ x.legal _ x.u.file.A.realizes_pick
  let c : CastList x.u.file Unit := {
    rod := fun _ => x.u.port
    o := fun _ => (r.bin i).s
    e := fun _ => x.e
    core := x.u.file.q - {x.u.port}
    eq := by
      rw [roll_single]
      exact tsub_add_cancel_of_le (by simpa using x.u.mem)
    response := fun _ => x.resp
    back := fun _ => ⟨x.back.1, by simp⟩ }
  have g := c.ready w x.u.file.A.realizes_pick
  rw [roll_single,← Multiset.cons_zero] at g
  have b : Budget w.stack x.u.file.cap := ⟨_,_,w.badge⟩
  obtain ⟨v,k⟩ := b.warm two
  have scale := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr x.pos) (r.bin i).c.arch_pos
  refine ⟨div_nonneg g.nonneg scale.le, (div_le_iff₀ scale).mpr ?_⟩
  let l := (r.bin i).c.l
  have hl : 0 < l := zero_lt_one.trans_le (hr.valid i).one_le
  have hlen : r.b ≤ two.val * r.a := by
    apply (div_le_iff₀ hr.a_pos).mp
    rw [show (two.val : ℝ) = 2 by norm_num [two]]
    exact (Real.log_le_log_iff (div_pos (hr.a_pos.trans hr.lt) hr.a_pos) (by norm_num)).mp hr.width
  have low := div_le_div_of_nonneg_left hr.a_pos.le hl (r.bin i).c.lt.le
  have rat : r.b / l / (r.a / l) = r.b / r.a := by field_simp
  obtain ⟨y,eq,hy⟩ := x.registers
  rw [← one_mul x.e]
  apply g.bill k
  change View.Covers _ (focus w.stack _) (dot _ x.u.port.code) _
  have e := w.page x.u.point
  change x.u.page _ = focus _ (c.actor x.u.file.A.pick default).b.clock at e
  rw [eq,dot_iSup,← e, show r.K * (x.n * (r.bin i).c.arch) =
      ∑ᶠ _ : Fin x.n, 1 * (r.bin i).c.arch * (r.P.d * log r.N - r.q * log (r.b/l/(r.a/l))) by
    simp [finsum_eq_sum_of_fintype,rat,Request.K]; ring]
  refine View.Covers.iSup fun j => ?_
  have m := hy _ x.u.file.A.realizes_pick j
  exact (m.typed _).box zero_le_one (div_pos hr.a_pos hl)
    (div_le_div_of_nonneg_right hr.lt.le hl.le)
    ((div_le_div_of_nonneg_right hlen hl.le).trans_eq (mul_div_assoc ..))
    hr.side (hr.dvd _ he) m.box ((m.tag _).weaken low le_rfl le_rfl)

theorem pricing (ok : Reflects V)
    (budget : ∀ P : File V → Prop, Selection P → BudgetPrinciple P)
    (funds : ∀ P : File V → Prop, Selection P → ∀ F, Generated P F → Funded F) :
    Pricing V where
  reflects := ok
  budget := budget
  pays E I _ r hr P sel rigid := by
    have := budget P sel
    exact ⟨auction_valid (funds P sel), fun _ => answers_of_feasible hr⟩
  exists_packet _ hn P rigid := ⟨(Dust.exists_packet hn P rigid).choose⟩
  deficit _ _ he hr P sel _ x h i := deficit (funds P sel) he hr (x i) h

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
