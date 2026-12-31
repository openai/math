module

public import OAI.Geometry.Langlands.EF.Shrink.Bank
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Render
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Routes

/-!
# EF Shrink: representing changes of rack

Gather routes, a small symbol indexing the stroke at each node, and
encoded old pin data suffice for a trivalent representation of the new
rack code. Pin addresses themselves are never used as addresses here;
their codes just travel with the pins.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion.Canvas

open Page Planner Desk

variable {s : Scale} {u d p : ℕ} {f : Fibration s u}
variable {S A P : Type}

private abbrev Cable (s : Scale) := Bool × BitVec (s.h^2) × Row s

private def splice (keep : Bool) (r : Row s) (old : Cable s) : Cable s :=
  (if keep then old.1 else false,
   if keep then old.2.1 else .ofNat _ 0,
   if keep then r + old.2.2 else 0)

private theorem cable_rule (c : Canvas s S d A) (v : c.Valid f)
    (old : Pins s p P) (dummy : S) (n a j) :
    let t := (c.stroke n).inheritSlot a
    let seek := (n, t.getD dummy)
    splice t.isSome (c.gather.mask seek) (encodePins old (c.gather.pull seek).1 j)
      = encodePins (pins v old) n (a, j) := by
  simp only [encodePins, pins, pinNode, pinMask]
  cases (c.stroke n).inheritSlot a <;> rfl

variable [Fees] [Fees.Laws] {γ : Type} {D : Desk γ} {i j k : ℕ}

private theorem splice_wire (h : Space s D.g)
    {I J : Type} [Finite I] [Finite J]
    {old : γ → J → Cable s} {seek : γ → I → J}
    {keep : γ → I → Bool} {mask : γ → I → Row s} (row : D.Rows J)
    (ho : D.WireRep 0 old) (hs : D.Symbol i seek)
    (hk : D.Symbol j keep) (hm : D.Symbol k mask) :
    D.WireRep (3*i + 3*j + k + 20)
      (fun g x => splice (keep g x) (mask g x) (old g (seek g x))) := by
  -- Boolean flag
  have b := hs.read ((ho.post .fst).symbol row (h.cap h.boolean) D.boolWidth)
  have b' := (hk.choose b (D.symbols (fun _ => false) hk.rows)).send D.boolWidth
  -- Mask
  have r := hs.read ((ho.post (.comp .snd .snd)).symbol row h.row h.rowWidth)
  have m := (hm.zip r h.rows).map (fun y => y.1 + y.2)
  have m' := (hk.choose m (D.symbols (fun _ => 0) hk.rows)).send h.rowWidth
  -- Address word
  have addr : D.WireRep (j+(i+1+1)+1)
      (fun g x => if keep g x then (old g (seek g x)).2.1 else .ofNat _ 0) := by
    have a := hs.readCount ((ho.post (.comp .fst .snd)).nat row h.word.ge)
    refine ((hk.chooseCount a (D.zeros hk.rows)).vector _).congr (fun g => ?_)
    funext x
    cases keep g x <;> simp
  exact (b'.zip (addr.zip m')).weaken (by omega)

variable [Finite S] {c : γ → Canvas s S d A}

private theorem pins_wire [Finite A] [Finite P] (v : ∀ g, (c g).Valid f)
    (old : γ → Pins s p P) (dummy : S)
    (h : Space s D.g) (hs : Light s S) (ha : Light s A) (hp : Light s P)
    (hg : D.Route i (fun g => (c g).gather))
    (ho : D.WireRep 0 (fun g => encodePins (old g)))
    (ht : D.Symbol j (fun g (x : Node s × A) => ((c g).stroke x.1).inheritSlot x.2)) :
    D.WireRep (4*i + 7*j + 50) (fun g => encodePins (pins (v g) (old g))) := by
  have rows := h.stubs₂ ha hp
  have t := ht.reindex (fun x => (x.1, x.2.1)) rows
  have seek := (D.symbols Prod.fst rows).zip (t.map (fun z => z.getD dummy)) (h.stubs hs)
  have mask := seek.read hg.mask
  have pick := ((seek.read hg.pull).map Prod.fst).zip
    (D.symbols (fun x => x.2.2) rows) (h.stubs hp)
  have wire := splice_wire h (h.stubs hp) ho.uncurry pick (t.map Option.isSome) mask
  refine (wire.curry.congr (fun g => ?_)).weaken (by omega)
  funext n x
  exact cable_rule _ (v g) (old g) dummy n x.1 x.2

private theorem routes (v : ∀ g, (c g).Valid f)
    (h : Space s D.g) (hs : Light s S) (hd : Light s (Fin d))
    (hg : D.Route i (fun g => (c g).gather))
    (ht : ∀ b, D.Symbol j (fun g (x : Node s × Fin d) => ((c g).stroke x.1).travel b x.2)) :
    D.Route (i+2*j+5) (fun g => links (v g)) ∧
    D.Route (i+2*j+5) (fun g => (links (v g)).flip) := by
  have fields (b) :
      D.Symbol (i+2*j+5) (fun g => (c g).nextNode b) ∧
      D.Symbol (i+2*j+5) (fun g => (c g).nextMask b) := by
    have rows := h.stubs hd
    have seek := (D.symbols Prod.fst rows).zip ((ht b).map Prod.fst) (h.stubs hs)
    exact ⟨(((seek.read hg.pull).map Prod.fst).zip ((ht b).map Prod.snd) rows).mono (by omega),
      (seek.read hg.mask).mono (by omega)⟩
  exact ⟨⟨(fields false).1, (fields false).2⟩,
    ⟨(fields true).1, (fields true).2.congr (fun _ _ => (links_flip_mask ..).symm)⟩⟩

-- Many bit fields in the rack.
set_option synthInstance.maxSize 512 in
/-- All fields required for the rack code by reaching via gather.
The stroke need only be indexed by a light stamp. -/
theorem redraw [Finite A] [Finite P] {T : Type} [Finite T]
    (v : ∀ g, (c g).Valid f) (old : γ → Pins s p P) (dummy : S)
    (h : Space s D.g) (hs : Light s S) (hd : Light s (Fin d))
    (ha : Light s A) (hp : Light s P) (ht : Light s T)
    {stamp : γ → Node s → T} (pen : T → Stroke S d A)
    (draw : ∀ g n, pen (stamp g n) = (c g).stroke n)
    (hg : D.Route i (fun g => (c g).gather))
    (ho : D.WireRep 0 (fun g => encodePins (old g)))
    (hw : D.Symbol j stamp) :
    D.WireRep (10*i + 20*j + 200) (fun g => (rack (v g) (old g)).encode) := by
  have live : D.Symbol j (fun g => (c g).live) :=
    (hw.map (fun t => (pen t).live)).congr (fun _ _ => congrArg _ (draw ..))
  have pairs (X : Type) [Finite X] (hx : Light s X) :
      D.Symbol (j+2) (fun g (x : Node s × X) => ((c g).stroke x.1, x.2)) := by
    have rows := h.stubs hx
    have both := (hw.reindex Prod.fst rows).zip (D.symbols Prod.snd rows) (h.two ht hx)
    refine (both.map (fun y => (pen y.1, y.2))).congr (fun _ _ => ?_)
    rw [draw]
  have pin := pins_wire v old dummy h hs ha hp hg ho
    ((pairs A ha).map (fun y => y.1.inheritSlot y.2))
  obtain ⟨l, r⟩ := routes v h hs hd hg
    (fun b => (pairs (Fin d) hd).map (fun y => y.1.travel b y.2))
  have geo := (l.code h hd).pair ((r.code h hd).pair pin)
  exact ((live.send D.boolWidth).pair geo).weaken (by omega)

end Motion.Canvas

end OAI.Geometry.Langlands.EF.Shrink
