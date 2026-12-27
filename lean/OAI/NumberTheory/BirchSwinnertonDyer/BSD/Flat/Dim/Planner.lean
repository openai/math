module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler.Compiler

/-!
Planner cost of compiling given allocation conditions. Static labels/indices
are arbitrary finite types; register lookups are ROM lookups on these types,
not computations of rank order from their definitions. Profiles are themselves
small enough to treat as ROM inputs! (But not in product with large addresses.)
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

namespace Compress.Source

variable {b : Board} {Ω I J α : Type} {s : Source b Ω} {t : ℕ}

lemma Got.opt [View α] {x : Ω → I → α} (h : s.Got t x) (z : α) :
    s.Got t (fun ω (i : Option I) ↦ i.elim z (x ω)) :=
  h.map (f := fun f (i : Option I) ↦ i.elim z f) (.pi fun
    | none => .const _
    | some _ => Wired.id.app _)

end Compress.Source

namespace Reflex.Compiler

open Compress Compress.Source Function Plate
open scoped Classical

set_option synthInstance.maxSize 8192

@[expose] public section

/-- Planner source. -/
abbrev Input (p : Params) (A V : Type) [Fintype A] :=
  Plate.Typed p A V p.StaticQ × p.Assign × p.Lits

structure Space (b : Board) (p : Params) (A V : Type) : Prop where
  atk : Nat.card A ≤ b.M
  vk : Nat.card V ≤ b.M
  pin : Nat.card p.StaticQ ≤ b.M
  place : Nat.card (Place p) ≤ b.M
  rail : Nat.card p.RailQ ≤ b.M
  here : Nat.card (Here p) ≤ b.M
  line : Nat.card (Line p) ≤ b.M
  tq : p.T ≤ b.M
  pair : Nat.card (Relay.Pair p) ≤ b.M
  q : p.q ≤ b.M

  k : p.k ≤ b.H
  cex : p.extCount ≤ b.M
  addr : 2*p.h + 1 ≤ b.H
  reserve : p.portCount ≤ b.H
  field : p.sbits ≤ b.H
  page : p.wordMax+1 ≤ b.H
  word : p.w ≤ b.H
  slots (i) : cap p i ≤ b.H
  lev : 2*p.n+1 ≤ b.H
  desc : Nat.card (Desc p) ≤ b.M
  pat : Nat.card (p.Port → Kind p) ≤ b.M
  prof : Nat.card (Profile p) ≤ b.M
  thin : Thin (b.H^4) (Desc p)

end

variable {p : Params} {A V : Type} [Fintype A] [Fintype V] {b : Board}
variable (sp : Space b p A V)

local notation "S" => Source.of b (@id (Input p A V))

lemma code_got : (S).Got 0 (fun x ↦ x.1.val.code) :=
  (S).input.fst.map ((Wired.comap Plate.code code_injective).comp
    (Wired.comap _ Subtype.val_injective))

lemma cut_wire (n) : Wired (cut n) :=
  Wired.of_finVal (Wired.mod_pow_two _)


include sp

omit [Fintype A] [Fintype V] in
lemma labelThin : Thin (b.H^4) p.Label := by
  have := (Box.bool.fun_type p.LabelBit).thin
  rw [Fintype.card_option,Fintype.card_fin,mul_one] at this
  exact this.mono (sp.addr.trans b.H4)

lemma labels : (S).Got 20 (fun x ↦ label x.2.1) := by
  obtain ⟨⟩ := id sp
  have y := (S).input.snd.fst
  have bits : (S).Got 0 (fun x (d : Door p) (i : p.LabelBit) ↦ x.2.1 (d.1,d.2,i)) :=
    y.map (f := fun f (d : Door p) i ↦ f (d.1,d.2,i)) (.pi fun _ ↦ .pi fun _ ↦ Wired.id.app _)
  have flag := (bits.each (Wired.id.app none)).toNat.rowSum.le ((S).numeral p.extCount)
  have assigned : (S).Got 20 (fun x (d : Door p) ↦ p.assignLabel x.2.1 d.1 d.2) :=
    (((flag.reindex Prod.fst).select bits ((S).const fun _ _ ↦ false)
      (fun _ ↦ (labelThin sp).fits _)).cong (fun x ↦ by
        funext d
        simp [Params.assignLabel])).up
  exact assigned.map (f := fun f (i : p.StaticQ) ↦ match i with
    | (.inl (e,u,r),h) => f (e,u,r,h)
    | _ => fun _ ↦ true)
    (.pi fun
      | (.inl (_,_,_),_) => Wired.id.app _
      | (.inr _,_) => .const _)


lemma alive : (S).Reg 25 (fun x ↦ live (V := V) x.2.1) := by
  obtain ⟨⟩ := id sp
  have flag := (((labels sp).each (Wired.id.app none)).opt true).reindex (pin (V := V))
  refine ((((S).static id).branch ((S).static fun _ ↦ none) flag).cong ?_).up
  rintro x (_|(_|_)) <;> rfl

omit sp in
lemma widths :
    (S).Got 0 (fun x r ↦ cut p.sbits (width x.1.val r)) := by
  refine Got.each ?_ (cut_wire _)
  exact (code_got (p:=p) (A:=A) (V:=V) (b:=b)).fst.map (f := fun f (r : Ref p V) ↦ match r with
    | none => 0
    | some (.inl v) => f v
    | some (.inr _) => p.Q)
    (.pi fun
      | none => .const _
      | some (.inl _) => Wired.id.app _
      | some (.inr _) => .const _)

lemma refs : (S).Reg 2 (fun x (w : Use p A) ↦ x.1.val.ref w.1 w.2) := by
  obtain ⟨⟩ := id sp
  apply Got.parse (fun r ↦ (Fintype.equivFin _ r).val) code_got.snd.snd.snd.fst.uncurry
    (fun _ _ h ↦ (Fintype.equivFin _).injective (Fin.ext h)) (Fits.nat fun r ↦
      (Fintype.equivFin _ r).isLt.trans (lt_of_le_of_lt (by board_size) b.wide_gt))

lemma kinds : (S).Reg 29 (fun x (w : Use p A) ↦ kind x.2.1 (x.1.val.ref w.1 w.2)) := by
  obtain ⟨⟩ := id sp
  exact ((alive sp).gather (refs sp)).map (Option.map high)

lemma descriptions : (S).Reg 20 (fun x ↦ desc x.1.val) := by
  obtain ⟨⟩ := id sp
  have code := code_got (p:=p) (A:=A) (V:=V) (b:=b)
  have head := code.snd.fst.each (cut_wire p.headerBits)
  have tl := code.snd.snd.fst.uncurry.each (cut_wire p.sbits)
  have low : Nat.card p.Low ≤ b.M := by
    rw [Nat.card_eq_fintype_card,Binary.card]; exact sp.q
  have ll : (S).Reg 2 (fun x (w : Use p A) ↦ x.1.val.shift w.1 w.2) := by
    apply Got.parse (fun l ↦ (Fintype.equivFin _ l).val) code.snd.snd.snd.snd.uncurry
      (fun _ _ h ↦ (Fintype.equivFin _).injective (Fin.ext h)) (Fits.nat fun r ↦
        (Fintype.equivFin _ r).isLt.trans (lt_of_le_of_lt (by board_size) b.wide_gt))
  have sh := ll.emit p.lane ((Board.thin_fin (b := b) (by board_size)).fits _)
  have wd := widths.gather (refs sp) (((Box.fin _).thin.mono (sp.field.trans b.H4)).fits _)
  have fg := (refs sp).test fun r ↦ (pin r).isSome
  have ports := (fg.zip (wd.zip (tl.zip sh))).curry
  exact ((((S).const (fun _ ↦ true)).zip (head.zip ports)).toReg sp.thin).up

lemma profiles : (S).Reg 34 (fun x ↦ profile x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  have pat : (S).Reg 31 (fun x a i ↦ kind x.2.1 (x.1.val.ref a i)) := by
    refine Got.parse (fun f i ↦ num (f i)) (kinds sp).got.curry
      (fun _ _ h ↦ funext fun i ↦ num_inj (congrFun h i)) ?_
    refine Fits.mono (Fits.pi fun i ↦
      (Board.fits_num (b := b) (α := Kind p) (by board_size)).pull (fun f : p.Port → Kind p ↦ f i)) ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    calc
      _ ≤ b.H^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by board_size)
      _ ≤ _ := Nat.pow_le_pow_right (le_trans (by decide) b.base) (by decide)
  exact (descriptions sp).pair pat

lemma homes : (S).Reg 44 (fun x ↦ home x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  exact (profiles sp).rota (Relay.tpos _)

variable (ok : ∀ x : Input p A V, Sound x.1.val x.2.1)
include ok

lemma installs : (S).Reg 80 (fun x ↦ install x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  have d := ((homes sp).pair ((descriptions sp).map select)).map some
  exact (d.allocate region (fun x ↦ (ok x).park)).up

lemma layouts : (S).Reg 82 (fun x ↦ layout x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  exact ((descriptions sp).orElse (Desc.idle p)).gather (installs sp ok)

lemma feeders : (S).Reg 80 (fun x ↦ feeder x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  have rq := ((kinds sp).pair ((homes sp).reindex Prod.fst)).map
    (fun z ↦ z.1.join.map (fun e ↦ (e,z.2)))
  have rt := rq.allocate group (fun x ↦ (ok x).send)
  exact (rt.bind ((refs sp).map pin)).up

lemma reroutes : (S).Got 82 (fun x ↦ reroute x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  have ii : (S).Got 82 (fun x ↦ issued x.1.val x.2.1) :=
    ((labels sp).opt (fun _ ↦ false)).gather (feeders sp ok) ((labelThin sp).fits _)
  exact ii.map (f := fun f (i : p.AssignBit) ↦ f (i.1,i.2.1) i.2.2)
    (.pi fun _ ↦ (Wired.id.app _).app _)

lemma liveAt : (S).Reg 100 (fun x (z : Place p × p.Port) ↦
    live x.2.1 (refAt x.1.val x.2.1 z.1 z.2)) := by
  obtain ⟨⟩ := id sp
  have add := (((installs sp ok).reindex (Prod.fst (β := p.Port))).pair ((S).static Prod.snd)).map
    (fun t ↦ t.1.map fun a ↦ (a,t.2))
  have r := add.bind (refs sp)

  refine (((alive sp).gather r).cong ?_).up
  intro x z
  simp [refAt]

  cases install x.1.val x.2.1 z.1 <;> rfl

def slotName (m : BoardPlate p A V) (y : p.Assign) {n}
    (z : Place p × Page p n) :=
  (entry (layout m y z.1) z.2).bind fun a ↦
    (live y (refAt m y z.1 a.1)).map fun t ↦ (t,a.2)

lemma slots : (S).Reg 116 (fun x ↦ slotName (n := b.H) x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp
  let i := Prod.fst (α := Place p) (β := Page p b.H)
  have ent := (((layouts sp ok).reindex i).pair ((S).static Prod.snd)).map
    (fun z ↦ entry z.1 z.2)
  have req := (ent.pair ((S).static i)).map (fun t ↦ t.1.map fun a ↦ (t.2,a.1))
  have ta := req.bind (liveAt sp ok)
  refine (((ent.pair ta).map (fun t ↦ t.1.bind (fun a ↦ t.2.map fun u ↦ (u,a.2)))).cong ?_).up
  intro x z
  simp only [slotName,i]
  cases entry (layout x.1.val x.2.1 z.1) z.2 <;> rfl

def railName (m : BoardPlate p A V) (y : p.Assign) (z : Door p × WordPage p) :
    Option (Name p V) := (feeder m y z.1).map (fun i ↦ (.inr i,part z.2))

lemma rails : (S).Reg 85 (fun x ↦ railName x.1.val x.2.1) := by
  obtain ⟨⟩ := id sp

  exact (((feeders sp ok).reindex Prod.fst).pair ((S).static Prod.snd)).map
    (fun z : Option p.StaticQ × WordPage p ↦ z.1.map
      (fun i ↦ ((.inr i,part z.2) : Name p V)))

def stretch (s : Slot p) : Page p (cap p s) → Page p b.H
  | .inl i => .inl i
  | .inr j => .inr (Fin.castLE (sp.slots s) j)

lemma names : (S).Reg 117 (fun x ↦ name x.1.val x.2.1) := by
  let combine (t : (Place p × Page p b.H → ℕ) × (Door p × WordPage p → ℕ)) : Here p → ℕ
    | (u,.inl (.inl (e,s),w)) => t.2 ((e,u,s),w)
    | (u,.inl (.inr j,w)) =>
      num (some ((.inr (jackPin u (.inr j)),part w) : Name p V))
    | (u,.inr ⟨s,j⟩) => t.1 ((u,s),stretch sp s j)
  have hw : Wired combine := by
    refine .pi ?_
    rintro ⟨u,⟨_|_,_⟩|⟨_,_⟩⟩
    · exact Wired.id.snd.app _
    · exact .const _
    · exact Wired.id.fst.app _
  refine (((slots sp ok).got.pair (rails sp ok).got).map hw).cong ?_
  intro x
  apply funext
  rintro ⟨u,⟨_|_,_⟩|⟨_,_|_⟩⟩ <;> rfl

public theorem planner_runs (pal : Palette p (Name p V))
    {ins : p.Lits × Layout p × Paint p × Patch p → p.Instr}
    (wi : Wired ins) :
    Runs (b.tier 250) (fun x : Input p A V ↦
      (reroute x.1.val x.2.1,ins (x.2.2,layout x.1.val x.2.1,
        paint x.1.val x.2.1 pal,patch x.1.val x.2.1 pal))) := by
  obtain ⟨⟩ := id sp
  have n := names sp ok
  have k := n.map mark
  have pc := Relay.readable k (fun x ↦ (ok x).light)
  let color (o : Option (Name p V)) := o.elim 0 pal.val
  have wc : Fits (b.H^4) color :=
    ((Box.fin _).thin.mono ((Nat.le_succ _).trans (sp.addr.trans b.H4))).fits _
  have t := ((layouts sp ok).out sp.thin).pair ((n.emit color wc).pair (pc.emit color wc))
  have r := (reroutes sp ok).pair (((S).input.snd.snd.pair t).map wi)
  exact (r.up (u := 250)).reads

end Reflex.Compiler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
