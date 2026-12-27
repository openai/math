module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream.Stream
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.ReflTier

/-! Single slot circuit: quasi-linear (slot bits × poly(n)). -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream

open Raw Compress Compress.Source
open scoped Classical
open Fintype (card)

public structure Room (b : Board) (p : Params) (m : ℕ) : Prop where
  sb : p.sbits ≤ b.H
  rl : p.rLo ≤ b.H
  q : p.q ≤ b.M
  mmax : m ≤ b.M
  r : p.portCount ≤ b.M
  w : p.w ≤ b.M
  hdr : p.headerBits ≤ b.M
  wm : p.wordMax ≤ b.M
  matrix : Nat.card (p.Port × p.Lane) ≤ b.M
  matrix' : Nat.card (p.Lane × p.Port) ≤ b.M
  cell : Nat.card (Cell p m) ≤ b.M
  head : Nat.card (p.Lane × Head p) ≤ b.M
  pos : Nat.card (Pos p m) ≤ b.M
  rj : Nat.card (p.Port × Fin p.wordMax) ≤ b.M

/-- Slot input witness. -/
abbrev Seeds (p : Params) (m : ℕ) := Desc p × Input p m × Stat p

variable {b : Board} {p : Params} {m : ℕ}

abbrev src (b : Board) (p : Params) (m : ℕ) :=
  Source.of b (fun x : Seeds p m ↦ x)

instance portNE : Nonempty p.Port :=
  ⟨⟨0,Nat.pow_pos (by decide)⟩⟩

instance laneNE : Nonempty p.Lane := ⟨p.lane 0⟩

namespace Room

variable (rm : Room b p m)

lemma fieldThin (rm : Room b p m) : Thin (b.H^4) (Field p) :=
  Thin.fin (Nat.pow_le_pow_right (by decide) (rm.sb.trans b.H4))

lemma fieldAmt {I : Type} {t} {x : Seeds p m → I → Field p}
    (rm : Room b p m) (h : (src b p m).Got t x) :
    (src b p m).Amt t 1 (fun ω i ↦ (x ω i).val) :=
  (h.each Wired.finVal).amt (fun ω i ↦ (x ω i).2.trans_le
    ((Nat.pow_le_pow_right (by decide) rm.sb).trans_eq b.cap_one.symm))

lemma lens_amt (rm : Room b p m) :
    (src b p m).Amt 0 1
      (fun ω (il : p.Port × p.Lane) ↦ lens ω.2.1 il.1 il.2) :=
  rm.fieldAmt (src b p m).input.snd.fst.fst.uncurry

lemma width_amt (rm : Room b p m) :
    (src b p m).Amt 0 1 (fun ω i ↦ ω.1.width i) :=
  rm.fieldAmt (src b p m).input.fst.snd.snd.zip_snd.zip_fst

lemma fixed_got (b : Board) (p : Params) (m : ℕ) :
    (src b p m).Got 0 (fun ω i ↦ ω.1.fixed i) :=
  (src b p m).input.fst.snd.snd.zip_fst


include rm

lemma totals :
    (src b p m).Got 20 (fun ω ↦ decide (Tot ω.1 ω.2.2)) := by
  have aux := rm; cases aux
  let s := src b p m
  have goal := rm.fieldAmt s.input.fst.snd.snd.zip_snd.zip_snd.zip_fst
  have stat := rm.fieldAmt (s.input.snd.snd.uncurry.reindex Prod.swap)
  have test := (stat.rowSum.compare goal).allFlags
  refine test.up.cong (fun ω ↦ ?_)
  simp [Tot,Desc.total]

  rfl

omit rm in
lemma both {Ω} {s : Source b Ω} {x y} {t u}
    (hx : s.Got t x) (hy : s.Got u y) :
    s.Got (max t u + 2) (fun ω ↦ x ω && y ω) :=
  ((hx.repeatOn Unit).binary (hy.repeatOn Unit) (· && ·)).app ()

lemma lengths :
    (src b p m).Got 30 (fun ω ↦ decide (ω.1.Lengths (lens ω.2.1))) := by
  have aux := rm; cases aux
  let s := src b p m
  have small := (rm.lens_amt.le (s.numeral p.wordMax)).allFlags
  have total := (rm.lens_amt.rowSum.compare rm.width_amt).allFlags
  have fixed := (((fixed_got b p m).reindex Prod.fst).binary
    (rm.lens_amt.compare (s.numeral p.w))
    (fun h t ↦ decide (h → t))).allFlags
  refine (both small (both total fixed)).up.cong (fun ω ↦ ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.forall]
  exact ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2⟩, fun h ↦ ⟨h.small,h.total,h.fixed⟩⟩


lemma packed :
    (src b p m).Got 10 (fun ω ↦ payload ω.1 ω.2.1) := by
  have aux := rm; cases aux
  let s := src b p m
  have inp := s.input.snd.fst
  have z := ((fixed_got b p m).reindex Prod.fst).select
    (s.const (fun _ ↦ 0)) inp.fst.uncurry (fun _ ↦ rm.fieldThin.fits _)
  have w : Wired (fun a : p.Port × p.Lane → Field p ↦
      fun (u : p.Port × MetaBit p) (l : p.Lane) ↦ (a (u.1,l)).val.testBit u.2) :=
    .pi fun _ ↦ .pi fun _ ↦ (Wired.bit _).comp (Wired.finVal.comp ((Wired.id (α := p.Port × p.Lane → Field p)).app _))
  refine (Got.split ((z.map w).cong ?_) inp.snd).up
  intro ω; funext i l
  simp only [payload]; split
  · simp
  · rfl


/-- Locate metadata lane and bit offset for each payload bit.
Cut twice: first pages grouped by port, then bits grouped by lane. -/
lemma places :
    let s := src b p m
    ∃ (i : Seeds p m → Pos p m → p.Port) (l : Seeds p m → Pos p m → p.Lane)
      (j : Seeds p m → Pos p m → ℕ) (ok : Seeds p m → Pos p m → Bool),
      s.Reg 100 i ∧ s.Reg 100 l ∧ s.Amt 100 10 j ∧ s.Got 100 ok ∧
      ∀ ω pos, place ω.1 (lens ω.2.1) pos =
        if ok ω pos then some (i ω pos,l ω pos,j ω pos) else none := by
  have aux := rm; cases aux
  intro s
  have q := s.numeral (I:=p.Port) p.q
  have space : s.Amt 10 3 (fun ω i ↦ ω.1.space i) :=
    (((rm.width_amt.add q).sub (s.numeral 1)).div q).up
  have page := (s.static (Prod.fst (β := p.Lane) (α := Fin m))).indexVal
  have offset := (s.static (Prod.snd (β := p.Lane) (α := Fin m))).indexVal
  have ip := space.findCut page
  let i₀ : p.Port := Classical.ofNonempty
  let l₀ : p.Lane := Classical.ofNonempty
  have i := ip.map (·.getD i₀)
  have k := ((page.sub (space.prefix.gather i)).mul (s.numeral p.q)).add offset
  have lp := rm.lens_amt.locate i k
  have l := lp.map (·.getD l₀)
  have j := k.sub (rm.lens_amt.starts.gather (i.pair l))
  have ok := (ip.test Option.isSome).binary (lp.test Option.isSome) (· && ·)
  refine ⟨_,_,_,_, i.up,l.up,j.up,ok.up,fun ω pos ↦ ?_⟩
  clear ok i j k l ip lp
  let d := ω.1
  let n := lens ω.2.1
  let pi := port d pos
  let I := pi.getD i₀
  let k := kpos d pos I
  let pl := Reflex.locate (n I) k
  let L := pl.getD l₀
  change place d n pos = if (pi.isSome && pl.isSome) then
    some (I,L,k-start (n I) L) else none
  cases h : pi with
  | none => simp [place,show port d pos = _ from h]
  | some i' =>
    have : I = i' := by simp [I,h]
    subst i'
    rw [place,show port d pos = _ from h,Option.bind_some]
    cases g : pl with
    | none => simp [show Reflex.locate _ (kpos d pos I) = _ from g]
    | some l' =>
      have : L = l' := by simp [L,g]
      subst l'
      simp [show Reflex.locate _ (kpos d pos I) = _ from g]
      rfl

omit rm in
lemma bits (b p m) : (src b p m).Got 0 (fun ω ↦ bit ω.2.1) :=
  (src b p m).input.snd.fst.snd.uncurry

lemma valid :
    (src b p m).Got 150 (fun ω ↦ decide (Ok ω.1 ω.2.1 ∧ Tot ω.1 ω.2.2)) := by
  have aux := rm; cases aux
  obtain ⟨i,l,j,ok,_,_,_,hok,h⟩ := rm.places
  have pad := (hok.binary (bits b p m) (fun u v ↦ u || !v)).allFlags
  refine (both (both rm.lengths pad) rm.totals).up.cong ?_
  intro ω
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨hlen,hp⟩
    refine ⟨hlen,fun pos e ↦ ?_⟩
    rw [h] at e
    specialize hp pos
    split at e
    · cases e
    · rename_i hn; simpa [hn] using hp
  · intro ho
    refine ⟨ho.lengths,fun pos ↦ ?_⟩
    cases g : ok ω pos <;> simp
    exact ho.padding _ (by simp [h,g])


lemma translate {I : Type} [Finite I] {t u : ℕ}
    {i : Seeds p m → I → p.Port} {l : Seeds p m → I → p.Lane}
    (hi : (src b p m).Reg t i) (hl : (src b p m).Reg u l)
    (hI : Nat.card I ≤ b.L := by board_size) :
    (src b p m).Reg (max t u + 12) (fun ω j ↦ tr ω.1 (i ω j) (l ω j)) := by
  have aux := rm; cases aux
  let e : ZMod 2 ≃ Bool := Fintype.equivOfCardEq (by simp)
  let r (k : p.Lane) := e ∘ p.lane.symm k
  have inj : Function.Injective r := fun _ _ h ↦
    p.lane.symm.injective (funext fun j ↦ e.injective (congrFun h j))
  have shift := ((src b p m).input.fst.snd.snd.zip_snd.zip_snd.zip_snd).toReg
    (Board.thin_fin (by board_size))
  refine ((shift.gather hi).bitwise hl r inj
    (fun x y ↦ e (e.symm x + e.symm y)) ?_).up
  intros
  simp [r,tr,Desc.shift]
  rfl

omit rm in
lemma tr_symm (d : Desc p) (i) : (tr d i).symm = tr d i := by
  have : -(d.shift i) = d.shift i := by
    funext j
    change -(d.shift i j) = _
    generalize d.shift i j = x
    fin_cases x <;> decide
  apply Equiv.ext
  intro l
  simp [tr,this]

lemma pieces :
    (src b p m).Got 40 (fun ω ↦ piece ω.1 ω.2.1 ω.2.2) := by
  have aux := rm; cases aux
  let s := src b p m
  have head : s.Got 0 (fun ω (c : p.Lane × Head p) ↦
      c.2.elim ω.1.1 (fun i ↦ ω.1.2.1.val.testBit i)) :=
    s.input.fst.map (f := fun d (c : p.Lane × Head p) ↦ c.2.elim d.1
      (fun i ↦ d.2.1.val.testBit i)) (Wired.pi fun
      | (_,none) => Wired.id.fst
      | (_,some i) => (Wired.bit i).comp (Wired.finVal.comp Wired.id.snd.fst))
  have hi := s.static (Prod.snd (α := p.Lane) (β := p.Port))
  have hl := rm.translate hi (s.static Prod.fst)
  have x := s.input.snd.fst.fst.uncurry.gather (hi.pair hl) (rm.fieldThin.fits _)
  have stat := s.input.snd.snd.uncurry
  exact (Got.split
    ((s.const (fun _ ↦ 0)).zip ((s.const (fun _ ↦ 0)).zip head))
    (Got.split (x.zip (stat.zip (s.const _)))
      ((s.const (fun _ ↦ 0)).zip ((s.const (fun _ ↦ 0)).zip (bits _ _ _))))).up


def coord (z : Option (p.Lane × Seat p)) :=
  (z.elim 0 (fun x ↦ x.1.succ), Fintype.equivFin _ (z.elim (marker p) Prod.snd))

lemma data_coords :
    (src b p m).Got 200 (fun ω pos ↦ coord (loc ω.1 ω.2.1 (.inr (.inr pos)))) := by
  have aux := rm; cases aux
  let s := src b p m
  obtain ⟨i,l,j,ok,hi,hl,hj,hok,h⟩ := rm.places
  have pos : 0 < p.wordMax := Nat.pow_pos (by decide)
  let idx ω k : Fin p.wordMax := ⟨j ω k % p.wordMax,Nat.mod_lt _ pos⟩
  have ridx := (hj.mod (s.numeral p.wordMax)).got.index (x := idx)
  have cond := hok.binary (hj.lt (s.numeral p.wordMax)) (· && ·)
  have active := rm.translate hi hl
  have kl := ((active.map Fin.succ).branch (s.static fun _ ↦ 0) cond).out
    (Board.thin_fin (by board_size))
  have seat := ((hi.pair ridx).map (fun v ↦ (Sum.inr (Sum.inr v) : Seat p))).branch
    (s.static fun _ ↦ marker p) cond
  have ks := (seat.map (Fintype.equivFin _)).out (Board.thin_fin (by board_size))
  refine (kl.zip ks).up.cong ?_
  intro ω; funext k

  rw [loc,h]
  cases ok ω k
  · simp [coord,dataAddr]
  by_cases e : j ω k < p.wordMax
  · simp [coord,dataAddr,e,tr_symm,idx,Nat.mod_eq_of_lt e]
  · simp [coord,dataAddr,e]

lemma atoms :
    (src b p m).Got 210 (fun ω ↦ atom ω.1 ω.2.1 ω.2.2) := by
  let s := src b p m
  have co : s.Got 202 (fun ω c ↦ coord (loc ω.1 ω.2.1 c)) :=
    Got.split (t:=0) (u:=201) (s.const (fun x : p.Lane × Head p ↦ coord (some (x.1,.inl x.2)))) (Got.split (t:=0) (u:=200)
      (s.const (fun x : p.Lane × p.Port ↦ coord (some (x.1,.inr (.inl x.2)))) ) rm.data_coords)
  exact (co.zip_fst.zip (co.zip_snd.zip rm.pieces)).up


public lemma thin : Thin (b.H^4) (Atom p) := by
  have aux := rm; cases aux
  have qle : p.q+1 ≤ 2^b.H := (show _ ≤ b.L by board_size).trans b.bits.le
  have seatle : card (Seat p) ≤ 2^b.H := (show _ ≤ b.L by board_size).trans b.bits.le
  have field := (Box.fin p.sbits).thin.mono rm.sb
  refine ((Thin.fin qle).prod ((Thin.fin seatle).prod
    (field.prod (field.prod Thin.bool)))).mono ?_
  have hb : 2^20 ≤ b.H := b.base
  rw [pow_succ]
  have := Nat.mul_le_mul_right b.H (show 5 ≤ b.H^3 from
    (by omega : 5 ≤ b.H).trans (Nat.le_self_pow (by decide) _))
  omega

def sorted (p : Params) (m : ℕ) : Sorter p m where
  run x :=
    let a i := x ((Fintype.equivFin _).symm i)
    let key i := (a i).1.val
    a ∘ StableSort.sorted key
  spec x := by
    let e := (Fintype.equivFin (Cell p m)).symm
    let key i := (x (e i)).1.val
    exact ⟨fun _ _ hij ↦ StableSort.mono key hij, (StableSort.sorted key).trans e, fun _ ↦ rfl⟩


lemma queries :
    (src b p m).Got 240 (fun ω ↦ query ω.1 (sorted p m) ω.2.1 ω.2.2) := by
  have aux := rm; cases aux
  have get := rm.atoms.reindex (Fintype.equivFin _).symm
  have order := ((get.zip_fst.each Wired.finVal).amt1
    (fun _ _ ↦ le_trans (Fin.isLt _).le (by board_size))).sorted
  refine ((get.gather order (rm.thin.fits _)).map
    (f := fun a (i : Fin (count p m)) ↦ Window.atBlock (bw p) (marker p) a i.val) ?_).up
  refine Wired.pi fun i ↦ Wired.pi fun r ↦ Wired.pi fun k ↦ ?_
  simp only [Window.atBlock]
  cases Window.index (card (Cell p m)) i.val r k
  · exact .const _
  · exact Wired.id.app _

end Room

@[expose] public def descSize (p : Params) :=
  1 + (p.headerBits + p.portCount*(1+(p.sbits+(p.sbits+p.rLo))))

public lemma box_desc : Box (descSize p) (Desc p) := by
  have port := Box.bool.prod ((Box.fin p.sbits).prod
    ((Box.fin p.sbits).prod (Box.fin p.rLo)))
  have arr := port.fun_type (Fin p.portCount)
  rw [Fintype.card_fin] at arr
  exact Box.bool.prod ((Box.fin _).prod arr)

lemma seeds (rm : Room b p m) : Box (b.tier 0) (Seeds p m) := by
  rcases rm with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have n := Box.fin p.sbits
  refine (box_desc.prod ((((n.fun_type p.Lane).fun_type p.Port).prod
    ((Box.bool.fun_type p.Lane).fun_type (Fin m))).prod
      ((n.fun_type p.Port).fun_type p.Lane))).mono ?_
  rw [← mul_assoc (card p.Port), ← Fintype.card_prod, ← mul_assoc (card p.Lane),
    ← Fintype.card_prod, ← mul_assoc (card (Fin m)), ← Fintype.card_prod]
  unfold descSize
  refine le_trans (b := b.L) ?_ ?_
  · board_size
  rw [Board.tier_zero]
  exact Nat.le_mul_of_pos_right _ (pow_pos (b.one 1) _)


public theorem Room.slot (rm : Room b p m) :
    ∃ sort : Sorter p m, Easy (b.tier 250) (tensor sort) := by
  let sorted := Room.sorted p m
  have filter : Runs _ _ := rm.valid.reads
  let src := src b p m
  have out := (src.input.fst.pair (rm.packed.pair rm.queries)).reads
  have h := ((seeds rm).easy.filter_runs filter).map_runs out
  refine ⟨sorted, ?_⟩
  have cost := h.mono ((Nat.add_le_add_right (b.tier_add ..) _).trans
    ((b.tier_add ..).trans (b.tier_mono (show _ ≤ 250 by decide))))
  convert cost using 1
  funext r
  rcases r with ⟨d,payloads,queries⟩
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single d]
  · rw [Fintype.sum_prod_type]
    simp only [src,Source.of,tensor,sorted, Prod.mk.injEq, true_and, ←ite_and]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    exact if_congr (by tauto) rfl rfl
  · intro d' h
    simp [src,Source.of,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream
