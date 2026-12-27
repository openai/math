module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source.Addr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierSolve

/-!
# Grid readability

Readable grid codes yield cheap base, cell, and incidence operations.
Also, inverse of an equivariant bijection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

/-- Looser input-size conditions for grid ops; useful also for the
destination of a provided frame. -/
structure Manageable (b : Board) {q : ℕ} (S : Shape q) : Prop where
  degree : S.d ≤ b.H
  high : Nat.card (Binary S.h) ≤ b.H
  low : Nat.card (Binary q) ≤ b.K
  base : Nat.card S.B ≤ b.W 16400

variable {b : Board} {q : ℕ} {S : Shape q}

lemma Small.manageable (h : Small b S) : Manageable b S :=
  ⟨h.degree, h.high, h.low, h.base.trans (b.mono (by decide))⟩

lemma FitsFrame.manageable {m : Motif} {C d : ℕ} {f : Frame m S}
    (hf : FitsFrame C d f) (h : Small b S) (hc : C ≤ b.H) (hd : d ≤ b.H) :
    Manageable b f.dst :=
  ⟨hf.degree.trans_le hd, hf.high h, h.low, (hf.base h hc).trans (b.mono (by decide))⟩

namespace Source
open Rows RowAPI
variable {Ω I : Type} {s : Source b Ω} {t u v : ℕ}

structure HasGrid (s : Source b Ω) (t : ℕ) (g : Ω → Grid S) : Prop where
  size : Manageable b S
  code : s.Got t (fun ω => gridCode (g ω))

namespace HasGrid
variable {g : Ω → Grid S} (h : s.HasGrid t g)
include h


lemma bases : s.Reg t (fun ω (p : Fin S.d × S.B) => (g ω).base p.1 p.2) :=
  h.code.zip_fst.reg

lemma offsets : s.Reg t (fun ω (p : Fin S.d × S.B) => (g ω).offset p.1 p.2) :=
  h.code.zip_snd.reg

lemma backs : s.Reg (t+5) (fun ω (p : Fin S.d × S.B) => ((g ω).base p.1).symm p.2) := by
  obtain ⟨_,_,_,_⟩ := h.size
  apply Reg.pi (t := t+4)
  intro i
  exact (h.bases.reindex (Prod.mk i)).inverse (e := fun ω => (g ω).base i)

variable [Finite I] {c : Ω → I → Fin S.d} {x : Ω → I → S.B}

lemma base (hc : s.Reg u c) (hx : s.Reg v x)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Reg (max t (max u v) + 5) (fun ω i => (g ω).base (c ω i) (x ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  exact (h.bases.gather (hc.pair hx)).up

lemma baseBack (hc : s.Reg u c) (hx : s.Reg v x)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Reg (max t (max u v) + 7) (fun ω i => ((g ω).base (c ω i)).symm (x ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  exact (h.backs.gather (hc.pair hx)).up

lemma offset (hc : s.Reg u c) (hx : s.Reg v x)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Reg (max t (max u v) + 5) (fun ω i => (g ω).offset (c ω i) (x ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  exact (h.offsets.gather (hc.pair hx)).up


variable {a : Ω → I → S.Cell}

lemma stepHi (hc : s.Reg u c) (ha : s.Adr S.Lane v a)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr S.Lane (max t (max u v) + 15) (fun ω i => (g ω).step (c ω i) (a ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  have hr := h.base hc ha.rows
  have hl := ((h.offset hc ha.rows).pair ha.lanes).map (fun p => p.1 + p.2)
  refine ((hr.addrEnd hl).cong ?_).up
  intro ω i
  exact ((g ω).step_eq ..).symm

lemma backHi (hc : s.Reg u c) (ha : s.Adr S.Lane v a)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr S.Lane (max t (max u v) + 20) (fun ω i => ((g ω).step (c ω i)).symm (a ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  have hr := h.baseBack hc ha.rows
  have hl := ((h.offset hc hr).pair ha.lanes).map (fun p => -p.1 + p.2)
  refine ((hr.addrEnd hl).cong ?_).up
  intro ω i
  let j := c ω i
  let x := a ω i
  let k := g ω
  change ((k.base j).symm x.1, -k.offset j ((k.base j).symm x.1) + x.2) =
    (k.step j).symm x
  apply (k.step j).injective
  rw [Equiv.apply_symm_apply,k.step_eq]
  simp
end HasGrid


section
variable [Finite I] {a : Ω → I → S.Cell}

lemma Adr.lo (ha : s.Adr S.Lane t a) (m : Manageable b S)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (t+6) a := by
  obtain ⟨_,_,_,_⟩ := m
  have hb : s.Reg t (fun ω i => (a ω i).1) := ha.rows
  have hr := hb.pair (ha.lanes.map Prod.fst)
  have hl := ha.lanes.map Prod.snd
  exact (Adr.mk (x := a) (L := Binary q) hr hl).up

lemma Adr.hi (ha : s.Adr (Binary q) t a) (m : Manageable b S)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr S.Lane (t+6) a := by
  obtain ⟨_,_,_,_⟩ := m
  have hp : s.Reg t (fun ω i => ((a ω i).1, (a ω i).2.1)) := ha.rows
  have hr := hp.map Prod.fst
  have hl := (hp.map Prod.snd).pair ha.lanes
  exact (Adr.mk (x := a) (L := S.Lane) hr hl).up
end

namespace HasGrid
variable [Finite I] {g : Ω → Grid S} (h : s.HasGrid t g)
variable {c : Ω → I → Fin S.d} {a : Ω → I → S.Cell}
include h

lemma step (hc : s.Reg u c) (ha : s.Adr (Binary q) v a)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t (max u v) + 32)
      (fun ω i => (g ω).step (c ω i) (a ω i)) :=
  ((h.stepHi hc (ha.hi h.size)).lo h.size).up


lemma back (hc : s.Reg u c) (ha : s.Adr (Binary q) v a)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t (max u v) + 32)
      (fun ω i => ((g ω).step (c ω i)).symm (a ω i)) :=
  ((h.backHi hc (ha.hi h.size)).lo h.size).up

lemma place {p : Ω → I → S.Inc} (hp : s.Adr (Binary q) u p)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t u + 48) (fun ω i => (g ω).place (p ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  have e := hp.snd
  have x := e.snd
  exact ((h.step e.fst x).branch x (hp.fst.out b.bool4)).up

lemma inc {z : Ω → I → S.Slot} (hz : s.Reg u z) (ha : s.Adr (Binary q) v a)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t (max u v) + 48) (fun ω i => (g ω).inc (z ω i) (a ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  have hd := hz.map Prod.fst
  have hc := hz.map Prod.snd
  have sx := (h.back hc ha).branch ha (hd.out b.bool4)
  exact ((sx.tag hc).tag hd).up


lemma endAt {z : Ω → I → Bool} {r : Ω → I → S.Bank}
    (hz : s.Reg u z) (hr : s.Adr (Binary q) v r)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Adr (Binary q) (max t (max u v) + 66)
      (fun ω i => (g ω).endAt (z ω i) (r ω i)) := by
  obtain ⟨_,_,_,_⟩ := h.size
  let d : Fin S.d := ⟨0,S.dpos⟩
  let raw : S.Bank → S.Arc := Sum.elim (Prod.mk d) id
  have he := hr.map raw (by rintro (x|x) u <;> rfl)
  have near := he.snd
  have far := h.place (he.tag hz)
  have bit := hr.rows.test Sum.isRight
  refine ((far.branch near bit).cong ?_).up
  intro ω i
  cases r ω i <;> rfl

end HasGrid


section
variable {L X Y : Type} [AddGroup L] [Rows L X] [Rows L Y]
variable [Finite X] [Finite Y] [Finite L]

lemma Adr.viaInv [Finite I] {y : Ω → I → Y} (hy : s.Adr L t y)
    (f : Ω → X ≃ Y) (hf : s.Got u (fun ω => RowAPI.rows L (f ω)))
    (sh : ∀ ω, ShiftEq L (f ω))
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (max t u + 24) (fun ω i => (f ω).symm (y ω i)) := by
  let e ω := rowEquiv (f ω) (sh ω)
  have back := (hf.reps.rows.inverse (e := e)).gather hy.rows
  have disp := hf.reps.lanes.gather back
  refine ((back.addrPair ((disp.pair hy.lanes).map (fun p => -p.1+p.2))).cong ?_).up
  intro ω i
  let z := y ω i
  let r := (e ω).symm (row L z)
  apply (f ω).injective
  rw [Equiv.apply_symm_apply]
  exact apply_preimage (sh ω) r z ((e ω).apply_symm_apply _)

lemma Got.rowsInv {f : Ω → X ≃ Y} (hf : s.Got t (fun ω => RowAPI.rows L (f ω)))
    (sh : ∀ ω, ShiftEq L (f ω))
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Got (t+24) (fun ω => RowAPI.rows L (f ω).symm) :=
  ((s.address L (fun r => Rows.pair r 0)).viaInv f hf sh).got.up
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source
