module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Coupon
public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Fee
public import OAI.NumberTheory.Langlands.BlochKato.SR.Reliable
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Endpoint prices via transferring along meter projections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render

open Analysis.Langlands

variable (r : Render a) (i : T.I)

/-- Passive columns (markers + all meters). -/
abbrev pack := (T.wire i a.ι).prod (r.array i)

def rotate (x : r.full i) : (T.Y i).prod (r.pack i) := (x.1.1,x.1.2,x.2)

/-- Payload (register + leg-private meters). -/
abbrev room := (T.reg i a).prod (T.stack i r.q.Id)

/-- Wordwise price transfer interface used by the ribbon-based bounds. -/
structure Transfer : Prop where
  naked {Y : ALab finiteKit} (π : r.full i →+ Y)
      (s : Script (T.surface i).D Y.lab) :
    Function.Surjective π → s.Valid → s.relOnly = s →
    (∀ z x y, (r.pad i).rel.rel z x y = s.rel z (π x) (π y)) →
    (r.E i).pay ⟨s, 0⟩ ≤ r.price i
  shady (s : Script (T.surface i).D ((T.Y i).prod (r.pack i)).lab) :
    s.Valid → s.relOnly = s →
    (∀ z x y, (r.pad i).rel.rel z x y = s.rel z (r.rotate i x) (r.rotate i y)) →
    (r.E i).pay ⟨s,(r.E i).remote.tens (A' := (r.pack i).lab) (T.refs r.o i) 0⟩ ≤ r.price i
  zero (Y : ALab finiteKit) : (r.E i).remote.Positive Y 0
  tile : WordFree B.D.ℓ (T.k i) (T.tile i)
  stack (ι : Type) [Fintype ι] : WordFree B.D.ℓ (T.k i) (T.stack i ι)
  reg : WordFree B.D.ℓ (T.k i) (T.reg i a)
  room : WordFree B.D.ℓ (T.k i) (r.room i)


theorem pad_solo (quiet : IsEmpty r.q.Id) (z) :
    (r.pad i).rel.rel z =
      r.q.age (T.blur i z) • r.spread i (r.q.rel i) (T.record i z) :=
  r.pad_slot i z none (by rintro (_|j) ne; exact (ne rfl).elim; exact isEmptyElim j)

theorem spread_proj (t : Brush T (T.reg · a)) (g) (h : Tone.Chime (T.reg i a) (t i g))
    (x y) :
    r.spread i (t i) g x y = t i g x.1 y.1 := by
  rw [spread, product_eq_proj h.good h.nonneg]
  rfl

theorem pad_family (z) (hq : r.q.age = 0) (x y) :
    (r.pad i).rel.rel z x y = ∑ j,
      r.q.ages j (T.blur i z) * r.q.priv j i (T.record i z)
        (r.take i (r.priv j) x) (r.take i (r.priv j) y) := by
  rw [pad_rel,Fintype.sum_option]
  rw [Edit.slotAge,hq]
  rw [show (0 : Age B.C.base.G) (T.blur i z) = 0 from rfl]
  rw [zero_smul,zero_add]
  simp_rw [Finset.sum_apply]
  rfl

def coupons : r.array i →+ T.stack i r.q.Id :=
  combine (fun x j l => x (r.priv j,l)) fun _ _ => rfl

theorem coupons_onto : Function.Surjective (r.coupons i) :=
  fun z => ⟨fun (d,l) => match d with
    | .inr (.inl j) => z j l
    | _ => 0, rfl⟩


namespace Transfer

variable {r i} (h : r.Transfer i) (run : T.Running) (hl : T.Leased)
include h run hl

theorem bare (quiet : IsEmpty r.q.Id)
    (t : r.q.rel.Bare r.o) (hp : 0 ≤ r.q.age) (hf : T.music.Narrow r.q.age)
    {L} (hL : ∀ z, r.q.age.sig z ≤ L) :
    T.music.cost r.q.age - T.price * T.size a * L^2 ≤ r.price i := by
  obtain ⟨p,c,u,e⟩ := t.code i
  have b := hl.rebate r.o h.tile h.reg (h.zero _) p u c hp hf hL
  rw [run.rate_block, run.rate_reg, one_mul] at b
  refine b.trans (h.naked (AddMonoidHom.fst _ _) _ (fun z => ⟨(z,0),rfl⟩)
    (T.ink_valid i hp (narrow_short hf) (fun g => (p.chime g).good)) (T.ink_only ..) ?_)
  intro z x y
  rw [pad_solo _ _ quiet,T.ink_rel]
  have := r.spread_proj i r.q.rel (T.record i z) (by rw [e]; exact p.chime _) x y
  simp only [Pi.smul_apply,this]
  rw [e]
  rfl


theorem masked (quiet : IsEmpty r.q.Id)
    {v M} (t : r.q.rel.Masked r.o v M)
    (f : Patch T r.q.age) (th : Thin T v r.q.age) :
    M * T.music.cost r.q.age ≤ r.price i := by
  obtain ⟨ι,inst,p,ν,rfl,c,o,e⟩ := t.code i
  let ν' : r.pack i →+ T.stack i ι := ν.comp (AddMonoidHom.fst _ _)
  have surj : Function.Surjective (fun c (_ : Unit) => ν' c) := by
    intro z
    obtain ⟨x,hx⟩ := o (z ())
    exact ⟨(x,0),funext (fun | () => hx)⟩
  have q : Rally T (fun _ : Unit => r.q.age) :=
    ⟨fun _ => f, fun _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  have b := hl.shaded r.o (h.stack ι) q (fun _ => p) (fun _ => ν') surj (fun _ => c) (fun _ => th)
  rw [run.rate_stack,Fintype.sum_unique] at b
  refine b.trans (h.shady _ (q.valid _) (T.inks_only ..) ?_)
  intro z x y
  rw [pad_solo _ _ quiet,postal,Fintype.sum_unique,T.ink_rel]
  have := r.spread_proj i r.q.rel (T.record i z) (by rw [e]; exact (p.shade ν).chime _) x y
  simp only [Pi.smul_apply,this]
  rw [e]
  rfl


theorem probe (d : r.q.Drill) {v}
    (t : ∀ j, (r.q.priv j).Probe r.o v) (th : ∀ j, Thin T v (r.q.ages j)) :
    ∑ j, T.music.cost (r.q.ages j) ≤ r.price i := by
  choose p c e using fun j => (t j).code i
  let ν (j : r.q.Id) : r.pack i →+ T.tile i :=
    combine (fun x => r.coupons i x.2 j) (fun _ _ => rfl)
  have surj : Function.Surjective (fun c j => ν j c) := by
    intro z
    obtain ⟨x,hx⟩ := r.coupons_onto i z
    exact ⟨(0,x),hx⟩
  have q : Rally T r.q.ages := ⟨d.patch,d.apart⟩
  have b := hl.shaded r.o h.tile q p ν surj c th
  simp only [run.rate_block,one_mul] at b
  refine b.trans (h.shady _ (q.valid _) (T.inks_only ..) ?_)
  intro z x y
  rw [pad_family _ _ _ d.vacant, postal,T.inks_rel]
  simp_rw [Finset.sum_apply,e]
  rfl


theorem launch (d : r.q.Drill) (t : ∀ j, (r.q.priv j).Launch r.o)
    {L} (hL : ∀ j z, (r.q.ages j).sig z ≤ L) :
    ∑ j, (T.music.cost (r.q.ages j)
      - T.price * (T.size a + Fintype.card r.q.Id) * L^2) ≤ r.price i := by
  choose p c u e using fun j => (t j).code i
  let select (j : r.q.Id) : r.room i →+ T.plus i a :=
    combine (fun x => (x.1,x.2 j)) (fun _ _ => rfl)
  let π : r.full i →+ r.room i :=
    combine (fun x => (x.1,r.coupons i x.2)) (fun _ _ => rfl)
  have surj : Function.Surjective π := by
    rintro ⟨x,z⟩
    obtain ⟨y,rfl⟩ := r.coupons_onto i z
    exact ⟨(x,y),rfl⟩
  have q : Rally T r.q.ages := ⟨d.patch,d.apart⟩
  have b := hl.billed r.o h.tile h.room (h.zero _) q (fun j => (p j).pre (select j))
    (fun j => (u j).pre _ (fun z => ⟨(z.1,fun _ => z.2),rfl⟩)) (fun j => (c j).pre _) hL
  have rate : T.inkRate i (r.room i) = T.size a + Fintype.card r.q.Id := by
    rw [← run.rate_reg i, ← run.rate_stack i]
    exact rate_prod (T.E i).X (T.reg i a).lab (T.stack i r.q.Id).lab
  simp only [run.rate_block,one_mul,rate] at b
  refine b.trans (h.naked π _ surj (q.valid _) (T.inks_only ..) ?_)
  intro z x y
  rw [pad_family _ _ _ d.vacant,postal,T.inks_rel]
  simp_rw [Finset.sum_apply,e]
  rfl


omit hl in
theorem free (quiet : IsEmpty r.q.Id) (hf : r.q.age = 0) :
    0 ≤ r.price i := by
  rw [← (run.sound r.o i).zero (r.full i).lab]
  refine h.naked (AddMonoidHom.id _) 0 Function.surjective_id .zero ?_ ?_
  · funext x y; simp [Script.relOnly]
  · intro z x y
    rw [pad_solo _ _ quiet,hf,show (0 : Age B.C.base.G) (T.blur i z) = 0 from rfl, zero_smul]
    simp [Script.rel]

end Transfer
end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
