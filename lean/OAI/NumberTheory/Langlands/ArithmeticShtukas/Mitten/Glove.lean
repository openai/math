module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Lacing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Carry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Ward
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex


/-!
# The D voucher credential mechanism
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open scoped _root_.Topology
structure Bond (g : Gear) (Y : g.N) where
  E : g.N
  trim : g.c.Cut (Y ⊗ₒ E)

abbrev Bond.loss {g : Gear} {Y : g.N} (b : Bond g Y) (t : Gift g Y) :=
  dist (g.c.wr t.clip b.E) b.trim

structure Reserves {g : Gear} {Y : g.N} (L : Shelf g.c) (t : Gift g Y) (b : Bond g Y) : Prop where
  rank : g.c.rank t.sp.carrier = 1
  sal : L.sal t.clip
  tenant : Tenant L b.E b.trim t.sp

open Showroom Low Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    {d c : ℝ} {hd : 0 < d}

abbrev Ticket {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d) (Y : A.N) :=
  Gift (rawGear T hd) (cell Y)

variable {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
    {V : UFrame M} {S : Slots B D V} {a : Band D}
    {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
    {R : Stage B} {T : Theater L R} [U.CI] [W.CI]
    {k : T.Back} (v : L.Valid P) (r : W.Reindex U) (z : a.Ends J)
    {Y : (eve L U).N}

abbrev Vouch (k : T.Back) (hd : 0 < d) (Y : (eve L U).N) :=
  Ticket (station k U) hd Y


def Guard (k : T.Back) (v : L.Valid P) (d : ℝ) (x : Spin Y) : Prop :=
  ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J),
    ∃ ys, Matches (k.sight v r z) d x ys ∧ ∀ j, B.op.W.rank (tip (ys j)) = 1

structure Secured (t : Vouch k hd Y) : Prop where
  rank : (eve L U).W.rank (tip t.sp) = 1
  guard : Guard k v d t.sp
  on : (station k U).door.On hd t.clip
  tenant : ∃ F, Credential (station k U) hd F (band (station k U) hd t.clip F) t.sp

abbrev East (k : T.Back) (hd : 0 < d) (r : W.Reindex U) (Y : (eve L U).N) :=
  ∀ j, Ticket (east k) hd (room B U (r j) Y)

structure Shines (t : Vouch k hd Y) (ts : East k hd r Y) : Prop where
  matches_clip : (k.sight v r z).Matches hd t.clip (fun j => (ts j).clip)
  matches_sp : Matches (k.sight v r z) d t.sp (fun j => (ts j).sp)

structure Charter (t : Vouch k hd Y) : Prop extends Secured v t where
  ep : ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J),
    ∃ (ts : East k hd r Y), Shines v r z t ts ∧ ∃ bs : ∀ j,
        Bond (rawGear (east k) hd) (cell (room B U (r j) Y)),
      (∀ j, Reserves (shelf (east k) hd) (ts j) (bs j)) ∧
        Tendsto (fun j => Bond.loss (bs j) (ts j)) W.f (𝓝 0)

theorem charter (sep : Display.Separable a P)
    (vol : Balloons B.op) (supply : Spigot.Supply B.op.W.rank)
    {b : (station k U).Cut d Y} (on : (station k U).door.On hd b) :
    ∃ t : Vouch k hd Y, Charter v t ∧ t.clip = b := by
  obtain ⟨x,hr,tn,g⟩ := lace k v sep vol supply on
  refine ⟨⟨x,b⟩,⟨⟨hr,?_,on,_,tn⟩, ?_⟩,rfl⟩
  · intro J W _ r z
    obtain ⟨ys,h⟩ := g r z
    exact ⟨ys,h.1,h.2.1⟩
  intro J W _ r z
  obtain ⟨ys,h⟩ := g r z
  let q := k.sight v r z
  obtain ⟨bs,e⟩ := q.frame.onto (q.wash.wash hd b)
  have hb : q.Matches hd b bs := ⟨on,e.symm⟩
  obtain ⟨s,g',l⟩ := h.tender_exact hb
  refine ⟨fun j => ⟨ys j,bs j⟩,⟨hb,h.1⟩,
    fun j => ⟨cell (s j).E,(s j).trim⟩,fun j => ?_,l⟩
  refine ⟨(rank_raw (east k) hd (tip (ys j))).trans (h.2.1 j), ?_,g' j⟩
  exact k.raw.full T.bright.full hd (bs j)

variable {v} {x : Spin Y} {t : Vouch k hd Y}

lemma Secured.reserves (h : Secured v t) :
    ∃ b, Reserves (shelf (station k U) hd) t b ∧ b.loss t = 0 := by
  obtain ⟨F,hF⟩ := h.tenant
  refine ⟨⟨cell F,_⟩,⟨(rank_raw _ hd (tip t.sp)).trans h.rank,h.on,hF⟩, dist_self _⟩

lemma Guard.down (h : Guard k v d x) (le : c ≤ d) : Guard k v c x := by
  intro J W _ r z
  obtain ⟨ys,⟨f,hg,e⟩,hr⟩ := h r z
  exact ⟨ys,⟨f,Sight.MatchesArrow.down (f := x.val) hg le,e⟩,hr⟩

def reduce (hc : 0 < c) (le : c ≤ d) (t : Vouch k hd Y) : Vouch k hc Y :=
  ⟨t.sp,(down ((station k U).F Y) le).push t.clip⟩

theorem Secured.down (h : Secured v t) (hc : 0 < c) (le : c ≤ d) :
    Secured v (reduce hc le t) where
  rank := h.rank
  guard := Guard.down (x := t.sp) h.guard le
  on := h.on.down_push hc le
  tenant := by
    obtain ⟨F,h⟩ := h.tenant
    have p := credential_down _ hc le h
    erw [← band_down _ hc hd le] at p
    exact ⟨F,p⟩

variable {K : Type} {G : UFrame K} [G.CI]
lemma match_comp (s : G.Reindex W) (zz : a.Ends K)
    {X : (eve L U).N} {f : Mid (eve L U) X Y} {fs}
    (h : (k.sight v (r.comp s) zz).MatchesArrow d f fs) :
    (k.sight v s zz).MatchesArrow d ((Carry.Ψ k v r).map f) fs := by
  have l := (k.train_rel v (r.comp s) zz (midMat f) _).mp h
  have e : (k.incl v (r.comp s)).e.mat (midMat f) =
      (k.incl v s).e.mat ((k.incl v r).e.mat (midMat f)) :=
    congrArg (L.rig G).actor.W.mop (v.incl_comp r s
      ((L.rig U).actor.W.munop (midMat f)))
  rw [e] at l
  exact (k.train_rel v s zz _ _).mpr l

lemma Guard.carry (h : Guard k v d x) : Guard k v d (Carry.spin k v r x) := by
  intro K G _ s zz
  obtain ⟨ys,⟨f,g,e⟩,hr⟩ := h (r.comp s) zz
  exact ⟨ys,⟨f,match_comp (f := x.val) r s zz g,e⟩,hr⟩

variable (v)
def haul (t : Vouch k hd Y) : Vouch k hd (Carry.φ k v r Y) :=
  ⟨Carry.spin k v r t.sp, (k.incl v r).wash hd t.clip⟩

theorem Secured.haul (h : Secured v t) : Secured v (Mitten.haul v r t) where
  rank := ((k.incl v r).e.rank_on (tip t.sp)).trans h.rank
  guard := Guard.carry (x := t.sp) r h.guard
  on := (k.incl v r).soap.on h.on
  tenant := by
    obtain ⟨F,p⟩ := h.tenant
    have g := Carry.credential k v r p
    erw [Carry.band_wash k v r h.on F] at g
    exact ⟨_,g⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
