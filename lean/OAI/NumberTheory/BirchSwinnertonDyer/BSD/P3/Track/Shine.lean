module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Firm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Relay

/-!
# Refining operators as scalar matrices

Compute in any window with enough axes: the data are the global
ordinary twist and lamp (including mode in the unary case).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Track
open P2 SharedCat Log Common.Hodge Refinement
open scoped RootOrder

variable (R : Realization) [R.World] {c p : Nat.Primes} {z : ℝ}
  (n : ℕ) {d : Plain (Axis z)} {l : Lamp c p (Axis z)}
  {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {B : AxBlock (Axis z) I} {C : AxBlock (Axis z) J}
  {x : Root I} {y : Root J} {k : Lamp c p I} {k' : Lamp c p J}

local notation "W" => R.framem (c.val ^ n)

omit [R.World] in
theorem Firm.home (h : Firm R.ref d) :
    (WideLayout ℝ Seam R.ref_nn).Good (big R.ref d) :=
  (h.inflate (incl z) R.ref_nn).good _

abbrev node (c : Nat.Primes) (n : ℕ) (h : Firm R.ref d) :=
  (R.framem (c.val ^ n)).raw (h.home R)

namespace Sees

@[expose] def gleamHere (s : Sees R.ref B d l x k) (h : Ready R.ref d l) :=
  emit ((W).atIso (s.loc h R.ref_nn)) (glow R n B.booth (s.on h))

@[expose] def gleam (s : Sees R.ref B d l x k) (h : Ready R.ref d l) :
    End (node R c n h.firm) :=
  (s.gleamHere R n h).coeHom.raw

theorem gleam_grow (s : Sees R.ref B d l x k) (h : Ready R.ref d l)
    (a : I ↪ J) (b : B.Sub a C) :
    s.gleam R n h = (s.grow b).gleam R n h :=
  (W).emit_grow _ b.booth (s.loc h R.ref_nn) ((s.grow b).loc h R.ref_nn)
    _ _ ((relays R c p).grow n a b.booth (s.on h) ((s.grow b).on h))

theorem gleam_eq (s : Sees R.ref B d l x k) (t : Sees R.ref C d l y k')
    (h : Ready R.ref d l) :
    s.gleam R n h = t.gleam R n h := by
  obtain ⟨K,_,_,D,a,b,ha,hb⟩ := joint_block B C
  rw [s.gleam_grow R n h a ha, t.gleam_grow R n h b hb]
  have e := Twist.inflate_injective _ _ ((s.grow ha).eq.trans (t.grow hb).eq.symm)
  have g := Lamp.map_injective _ ((s.grow ha).map.trans (t.grow hb).map.symm)
  congr!

end Sees

private theorem existsShine (h : Ready R.ref d l) :
    ∃ u : End (node R c n h.firm), ∀ {I : Type} [Finite I] [LinearOrder I] {B : AxBlock (Axis z) I}
      {x k} (s : Sees R.ref B d l x k), u = s.gleam R n h := by
  obtain ⟨I,_,_,B,-,hc⟩ := find_block _ h.needs_finite
  obtain ⟨_,_,s⟩ := sees B hc
  exact ⟨_,fun t => s.gleam_eq R n t h⟩

def shine (h : Ready R.ref d l) : End (node R c n h.firm) :=
  (existsShine R n h).choose

theorem shine_eq (h : Ready R.ref d l) (s : Sees R.ref B d l x k) :
    shine R n h = s.gleam R n h :=
  (existsShine R n h).choose_spec _

theorem shine_over (h : Ready R.ref d l) :
    (shine R n h).coeHom.over
      (R.paletteMod (c.val ^ n) (insert z (incl z '' needs R.ref d l))) := by
  obtain ⟨I,_,_,B,e,hc⟩ := find_block _ h.needs_finite
  obtain ⟨_,_,s⟩ := sees B hc
  rw [shine_eq R n h s, ← e]
  exact (s.gleamHere R n h).coeHom.raw_over

theorem shine_commute (h : Ready R.ref d l) {l'} (h' : Ready R.ref d l') (a : ApartLamp l l') :
    Commute (shine R n h) (shine R n h') := by
  obtain ⟨I,_,_,B,-,hc⟩ := find_block _ (h.needs_finite.union h'.needs_finite)
  obtain ⟨x,k,s⟩ := sees B (Set.subset_union_left.trans hc)
  obtain ⟨y,k',t⟩ := sees B (Set.subset_union_right.trans hc)
  obtain rfl := Twist.inflate_injective _ _ (s.eq.trans t.eq.symm)
  rw [shine_eq R n h s, shine_eq R n h' t]
  have u := glow_commute R n B.booth (s.on h) (t.on h')
    (apart_local (a := B.k) (by rwa [s.map, t.map]))
  exact (u.map (emit ((W).atIso (s.loc h R.ref_nn)))).map
    ((RawOver.forget _).mapEndRingHom _)

theorem shine_idem {m i f r} (h : Ready R.ref d (Lamp.unary (c := c) (p := p) m i f r)) :
    IsIdempotentElem (shine R n h) := by
  obtain ⟨I,_,_,B,-,hc⟩ := find_block _ h.needs_finite
  obtain ⟨x,k,s⟩ := sees B hc
  rw [shine_eq R n h s]
  cases k with
  | witt => cases s.map
  | unary =>
    exact ((glow_idem R n B.booth (s.on h)).map
      (emit ((W).atIso (s.loc h R.ref_nn)))).map ((RawOver.forget _).mapEndRingHom _)

theorem shine_witt (hd : Firm R.ref d) :
    ∃ φ : SeatTone p →+* End (node R p n hd), ∀ x, shine R n (hd.ready (c := p) rfl x) = φ x := by
  obtain ⟨I,_,_,B,-,hc⟩ := find_block _ hd.finite
  have e := big_booth B (Twist.inflate_restrict _ _ hc)
  have s x : Sees R.ref B d (Lamp.witt (p := p) rfl x) _ (.witt rfl x) := ⟨e,rfl⟩
  have h := hd.ready (c := p) rfl
  obtain ⟨w,t⟩ := glow_witt R n B.booth (fun x => (s x).on (h x))
  let i := (R.framem (p.val ^ n)).atIso ((s 0).loc (h 0) R.ref_nn)
  refine ⟨((RawOver.forget _).mapEndRingHom _).comp ((emit i).comp w), fun x => ?_⟩
  rw [shine_eq R n (h x) (s x)]
  erw [RingHom.comp_apply, RingHom.comp_apply, ← t x]
  rfl

theorem shine_red (h : Ready R.ref d l) {m n : ℕ} (le : m ≤ n) :
    Raw.Sent (R.red (pow_dvd_pow c.val le)) (shine R n h).coeHom (shine R m h).coeHom := by
  obtain ⟨I,_,_,B,-,hc⟩ := find_block _ h.needs_finite
  obtain ⟨x,k,s⟩ := sees B hc
  rw [shine_eq R n h s, shine_eq R m h s]
  refine (R.redBase (pow_dvd_pow c.val le)).emit_sent (s.loc h R.ref_nn)
    (glow R n B.booth (s.on h)) (glow R m B.booth (s.on h)) ?_
  cases k <;> exact (relays R c p).red le B.booth (s.on h) (s.on h)

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
