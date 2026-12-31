module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Stockade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cruise
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-!
# Matching at palms: coins
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    (H : Flight z w b g)

namespace Flight

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

abbrev Pennon (X : x.Spool) (X' : y.Spool) := Palm H.helm X.1 X'.1

abbrev core (X : x.Bark) : H.Pennon X.left (H.k.reach X).left :=
  H.helm.std X.1

open scoped Topology

theorem drift (X : x.Spool) {B : y.Bundle} (p : Palm H.helm X.1 B) :
    Tendsto (fun j => (y.B j).rank (B j)) V.f (𝓝 (x.Ws.rank X)) := by
  rw [x.rank]
  have t : ∀ᶠ i in U.f, Tendsto (fun j => (y.B j).rank (B j)) (b.over i).f
      (𝓝 ((x.B i).rank (X.1 i))) := by
    filter_upwards [p.hit, H.helm.fair] with i e h
    rw [← (e h).1]
    exact ((H.helm.foot i h).lens.tendsto_rank (p.row i h).cross).congr'
      ((e h).2.mono fun j => congrArg (y.B j).rank)
  intro s hs
  exact b.eventually_iff.mpr
    ((t.and ((Bench.Thread.tendsto X).eventually (eventually_eventually_nhds.mpr hs))).mono
      fun _ n => n.1 n.2)

theorem height {A : x.Bundle} {B : y.Bundle} (p : Palm H.helm A B)
    (h : x.Short A) : y.Short B :=
  ⟨_, H.drift ⟨A, h⟩ p (ge_mem_nhds (lt_add_one _))⟩

theorem tether (p : H.Pennon X X') : x.Ws.rank X = y.Ws.rank X' :=
  tendsto_nhds_unique (H.drift X p) (by rw [y.rank]; exact Bench.Thread.tendsto X')

def Coin (p : H.Pennon X X') (q : H.Pennon Y Y')
    (f : x.Ws.arr X Y) (f' : y.Ws.arr X' Y') : Prop :=
  ∃ v v', p.Rel q v v' ∧ Shows f v ∧ Shows f' v'

variable {H}

theorem cert_iff {p : H.Pennon X X'} {c : Cover g X X'} :
    H.Cert p c ↔
    ∀ T f f', H.Coin p (H.core T) f f' → c.pass (H.k.cover T) f = f' := by
  constructor
  · rintro h T f f' ⟨v, v', r, l, u⟩
    rw [← l.2.2, ← u.2.2]
    exact h.exits T _ _ r
  · exact fun h => ⟨rfl, rfl, fun T v v' r =>
      h T _ _ ⟨_, _, r, shows_loop rfl rfl v, shows_loop rfl rfl v'⟩⟩

namespace Coin
variable {p : H.Pennon X X'} {q : H.Pennon Y Y'} {r : H.Pennon Z Z'}
    {f : x.Ws.arr X Y} {f' : y.Ws.arr X' Y'}

theorem seq (h : H.Coin p q f f') {m m'} (k : H.Coin q r m m') :
    H.Coin p r (f ≫ₐ m) (f' ≫ₐ m') := by
  obtain ⟨_, _, a, l, u⟩ := h
  obtain ⟨_, _, b, s, t⟩ := k
  exact ⟨_, _, a.seq b, l.seq s, u.seq t⟩

abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Flight.Pennon.pair
    (p : H.Pennon X X') (q : H.Pennon Y Y') : H.Pennon (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  p.zip q

variable (r)
theorem wr (h : H.Coin p q f f') :
    H.Coin (p.pair r) (q.pair r) (x.Ws.A.wr f Z) (y.Ws.A.wr f' Z') := by
  obtain ⟨_, _, a, l, u⟩ := h
  exact ⟨_, _, a.wr r, l.wr rfl, u.wr rfl⟩

theorem wl (h : H.Coin p q f f') :
    H.Coin (r.pair p) (r.pair q) (x.Ws.A.wl Z f) (y.Ws.A.wl Z' f') := by
  obtain ⟨_, _, a, l, u⟩ := h
  exact ⟨_, _, a.wl r, l.wl rfl, u.wl rfl⟩

theorem core {A B : x.Bark} {f f'}
    (h : H.Coin (H.core A) (H.core B) f f') :
    (H.k.cover A).pass (H.k.cover B) f = f' := by
  obtain ⟨v, v', a, l, u⟩ := h
  rw [shows_iff] at l u
  subst f f'
  apply (H.k.cover A).bridge.hom_isIso.cancel_left.mp
  rw [Cover.hom_pass]
  apply H.latch
  filter_upwards [a, H.helm.fair] with i t fair
  intro good
  obtain ⟨f₀, g₀, c, l, u⟩ := t fair
  obtain eq : f₀ = v i := eq_of_heq l
  subst f₀
  refine c.congr ?_
  filter_upwards [u, b.back i] with j uj e
  subst i
  rw [b.slice_base]
  exact eq_of_heq uj

end Coin

variable (H)

abbrev flag : H.Pennon (tUnit _) (tUnit _) := H.helm.unit

theorem unity_coin :
    H.Coin H.flag (H.core (Bark.unit x)) (x.Ws.F.map (Bark.unity x))
      (y.Ws.F.map (Bark.unity y)) := by
  refine ⟨_, _, ?_, shows_wire _, shows_wire _⟩
  exact .of_forall fun i h => ⟨_, _, (H.helm.foot i h).src.unit.rel,
    .refl _, .of_forall fun _ => .refl _⟩

theorem mul_coin (A B : x.Bark) :
    H.Coin ((H.core A).pair (H.core B)) (H.core (A.zip B)) (x.Ws.F.map (A.mul B))
      (y.Ws.F.map ((H.k.reach A).mul (H.k.reach B))) := by
  refine ⟨_, _, ?_, shows_wire _, shows_wire _⟩
  refine .of_forall fun i h => ⟨_, _, ((H.helm.foot i h).src.mul _ _).rel,
    .refl _, ?_⟩
  filter_upwards [b.back i] with j e
  subst i; rfl

theorem loose {r : S.Region} (hr : S.Bank r) :
    H.helm.Clears (fun _ => ⊥) (fun _ => r) :=
  (H.free r hr).mono fun _ c z => Lens.Issues₂.clears (c z.good)
    (.of_forall fun j => (y.salt j).split) (.of_forall fun _ => hr)

theorem mint (p : H.Pennon X X') (q : H.Pennon X Y')
    {r : S.Region} (hr : S.Bank r) :
    ∃ f', H.Coin p q (aid _) f' ∧ y.Ws.stored.Supports (V.cls (fun _ => r)) f' := by
  obtain ⟨v, t, u⟩ := p.clears q (H.loose hr) (fun _ => aid _)
    (.of_forall fun i => (x.B i).s.supports_aid ..)
  have a : Shows (X := X) (Y := X) (aid _) (fun i => aid ((x.B i).F (X.1 i))) :=
    (shows_iff ..).mpr (x.deck.map_aid _)
  have d : Shows (y.cast X' Y' v) v := (shows_iff ..).mpr rfl
  exact ⟨_, ⟨_, _, t, a, d⟩, d.supports _ u⟩

private theorem minted {A : x.Bark} {p : H.Pennon A.left X'} {f k}
    (i : H.Coin (H.core A) p (aid _) f)
    (o : H.Coin p (H.core A) (aid _) k) :
    f ≫ₐ k = aid _ ∧ f.IsIso ∧ k.IsIso := by
  have e := (i.seq o).core.symm
  rw [Mor.aid_seq, Cover.pass_aid] at e
  have r : len y.E (y.Ws.F (H.k.reach A).left) = len y.E (y.Ws.F X') := by
    erw [y.Ws.len_eq, y.Ws.len_eq]
    exact (H.tether (H.core A)).symm.trans (H.tether p)
  have h : (f ≫ₐ k).IsIso := by rw [e]; exact (IsoA.refl _).hom_isIso
  have sf := (len y.E).rk_monic h.monic.of_seq
  have sk := (len y.E).rk_epic h.epic.of_seq
  exact ⟨e, (len_faithful _).isIso_iff.mpr ⟨sf, sf.trans r⟩,
    (len_faithful _).isIso_iff.mpr ⟨sk.trans r, sk⟩⟩

theorem mint_in {A : x.Bark} (p : H.Pennon A.left X') :
    ∃ f, H.Coin (H.core A) p (aid _) f ∧ f.IsIso ∧ y.Ws.stored.Supports ⊥ f := by
  obtain ⟨r, t, br, bt, -, -, d⟩ := S.bank_top.split
  obtain ⟨k, o, -⟩ := H.mint p (H.core A) br
  obtain ⟨f, i, s⟩ := H.mint (H.core A) p br
  obtain ⟨g, j, u⟩ := H.mint (H.core A) p bt
  obtain ⟨e, b, c⟩ := H.minted i o
  obtain rfl : f=g := c.cancel_right.mp (e.trans (H.minted j o).1.symm)
  have v := s.inf u
  rw [((V.cls_disjoint _ _).mpr (.of_forall fun _ => d)).eq_bot] at v
  exact ⟨_, i, b, v⟩

theorem mint_out (p : H.Pennon X X') :
    ∃ A f k, H.Coin p (H.core A) f k ∧ k.IsIso := by
  obtain ⟨A, rfl⟩ := Bark.exists_left X
  obtain ⟨k, o, -⟩ := H.mint p (H.core A) S.bank_top
  obtain ⟨f, i, -⟩ := H.mint (H.core A) p S.bank_top
  exact ⟨_, _, _, o, (H.minted i o).2.2⟩

theorem voucher (p : H.Pennon X X') : ∃ c : Cover g X X', H.Cert p c := by
  obtain ⟨A, rfl⟩ := Bark.exists_left X
  obtain ⟨f, i, b, s⟩ := H.mint_in p
  let d := H.k.cover A
  let c : Cover g A.left X' :=
    ⟨d.bridge.trans b.iso, d.free.seq ((supports_pull y.W y.t ..).mp s)⟩
  refine ⟨c, cert_iff.mpr ?_⟩
  intro B u v o
  have e : d.pass c (aid _) = f := by
    apply d.bridge.hom_isIso.cancel_left.mp
    erw [Cover.hom_pass, g.map_aid, Mor.aid_seq]
    rfl
  apply b.cancel_left.mp
  rw [← (i.seq o).core]
  rw [← e]
  exact (d.pass_seq c _ _ _).symm

variable {H}
    {p : H.Pennon X X'} {q : H.Pennon Y Y'}
    {c : Cover g X X'} {d : Cover g Y Y'}

theorem Coin.slide (hc : H.Cert p c) (hd : H.Cert q d)
    {f k} (i : H.Coin p q f k) : c.pass d f = k := by
  obtain ⟨A, u, v, o, hv⟩ := H.mint_out q
  apply hv.cancel_right.mp
  rw [← cert_iff.mp hc A _ _ (i.seq o)]
  rw [← cert_iff.mp hd A _ _ o]
  exact (c.pass_seq d _ _ _).symm

theorem Coin.paid {A f k} (i : H.Coin p (H.core A) f k)
    (h : k.IsIso) (e : c.pass (H.k.cover A) f = k) :
    H.Cert p c := by
  obtain ⟨d, hd⟩ := H.voucher p
  rw [Cover.eq_of_pass e (cert_iff.mp hd A _ _ i) h]
  exact hd

theorem unique_voucher {d : Cover g X X'} (hc : H.Cert p c) (hd : H.Cert p d) : c=d := by
  obtain ⟨A, u, v, i, h⟩ := H.mint_out p
  exact Cover.eq_of_pass (cert_iff.mp hc A _ _ i) (cert_iff.mp hd A _ _ i) h

theorem pair_voucher (hc : H.Cert p c) (hd : H.Cert q d) :
    H.Cert (p.pair q) (c.zip d) := by
  obtain ⟨A, u, v, i, h⟩ := H.mint_out p
  obtain ⟨B, f, k, j, t⟩ := H.mint_out q
  refine ((i.wr q).seq ((j.wl _).seq (H.mul_coin A B))).paid ?_ ?_
  · exact (y.Ws.A.wrIso h.iso _).hom_isIso.seq
      ((y.Ws.A.wlIso _ t.iso).hom_isIso.seq (y.Ws.F.map_isIso (Bark.mul_isIso ..)))
  · rw [Cover.pass_seq _ ((H.k.cover A).zip d), Cover.pass_wr,
      cert_iff.mp hc A _ _ i, Cover.pass_seq _ ((H.k.cover A).zip (H.k.cover B)), Cover.pass_wl,
      cert_iff.mp hd B _ _ j, Castor.pass_mul]
    rfl

theorem certify (H : Flight z w b g) : H.Certified where
  short p := H.height p
  exists_cert p l r := by subst l r; exact H.voucher _
  unique a d := by
    obtain rfl := a.left; obtain rfl := a.right
    exact unique_voucher a d
  std T := cert_iff.mpr (fun _ _ _ i => i.core)
  unit := H.unity_coin.paid (y.Ws.F.map_isIso Bark.unity_isIso) H.k.pass_unity
  zip a d := by
    obtain rfl := a.left; obtain rfl := a.right
    obtain rfl := d.left; obtain rfl := d.right
    exact pair_voucher a d
  natural a d i := by
    obtain rfl := a.left; obtain rfl := a.right
    obtain rfl := d.left; obtain rfl := d.right
    exact Coin.slide a d ⟨_, _, i, shows_loop rfl rfl _, shows_loop rfl rfl _⟩
end Flight

omit [Serre.Available] in
theorem pawned : CertLaw where
  holds := Flight.certify

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
