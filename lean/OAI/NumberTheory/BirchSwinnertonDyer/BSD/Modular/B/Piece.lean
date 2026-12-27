module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Uniform.Thin

/-!
# Extracting a large piece with small residual eigenspace

For a lit operator f on a patching stage, take f(depth) and cut once
by z=0. Result: cardinal growth of degree q+3 and uniform bound on
the cardinality of the residual eigenspace. This is all we will need
of the augmentation group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


variable {V G I : Type*} [AddCommGroup V] {p : Primes} {H : AddSubgroup V}

def Intertwines.res {a : G → AddMonoid.End V} {f} (w : Intertwines H a f) :
    AddMonoid.End H :=
  (f.comp H.subtype).codRestrict H (fun x => w.mem _ x.property)

lemma Intertwines.res_comm [Group G] {a : G → AddMonoid.End V} {f}
    (w : Intertwines H a f) (h : Action H a) (g x) :
    w.res (h.rep g x) = h.rep g (w.res x) :=
  Subtype.ext (w.comm _ _ x.property)

def fiber (t : I → AddMonoid.End V) (e : I → ZMod p) : AddSubgroup V where
  carrier := {x | Fiber t e x}
  zero_mem' := by simp [Fiber]
  add_mem' := by
    rintro x y ⟨xp,hx⟩ ⟨yp,hy⟩
    simp [Fiber,xp,hx,yp,hy]
  neg_mem' := by
    rintro x ⟨xp,hx⟩
    simp [Fiber,xp,hx]


namespace Stage

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Uniform

variable {m b N : ℕ} {Q : Type*} {a : Deck p m Q → AddMonoid.End V}
  {t : I → AddMonoid.End V} {e : I → ZMod p}
  (s : Stage H a t e b N)

lemma cofree : Cofree p m s.action.rep where
  killed x := Subtype.ext (s.killed _ x.property)
  lift i hi x hx := by
    obtain ⟨y,hy,w⟩ := s.lift i hi x x.property (congrArg Subtype.val hx)
    exact ⟨⟨_,hy⟩,Subtype.ext w⟩
  averaging := by
    intro _
    obtain ⟨r,hr⟩ := s.averaging
    refine ⟨r,fun x => Subtype.ext ?_⟩
    change H.subtype _ = _
    rw [map_sum]
    exact hr x (fun _ => s.action.mem _ _ x.property)

lemma inside [Finite H] {W : AddSubgroup H} {P : V → Prop}
    (h : ∀ x ∈ W, P x.val) :
    Nat.card W ≤ Nat.card {x // x ∈ H ∧ P x} := by
  have : Finite {x // x ∈ H ∧ P x} :=
    Finite.of_injective (fun x => (⟨x,x.property.1⟩ : H))
      (fun _ _ e => by rw [Subtype.ext_iff] at e; exact Subtype.ext e)
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val.val,x.val.property,h _ x.property⟩)
    (fun _ _ e => by rw [Subtype.ext_iff] at e; exact Subtype.ext (Subtype.ext e))

lemma socle_card : Nat.card (depth p s.action.rep 1) ≤ b := by
  have := s.finite
  exact (inside (fun _ h => s.action.shallow_rep.mp h)).trans s.small

def delta (q : Q) := s.action.rep (diamond p m q) - 1

lemma delta_comm (q) (g) (x) :
    s.delta q (s.action.rep g x) = s.action.rep g (s.delta q x) := by

  simp only [delta,end_sub,AddMonoid.End.one_apply,map_sub]
  rw [← end_mul,← end_mul,← map_mul,← map_mul]
  rw [show diamond p m q * g = g * diamond p m q from Prod.ext
    (by simp [diamond]) (mul_comm _ _)]

def Y (S : Finset Q) : AddSubgroup H where
  carrier := {x | x.val ∈ fiber t e ∧ ∀ q ∈ S, s.delta q x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨(fiber _ _).add_mem hx hy, fun q hq => by rw [map_add,ex q hq,ey q hq,add_zero]⟩
  neg_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨(fiber _ _).neg_mem hx,fun q hq => by rw [map_neg,ex q hq,neg_zero]⟩

lemma stable (S) (g) : ∀ x ∈ s.Y S, s.action.rep g x ∈ s.Y S := by
  rintro x ⟨⟨xp,hx⟩,ex⟩
  refine ⟨⟨?_,fun i => ?_⟩, fun q hq => by rw [s.delta_comm,ex q hq,map_zero]⟩
  · rw [s.action.coe_rep, ← map_nsmul,xp,map_zero]
  · rw [s.action.coe_rep,(s.trace i).comm _ _ x.property,hx,map_nsmul]

variable [Fintype Q]


lemma Y_thin : Thin p s.action.rep (s.Y Finset.univ) N := by
  have := s.finite
  refine ⟨s.stable _,(inside ?_).trans_lt s.thin⟩
  rintro x ⟨⟨hx,ex⟩,sh⟩
  refine ⟨hx, fun d => ?_, s.action.shallow_rep.mp sh⟩
  let K := stabilizer p s.action.rep 0 x
  have fix := diamond_gen K
    (fun q => show Shallow p s.action.rep _ _ from shallow_zero.mpr (ex q (Finset.mem_univ q))) d
  have : s.action.rep (1,d) x = x :=
    sub_eq_zero.mp ((shallow_zero (p := p) (a := s.action.rep)).mp fix)
  exact congrArg Subtype.val this


def cut : AddMonoid.End H :=
  (Deck.uniform p m Q).z s.action.rep N (some (.inl 0)) (some (.inl 1)) (some (.inl 2))

lemma cut_comm (f : AddMonoid.End H) (hf : ∀ g x, f (s.action.rep g x) = s.action.rep g (f x))
    (x) : f (s.cut x) = s.cut (f x) :=
  (Deck.uniform p m Q).z_comm _ _ _ _ _ hf x

def E (S) := s.Y S ⊓ s.cut.ker

def raw (q b N : ℕ) := capacity b (q+4) ((q+4) * (4 * period N))

lemma full {q} (hq : Nat.card Q = q) : Nat.card (s.E Finset.univ) ≤ raw q b N := by
  have := s.finite
  let u := Deck.uniform p m Q
  have d : Nat.card (Fin 3 ⊕ Q)+1 = q+4 := by rw [Nat.card_sum,Nat.card_fin,hq]; omega
  rw [raw,← d]
  refine (AddSubgroup.card_le_of_le ?_).trans (u.card_depth s.socle_card _)
  rintro x ⟨hy,hz⟩
  obtain ⟨n,hn⟩ := exhaust s.action.rep u.pGroup (fun w => ⟨_,s.cofree.killed w⟩)
  apply u.z_bound _ _ _ s.Y_thin hy (show s.cut x = 0 from hz) _ ⟨_,hn x⟩
  rintro (_| (i|r)) h₀ h₁ h₂
  · exact Subtype.ext hy.1.1
  · fin_cases i <;> contradiction
  · exact hy.2 r (Finset.mem_univ _)


lemma step [DecidableEq Q] (S : Finset Q) (r) :
    Nat.card (s.E S) ≤ Nat.card (s.E (insert r S))^2 := by
  have := s.finite
  let D := s.delta r
  have join {x : H} (hx : x ∈ s.E S) (e : D x = 0) : x ∈ s.E (insert r S) := by
    refine ⟨⟨hx.1.1, fun q hq => ?_⟩,hx.2⟩
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact e
    · exact hx.1.2 q h
  have mem (x) (hx : x ∈ s.E S) : D x ∈ s.E (insert r S) := by
    have hy : D x ∈ s.Y S := (s.Y S).sub_mem (s.stable _ _ _ hx.1) hx.1
    have hz : s.cut (D x) = 0 := by
      rw [← s.cut_comm D (s.delta_comm r),show s.cut x=0 from hx.2,map_zero]
    apply join ⟨hy,hz⟩
    have sq := s.square r x x.property hx.1.1
    rw [_root_.sq] at sq
    exact Subtype.ext sq
  rw [sq]
  exact card_fiber _ _ (fun x => (⟨_,mem _ x.property⟩ : s.E _))
    (fun x y e => join ((s.E S).sub_mem x.property y.property)
      (by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val e))

def bound (q b N : ℕ) := raw q b N ^ (2^q)


lemma cut_bound {q} (hq : Nat.card Q = q) :
    Nat.card (s.E ∅) ≤ bound q b N := by
  classical
  have le (S) : Nat.card (s.E ∅) ≤ Nat.card (s.E S) ^ (2^S.card) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert r S hr ih =>
      rw [Finset.card_insert_of_notMem hr,pow_succ',pow_mul]
      exact ih.trans (Nat.pow_le_pow_left (s.step S r) _)
  refine (le Finset.univ).trans ?_
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,hq]
  exact Nat.pow_le_pow_left (s.full hq) _

def penalty (q d : ℕ) := scale (q+4) d

lemma penalty_pos (q d) : 0 < penalty q d := by unfold penalty scale; positivity

include s in
theorem piece {f : AddMonoid.End V} {q n d : ℕ} (hq : Nat.card Q = q)
    (hf : Intertwines H a f) (ht : Intertwines H t f)
    (lit : ∃ x ∈ H, Shallow p a d x ∧ f x ≠ 0)
    (hn : 0 < n) (hm : penalty q d * n ≤ m) :
    ∃ L : AddSubgroup V, L ≤ H.map f ∧ L ≤ depth p a (penalty q d * n) ∧
      (∀ i, ∀ x ∈ L, t i x ∈ L) ∧
      p.val^(n^(q+3)) ≤ Nat.card L ^ (penalty q d * p.val) ∧
      Nat.card ↥(L ⊓ fiber t e) ≤ bound q b N := by
  have := s.finite
  let u := Deck.uniform p m Q
  let r := penalty q d * n
  let M := (depth p s.action.rep r).map hf.res

  let W := M ⊓ s.cut.ker
  let L := W.map H.subtype
  have hf' := hf.res_comm s.action
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_,⟨⟨x,_,rfl⟩,_⟩,rfl⟩
    exact ⟨x,x.property,rfl⟩
  · rintro _ ⟨_,⟨⟨x,h,rfl⟩,_⟩,rfl⟩
    exact s.action.shallow_rep.mp (Shallow.map h hf.res (fun g y => ⟨g,(hf' g y).symm⟩))
  · rintro i _ ⟨_,⟨⟨x,h,rfl⟩,z⟩,rfl⟩
    let T := (s.trace i).res
    have tc := (s.trace i).res_comm s.action
    refine ⟨T (hf.res x),⟨⟨T x,Shallow.map h T (fun g y => ⟨g,(tc g y).symm⟩),
      Subtype.ext (ht.comm _ _ x.property)⟩,?_⟩,rfl⟩
    show s.cut _ = 0
    rw [← s.cut_comm T tc,show s.cut (hf.res x) = 0 from z,map_zero]

  · have card : Nat.card W = Nat.card L :=
      Nat.card_congr (W.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
    obtain ⟨x,mem,hx,ne⟩ := lit
    have lower : 2^(n^(q+4)) ≤ Nat.card M :=
      u.growth (d := d) s.cofree hf.res hf'
        ⟨⟨x,mem⟩,s.action.shallow_rep.mpr hx,fun h => ne (congrArg Subtype.val h)⟩
        (by rw [Nat.card_sum,Nat.card_fin,hq]; omega) hn le_rfl hm
    have upper : Nat.card M ≤ Nat.card W ^ r := u.z_cost _ _ _ _ hf' _
    rw [pow_mul, ← card]
    suffices h : 2^(n^(q+3)) ≤ Nat.card W ^ penalty q d by
      refine (Nat.pow_le_pow_left (show p.val ≤ 2^p.val from (Nat.lt_pow_self (by decide)).le)
        _).trans ?_
      rw [pow_right_comm]
      exact Nat.pow_le_pow_left h _
    apply (Nat.pow_le_pow_iff_left hn.ne').mp
    rw [← pow_mul,← pow_mul,← pow_succ]
    exact lower.trans upper
  · choose f hf eq using fun x : ↥(L ⊓ fiber t e) => x.property.1
    have mem (x) : f x ∈ s.E ∅ :=
      ⟨⟨by change H.subtype (f x) ∈ _; rw [eq]; exact x.property.2,by simp⟩,(hf x).2⟩
    refine (Nat.card_le_card_of_injective (fun x => ⟨_,mem x⟩)
      (fun x y h => Subtype.ext ?_)).trans (s.cut_bound hq)
    rw [Subtype.mk.injEq] at h
    rw [← eq,← eq,h]

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
