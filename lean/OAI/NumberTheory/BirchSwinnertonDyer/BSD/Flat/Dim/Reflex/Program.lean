module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Socket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Side.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Side.Side
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Net
import Mathlib.Tactic.GCongr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-! Side circuit: universal occupancy cycles and programmable SIMD switching. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim.Reflex.Side

open Cir Function
open scoped Classical
open Fintype (card)

abbrev J := Fin 3
abbrev K := (J → Bool) × Bool

def test (k : K → Bool) (x : J → Bool) : ℚ :=
  if k (x,false) then 0 else if k (x,true) then -1 else 1

lemma dig (k x) : Dig (test k x) := by unfold test; split_ifs <;> simp

lemma test_onto (f : (J → Bool) → ℚ) (h : ∀ x, Dig (f x)) :
    ∃ k, test k = f := by
  refine ⟨fun p ↦ if p.2 then decide (f p.1 = -1) else decide (f p.1 = 0), ?_⟩
  funext x
  rcases h x with e|e|e <;> simp [test,e]
  exact Eq.symm

variable {L P : Type}

def bits (x : L → P → Bool) : P × L → Bool :=
  fun (p,l) ↦ x l p

lemma bits_injective : Injective (bits (P := P) (L := L)) :=
  fun _ _ h ↦ funext fun l ↦ funext fun p ↦ congrFun h (p,l)

lemma extraction {c} {g : (L → P → Bool) → ℚ} (h : Easy c g) :
    ∃ (V S : Type) (_ : Fintype V) (_ : Fintype S) (pin : P × L → V)
      (refs : S → J → V) (key : S → K → Bool),
      Nonempty V ∧ card V ≤ 4*c + 3 ∧ card S ≤ c+3 ∧
      ∀ x, g x = ∑ y : V → Bool, if y ∘ pin = bits x then
        ∏ s, test (key s) (y ∘ refs s) else 0 := by
  let g' (z : Unit → P × L → Bool) := g (fun l p ↦ z () (p,l))
  have hi : Sim c g' := by
    rw [easy_iff,sim_iff] at h
    rw [sim_iff]
    obtain ⟨Ω,fin,film,lab,size,entropy,obs,val⟩ := h
    refine ⟨Ω,fin,film,fun ω i ↦ bits (lab ω i),size,entropy,?_,?_⟩
    · rintro _ ⟨⟨p,l⟩,_,rfl,rfl⟩
      exact obs (fun a ↦ a l p) ⟨l, _, ⟨p,_,rfl,rfl⟩, rfl⟩
    · intro z
      obtain ⟨x,rfl⟩ : ∃ x, z = fun i ↦ bits (x i) :=
        ⟨fun i l p ↦ z i (p,l), rfl⟩
      change g (x ()) = _
      refine (val x).trans ?_
      apply Finset.sum_congr rfl
      intro ω _
      congr 1
      exact propext ⟨fun h ↦ funext fun i ↦ congrArg bits (congrFun h i),
        fun h ↦ funext fun i ↦ bits_injective (congrFun h i)⟩

  obtain ⟨n,nv,nt,v⟩ := hi.net
  let refs : Option n.T → J → Option n.V := fun
    | none => fun _ ↦ none
    | some t => some ∘ n.read t
  let check : Option n.T → (J → Bool) → ℚ := fun
    | none => fun x ↦ if x 0 then 0 else 1
    | some t => (n.gate t).table ((n.gate t).mask ())
  have hcheck (s x) : Dig (check s x) := by
    cases s with
    | none => cases hx : x 0 <;> simp [check,hx]
    | some t => exact (n.gate t).small _ _
  choose key hk using fun s ↦ test_onto _ (hcheck s)
  refine ⟨Option n.V, Option n.T, inferInstance, inferInstance, some ∘ n.pin, refs,
    key, inferInstance, by simp; omega, by simp; omega, fun x ↦ ?_⟩
  change g' (fun _ ↦ bits x) = _
  rw [← v]
  simp only [hk, Fintype.prod_option]
  unfold Net3.val
  let e (z : n.Vars) (r : Option n.V) := r.elim false (fun a ↦ z a ())
  refine @Fintype.sum_of_injective ℚ _ _ (_) (_) (_) e ?_ _ _ ?_ ?_
  · exact fun _ _ h ↦ funext fun a ↦ funext fun | () => congrFun h (some a)
  · intro y hy
    have yn : y none = true := by
      by_contra! hc
      have hc' : y none = false := by simpa using hc
      exact hy ⟨fun a _ ↦ y (some a), funext fun | none => hc'.symm | some _ => rfl⟩
    simp [check,refs,yn]

  · intro z
    have iffpin : n.pins z = (fun _ ↦ bits x) ↔
        e z ∘ some ∘ n.pin = bits x := by
      exact ⟨fun h ↦ congrFun h (), fun h ↦ funext fun | () => h⟩
    simp only [iffpin,check,refs,Function.comp_apply,e,Option.elim_none]
    simp [Net3.sign, Gate3.eval, Gate3.atLane, Function.comp_def]

variable {B T R U : Type} [AddCommGroup L] [AddCommGroup B] {m : ℕ}

structure Board (B T R U P L : Type) (m : ℕ) where
  step : Fin m → B × L
  bank : (P ⊕ ((T × J) ⊕ R)) ↪ B
  tap : ((Fin m × B) ⊕ (T × K)) ↪ U

namespace Board

variable (w : Board B T R U P L m)

def pin : P × L → B × L := fun (p,l) ↦ (w.bank (.inl p),l)
def pos (t : T) (j : J) := w.bank (.inr (.inl (t,j)))
def slot : T × L → J → B × L := fun (t,l) j ↦ (w.pos t j,l)

abbrev Tape (L U : Type) := L → U → Bool

def sw (u : Tape L U) (k : Fin m) : B × L → Bool :=
  fun (b,l) ↦ u l (w.tap (.inl (k,b)))

def key (u : Tape L U) : T × L → K → Bool :=
  fun (t,l) k ↦ u l (w.tap (.inr (t,k)))

variable [Fintype B] [Fintype T] [Fintype L]

def side (u : Tape L U) (x : L → P → Bool) : ℚ :=
  eval w.step w.pin w.slot test (w.sw u) (w.key u) (bits x)


lemma realizes [Fintype R] (hs : Reaches w.step) {c : ℕ}
    (reserve : 4*c + 3 ≤ card R * card L) (sites : c+3 ≤ card T * card L)
    (g : (L → P → Bool) → ℚ) (hg : Easy c g) :
    ∃ tape, w.side tape = g := by
  obtain ⟨V,S,_,_,obs,refs,key,_,cv,cs,h⟩ := extraction hg
  let rv : V ↪ R × L := (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod]; exact cv.trans reserve)).some
  let ts : S ↪ T × L := (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod]; exact cs.trans sites)).some
  let seat (v : V) := (w.bank (.inr (.inr (rv v).1)), (rv v).2)
  have inj : Injective (Sum.elim w.pin (Sum.elim (uncurry w.slot) seat)) := by
    rintro (p|q|v) (p'|q'|v') <;>
      simp [pin, uncurry, slot, pos, seat, w.bank.injective.eq_iff]
    · exact Prod.ext
    · exact fun h1 h2 h3 ↦ Prod.ext (Prod.ext h1 h3) h2
    · exact fun h1 h2 ↦ rv.injective (Prod.ext h1 h2)
  obtain ⟨sw,k,univ⟩ := universal (pin := w.pin) (slot := w.slot)
      (seat := seat) (test := test) hs inj ⟨fun _ ↦ false, fun _ ↦ rfl⟩
      ts.injective obs refs key
  · let control (l) := Sum.elim
      (fun (i,b) ↦ sw i (b,l))
      (fun (t,j) ↦ k (t,l) j)
    let tape (l) := extend w.tap (control l) (fun _ ↦ false)
    have csw : w.sw tape = sw := by
      funext i p
      exact w.tap.injective.extend_apply (control p.2) (fun _ ↦ false) (.inl (i,p.1))
    have ck : w.key tape = k := by
      funext t j
      exact w.tap.injective.extend_apply (control t.2) (fun _ ↦ false) (.inr (t.1,j))

    refine ⟨tape, funext fun x ↦ ?_⟩
    rw [side, csw, ck, univ, h x]


abbrev State (L U B : Type) := Tape L U × (B × L → Bool)

def layers (s : State L U B) :=
  walk w.step (w.sw s.1) s.2

def value (s : State L U B) (q : T × L) :=
  test (w.key s.1 q) (s.2 ∘ w.slot q)

def Good (s : State L U B) :=
  w.layers s (Fin.last m) = s.2 ∧ ∀ q, w.value s q ≠ 0

abbrev World := {s // w.Good s}

abbrev Panel (U P : Type) := (U → Bool) × (P → Bool)

def lab (s : State L U B) (l : L) : Panel U P :=
  (s.1 l, fun p ↦ s.2 (w.pin (p,l)))

variable [Fintype U]

lemma side_eq (z : L → Panel U P) :
    w.side (fun l ↦ (z l).1) (fun l ↦ (z l).2) =
      ∑ ω : w.World, if w.lab ω.1 = z then ∏ q, w.value ω.1 q else 0 := by
  let u := fun l ↦ (z l).1
  let out := fun l ↦ (z l).2
  let sgn (s : State L U B) :=
    if w.layers s (Fin.last m) = s.2 ∧ w.lab s = z then ∏ q, w.value s q else 0
  trans ∑ s, sgn s
  · unfold side eval
    refine @Fintype.sum_of_injective ℚ _ _ (_) (_) (_) (fun x ↦ (u,x)) ?_ _ _ ?_ ?_
    · exact fun _ _ h ↦ congrArg Prod.snd h
    · intro s hs
      unfold sgn
      rw [_root_.ite_eq_right]
      rintro ⟨_,h⟩
      apply hs
      exact ⟨s.2, Prod.ext (funext fun l ↦ congrArg Prod.fst (congrFun h.symm l)) rfl⟩

    · intro x
      have iff : w.lab (u,x) = z ↔ x ∘ w.pin = bits out := by
        refine ⟨fun h ↦ funext fun (p,l) ↦ ?_, fun h ↦ funext fun l ↦
          Prod.ext rfl (funext fun p ↦ congrFun h (p,l))⟩
        exact congrFun (congrArg Prod.snd (congrFun h l)) p
      simp only [sgn,iff]
      rfl
  · symm
    refine Fintype.sum_of_injective _ (Subtype.val_injective) _ _ ?_ ?_
    · intro s hs
      unfold sgn
      split
      · rename_i h
        by_contra hn
        apply hs
        exact ⟨⟨s,h.1,fun q ↦ Finset.prod_ne_zero_iff.mp hn q (Finset.mem_univ q)⟩,rfl⟩
      · rfl
    · intro ω
      simp [sgn,ω.2.1]

def inSig (u : U) (ω : w.World) (l : L) := ω.1.1 l u
def varSig (b : B) (ω : w.World) (l : L) := ω.1.2 (b,l)

def ports : Ports w.World L := Set.range w.inSig ∪ Set.range w.varSig

def read (f : Oracle w.World L) : State L U B :=
  (fun l u ↦ f.run (w.inSig u) l, fun (b,l) ↦ f.run (w.varSig b) l)

def signal (k : Fin (m+1)) (b : B) (ω : w.World) (l : L) :=
  w.layers ω.1 k (b,l)

variable [Masks L]

omit [Fintype T] [Fintype U] in
lemma mux_paid :
    Paid (m * (card B * 80)) (fun f ↦ w.layers (w.read f) (Fin.last m) = (w.read f).2)
      (fun f ω ↦ w.read f = ω.1) (fun _ ↦ 1) := by
  let ctrl t b := w.inSig (w.tap (.inl (t,b)))
  refine (Paid.pi fun t : Fin m ↦ Paid.pi fun b : B ↦
    Paid.mux (w.step t).2 (ctrl t b) (w.signal t.castSucc b)
      (w.signal t.castSucc (b + (w.step t).1)) (w.signal t.succ b)
      (by
        intro ω l
        simp only [signal,layers,walk_succ,ctrl,inSig,sw]
        split <;> rfl)).imp (by simp) (by simp) ?_
  intro f pass
  have faithful (k : Fin (m+1)) (b : B) (l : L) :
      f.run (w.signal k b) l = w.layers (w.read f) k (b,l) := by
    induction k using Fin.induction generalizing b l with
    | zero =>
      have : w.signal 0 b = w.varSig b := by funext ω l; simp [signal,layers,varSig]
      rw [this,layers,walk_zero]; rfl

    | succ t ih =>
      rw [pass,ih,ih]
      simp only [layers, walk_succ, sw, read, ctrl]
      split <;> rfl
  constructor
  · funext p
    rcases p with ⟨b,l⟩
    have : w.signal (Fin.last m) b = w.varSig b := by
      funext ω l
      rw [signal,ω.2.1]
      rfl
    rw [← faithful,this]
    rfl
  · intro ω h t b
    have agree (k) (b) : f.run (w.signal k b) = w.signal k b ω := by
      funext l
      rw [faithful,h]; rfl
    refine ⟨funext fun l ↦ ?_, agree _ _, agree _ _⟩
    exact congrFun (congrFun (congrArg Prod.fst h) l) _


omit [Fintype B] [Fintype U] in
lemma test_paid :
    Paid (card T * 10485760) (fun f ↦ ∀ q, w.value (w.read f) q ≠ 0)
      (fun f ω ↦ w.read f = ω.1)
      (fun ω ↦ ∏ q, w.value ω.1 q) := by
  let inp t : K ⊕ J → w.World → L → Bool :=
    Sum.elim (fun k ↦ w.inSig (w.tap (.inr (t,k)))) (fun j ↦ w.varSig (w.pos t j))
  let tab (b : K ⊕ J → Bool) := test (b ∘ Sum.inl) (b ∘ Sum.inr)
  have cost : card (K ⊕ J) = 19 := by simp [K,J]
  refine (Paid.pi fun t ↦ Paid.table (inp t) (fun _ ↦ 0) tab (fun _ ↦ dig _ _)
    (by
      intro ω l
      simp only [add_zero]
      exact ω.2.2 (t,l))).imp ?_ ?_ ?_
  · simp only [cost, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact le_rfl
  · intro ω
    rw [Fintype.prod_prod_type]
    simp only [add_zero]
    rfl
  · intro f hf
    simp only [add_zero] at hf
    refine ⟨fun (t,l) ↦ hf t l, ?_⟩
    intro ω h t i
    funext l
    cases i with
    | inl k => exact congrFun (congrFun (congrArg Prod.fst h) l) (w.tap (.inr (t,k)))
    | inr j => exact congrFun (congrArg Prod.snd h) (w.pos t j,l)


theorem sim_side :
    Sim (m * (card B * 80) + card T * 10485760 + (card U + card B))
      (fun z : L → Panel U P ↦ w.side (fun l ↦ (z l).1) (fun l ↦ (z l).2)) := by
  refine (w.mux_paid.both w.test_paid).sim w.ports (fun ω ↦ w.lab ω.1)
    ?_ ?_ ?_ (Nat.le_add_right ..) ?_ ?_
  · rintro _ (⟨_,⟨u,_,rfl,rfl⟩,rfl⟩ | ⟨_,⟨p,_,rfl,rfl⟩,rfl⟩)
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨w.bank (.inl p),rfl⟩
  · intro x y h
    exact Subtype.ext (Prod.ext
      (funext fun l ↦ funext fun u ↦ congrFun (h _ (Or.inl ⟨u,rfl⟩)) l)
      (funext fun (b,l) ↦ congrFun (h _ (Or.inr ⟨b,rfl⟩)) l))
  · intro f pass
    refine ⟨⟨w.read f, pass⟩, ?_, rfl,rfl⟩
    rintro _ (⟨u,rfl⟩ | ⟨b,rfl⟩) <;> rfl
  · apply le_trans (b := 2 ^ ((card U + card B)*card L))
    · apply le_trans (b := card (State L U B))
      · exact Fintype.card_subtype_le ..
      · simp [State,Tape,add_mul,pow_add,pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  · intro z
    simp only [one_mul]
    exact w.side_eq z

end Board

lemma double (n) (x : Binary n) : x+x=0 := by
  funext i
  change x i + x i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

public theorem hasSide_of (p : Params) (b t : ℕ)
    (reserve : 4*p.M + 3 ≤ t * p.H)
    (pins : 4*p.B ≤ t * p.H)
    (base : t + (t*3+t) ≤ 2^b)
    (control : (b + (p.rHi + (p.rLo + p.rW)))^2 * 2^b + t*16 ≤ p.T * p.tapeRows)
    (budget :
      ((b + (p.rHi + (p.rLo + p.rW)))^2 * (2^b * 80) + t * 10485760 +
      (p.T * p.tapeRows + 2^b)) * p.H ≤ p.D * p.h) : p.HasSide := by
  intro P _ hp
  obtain ⟨m,hm,d,hs⟩ := reaches (b + (p.rHi + (p.rLo + p.rW))) (Binary b × p.Lanes)
    (by rw [Fintype.card_prod, Binary.card, p.card_lanes]; simp only [pow_add]; rfl)
    (fun _ ↦ Prod.ext (double ..) (Prod.ext (double ..) (Prod.ext (double ..) (double ..))))
  have tape_card : card p.TapeRows = p.T * p.tapeRows := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hpos : 0 < p.H := p.card_lanes ▸ Fintype.card_pos

  let w : Board (Binary b) (Fin t) (Fin t) p.TapeRows P p.Lanes m :=
    { step := d
      bank := (Embedding.nonempty_of_card_le (by
        rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
          Fintype.card_fin,Binary.card]
        exact (Nat.add_le_add_right ((mul_le_mul_iff_left₀ hpos).mp (hp.trans pins)) _).trans base)).some
      tap := (Embedding.nonempty_of_card_le (by
        rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
          Fintype.card_fin,Binary.card,tape_card, show card K = 16 by simp [K,J]]
        exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _).trans control)).some }
  refine ⟨w.side,_, ?_, w.sim_side, w.realizes hs ?_ ?_⟩
  · rw [Fintype.card_fin,Binary.card,tape_card]
    apply le_trans _ budget
    gcongr
  · rw [Fintype.card_fin,p.card_lanes]; exact reserve
  · rw [Fintype.card_fin,p.card_lanes]; omega

end BSD.Flat.Dim.Reflex.Side

namespace BSD.Flat.Dim.Reflex

open Filter Params

public theorem preparation (k s c : ℕ) (a : ℚ) :
    ∀ᶠ n in large, let p := Params.mk k a s c n; p.SocketSizes ∧ p.HasSide := by
  abegin n =>
    intro p
    constructor
    · constructor <;> grow [railRows, tapeRows, instrRows, litRows, litSize, cableRows]
    · apply Side.hasSide_of p (logS n 1 1 (-117/100) 0)
        (powS n 1 1 (-12/10) 0)
      all_goals grow [tapeRows]

end BSD.Flat.Dim.Reflex

end OAI.NumberTheory.BirchSwinnertonDyer
