module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rows

/-!
# Sensor steps

Transport at the stamp and the arch-edge sector reading calculation.
Scalar travel controls modified travel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 SharedCat QSlot _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {ℓ : Nat.Primes}
  (S : Sense R ℓ Bool)

local notation "ρ" => xyRay ℓ
variable {i j : Bool} {T : Primary} {a b : ℝ}
variable {ps qs : List (Cut (STw ℓ Bool))}

abbrev single (T : Primary) (i : Bool) (a : ℝ) : Wrd Bool :=
  .ins (.plus T) i (Real.log a)

lemma quiet_single : Quiet (!i) (single T i a) := by
  intro k
  simp [single]

lemma axes_single : (single T i a).axes ⊆ {i} := by simp [single]

abbrev color (T : Primary) (ps) (i) (a) (k : T.obj.ι) :
    Decodes (S.X (single T i a)) (S.X 1) ps :=
  S.prismR ps _ i k

lemma zoom_color (T : Primary) (a) (hx : S.HearBand ps i) (r : S.Restr ps qs)
    (k : T.obj.ι) :
    Zoomable (r _) (r _) (color S T ps i a k) (color S T qs i a k) :=
  (hx.res_row axes_single k r).symm

private theorem says_append {x y z : Wrd Bool} {K : WKey Bool → Prop}
    {M : Sense.Saying ℓ x y} {N : Sense.Saying ℓ y z} {d}
    {f : Sat (S.slot x ps) (S.slot y ps) d} {g : S.slot y ps ⟶ S.slot z ps}
    (hf : S.Says K f M) (hg : S.Writes K g N) :
    S.Says K (f.append g) (fun u => N u * M u) := by
  have E : f.append g = (f.comp (Sat.ofNat g)).relax (add_zero _).le := by
    refine Sat.ext fun x y h => ?_
    rw [Sat.relax_app,Sat.comp_app _ _ h (add_zero _).le]
    exact congrArg (fun t => f.app x y h ≫ t.app y) (Sat.nat_ofNat g).symm
  rw [E]
  exact (hf.comp hg.ink).relax _

/-- A seam transport on a listening slot which reads at the
arch contact as identity between corresponding Betti rows. -/
def Ship (r : S.Restr ps qs) {d : STw ℓ Bool} (hd : 0 ≤ d)
    (w : Sat (S.slot (single T i a) ps) (S.slot (single T j b) ps) d) : Prop :=
  ∀ k : T.obj.ι,
    (w.descend (r _) (r _)).append (color S T qs j b k) =
      ((Sat.id _).relax hd).prepend (color S T qs i a k)

def Floats (T : Primary) (i : Bool) (a : ℝ) (j : Bool) (b : ℝ)
    (r : S.Restr ps qs) {d : STw ℓ Bool} (hd : 0 ≤ d) : Prop :=
  ∃ w : Sat (S.slot (single T i a) ps) (S.slot (single T j b) ps) d,
    Ship S r hd w

lemma floats_self (T : Primary) (i : Bool) (a : ℝ) (r : S.Restr ps qs)
    {d : STw ℓ Bool} (hd : 0 ≤ d) :
    Floats S T i a i a r hd := by
  refine ⟨(Sat.id _).relax hd,fun k => ?_⟩
  rw [Sat.descend_relax,Sat.descend_id]
  exact Sat.ext fun _ _ _ => (color S T qs i a k).naturality _

private lemma row_out (g : Bool → GQ) (x : Wrd Bool) (k : x.ι) :
    (WOp.rowAt x i k 0).mat ℓ g =
      Coord.row ℤ_[ℓ] k * (WAtom.bettiOut x i 0).mat ℓ (g i) :=
  WOp.mat_rowAt x i k 0 ℓ g

private lemma lit_label {s : Cut Seam} (lit : Lit s.val)
    (g : Bool → GQ) (hg : (WKey.edge j i s).Labels g) :
    Common.gaussChar (g j/g i) = 1 := by
  obtain ⟨u,h⟩ := hg
  have e : (⟨u,g j/g i⟩ : TimeAxis).g = g j/g i := rfl
  exact (congrArg Common.gaussChar e.symm).trans (lit _ h)

private lemma out_tran {s : Cut Seam} (u : Bool) (P : Pole)
    (lit : Lit s.val) (g : Bool → GQ)
    (hg : (WKey.edge j i s).Labels g) :
    (WAtom.bettiOut (single T j b) j 0).mat ℓ (g j) *
        (WAtom.tran T j i (Real.log b) (Real.log a) s u P).mat ℓ (g j/g i) =
      (WAtom.bettiOut (single T i a) i 0).mat ℓ (g i) := by
  have id := WAtom.bettiOut_tran j i 0 T (Real.log b) (Real.log a) s u P ℓ (g j) (g i) 0
  rw [ite_eq_left (lit_label lit g hg),Matrix.castInt_one,Matrix.one_mul] at id
  exact id

private lemma row_tran {s : Cut Seam} (u : Bool) (P : Pole)
    (k : T.obj.ι) (lit : Lit s.val) (g : Bool → GQ)
    (hg : (WKey.edge j i s).Labels g) :
    (WOp.rowAt (single T j b) j k 0).mat ℓ g *
        (WAtom.tran T j i (Real.log b) (Real.log a) s u P).op.mat ℓ g =
      (WOp.rowAt (single T i a) i k 0).mat ℓ g := by
  rw [row_out,row_out,Matrix.mul_assoc,WAtom.op,WOp.mat_atom]
  have label : ((WAtom.tran T j i (Real.log b) (Real.log a) s u P).key).label g = g j/g i := rfl
  rw [label, out_tran _ _ lit g hg]

lemma floats_edge (ne : j ≠ i) {s : Cut Seam} {u : Bool} {P : Pole}
    (lit : Lit s.val)
    (fwd : Forward s.val (Real.log b) (Real.log a))
    (pays : P4.Pays T s.val u P)
    (hp : S.Listens ps (.edge j i s)) (hi : S.HearBand qs i) (hj : S.HearBand qs j)
    (r : S.Restr ps qs) {d : STw ℓ Bool} (hd : 0 ≤ d)
    (fee : ρ (.unary (if u then j else i) P) ≤ d) :
    Floats S T i a j b r hd := by
  let A : WOp (single T i a) (single T j b) :=
    (WAtom.tran T j i (Real.log b) (Real.log a) s u P).op
  have hear : A.Heard S ps := by
    refine ⟨(WOp.tran_avail ne fwd pays).ready S,?_⟩
    simpa [A] using hp
  have cost : STw.ofTT ℓ A.cost ≤ d := by
    have e : A.cost = LegTwist.unary (if u then j else i) P := by simp [A]
    rw [e]
    exact fee
  let K := WKey.InArchEdge {i,j} j i s
  have acc : S.Accurate K qs (WKey.edge j i s).Labels := by
    apply S.accurate_arch_edge _ (hp.res r) (by simp) (by simp) ⟨ne,pays.compact s.2⟩
    rintro _ (rfl|rfl)
    · exact hi
    · exact hj
  refine ⟨(A.eval S ps).relax cost, fun k => ?_⟩
  rw [Sat.descend_relax, hear.descend r]
  have u₁ : ∀ m ∈ A.keys, K m := by
    intro m hm
    exact Or.inr (Or.inl (by simpa [A] using hm))
  have u₂ : ∀ m, WKey.InArch {j} m → K m := fun _ h =>
    Or.inl (h.mono (by simp))
  have u₃ : ∀ m, WKey.InArch {i} m → K m := fun _ h =>
    Or.inl (h.mono (by simp))
  change _ = (Sat.ofNat (color S T qs i a k)).relax hd
  refine (says_append S ((Sense.Says.eval (hear.res r) u₁).relax cost)
    ((hj.row axes_single k).mono u₂)).eq
    (((hi.row axes_single k).mono u₃).ink.relax hd) acc ?_
  exact fun _ hg => row_tran u P k lit _ hg

/-! ## One step of travel -/

variable {f : Bill i j} {p : Halt i} {q : Halt j}

/-- Ordinary (padded) sections -/
abbrev Deck (p : Halt i) := (Γ (S.X 1)).obj (ρ p.padded)

/-- Coefficient sections -/
abbrev Hold (T : Primary) (p : Halt i) :=
  (Γ (S.X (single T i p.a))).obj (ρ p.d)

variable {C : Obj S.P}

/-- A coefficient position reads, at the guard and a particular row,
as a scalar position. -/
def Signals (hp : p.Good) (k : T.obj.ι) (x : C ⟶ Deck S p)
    (v : C ⟶ Hold S T p) : Prop :=
  Close (ρ p.padded) (color S T [hp.guardK ℓ] i p.a k) x v

def Agrees (hp : p.Good) (x y : C ⟶ Deck S p) : Prop :=
  Hops [hp.guardK ℓ] (ρ p.padded) x y

def TripStep (h : f.Good T p q) (x : C ⟶ Deck S p) (y : C ⟶ Deck S q) : Prop :=
  Hops [h.stampK ℓ] (ρ (f.tally p q)) x y

lemma Halt.Good.hear (hp : p.Good) :
    S.HearBand [hp.guardK ℓ] i :=
  Sense.listens_pin.mpr ⟨⟨_,hp.time_nn⟩,fun _ => killed _ List.mem_cons_self⟩

namespace Bill.Good

variable (h : f.Good T p q)

lemma long_hear (hq : q.Good) :
    S.HearBand [h.longK ℓ hq,h.stampK ℓ] j := by
  let t : Cut ℝ := ⟨_,add_nonneg hq.time_nn h.loss_nn⟩
  have e : WKey.duration (.infinite ()) t = h.long hq := Subtype.ext (add_smul _ _ Pole.H)
  apply Sense.listens_pin.mpr
  refine ⟨t,?_⟩
  rw [e]
  exact fun _ => killed _ List.mem_cons_self

lemma floats (hp : p.Good) (hq : q.Good) :
    Floats S T i p.a j q.a
      (fun _ => restrict_tail _ (h.longK ℓ hq) (h.stampK ℓ))
      (map_nonneg ρ h.ticket) := by
  by_cases e : i = j
  · cases e
    rw [(h.straight rfl).cutoff]
    exact floats_self ..
  · cases Bill.flip_of_ne e
    apply floats_edge S (s := h.seam) (flip_ne j) (h.switch e).lit
      (h.switch e).forward (h.switch e).pays _
      ((hp.hear S).res (h.guard_res S hp hq)) (h.long_hear S hq)
    · cases j <;> exact le_rfl
    · rw [Sense.listens_edge,h.switchK e]
      exact fun _ => killed _ List.mem_cons_self

lemma step (hp : p.Good) (hq : q.Good)
    (x : C ⟶ Deck S p) : ∃ y, TripStep S h x y :=
  h.can_hop S hp hq x

lemma step_agree (hp : p.Good) (hq : q.Good)
    {x x' : C ⟶ Deck S p} {y y' : C ⟶ Deck S q}
    (g : TripStep S h x y)
    (g' : TripStep S h x' y')
    (close : Agrees S hp x x') :
    Agrees S hq y y' := by
  obtain ⟨_,_,_,s⟩ := h.shelter S hp hq
  exact s.sends_id (h.guard_res S hp hq _) g g' close

lemma step_signals (hp : p.Good) (hq : q.Good)
    (v : C ⟶ Hold S T p) :
    ∃ u : C ⟶ Hold S T q, ∀ x y, TripStep S h x y →
      ∀ k, Signals S hp k x v → Signals S hq k y u := by
  obtain ⟨w,read⟩ := h.floats S hp hq
  obtain ⟨u,hu⟩ := h.can_sail S hp hq quiet_single w v
  obtain ⟨_,_,_,s⟩ := h.shelter S hp hq
  refine ⟨u, fun x y g k close => ?_⟩
  exact s.sends
    (zoom_color S T p.a (hp.hear S) (h.guard_res S hp hq) k)
    (zoom_color S T q.a (hq.hear S) (fun _ => restrict_head _ _ _) k)
    (zoom_color S T q.a (h.long_hear S hq) (fun _ => restrict_shrink _ s.le _) k)
    (map_nonneg ρ h.ticket) (read k) ((ρ).monotone' hq.le) g hu close

end Bill.Good

/-! ## Traversing a passage -/

variable {k : Bool} {r : Passage i j k}

/-- A scalar journey at a sensor. -/
def Journey (h : r.Good T) (x : C ⟶ Deck S r.start.halt)
    (z : C ⟶ Deck S r.finish.halt) : Prop :=
  ∃ y : C ⟶ Deck S r.mid, ∃ z' : C ⟶ Deck S r.pen,
    TripStep S h.first x y ∧ TripStep S h.second y z' ∧
      Both (ρ r.finish.halt.padded) z' z

variable {S}

lemma Journey.pre {h : r.Good T} {x : C ⟶ Deck S r.start.halt}
    {z : C ⟶ Deck S r.finish.halt}
    (g : Journey S h x z) {C' : Obj S.P} (u : C' ⟶ C) :
    Journey S h (u ≫ x) (u ≫ z) := by
  obtain ⟨_,_,f₁,f₂,f₃⟩ := g
  exact ⟨_,_,Hops.pre f₁ _,Hops.pre f₂ _,f₃.pre _⟩

variable (S)

namespace Passage.Good
variable (h : r.Good T)

lemma journey (x : C ⟶ Deck S r.start.halt) :
    ∃ z, Journey S h x z := by
  obtain ⟨y,f⟩ := h.first.step S h.start.halt h.mid x
  obtain ⟨z,g⟩ := h.second.step S h.mid h.pen y
  exact ⟨_,y,z,f,g,Both.reaches z ((ρ).monotone' h.tail_padded)⟩

lemma journey_agree {x x' : C ⟶ Deck S r.start.halt} {z z' : C ⟶ Deck S r.finish.halt}
    (g : Journey S h x z) (g' : Journey S h x' z')
    (close : Agrees S h.start.halt x x') :
    Agrees S h.finish.halt z z' := by
  obtain ⟨_,_,f₁,f₂,t⟩ := g
  obtain ⟨_,_,f₁',f₂',t'⟩ := g'
  have c₁ := h.first.step_agree S h.start.halt h.mid f₁ f₁' close
  have c₂ := h.second.step_agree S h.mid h.pen f₂ f₂' c₁
  exact (t.symm.hops _).trans ((Hops.mono c₂ t.left).trans (t'.hops _))

lemma journey_signals (v : C ⟶ Hold S T r.start.halt) :
    ∃ u : C ⟶ Hold S T r.finish.halt, ∀ x z, Journey S h x z →
      ∀ k, Signals S h.start.halt k x v → Signals S h.finish.halt k z u := by
  obtain ⟨w,hw⟩ := h.first.step_signals S h.start.halt h.mid v
  obtain ⟨u,hu⟩ := h.second.step_signals S h.mid h.pen w
  refine ⟨climb u ((ρ).monotone' h.tail), ?_⟩
  rintro x z ⟨y,z',f₁,f₂,t⟩ k close
  have c := hu y z' f₂ k (hw x y f₁ k close)
  have e : climb z' t.left = z := t.climbs.trans (climb_self _)
  rw [← e]
  exact Close.climb_to c _ _ ((ρ).monotone' h.finish.halt.le) t.left

end Passage.Good
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
