module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Orchestra

/-!
# Lacing the words

A duet join gives a specified coordinate weave for the two component
words into the product state. Its coordinate pairing is the simple one
of the given arities, `Duet.Join.pair`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Arity

/-- Possible concatenations of states by arity. -/
inductive Link : Arity → Arity → Arity → Prop
  | pair : Link .solo .solo .pair
  | left : Link .pair .solo .tri
  | right : Link .solo .pair .tri
  | vacL : Link .vac .solo .solo
  | vacR : Link .solo .vac .solo

/-- Coordinate pairing of a concatenation. -/
@[instance_reducible]
def pack (n : Shape) : {a b c : Arity} → Link a b c →
    shape n a × shape n b ≃ shape n c := by
  intro a b c p
  cases a <;> cases b <;> cases c <;> try (exfalso; cases p <;> done)
  · exact Equiv.punitProd _
  · exact Equiv.prodPUnit _
  · exact Equiv.refl _
  · exact Equiv.refl _
  · exact Equiv.prodAssoc _ _ _

end Arity

variable {d : Duet} {σ : State T (d.left.axes T)}
variable {τ : State T (d.right.axes T)} {υ : State T (d.out.axes T)}

lemma Duet.Join.link (j : d.Join σ τ υ) : Arity.Link σ.arity τ.arity υ.arity := by
  cases j
  · exact .pair
  · exact .pair
  · exact .left
  · exact .vacL
  · exact .right
  · exact .vacR

abbrev Duet.Join.pair (j : d.Join σ τ υ) (n : Shape) := Arity.pack n j.link

lemma Duet.Join.left_change (j : d.Join σ τ υ) {σ' : State T (d.left.axes T)}
    (r : Run e σ σ') (j' : ∃ υ', d.Join σ' τ υ') :
    σ.arity = σ'.arity ∨ (σ.arity = .vac ∧ σ'.arity = .pair) := by
  cases r <;> try exact .inl rfl
  · exact .inr ⟨rfl,rfl⟩
  · cases j
  · obtain ⟨_,q⟩ := j'; cases q
  · cases j

lemma Duet.Join.right_change (j : d.Join σ τ υ) {τ' : State T (d.right.axes T)}
    (r : Run e τ τ') (j' : ∃ υ', d.Join σ τ' υ') :
    τ.arity = τ'.arity ∨ (τ.arity = .pair ∧ τ'.arity = .vac) := by
  cases r <;> try exact .inl rfl
  · obtain ⟨_,q⟩ := j'; cases q
  · exact .inr ⟨rfl,rfl⟩
  · obtain ⟨_,q⟩ := j'; cases q
  · cases j

namespace Perf
open WX.Limb

variable (X : Perf C T v u)

lemma mark_reaxis (h : s ⊆ t) (x : ↥s) (k) :
    (X.mark x k).reaxis (incZone h) = X.mark (incZone h x) k :=
  WW.reaxis_reaxis ..

lemma join_pair (j : d.Join σ τ υ) (p : d = .ba ∨ d = .al) :
    (X.L d).joinWord (X.R d) (X.word σ) (X.word τ) = X.word υ := by
  funext k
  change (X.word σ k).reaxis (incZone (d.left_out T)) *
    (X.word τ k).reaxis (incZone (d.right_out T)) = _
  rcases p with rfl|rfl <;> cases j <;>
    simp only [State.a, State.b, State.l, word_pos, word_neg,
      WW.reaxis_dual, mark_reaxis] <;> rfl

variable {i a : ℝ}

lemma join_bal' (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L) :
    (X.L .bal').joinWord (X.R .bal') (X.word (.b hi)) (X.word (.al' ha hx)) =
      X.word (.tri' hi ha hx) := by
  let d := Duet.bal'
  funext k
  change (X.word (.b hi) k).reaxis (incZone (d.left_out T)) *
    (X.word (.al' ha hx) k).reaxis (incZone (d.right_out T)) = _
  simp only [State.b, State.al', word_pos,word_al,WW.reaxis_mul,
    WW.reaxis_dual,mark_reaxis]
  rfl

lemma unitB (hi : i ∈ T.B) :
    Two (X.L .bal') (X.R .bal') (X.word (.b hi)) (X.word .vac)
      (X.word (.pos' (T.B_pos hi))) where
  apart := X.apart _
  scalar := rfl
  word := funext fun k => X.mark_reaxis (Duet.bal'.left_out T) ⟨i,hi⟩ k

lemma unitL (hx : x ∈ T.L) :
    Two (X.R .bal) (X.L .bal) (X.word (.l hx)) (X.word .vac)
      (X.word (.pos' (T.L_pos hx))) where
  apart := (X.apart _).symm
  scalar := rfl
  word := funext fun k => X.mark_reaxis (Duet.bal.right_out T) ⟨x,hx⟩ k

lemma weave_exists (j : d.Join σ τ υ) (k : J) :
    ∃ w : WW.Weave ((X.L d).joinWord (X.R d) (X.word σ) (X.word τ) k)
      (X.word υ k), w.e = j.pair X.coeff.ι := by
  cases j with
  | ba hi ha =>
    exact ⟨.ofEq (congrFun (X.join_pair (.ba hi ha) (.inl rfl)) k),rfl⟩
  | al ha hx =>
    exact ⟨.ofEq (congrFun (X.join_pair (.al ha hx) (.inr rfl)) k),rfl⟩
  | bal' hi ha hx => exact ⟨.ofEq (congrFun (X.join_bal' hi ha hx) k),rfl⟩
  | b hi => exact ⟨(X.unitB hi).weave k,rfl⟩
  | l hx => exact ⟨(WW.Weave.swap _ _).trans ((X.unitL hx).weave k),rfl⟩
  | @bal i a x hi ha hx =>
    let d := Duet.bal
    let f := X.mark ⟨i,T.B_all hi⟩ k
    let g := (X.mark ⟨a,T.A_all ha⟩ k).dual
    let h := X.mark ⟨x,T.L_all hx⟩ k
    have e : (X.L d).joinWord (X.R d) (X.word (.ba' hi ha)) (X.word (.l hx)) k = f*g*h := by
      change (X.word (.ba' hi ha) k).reaxis (incZone (d.left_out T)) *
        (X.word (.l hx) k).reaxis (incZone (d.right_out T)) = _
      simp only [State.ba',State.l,word_ba,word_pos,WW.reaxis_mul,WW.reaxis_dual,mark_reaxis]
      rfl
    exact ⟨(WW.Weave.ofEq e).trans (.assoc f g h),rfl⟩

def resetWeave {L : Type} {x y : WW L} (e : x.ι ≃ y.ι)
    (p : ∃ w : WW.Weave x y, w.e = e) : WW.Weave x y where
  e := e
  perm := p.choose.perm
  act := p.choose_spec ▸ p.choose.act

/-- Weft defined by the standard pairing of coordinates. -/
def lace (j : d.Join σ τ υ) :
    X.Lace d (X.word σ) (X.word τ) (X.word υ) where
  apart := X.apart d
  left := X.valid_word _ _
  right := X.valid_word _ _
  final := X.valid_word _ _
  w k := resetWeave (j.pair _) (X.weave_exists j k)

lemma lace_pair (j : d.Join σ τ υ) (k : J) :
    (X.lace j).pair k = j.pair X.coeff.ι := rfl

lemma lace_unitB (hi : i ∈ T.B) :
    X.lace (.b hi) = (X.unitB hi).weft (X.valid_word _ _) := rfl

lemma lace_unitL (hx : x ∈ T.L) :
    X.lace (.l hx) = ((X.unitL hx).weft (X.valid_word _ _)).swap := rfl

lemma peelB (hi : i ∈ T.B) {F} (l : Lit T.B F) :
    PeelTray (X.L .bal') (X.R .bal') (X.tray _ (.b hi) F)
      (X.tray _ .vac []) (X.tray _ (.pos' (T.B_pos hi)) F) where
  toTwo := X.unitB hi
  ps := by
    rw [tray_ps,tray_ps,tray_ps,X.cuts_L .bal' l]
    simp only [cuts,List.map_nil,List.append_nil]; rfl

lemma peelL (hx : x ∈ T.L) {F} (l : Lit T.L F) :
    PeelTray (X.R .bal) (X.L .bal) (X.tray _ (.l hx) F)
      (X.tray _ .vac []) (X.tray _ (.pos' (T.L_pos hx)) F) where
  toTwo := X.unitL hx
  ps := by
    rw [tray_ps,tray_ps,tray_ps,X.cuts_R .bal l]
    simp only [cuts,List.map_nil,List.append_nil]; rfl

lemma laceL_unitB (hi : i ∈ T.B) {F} (l : Lit T.B F) (f : Forest F) :
    X.laceL (X.lace (.b hi)) l f =
      (X.peelB hi l).qWeft (X.blank_tray _ _ f) (X.blank_tray _ _ (by simp)) (X.blank_tray _ _ f) :=
  rfl

lemma laceR_unitL (hx : x ∈ T.L) {F} (l : Lit T.L F) (f : Forest F) :
    X.laceR (X.lace (.l hx)) l f =
      ((X.peelL hx l).qWeft (X.blank_tray _ _ f) (X.blank_tray _ _ (by simp)) (X.blank_tray _ _ f)).swap :=
  rfl

namespace Orchestra
variable {X} (M : X.Orchestra)

/-- Stack for the marking states in a duet join. -/
abbrev join (j : d.Join σ τ υ) :
    Stack (M.K d).day (X.link d)
      ((M.player d.left).model σ)
      ((M.player d.right).model τ)
      ((M.player d.out).model υ) :=
  M.model d (X.lace j)

variable {F : List (Edge ℝ)}

abbrev joinL (j : d.Join σ τ υ) (l : Lit (d.left.axes T) F) (f : Forest F) :
    Stack (M.K d).day (X.link d)
      ((M.player d.left).stave σ F)
      ((M.player d.right).model τ)
      ((M.player d.out).stave υ F) :=
  M.stack d (X.laceL (X.lace j) l f)

abbrev joinR (j : d.Join σ τ υ) (l : Lit (d.right.axes T) F) (f : Forest F) :
    Stack (M.K d).day (X.link d)
      ((M.player d.left).model σ)
      ((M.player d.right).stave τ F)
      ((M.player d.out).stave υ F) :=
  M.stack d (X.laceR (X.lace j) l f)


lemma joinL_π (j : d.Join σ τ υ) (l : Lit (d.left.axes T) F) (f : Forest F) :
    (M.join j).NatRel (M.joinL j l f)
      ((M.player d.left).π _ _) (𝟙 _) ((M.player d.out).π _ _) :=
  (M.pair d).natRel_π (X.laceL (X.lace j) l f)

lemma joinR_π (j : d.Join σ τ υ) (l : Lit (d.right.axes T) F) (f : Forest F) :
    (M.join j).NatRel (M.joinR j l f)
      (𝟙 _) ((M.player d.right).π _ _) ((M.player d.out).π _ _) :=
  (M.pair d).natRel_π (X.laceR (X.lace j) l f)


abbrev edgeL (j : d.Join σ τ υ) (l : Live (d.left.axes T) e) :=
  M.joinL j (F := [e]) (by simpa [Lit]) (by simp)

abbrev edgeR (j : d.Join σ τ υ) (l : Live (d.right.axes T) e) :=
  M.joinR j (F := [e]) (by simpa [Lit]) (by simp)


end Orchestra
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
