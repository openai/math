module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Picture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal.Express
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Proof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Testing equations on a fixed pin

Sector version of `P4/Ratio/Proof`. Split by locally constant
colors respected by contact ([Express](../Fax/Postal/Express.lean)). Slots on
a sector pin at x with both axes in play are bright
away from p, as in [BoardFrame](../BoardFrame.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open P2 P3 SharedCat
open scoped SharedCat.Cut
open _root_.CategoryTheory CategoryTheory Limits

variable {p ℓ : Nat.Primes} {R : Realization} [R.World]
variable {S : Sense R ℓ I} {ps qs : List (Cut (STw ℓ I))}
variable {U : Tile p} {a : Cut ℝ} {A B E G : Cut Seam}
variable {α β γ : Wrd I} {d e : STw ℓ I}

variable {T : Type} {M : GQ → T}

/-- M constant on A (on its positive locus projected to GQ). -/
def MonoColor (M : GQ → T) (A : Cut Seam) (m : T) : Prop :=
  ∀ u : TimeAxis, 0 < A.val u → M u.g = m

/-- M compatible with contacts at this sector. -/
def Compat (U : Tile p) (E : Cut Seam) (M : GQ → T) : Prop :=
  ∀ u v : TimeAxis, 0 < E.val u → 0 < E.val v → U.Contact u v → M u.g = M v.g

/-- A compact seam with locally constant compatible color. -/
structure Code (U : Tile p) (E : Cut Seam) (M : GQ → T) : Prop where
  compact : E.val.Compact
  lc : IsLocallyConstant M
  compat : Compat U E M

lemma smaller (c : E.val.Compact) (le : A ≤ E) : A.val.Compact :=
  Ratio.compact_smaller c le

lemma edge_mono (le : A ≤ E) : edge ℓ A ≤ edge ℓ E :=
  OrderHomClass.mono (LegTwist.pair y x) (show A.val ≤ E.val from le)

lemma rev_support {z} : 0 < (revCut A).val z ↔ 0 < A.val z⁻¹ :=
  Fax.Postal.rev_pos

private lemma cold_piece
    (cold : Fax.Postal.Cold U.sector (revCut A) (revCut B))
    (ca : A.val.Compact) (cb : B.val.Compact)
    (ka : S.Killed ps (edge ℓ A))
    (kp : S.Killed ps (root ℓ (U.pin a))) (α : Wrd I) :
    QSlot.Reg (S.slot α ps) (edge ℓ B) := by
  rw [edge, ← LegTwist.edgeCut_rev] at ka ⊢
  exact cold.reg ca.transpose cb.transpose xy ka (a := a) kp α

private lemma cold_of
    (no : ¬∃ u v : TimeAxis, 0 < A.val u ∧ 0 < B.val v ∧ U.Contact u v) :
    Fax.Postal.Cold U.sector (revCut A) (revCut B) := by
  intro u v hu hv q hq contact
  exact no ⟨_,_,rev_support.mp hu,rev_support.mp hv,q,hq,contact⟩

lemma eq_of_contact
    (ca : A.val.Compact) (cb : B.val.Compact)
    (ka : S.Killed ps (edge ℓ A)) (kb : S.Killed ps (edge ℓ B))
    (kp : S.Killed ps (root ℓ (U.pin a)))
    (f g : Sat (S.slot α ps) (S.slot β ps) d)
    (eq : ∀ u v : TimeAxis, 0 < A.val u → 0 < B.val v → U.Contact u v → f = g) :
    f = g := by
  by_cases c : ∃ u v : TimeAxis, 0 < A.val u ∧ 0 < B.val v ∧ U.Contact u v
  · obtain ⟨u,v,hu,hv,h⟩ := c
    exact eq u v hu hv h
  have r := cold_piece (cold_of c) ca cb ka kp β
  ext i j h : 1
  let k := j + (edge ℓ B).val
  let t : j ⟶ k := homOfLE (le_add_of_nonneg_right (edge ℓ B).property)
  have mono : Mono ((S.slot β ps).map t) := r.mono_map _ le_rfl
  rw [← cancel_mono ((S.slot β ps).map t), (kb β).eq_zero t le_rfl, comp_zero, comp_zero]

/-- Reorient to y / x. -/
private lemma Code.by_color (m : Code U E M) (P : Cut Seam → Prop)
    (cell : ∀ A ≤ E, ∀ t, MonoColor M A t → P A)
    (pair : ∀ A B, A+B ≤ E → Fax.Postal.Cold U.sector (revCut A) (revCut B) →
      P A → P B → P (A+B)) :
    P E := by
  rw [← revCut_revCut E]
  refine Fax.Postal.sort (V := U.sector) (revCut E)
    (m.lc.comp_continuous continuous_inv) ?_ (fun A => P (revCut A)) ?_ ?_
  · intro u v hu hv q hq contact
    exact m.compat _ _ (rev_support.mp hu) (rev_support.mp hv) ⟨q,hq,contact⟩
  · intro A le t h
    have l := WZone.revCut_mono le
    rw [revCut_revCut] at l
    refine cell _ l t (fun u hu => ?_)
    simpa using h _ (rev_support.mp hu)
  · intro A B le cold pa pb
    have l := WZone.revCut_mono le
    have e : revCut (A+B) = revCut A + revCut B :=
      Subtype.ext (map_add rev A.val B.val)
    rw [revCut_revCut,e] at l
    rw [e]
    exact pair _ _ l (by simpa only [revCut_revCut]) pa pb

abbrev drop (h : S.Restr ps qs) (f : Sat (S.slot α ps) (S.slot β ps) d) :
    Sat (S.slot α qs) (S.slot β qs) d :=
  f.descend (h α) (h β)

/-- On any pin-slot hearing E one may test an equation on monochrome pieces. -/
lemma Code.detect (c : Code U E M)
    (pin : S.Killed ps (root ℓ (U.pin a))) (k : S.Killed ps (edge ℓ E))
    (f g : Sat (S.slot α ps) (S.slot β ps) d)
    (test : ∀ A ≤ E, ∀ t, MonoColor M A t →
      ∀ qs (h : S.Restr ps qs), S.Killed qs (edge ℓ A) → drop h f = drop h g) :
    f = g := by
  let P (A) := ∀ qs (h : S.Restr ps qs), S.Killed qs (edge ℓ A) → drop h f = drop h g
  suffices P E by simpa only [drop, Sat.descend_self] using this _ (S.restr_self _) k
  refine c.by_color P test ?_
  intro A B le cold pa pb qs h heard
  have ca := smaller c.compact (le_self_add.trans le)
  have cb := smaller c.compact (le_add_self.trans le)
  have step t : S.Restr ps (t :: qs) := h.trans (fun _ => Ratio.consMore qs _)
  have eq : edge ℓ (A+B) = edge ℓ A + edge ℓ B := Ratio.edge_add _ _
  rw [eq] at heard
  apply Ratio.detect _ _ (heard β)
  · exact cold_piece cold ca cb (S.killed List.mem_cons_self) (pin.res (step _)) β
  · rw [drop,drop,Sat.descend_descend,Sat.descend_descend]
    exact pa _ (step _) (S.killed List.mem_cons_self)
  · rw [drop,drop,Sat.descend_descend,Sat.descend_descend]
    exact pb _ (step _) (S.killed List.mem_cons_self)

lemma bright (ne : ℓ ≠ p) (hc : E.val.Compact)
    (k : S.Killed ps (edge ℓ E)) (pin : S.Killed ps (root ℓ (U.pin a))) :
    S.Bright ps := by
  have pins (i : I) : ∃ t, S.Killed ps (STw.ordPin ℓ i (WKey.duration (.finite p) t)) := by
    have hx := pin.mono ((root ℓ).monotone' (U.pin_le a))
    rcases show i = x ∨ i = y by fin_cases i <;> decide with rfl | rfl
    · exact ⟨_,hx⟩
    · obtain ⟨b,h⟩ := RefinesPole.exists_costPin Pole (revCut E)
        (Seam.Capped.of_edge hc.transpose) (.finite p) a
      refine ⟨b,S.killed_pin_guard xy ?_ hx h⟩
      rw [LegTwist.edgeCut_rev]
      exact k
  have away := Ratio.away ne.symm
  intro α c h
  induction h with
  | zero => exact QSlot.reg_zero _
  | pin i t =>
    obtain ⟨s,hs⟩ := pins i
    have u : apart (WKey.duration (.finite p) s).val (WKey.duration (.finite ℓ) t).val :=
      RefinesPole.apart_pinCut Pole away s t
    exact S.reg_of_acyclic α (S.acyclic_ordPin_pair α i u) hs
  | leg i l =>
    obtain ⟨s,hs⟩ := pins i
    exact S.reg_of_acyclic α (S.acyclic_duration_leg α i away s l) hs
  | add _ _ f g => exact f.add g
  | smaller _ le f => exact f.of_le le

/-- The pin and the edge are a forest. -/
lemma regular (S : Sense R ℓ I) (c : E.val.Compact) (P : Cut Pole) (α : Wrd I) :
    QSlot.Regular (S.X α) [root ℓ P, edge ℓ E] := by
  have h : LegTwist.Rooted true (fun s => P2.edge s.val) [root ℓ P, edge ℓ E] [x,y] := by
    rw [root,STw.ordPin_apply]
    exact ⟨Fin.val, by decide,
      .cons (.mark (.pin _)) (.cons (.edge _ (by decide) (.seam _ c)) .nil)⟩
  exact (S.isPMat α).toIsSheaf.regular ((S.flexEdge α).clean h.forest)

/-! ## Fees and matrix readings -/

section

variable {X C : Type*} [AddCommGroup X] [Preorder X] [IsOrderedAddMonoid X]
  [Category* C] [Preadditive C]
  {F H L : X ⥤ C} {D : AddSubmonoid (Cut X)} {s r q : Cut X}
  {ι κ : Type*} [Fintype ι]
  {o : ι → Sat F L s.val} {o' : κ → Sat H L r.val} {n : ℕ}
  {N : Matrix κ ι (ZMod n)} {v w : X} {f : Sat F H v}

private lemma zero_after (k : QSlot.Killed L q) (le : v ≤ w) (big : v + q.val ≤ w)
    (g : Sat F L v) :
    g.relax le = 0 := by
  apply Sat.ext'
  intro i
  let t : i + v ⟶ i + w := homOfLE (by gcongr)
  rw [Sat.relax_app,← g.post le_rfl t,k.eq_zero t (by rw [add_assoc]; gcongr),comp_zero]
  rfl

/-- If the fee covers a killed cut, zero also has the reading. -/
private lemma zero_read (k : QSlot.Killed L q) (big : q.val ≤ v)
    (fog : s ∈ D) (h : f.ReadsMod D o o' N) :
    (0 : Sat F H v).ReadsMod D o o' N := by
  obtain ⟨Z,c,-⟩ := h
  have t : s.val + q.val ≤ v + r.val + s.val := by
    rw [add_comm _ s.val]
    exact add_le_add le_rfl (big.trans (le_add_of_nonneg_right r.property))
  have le := (le_add_of_nonneg_right q.property).trans t
  exact ⟨Z,c,s,fog,le,fun j => .ctor le (by rw [Sat.zero_comp, zero_after k le t]; rfl)⟩

/-- Conversely, going down in degree through a regular fee. -/
private lemma cancel_read (reg : QSlot.Reg L q) (nv : 0 ≤ v) (le : v ≤ w)
    (jump : w ≤ v + q.val) (fog : s ∈ D)
    (h : (f.relax le).ReadsMod D o o' N) :
    f.ReadsMod D o o' N := by
  obtain ⟨Z,c,t,ht,_,z⟩ := h
  -- Add s to ensure the reading is defined in lower degree too.
  have bound : s.val ≤ v + r.val + (t+s).val :=
    (le_add_of_nonneg_left t.property).trans
      (le_add_of_nonneg_left (add_nonneg nv r.property))
  refine ⟨Z,c,t+s,D.add_mem ht fog,bound,fun j => .ctor bound ?_⟩
  have inc : v + r.val + (t+s).val ≤ w + r.val + (t+s).val := by gcongr
  apply Sat.relax_injective reg inc (by
    rw [add_right_comm _ (t+s).val q.val,add_right_comm v]
    gcongr)
  simp only [Sat.relax_relax]
  simpa only [Sat.relax_comp_left,Sat.relax_relax] using
    ((z j).mono (show t ≤ t+s from le_self_add)).eq_relax

end

/-- Label values in the residue ring of a sensor. -/
abbrev Mat (S : Sense R ℓ I) (α β : Wrd I) :=
  Matrix β.ι α.ι (ZMod (ℓ.val ^ S.n))

/-- The Sat arrow displays a palette on E: on *any* piece with
constant matrix, on imposing the piece one has the corresponding reading. -/
def Traces (E : Cut Seam) (φ : GQ → Mat S α β)
    (f : Sat (S.slot α ps) (S.slot β ps) d) : Prop :=
  ∀ A ≤ E, ∀ m, MonoColor φ A m →
    ∀ qs (h : S.Restr ps qs), S.Killed qs (edge ℓ A) →
      S.Display (drop h f) m

namespace Traces

variable {φ : GQ → Mat S α β} {f : Sat (S.slot α ps) (S.slot β ps) d}

lemma res (tr : Traces E φ f) (h : S.Restr ps qs) : Traces E φ (drop h f) := by
  intro A le m hm rs k e
  rw [drop,drop,Sat.descend_descend]
  exact tr A le m hm rs (h.trans k) e

lemma relax (tr : Traces E φ f) (le : d ≤ e) : Traces E φ (f.relax le) := by
  intro A l m hm qs h k
  rw [drop,Sat.descend_relax]
  exact (tr A l m hm qs h k).relax le

/-- If f has vanishing built into the displayed palette (its output
fee includes the sector pin), f vanishes modulo that pin. -/
lemma vanish (tr : Traces E φ f) (c : Code U E φ) (ne : ℓ ≠ p)
    (k : S.Killed ps (edge ℓ E)) (pin : S.Killed ps (root ℓ (U.pin a)))
    (big : (root ℓ (U.pin a)).val ≤ d) :
    f = 0 := by
  refine c.detect pin k _ _ ?_
  intro A l m hm qs h ka
  rw [drop, drop, Sat.descend_zero]
  have v := tr A l m hm qs h ka
  exact v.unique (zero_read (pin.res h 1) big (S.lamp α).fog v)
    (bright ne c.compact (k.res h) (pin.res h))

/-- On the edge alone, if f can be divided the resulting
arrow still displays the palette, because the pin is regular. -/
lemma cancel {g : Sat (S.slot α [edge ℓ E]) (S.slot β [edge ℓ E]) d}
    (c : E.val.Compact) (nn : 0 ≤ d) (le : d ≤ e)
    (P : Cut Pole) (jump : e ≤ d + (root ℓ P).val)
    (tr : Traces E φ (g.relax le)) :
    Traces E φ g := by
  intro A l m hm qs h ka
  have k := S.killed (List.mem_singleton_self (edge ℓ A))
  have j : S.Restr [edge ℓ E] [edge ℓ A] := by simp [k.mono (edge_mono l)]
  have z := tr A l m hm _ j k
  rw [drop,Sat.descend_relax] at z
  have v : S.Display (drop j g) m :=
    cancel_read (regular S (smaller c l) P 1).head nn le jump (S.lamp α).fog z
  have := v.descend (show S.Restr [edge ℓ A] qs by simpa)
  rwa [drop,Sat.descend_descend] at this

variable {ψ : GQ → Mat S β γ} {g : Sat (S.slot β ps) (S.slot γ ps) e}

/-- Two palettes whose product reads r on all contacts give
the same Sat composition as a constant-r arrow. -/
lemma pair (tr : Traces E φ f) (tr' : Traces G ψ g)
    (c : Code U E φ) (c' : Code U G ψ) (ne : ℓ ≠ p)
    (k : S.Killed ps (edge ℓ E)) (k' : S.Killed ps (edge ℓ G))
    (pin : S.Killed ps (root ℓ (U.pin a)))
    {rhs : Sat (S.slot α ps) (S.slot γ ps) (d+e)} {r}
    (disp : S.Display rhs r)
    (prod : ∀ u v : TimeAxis, 0 < E.val u → 0 < G.val v → U.Contact u v →
      ψ v.g * φ u.g = r) :
    f.comp g = rhs := by
  refine c.detect pin k _ _ ?_
  intro A l m hm qs h ka
  refine c'.detect (pin.res h) (k'.res h) _ _ ?_
  intro B l' n hn rs j kb
  refine eq_of_contact (smaller c.compact l) (smaller c'.compact l')
    (ka.res j) kb (pin.res (h.trans j)) _ _ ?_
  intro u v hu hv contact
  have e : n * m = r := by
    rw [← hm u hu, ← hn v hv]
    exact prod u v (hu.trans_le (l u)) (hv.trans_le (l' v)) contact
  have read := (tr A l m hm rs (h.trans j) (ka.res j)).comp
    (tr' B l' n hn rs (h.trans j) kb)
  rw [e] at read
  have b := bright ne c.compact (k.res (h.trans j)) (pin.res (h.trans j))
  unfold drop
  rw [Sat.descend_descend, Sat.descend_descend, Sat.descend_comp _ _ _ (h.trans j _)]
  exact read.unique (disp.descend (h.trans j)) b

end Traces

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
