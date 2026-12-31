module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack

/-!
# Split displays: masks and actions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


section

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

def Proj.push (f : BoundedLatticeHom L M) (P : Proj L) : Proj M :=
  ⟨f P.A,f P.K,P.compl.map f⟩

variable [Ranked L] [Ranked M]

lemma Proj.push_img (f : BoundedLatticeHom L M) (P : Proj L) (x) :
    (P.push f).op.img (f x) = f (P.op.img x) := by
  rw [P.img,map_inf,map_sup]; rfl

lemma Proj.inf_compl (P : Proj L) {x y} (h : IsCompl x y)
    (a : P.Splits x) (b : P.Splits y) :
    IsCompl (P.A ⊓ x) (P.K ⊔ y) := by
  constructor
  · rw [disjoint_iff,inf_comm _ x,inf_assoc,← P.img,P.img_eq b]
    rw [inf_comm P.A, ← inf_assoc, h.inf_eq_bot,bot_inf_eq]
  · rw [codisjoint_iff, ← P.img_eq a, ← sup_assoc, sup_comm _ P.K, P.K_sup_img,
      sup_assoc,h.sup_eq_top,sup_top_eq]

end

namespace Rack

open Stage Finset

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K] {I : Type} {U : Tray K I} {w : Shape I}

variable (R : Rack U w)

def railProj (d : U.D) : Proj R.L :=
  ⟨_,_,(R.basic.compl_rail _ _ _ (U.well.pos d).le (U.nonneg d) (U.well.width d)).symm⟩

def junk (u : Finset U.D) := u.sup fun d => (R.railProj d).K

lemma built_junk {s t u} (h : ∀ d ∈ u, U.c d ∈ t) :
    R.Built s t (R.junk u) := by
  classical
  unfold junk
  induction u using Finset.induction_on with
  | empty => exact .bot
  | @insert d u _ ih =>
    rw [sup_insert]
    exact (built_rail (h d (mem_insert_self ..)) ..).sup
      (ih fun _ e => h _ (mem_insert_of_mem e))

lemma junk_compl (u) : IsCompl (R.circuit.dom u) (R.junk u) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact isCompl_top_bot
  | @insert d u hd ih =>
    rw [Circuit.dom_insert,junk,sup_insert]
    have l : ∀ e ∈ u, U.c e ∈ ({U.c d}ᶜ : Set _) :=
      fun e he => by simp [ne_of_mem_of_not_mem he hd]
    have split {x} (hx : R.Built ∅ {U.c d}ᶜ x) : (R.railProj d).Splits x :=
      (R.railProj d).splits_product R.basic.zero R.basic.one
        (R.basic.rail_product (by simp) hx ..)
        (R.basic.rail_product (by simp) hx ..)
    exact (R.railProj d).inf_compl ih (split (R.built_dom u l)) (split (R.built_junk l))

variable {i : I} {H : ℝ} (p : R.Screen i H)

def shade (u : Finset U.D) : p.S.Mask where
  d := p.map (R.circuit.dom u)
  j := p.map (R.junk u)
  split := (R.junk_compl u).map p.map
  pure := p.pure (R.built_dom u (fun _ _ => Set.mem_univ _))
  junk := p.pure (R.built_junk (fun _ _ => Set.mem_univ _))
  pos := by rw [p.rank,R.rk_dom];exact prod_pos (fun _ _ => U.weight_pos _)

def spin : List U.D → End p.S.W
  | [] => 1
  | d::l => ((R.pair d).ret.push p.map).op * ((R.pair d).entry.push p.map).op * spin l

lemma spin_crop (l) {a} (ha : 0 ≤ a) (x) :
    p.S.crop a ((R.spin p l).img x) = (R.spin p l).img (p.S.crop a x) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [spin, End.mul_img]
    rw [← p.S.crop_proj ha,← p.S.crop_proj ha,ih]

lemma spin_map (l x) :
    (R.spin p l).img (p.map x) = p.map (R.run U.deck l x) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [spin,End.mul_img,End.mul_img,ih,Proj.push_img,Proj.push_img]
    rfl

lemma spin_fixed (l) {x} (hx : ∀ d, (R.pair d).op.Fix x) :
    (R.spin p l).Fix (p.map x) := by
  induction l with
  | nil => exact le_rfl
  | cons d l ih =>
    rw [spin]
    refine End.Fix.mul ?_ ih
    rw [End.Fix,End.mul_img,Proj.push_img,Proj.push_img]
    exact OrderHomClass.monotone p.map (hx d)

lemma spin_lives {L N} (T : Segment.Sewn L N p.S) {s t}
    (h : p.Houses T s t) (l)
    (hl : ∀ d ∈ l, U.deck.i d ∈ s ∧ U.deck.j d ∈ s ∧ U.c d ∈ t) :
    T.Lives (R.spin p l) := by
  induction l with
  | nil => exact T.lives_one
  | cons d l ih =>
    rw [spin]
    obtain ⟨a,b,c⟩ := hl d List.mem_cons_self
    exact ((T.lives_proj _
      (h.built (built_rail c ..)) (h.built (built_packet b c _))).mul
      (T.lives_proj _ (h.built (built_packet a c _)) (h.built (built_rail c ..)))).mul
      (ih fun _ e => hl _ (List.mem_cons_of_mem _ e))

end Rack

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
