module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Spur
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Flying a kite

At any three ordered slots.

* Ready promoted actor and energy inequality.
* Sharp badge and lid control from issuance data
  (zero levy or tight energy).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false

namespace Desk

namespace Kite
variable {I X : Type} [Fintype I]
variable (k : Kite I X)

def LaunchFee [VerticalSystem] (V : Venue) [Finite X] (r : I → ℝ) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∀ᶠ E in atTop, ∀ᶠ t in atTop, ∀ w F,
    0 ∈ w → Shield k.pole w t F →
      V.M.Compare E (fun d => (k.rig id w t (d • r)).pack)
        (k.rig id w t 0).pack (g F.arch)

variable [VerticalSystem] [SaveAPI] {V : Venue}
variable [Finite X] [Nonempty X]

omit [Nonempty X] in
lemma fee {W} (h : k.Small W) :
    k.LaunchFee V 0 (k.smallFee W) := by
  refine ⟨by unfold smallFee; fun_prop, .of_forall fun E => ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht w F hw sh
  simp only [smul_zero]
  exact k.compare id h hw ht sh E


structure Slots where
  s : ℕ
  t : ℕ
  u : ℕ
  st : s < t
  tu : t < u

variable (C : Hood) (p : Slots)

/-- Lower energy bound after launching. -/
def gain := C.arch * log (Nat.card X) - k.loss C

def lid (r : I → ℝ) : Stack V X :=
  fun σ d => k.mast id (d • r) (σ p.t)

def deck (r : I → ℝ) : Stack V X :=
  fun σ d => k.rig id (C.vertices k.pole (σ p.s)) (σ p.t) (d • r)


def base (s : I → ℝ) : Stack V X :=
  append (spur C k.pole p.s) (hub k.pole) (k.mast id s) p.t

omit [Fintype I] [SaveAPI] [Nonempty X] in
lemma deck_eq (r σ d) :
    k.deck (V := V) C p r σ d = k.base C p (d • r) σ 0 := by
  simp [deck,base,append,attach,deliver,spur,hub,sparkCode,rig]

lemma stable (land : k.P.F ∈ V.fields) {r} (hr : 0 ≤ r) : Stable (k.lid (V := V) p r) := by
  refine ⟨(Sparse.coord p.t).map (fun t (d : ℝ) => k.mast (V := V) id (d • r) t), ?_,?_,?_⟩
  · simp only [lid,zero_smul]
    exact (k.safe id land).shape.pre _ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro σ t x y
    apply k.arc
    rintro ⟨ht,ht'⟩ i q
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (le_posPart _) (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left (le_posPart _) ht))
    simp only [form,Pi.smul_apply,smul_eq_mul]
    exact le_of_eq (by ring)
  · exact fun _ d hd => k.ok id land _ (fun i => mul_nonpos_of_nonpos_of_nonneg hd (hr i))



variable {r : I → ℝ}

lemma sound (land : k.P.F ∈ V.fields) (hr : 0 ≤ r) : Sound (k.deck (V := V) C p r) := by
  let := Observer.standard
  exact (Spur.ready ..).sound.sup (k.stable p land hr)

def yieldAt :=
  energy (k.base (V := V) C p 0) (hub k.pole) (sparkCode X)

lemma gain_le (land : k.P.F ∈ V.fields) : k.gain C ≤ k.yieldAt (V := V) C p :=
  k.loss_bound id rfl (spur_wall C k.pole p.s) (Spur.ready ..) (spur_fresh _ _ _ p.st) land

lemma drop (land : k.P.F ∈ V.fields) (hr : 0 ≤ r)
    (h : r = 0 ∨ k.yieldAt (V := V) C p = k.gain C)
    (D : ℝ) (hD : 0 < D) :
    Reaches through (fun σ =>
      (k.deck (V := V) C p r σ 0).rate - (k.deck (V := V) C p r σ (-D)).rate)
      (D * k.levy C r) := by
  simp only [deck_eq,neg_smul,zero_smul]
  rcases h with rfl|h
  · simp [levy]
    exact Reaches.const
  rw [show D * k.levy C r = k.levy C (D • r) by
    simp only [levy,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]; exact Finset.sum_congr rfl
      (fun _ _ => by ring)]
  exact k.levy_drop id rfl (spur_wall C k.pole p.s) (Spur.ready ..) (spur_fresh _ _ _ p.st) land
    (fun i => mul_nonneg hD.le (hr i)) h


lemma badge (land : k.P.F ∈ V.fields) {g} (hr : 0 ≤ r) (hf : k.LaunchFee V r g)
    (h : r = 0 ∨ k.yieldAt (V := V) C p = k.gain C)
    {H} (hi : g C.arch - k.levy C r ≤ H) :
    Badge (k.deck (V := V) C p r) (k.levy C r) H H := by
  refine ⟨k.sound C p land hr,k.drop C p land hr h,?_,?_⟩
  case refine_2 =>
    refine .of_forall fun E => ?_
    rw [sub_self]
    exact Reaches.const.mono (.of_forall fun σ =>
      Finset.sum_nonneg fun _ _ => ((k.sound C p land hr).base σ).loss_nonneg _)
  filter_upwards [hf.2] with E he
  intro ε hε
  obtain ⟨F,hf,sh⟩ := C.shield_pick k.pole g hf.1 hε
  have shboth : ∀ᶠ σ in through, Shield k.pole (C.vertices k.pole (σ p.s)) (σ p.t) F := by
    apply (Scale.eventually_fresh p.t (P := fun σ t =>
      Shield k.pole (C.vertices k.pole (σ p.s)) t F) ?_).mpr
    · exact .of_forall fun _ => (Scale.tendsto_coord p.s).eventually (sh _)
    · exact fun _ _ e => by dsimp only; rw [e p.s p.st]
  filter_upwards [shboth,(Scale.tendsto_coord p.t).eventually he] with σ hs he
  simp only [deck,zero_smul]
  exact (he _ F (C.vertices_zero ..) hs).cost (by linarith)



def fly (r : I → ℝ) : Stack V X :=
  reveal (k.deck C p r) (hub k.pole) (sparkCode X) p.u

def crest := (hub k.pole).next p.u

omit [Fintype I] [SaveAPI] [Nonempty X] in
lemma deck_low : spur C k.pole p.s ≤ k.deck (V := V) C p r := fun _ _ => le_sup_left

omit [Fintype I] [SaveAPI] in
lemma deck_pin : Pin (k.deck (V := V) C p r) (hub k.pole) (sparkCode X) :=
  letI := Observer.standard
  (Spur.ready ..).pin.more (k.deck_low C p)

omit [Fintype I] [SaveAPI] [Nonempty X] in
lemma deck_fresh : Fresh (k.deck (V := V) C p r) (hub k.pole) p.u where
  stack := by
    intro _ _ e
    funext
    rw [deck,deck,e _ (p.st.trans p.tu),e _ p.tu]
  time := by simp [Scale.Uses,hub]

lemma ready (land : k.P.F ∈ V.fields) (hr : 0 ≤ r) :
    Ready (k.fly (V := V) C p r) {⟨k.crest p,sparkCode X,k.yieldAt (V := V) C p⟩} := by
  have f := k.deck_fresh C p (V := V) (r := r)
  rw [show k.yieldAt (V := V) C p = energy (k.deck (V := V) C p r) (hub k.pole) (sparkCode X)
    by simp [yieldAt,energy,increment,query,k.deck_eq]]
  exact (((k.sound C p land hr).live).promote ⟨f.stack,by simp⟩
    f.time (k.deck_pin C p)).ready

/-- Approved by an aperture-localized levy. -/
structure Cleared (V : Venue) (H : ℝ) : Prop where
  approved : ∃ (r : I → ℝ) (g : ℝ → ℝ), 0 ≤ r ∧ k.LaunchFee V r g ∧
    (r = 0 ∨ k.yieldAt (V := V) C p = k.gain C) ∧ g C.arch - k.levy C r ≤ H

lemma cleared_fly (land : k.P.F ∈ V.fields) {H} (cl : k.Cleared C p V H) :
    ∃ r, 0 ≤ r ∧ Badge (k.fly (V := V) C p r) (k.levy C r) H H := by
  obtain ⟨r,g,hr,f,h,b⟩ := cl.approved
  have l := k.badge C p land hr f h b
  refine ⟨_,hr,?_⟩
  simpa [fly,reveal,append] using
    ((postage_copy (hub k.pole) _).afford (k.deck_pin C p) (k.deck_fresh ..) l.toSound).badge l


omit [Fintype I] in
lemma fly_tags (i) :
    ∀ w : View V, w.Tag (focus (k.fly C p r) (k.crest p).clock)
      k.P k.pole (k.band i).a (k.band i).b 1 (k.y i) := by
  refine (keeps_next (x := sparkCode X) (k.deck_fresh ..)).tag
    ((info_le ..).mpr (fun _ _ e => congrArg _ e)) ?_
  let b := hub k.pole
  rw [show focus (k.deck (V := V) C p r) b.clock = focus (k.base C p 0) b.clock by
    funext; simp [focus,Raster.vert,plate,deck_eq]]
  exact fun w => k.tag id _ _ _ w i

omit [Fintype I] in
lemma fly_typed (C : Cone) (r' : Lengths) :
    ∀ w : View V, w.Typed (focus (k.fly (C.hood r') p r) (k.crest p).clock)
      k.pole C (sparkCode X) :=
  (keeps_next (x := sparkCode X) (k.deck_fresh ..)).typed le_rfl fun w =>
    (Spur.typed k.pole p.s C r' w).more (w.free (focus_mono (k.deck_low _ _) _))


lemma fly_sub (land : k.P.F ∈ V.fields) (hr : 0 ≤ r) {x} (le : x ≤ sparkCode X) :
    energy (k.fly (V := V) C p r) (k.crest p) x ≤ energy (spur C k.pole p.s (V := V)) (hub k.pole) x := by
  refine ((k.deck_pin C p).energy_next_le (k.sound _ _ land hr) (k.deck_fresh ..) le).trans ?_
  simp only [energy,increment,query,k.deck_eq,zero_smul]
  let s := Spur.ready (L := X) (V := V) C k.pole p.s
  let f := spur_fresh (L := X) (V := V) C k.pole p.s p.st
  exact (k.safe id land).reduce s.sound s.pin (s.pin.mono le) f f

end Kite

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
