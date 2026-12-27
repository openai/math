module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# From global operators to local cues

A cue: slot operation furnished by a motion with local fee control.
A cue with Mirrors inherits global vanishing properties.
It also detects vanishing via slots of high duration.
In particular this gives local mask actions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3 Jets

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {P : ProCompletion C} (T : Theatre P) (Z : Sector)

abbrev Operator := Motion T.W.toFunctor T.W.toFunctor

/-- Slot action between poles h and t. -/
def cue (a : Operator T) (h t d : ℝ) :
    (T.run Z).slot h d ⟶ (T.run Z).slot t d :=
  (Z.pane h d).transport (Z.pane t d) (LocallyConstant.const _ a)

def Costs (a : Operator T) (c : ℝ) : Prop :=
  ∀ y ∈ Z.U, a.AtFee y.lab c

variable {T Z} {a b : Operator T} {h t d c c' : ℝ}

namespace Costs

lemma mono (f : Costs T Z a c) (le : c ≤ c') : Costs T Z a c' :=
  fun y hy => (f y hy).mono le

lemma allows (f : Costs T Z a c) (le : h+c ≤ t) (d) :
    (Z.pane h d).Allows (Z.pane t d) (LocallyConstant.const _ a) := by
  refine ⟨by simp, fun y hy => ?_⟩
  rw [Z.pane_region] at hy
  apply (f y hy).mono
  rw [Pane.le_room, Z.pane_lo _ _ y hy, Z.pane_lo _ _ y hy]
  simp; constructor <;> linarith

lemma mul (g : Costs T Z b c') (f : Costs T Z a c) : Costs T Z (b*a) (c'+c) :=
  fun y hy => (g y hy).mul (f y hy)

lemma sub (f : Costs T Z a c) (g : Costs T Z b c) : Costs T Z (a-b) c :=
  fun y hy => (f y hy).sub (g y hy)

lemma one (hc : 0 ≤ c) : Costs T Z 1 c :=
  fun _ _ => Motion.AtFee.one.mono hc

lemma sum {ι : Type*} [Fintype ι] {a : ι → Operator T} (f : ∀ i, Costs T Z (a i) c) :
    Costs T Z (∑ i, a i) c :=
  fun y hy => Motion.AtFee.sum (fun i _ => f i y hy)

lemma natural (f : Costs T Z a c) (le : h+c ≤ t) {h' t' d'} (le' : h'+c ≤ t')
    (hh : h ≤ h') (hl : h-d ≤ h'-d') (ht : t ≤ t') (htl : t-d ≤ t'-d') :
    (T.run Z).move hh hl ≫ cue T Z a h' t' d' =
    cue T Z a h t d ≫ (T.run Z).move ht htl :=
  (Pane.move_transport T.binary (Z.canMove_zero hh hl) (f.allows le' _)).trans
    (Pane.transport_move T.binary (f.allows le _) (Z.canMove_zero ht htl)).symm

end Costs

lemma cue_one (T : Theatre P) (Z : Sector) (le : h ≤ t) (d) :
    cue T Z 1 h t d = (T.run Z).move le (sub_le_sub_right le d) :=
  Pane.transport_one T.binary (Z.canMove_zero le (sub_le_sub_right le d))

lemma cue_add (f : Costs T Z a c) (g : Costs T Z b c) (le : h+c ≤ t) (d) :
    cue T Z (a+b) h t d = cue T Z a h t d + cue T Z b h t d :=
  Pane.transport_add T.binary (f.allows le d) (g.allows le d)

lemma cue_sub (f : Costs T Z a c) (g : Costs T Z b c) (le : h+c ≤ t) (d) :
    cue T Z (a-b) h t d = cue T Z a h t d - cue T Z b h t d :=
  Pane.transport_sub T.binary (f.allows le d) (g.allows le d)

lemma cue_mul (g : Costs T Z b c') (f : Costs T Z a c)
    {r} (le : h+c ≤ r) (le' : r+c' ≤ t) (d) :
    cue T Z (b*a) h t d = cue T Z a h r d ≫ cue T Z b r t d :=
  Pane.transport_mul T.binary (g.allows le' d) (f.allows le d)

lemma cue_sum {ι : Type*} [Fintype ι] {a : ι → Operator T}
    (f : ∀ i, Costs T Z (a i) c) (le : h+c ≤ t) (d) :
    cue T Z (∑ i, a i) h t d = ∑ i, cue T Z (a i) h t d := by
  let f₀ (a : Operator T) := LocallyConstant.const (PlaceOver Z.v) a
  rw [cue, show LocallyConstant.const (PlaceOver Z.v) (∑ i, a i) = ∑ i, f₀ (a i) from map_sum LocallyConstant.constAddMonoidHom ..]
  exact Pane.transport_sum T.binary (by simp) (fun i _ => (f i).allows le d)

open FM

/-- A bridge to the action on global sections in the union. -/
structure Mirrors (T : Theatre P) (Z : Sector) (a : Operator T) (g : T.Action) (c : ℝ) : Prop where
  costs : Costs T Z a c
  read {p : Pole} {h : ℝ} (hp : Z.Below p h) (x) :
    ∃ q : Pole, Z.Below q (h+c) ∧ ∃ y,
      g (T.W.emb p x) = T.W.emb q y ∧
      ∀ d, ap (cue T Z a h (h+c) d) (ap (T.read Z h d p) x) = ap (T.read Z (h+c) d q) y

namespace Mirrors

variable {g : T.Action}

lemma sat {k} (hk : Z.Below k c) (f : Sat T.W.toFunctor T.W.toFunctor k)
    (e : ∀ p x, g (T.W.emb p x) = T.W.emb (p+k) (ap (f.app p (p+k) le_rfl) x)) :
    Mirrors T Z f.motion g c where
  costs y hy := ⟨k, Motion.admits_motion _, hk y hy⟩
  read {p h} hp x := by
    have hq : Z.Below (p+k) (h+c) := fun y hy => add_le_add (hp y hy) (hk y hy)
    refine ⟨_,hq, _,e .., fun d => ?_⟩
    rw [← ap_comp, ← ap_comp]
    congr 1
    congr 1
    have hm := Z.canMove (h:=h) (h':=h+c) (d:=d) (d':=d)
      (hk.raise (by linarith)) (hk.raise (by linarith))
    rw [cue, Pane.transport_const T.binary hm]
    exact f.read_onPane T.binary T.binary hm (hp.pane d) le_rfl (hq.pane d).fits

variable (m : Mirrors T Z a g c) [Length.Complete C]
include m

lemma range {I : Type} [Finite I] {D : Deck I} (r : D.Regular T) (S)
    (hit : ∀ x, g x ∈ T.kernel (D.job S)) (h d) :
    imageSubobject (cue T Z a h (h+c) d) ≤ (T.run Z).image d ((r.chart Z).K (h+c) S) := by
  rw [FM.le_iff]
  intro x hx
  obtain ⟨z,rfl⟩ := (mem_imageSubobject ..).mp hx
  obtain ⟨q,hq,y,e,out⟩ := m.read (Z.pane_τ h d).below z
  specialize out d
  erw [T.read_τ, ap_id] at out
  apply mem_of_le (r.read_cut hq S d)
  rw [out, mem_push]
  exact ⟨y, (T.emb_mem_kernel ..).mp (e ▸ hit _), rfl⟩

omit [Length.Complete C] in
lemma detect (hz : Z.U ≠ ⊥) (kill : ∀ h d, cue T Z a h (h+c) d = 0) :
    g = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb v
  obtain ⟨h,b⟩ := p.finite_range.bddAbove
  have hp : Z.Below p h := fun _ _ => b ⟨_,rfl⟩
  obtain ⟨q,hq,y,e,out⟩ := m.read hp x
  obtain ⟨r,le,hr⟩ := hq.exists_ge
  let d := r.width / Z.width
  have := T.mono_read hr ((div_le_iff₀ (Z.width_pos hz)).mp (le_posPart d))
  have : Mono (T.read Z (h+c) d q) := by
    rw [← T.incl_read le hr.below d]; infer_instance
  have hy : y = 0 := by
    apply injective_ap (T.read Z (h+c) d q)
    rw [map_zero, ← out, kill, ap_zero]
  rw [e, hy, map_zero]; rfl

end Mirrors

/-- Local rank test on a slot of prescribed duration. -/
structure Thin (T : Theatre P) (Z : Sector) (a : Operator T) (c d E : ℝ) : Prop where
  costs : Costs T Z a c
  thin (h : ℝ) : rk (cue T Z a h (h+c) d) ≤ E * (T.run Z).weight

lemma Thin.mono {E E'} (f : Thin T Z a c d E) (le : E ≤ E') : Thin T Z a c d E' where
  costs := f.costs
  thin h := (f.thin h).trans (mul_le_mul_of_nonneg_right le (T.run Z).weight_nonneg)

variable {I J : Type} [Fintype I] [Fintype J]

/-- Local mask production. -/
structure Production (L : Chart (T.run Z) I) (c : ℝ) (p : Set I → Operator T) : Prop where
  sound : L.Sound c
  costs (S) : Costs T Z (p S) c
  add {S A} (dis : Disjoint S A) : p S + p A = p (S ∪ A)
  univ : p Set.univ = 1
  range (S h d) : imageSubobject (cue T Z (p S) h (h+c) d) ≤
    (T.run Z).image d (L.K (h+c) Sᶜ)

namespace Production
variable {L : Chart (T.run Z) I} {M : Chart (T.run Z) J}
    {p : Set I → Operator T} {q : Set J → Operator T}

def action (f : Production L c p) : L.Action c where
  nonneg := f.sound.nonneg
  detects := f.sound.detects
  act S h d := cue T Z (p S) h (h+c) d
  natural S _ _ _ _ hh hl := (f.costs S).natural le_rfl le_rfl hh hl _ _
  add h d {S A} dis := by rw [← cue_add (f.costs S) (f.costs A) le_rfl, f.add dis]
  univ h d := by rw [f.univ]; exact cue_one _ _ _ _
  range := f.range

variable (f : Production L c p)
include f

lemma collision (g : Production M c' q) (S A)
    (hit : ∀ i ∈ S, ∃ j ∉ A, L.Hits M i j d) :
    Thin T Z (p S * q A) (c+c') d 0 where
  costs := (f.costs S).mul (g.costs A)
  thin h := by
    suffices cue T Z (p S * q A) h (h+(c+c')) d = 0 by simp [this]
    rw [add_comm c, ← add_assoc, cue_mul (f.costs S) (g.costs A) le_rfl le_rfl]
    apply f.action.collision g.action
    intro i hi
    obtain ⟨j,hj,e⟩ := hit i hi
    exact ((T.run Z).image_mono d (M.K_le hj)).trans (e.image_le _)

lemma coupled (g : Production M c q) (hd : 0 ≤ d) {S A η}
    (match_ : L.Tracks M S A d c η) :
    Thin T Z (p S - q A) c d (η * (d+c)) where
  costs := (f.costs S).sub (g.costs A)
  thin h := by
    obtain ⟨_,hf,_,hD,le,u⟩ := match_
    have e := f.action.coupled g.action S A f.sound.pos g.sound.pos h d hf hD le
      (f.sound.light ..) (u ..)
    rw [cue_sub (f.costs S) (g.costs A) le_rfl]
    rw [Run.len_slot, max_eq_left (add_nonneg hd f.sound.nonneg), ← mul_assoc] at e
    exact e

end Production

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
