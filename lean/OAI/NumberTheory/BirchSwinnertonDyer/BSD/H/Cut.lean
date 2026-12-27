module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Flow

/-!
# Strip-through at a dynamic cut

Freeze all slots ≥ the cut, pricing through the earlier slots.
Changes measured against the state deployed on just the early slots
("face"). The formula also applies with late additions installed.
We suppose added observations are determined by something recorded
at 0 on the face.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Scales Set

/-! ## Restriction to the face -/
namespace Coeff

variable {V : Type*} {b : ℕ}

def face [Zero V] (u : Coeff V) (b : ℕ) : Coeff V :=
  u.filter (· < b)

lemma eval_face [AddCommMonoid V] [Module ℝ≥0 V] (u : Coeff V) (b s) :
    (u.face b).eval s = u.eval (clip b s) := by
  rw [eval, face, Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [clip, splice, ite_smul]

lemma Supp.face [Zero V] {u : Coeff V} (h : u.Supp (Iio b)) : u.face b = u := by
  ext i
  rw [Coeff.face, Finsupp.filter_apply]
  split; rfl; exact (h _ ‹_›).symm

lemma Supp.face_eq_zero [Zero V] {u : Coeff V} (h : u.Supp (Ici b)) : u.face b = 0 := by
  ext i
  rw [Coeff.face, Finsupp.filter_apply]
  split
  · exact h i (not_le_of_gt ‹_›)
  rfl

end Coeff

variable {b : ℕ}

def DynPose.face (p : DynPose) (b : ℕ) : DynPose :=
  ⟨p.page,p.center.face b,p.size.face b⟩

lemma DynPose.Supp.face {p : DynPose} (h : p.Supp (Iio b)) : p.face b = p := by
  simp [DynPose.face,h.1.face,h.2.face]

lemma DynPose.face_shift {u : Coeff Base} (p : DynPose) :
    (p.shift u).face b = (p.face b).shift (u.face b) := by
  refine DynPose.ext rfl (Coeff.ext_eval fun s => ?_) rfl
  simp [face,shift,Coeff.eval_face]

def DynObs.face (b : ℕ) (o : DynObs F Λ) : DynObs F Λ := (o.1,o.2.face b)

namespace PState
variable (S T : PState F Λ)

def face (b : ℕ) : PState F Λ := S.map (DynObs.face b)

lemma eval_face (b s) : (S.face b).eval s = S.eval (clip b s) := by
  simp [face, eval_def, DynObs.face,DynObs.eval,DynPose.face,DynPose.eval,Coeff.eval_face]

lemma Supp.face {S : PState F Λ} (h : S.Supp (Iio b)) : S.face b = S :=
  (Multiset.map_congr rfl fun o ho => (show DynObs.face b o = id o from
    Prod.ext rfl (h _ ho).face)).trans (Multiset.map_id _)

lemma face_shift (b) (u) : (S.shift u).face b = (S.face b).shift (u.face b) := by
  simp [face,shift_def,DynObs.face,DynObs.shift,DynPose.face_shift]

lemma face_pull (b) (p : Λ' → Λ) : (S.pull p).face b = (S.face b).pull p := by
  simp only [face,pull_def,Multiset.map_map]; rfl

@[simp] lemma face_cons (o) (b) : face (o ::ₘ S) b = o.face b ::ₘ S.face b :=
  Multiset.map_cons ..

@[simp] lemma face_empty (b) : face (0 : PState F Λ) b = 0 := rfl

@[simp] lemma face_add (b) : face (S+T) b = S.face b + T.face b := Multiset.map_add ..

lemma face_sum (V : I → PState F Λ) (s : Finset I) (b) :
    face (∑ i ∈ s, V i) b = ∑ i ∈ s, (V i).face b := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- Sizes only use early scales; positions flexible. -/
def Front (b : ℕ) : Prop :=
  ∀ o ∈ S, o.2.size.Supp (Iio b)

lemma Supp.front {S : PState F Λ} (h : S.Supp (Iio b)) : S.Front b :=
  fun _ ho => (h _ ho).2

@[simp] lemma front_add (b) : Front (S+T) b ↔ S.Front b ∧ T.Front b := by
  simp [Front, or_imp, forall_and]

@[simp] lemma front_empty (b) : Front (0 : PState F Λ) b := by simp [Front]

@[simp] lemma front_shift (u) (b) : (S.shift u).Front b ↔ S.Front b := by
  simp [Front, shift_def,DynObs.shift,DynPose.shift,-Prod.exists,-Prod.forall]

@[simp] lemma front_pull (p : Λ' → Λ) (b) : (S.pull p).Front b ↔ S.Front b := by
  simp [Front, pull_def,DynObs.pull,-Prod.exists,-Prod.forall]

lemma front_sum (V : I → PState F Λ) (s : Finset I) (b) :
    Front (∑ i ∈ s, V i) b ↔ ∀ i ∈ s, (V i).Front b := by
  classical
  induction s using Finset.induction_on <;> simp [*]


/-! ## Determination -/

def Reads (f : Λ → A) (g : Λ → B) : Prop :=
  ∀ l l', f l = f l' → g l = g l'

lemma Reads.self (f : Λ → A) : Reads f f := fun _ _ => id

lemma Reads.trans {f : Λ → A} {g : Λ → B} {h : Λ → C}
    (p : Reads f g) (q : Reads g h) : Reads f h :=
  fun l l' => (q l l').comp (p l l')

lemma Reads.pull {f : Λ → A} {g : Λ → B}
    (h : Reads f g) (p : Λ' → Λ) : Reads (f ∘ p) (g ∘ p) :=
  fun _ _ => h _ _

lemma Reads.of (f : Λ → A) (g : A → B) : Reads f (g ∘ f) :=
  fun _ _ => congrArg g

end PState
open PState (Reads)

namespace Config

def Access (W : Config F Λ) (f : Λ → A) : Prop :=
  ∀ o ∈ W, Reads f o.1.sym

@[simp] lemma access_zero (f : Λ → A) : Access (F := F) 0 f := by simp [Access]

lemma Access.spare {W R : Config F Λ} {f : Λ → A}
    (h : R.Access f) (g : W.Holds 0 f) : W.Spare (R.dilate 0) :=
  spare_dil_zero fun _ ho => g.det (h _ ho)

lemma access_pull (W : Config F A) (p : Λ → A) : (W.pull p).Access p := by
  intro _ ho
  obtain ⟨o,_,rfl⟩ := Multiset.mem_map.mp ho
  exact Reads.of _ o.1.sym

lemma Access.dilate {W : Config F Λ} {f : Λ → A} (h : W.Access f) (a) :
    (W.dilate a).Access f := by
  intro _ ho
  obtain ⟨o,hm,rfl⟩ := Multiset.mem_map.mp ho
  exact h o hm

end Config

namespace PState

def Access (S : PState F Λ) (f : Λ → A) : Prop :=
  ∀ o ∈ S, Reads f o.1.sym

variable {S R : PState F Λ} {f : Λ → A}

@[simp] lemma access_zero (f : Λ → A) : Access (F := F) 0 f := by simp [Access]

lemma Access.eval (a : S.Access f) (s) : (S.eval s).Access f := by
  intro _ ho
  obtain ⟨o,hm,rfl⟩ := Multiset.mem_map.mp ho
  exact a o hm

lemma Access.mono {g : Λ → B} (h : S.Access f) (p : Reads g f) : S.Access g :=
  fun _ ho => p.trans (h _ ho)

lemma access_pull (W : PState F A) (p : Λ → A) : (W.pull p).Access p := by
  intro _ ho
  obtain ⟨o,_,rfl⟩ := Multiset.mem_map.mp ho
  exact Reads.of _ o.1.sym

lemma Access.pull (a : S.Access f) (p : Λ' → Λ) : (S.pull p).Access (f ∘ p) := by
  intro _ ho
  obtain ⟨o,hm,rfl⟩ := Multiset.mem_map.mp ho
  exact (a o hm).pull p

lemma Access.shift (a : S.Access f) (u) : (S.shift u).Access f := by
  intro _ ho
  obtain ⟨o,hm,rfl⟩ := Multiset.mem_map.mp ho
  exact a o hm

lemma Access.delay (a : S.Access f) (d) : (S.delay d).Access f := by
  intro _ ho
  obtain ⟨o,hm,rfl⟩ := Multiset.mem_map.mp ho
  exact a o hm

@[simp] lemma access_singleton (o : DynObs F Λ) :
    Access {o} f ↔ Reads f o.1.sym := by simp [Access,-Prod.forall]

@[simp] lemma access_add : Access (S+R) f ↔ S.Access f ∧ R.Access f := by
  simp [Access, or_imp, forall_and]

lemma access_sum (V : I → PState F Λ) (s : Finset I) :
    Access (∑ i ∈ s, V i) f ↔ ∀ i ∈ s, (V i).Access f := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-! ## Cut pricing -/

/-- A stock-like input up to cut b, with additional late-scale position
motions (not required common among the observations). -/
structure Cut (S : PState F Λ) (b : ℕ) (f : Λ → A) : Prop where
  front : S.Front b
  holds : ∀ s, ((S.face b).eval s).Holds 0 f

/-- Late addition, accessible. -/
structure Later (R : PState F Λ) (b : ℕ) (f : Λ → A) : Prop where
  supp : R.Supp (Ici b)
  access : R.Access f

lemma Later.zero (b) (f : Λ → A) : Later (F := F) 0 b f :=
  ⟨by simp [Supp], access_zero _⟩

lemma Later.mono (h : R.Later b f) {b' : ℕ} (le : b' ≤ b)
    {g : Λ → B} (reads : Reads g f) : R.Later b' g :=
  ⟨h.supp.mono (Ici_subset_Ici.mpr le), h.access.mono reads⟩

lemma Later.add (a : S.Later b f) (d : R.Later b f) : Later (S+R) b f :=
  ⟨(supp_add ..).mpr ⟨a.supp,d.supp⟩,access_add.mpr ⟨a.access,d.access⟩⟩

lemma Later.sum {s : Finset I} {V : I → PState F Λ} (h : ∀ i ∈ s, (V i).Later b f) :
    Later (∑ i ∈ s, V i) b f :=
  ⟨(supp_sum ..).mpr fun i hi => (h i hi).supp, (access_sum ..).mpr fun i hi => (h i hi).access⟩

lemma Later.shift (h : R.Later b f) {u : Coeff Base} (g : u.Supp (Ici b)) :
    (R.shift u).Later b f := ⟨h.supp.shift g,h.access.shift u⟩

lemma Later.delay (h : R.Later b f) (d) : (R.delay d).Later (d+b) f :=
  ⟨h.supp.delay _ (fun _ g => Nat.add_le_add_left g d), h.access.delay d⟩

lemma Later.pull (h : R.Later b f) (p : Λ' → Λ) : (R.pull p).Later b (f ∘ p) :=
  ⟨h.supp.pull _, h.access.pull _⟩

lemma Later.record {g : Λ → B} {u : Coeff Base} (hu : u.Supp (Ici b)) (r : Reads f g) :
    Later (F := F) {DynObs.record u g} b f :=
  ⟨supp_record hu _, (access_singleton _).mpr r⟩

/-- Shop through the cut: fix late scales `t`; append fixed extras. -/
def shop (S : PState F Λ) (b : ℕ) (t : Scales) (W : Config F Λ) (s : Scales) :=
  S.eval (splice b s t) + W

lemma Later.splice (h : R.Later b f) (S : PState F Λ) (s t) :
    eval (S+R) (splice b s t) = S.shop b t (R.eval t) s := by
  rw [eval_add,splice_right h.supp.dep]
  rfl

variable [Finite Λ]

def pay (S : PState F Λ) (b : ℕ) (t : Scales) (c : Channel F) (W : Config F Λ) :=
  (S.face b).flow c (S.shop b t W)

variable [Nonempty Λ] {W W' : Config F Λ}

namespace Cut
variable (h : S.Cut b f)
include h

lemma tame (t) (a : W.Access f) :
    (S.face b).Tame (S.shop b t W) := by
  refine ⟨⟨b,?_⟩,fun s => (S.face b).eval s + W.dilate 0,
    fun c s => (a.spare (h.holds s)).price_eq c, ?_⟩
  · intro s u e
    have : splice b s t = splice b u t := by
      funext i; dsimp [splice]; split
      · exact e i ‹_›
      · rfl
    simp [shop,this]
  · intro s u
    dsimp [shop]
    rw [eval_face, show splice b (s+u) t = splice b s t + clip b u by
      funext; dsimp [splice,clip]; split <;> simp]
    exact (S.join ..).add (.self W)

lemma tends (t c) (a : W.Access f) :
    Tendsto (fun s => price c (S.shop b t W s) - price c ((S.face b).eval s))
      stream (𝓝 (S.pay b t c W)) :=
  (h.tame t a).tends c

lemma global (t c) (a : W.Access f) : S.pay b t c W ≤ S.pay b t none W :=
  (h.tame t a).le_global c

lemma tends_sub (t c) (a : W.Access f) (a' : W'.Access f) :
    Tendsto (fun s => price c (S.shop b t W s) - price c (S.shop b t W' s))
      stream (𝓝 (S.pay b t c W - S.pay b t c W')) := by
  simpa only [sub_sub_sub_cancel_right] using (h.tends t c a).sub (h.tends t c a')

lemma gap_limit (r : R.Later b f) (u : Submean F) :
    Tendsto (fun t => (S.face b).gap u +
      (S.pay b t none (R.eval t) - S.pay b t (some u) (R.eval t)))
      stream (𝓝 (gap (S+R) u)) := by
  refine (lex_splice b).outer (tendsto_gap ..) (.of_forall fun t => ?_)
  simp only [r.splice]
  exact (h.tame t (r.access.eval t)).gap_limit u

lemma gap_le (r : R.Later b f) (u : Submean F) :
    (S.face b).gap u ≤ gap (S+R) u :=
  ge_of_tendsto (h.gap_limit r u) (.of_forall fun _ =>
    le_add_of_nonneg_right (sub_nonneg.mpr (h.global _ _ (r.access.eval _))))

end Cut
end PState

namespace Stock
variable (X : Stock F A)

lemma state_cut : X.state.Cut X.bound X.sym :=
  ⟨X.supp.front, fun s => by rw [X.supp.face]; exact X.holds s⟩

lemma pay (t c) (W : Config F A) :
    X.state.pay X.bound t c (W.pull X.sym) = X.through c W := by
  rw [PState.pay,PState.flow,X.supp.face]
  simp only [PState.shop, splice_left X.supp.dep]
  rfl

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
