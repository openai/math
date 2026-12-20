module
public import OAI.NumberTheory.BSD.C04.High
public import OAI.NumberTheory.BSD.C04.Specified

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.Outer
open C02 Filter HeckeWeil.AR

variable {I N : Type}

def outer : Ultrafilter ℕ := Ultrafilter.of atTop
def uf (u : Ultrafilter I) : Ultrafilter (ℕ × I) :=
  outer.bind fun m => u.map (Prod.mk m)
def proj (π : I → N) (i : ℕ × I) : ℕ × N := (i.1, π i.2)

variable {u : Ultrafilter I}

lemma eventually_iff {P : ℕ × I → Prop} :
    (∀ᶠ i in uf u, P i) ↔ ∀ᶠ m in outer, ∀ᶠ i in u, P (m, i) :=
  Iff.rfl

lemma tendsto {X : Type*} {f : ℕ × I → X} {l : Filter X}
    (h : ∀ᶠ m in outer, Tendsto (fun i => f (m, i)) u l) :
    Tendsto f (uf u) l :=
  fun _ hx => eventually_iff.mpr (h.mono fun _ hm => hm hx)

lemma snd : Tendsto (@Prod.snd ℕ I) (uf u) u :=
  tendsto (.of_forall fun _ => tendsto_id)

lemma high {K : I → NF} (h : Exhausts u K) :
    High (uf u) (fun i => K i.2) Prod.fst where
  tendsto := by
    have : (outer : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    intro s hs
    exact eventually_iff.mpr ((show ∀ᶠ m in outer, m ∈ s from this hs).mono fun _ hm =>
      .of_forall fun _ => hm)
  contains F _ := eventually_iff.mpr (.of_forall fun m => h (F m))

variable {π : I → N} {L : N → Type*} {M : I → Type*}
  [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]

def Sp (P : (∀ n, ShaFiniteness.F (L n)) → Prop) (f : ∀ n : ℕ × N, ShaFiniteness.F (L n.2)) : Prop :=
  ∀ᶠ m in outer, P (fun n => f (m, n))

theorem restrict_ok {P : (∀ n, ShaFiniteness.F (L n)) → Prop}
    {H : ∀ i, ShaFiniteness.F (L (π i)) → ShaFiniteness.F (M i)} {C : ∀ i, M i}
    (r : RestrictionOK u π H C P) :
    RestrictionOK (L := fun n => L n.2) (M := fun i => M i.2)
      (uf u) (proj π) (fun i => H i.2) (fun i => C i.2) (Sp P) where
  below f a b hf :=
    tendsto ((eventually_iff.mp hf).mono fun m hm =>
      r.below (fun n => f (m, n)) a b hm)
  two f g b hb hf hg ε he :=
    eventually_iff.mpr (((eventually_iff.mp hf).and (eventually_iff.mp hg)).mono fun m hm =>
      r.two (fun n => f (m, n)) (fun n => g (m, n)) b hb hm.1 hm.2 ε he)
  law f hs a b t hf := by
    apply tendsto
    unfold Sp at hs
    filter_upwards [hs, eventually_iff.mp hf] with m hs hf
    exact r.law (fun n => f (m, n)) hs a b t hf
  order f g hs a b t hf hg hle := by
    apply tendsto
    unfold Sp at hs
    filter_upwards [hs, eventually_iff.mp hf, eventually_iff.mp hg, eventually_iff.mp hle]
      with m hs hf hg hle
    exact r.order (fun n => f (m, n)) (fun n => g (m, n)) hs a b t hf hg hle

theorem sp_fold {γ : Type*} (l : Filter N) (ev : ∀ n, γ → ShaFiniteness.F (L n))
    (ps : ℕ → List (ℝ × γ)) :
    Sp (Specified l ev) (fun n =>
      (ps n.1).foldr (fun p z => dil p.1 (ev n.2 p.2) ⊔ z) 0) := by
  refine Eventually.of_forall fun m => ?_
  change Specified l ev (fun n => (ps m).foldr (fun p z => dil p.1 (ev n p.2) ⊔ z) 0)
  induction ps m with
  | nil => exact Specified.zero
  | cons p _ ih => exact ((Specified.gen p.2).dil p.1).sup ih

end OAI.NumberTheory.BSD.C04.Outer
