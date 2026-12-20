module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Type
public import OAI.NumberTheory.RankCircuits.DeskTheory.Symmetry
public import OAI.NumberTheory.EllipticRank.LEX.Rename

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α} {k l : Sector ι}

variable {β : Type}

abbrev prodSt (x : Station C α) (y : Station C β) : Station C (α × β) :=
  (x.ready.prod y.ready).box

abbrev rigSt {K : Type} [Field K] [NumberField K] {S : Scene} {C : Costs S K}
    {k : Kit C} (c : Flow.Ctx k.flow) : Station C c.Ω :=
  (Kit.rig_ready c).box

variable (a) (x : Station C α) (y : Station C β)

lemma solo_iso {e E} (i : x.reel.Iso y.reel e E) (f : β → A) (p) :
    solo x a (f ∘ e) p = solo y a f p := by
  unfold solo tap
  rw [← pull_record]
  exact i.price y.ready.roll _ good_record

lemma hue_iso {e E} (i : x.reel.Iso y.reel e E) (f : β → A) :
    Hue a x k (f ∘ e) ↔ Hue a y k f := by
  unfold Hue
  simp_rw [solo_iso a x y i]

lemma solo_fst (f : α → A) (p) :
    solo (prodSt x y) a (f ∘ Prod.fst) p = solo x a f p := by
  have h := x.ready.roll.price_prod y.ready.roll .cold
    (good_record (p := here a p) (f := f)) good_zero
  rwa [Config.prod,map_zero,pull_record,add_zero,y.ready.roll.cold_zero,add_zero] at h

lemma solo_snd (f : β → A) (p) :
    solo (prodSt x y) a (f ∘ Prod.snd) p = solo y a f p := by
  have h := x.ready.roll.price_prod y.ready.roll .cold good_zero
    (good_record (p := here a p) (f := f))
  rwa [Config.prod,map_zero,pull_record,zero_add,x.ready.roll.cold_zero,zero_add] at h

lemma hue_fst (f : α → A) :
    Hue a (prodSt x y) k (f ∘ Prod.fst) ↔ Hue a x k f := by
  simp_rw [Hue,solo_fst]

lemma hue_snd (f : β → A) :
    Hue a (prodSt x y) k (f ∘ Prod.snd) ↔ Hue a y k f := by
  simp_rw [Hue,solo_snd]

variable {I : Type} [Fintype I] {T : I → Type}

abbrev piSt (x : ∀ i, Station C (T i)) : Station C (∀ i, T i) :=
  (Reel.Ready.pi fun i => (x i).ready).box

lemma solo_pi (x : ∀ i, Station C (T i)) (i : I) (f : T i → A) (p) :
    solo (piSt x) a (fun y => f (y i)) p = solo (x i) a f p := by
  let u : ∀ j, Config S K (T j) := Pi.single i (tap a f p)
  have h := Reel.price_pi (fun i => (x i).ready.roll) .cold (T := u) (fun j => by
    by_cases h : j = i
    · subst j
      simp [u,tap]
    · simp [u,h])
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i,
    show u i = record (here a p) f from Pi.single_eq_same ..,pull_record] at h
  · exact h
  · intro j _ hj
    simpa [u,hj] using (x j).ready.roll.cold_zero
  · simp
  · intro j _ hj
    simp [u,hj]
  · simp

lemma hue_pi (x : ∀ i, Station C (T i)) (i : I) (f : T i → A) :
    Hue a (piSt x) k (fun y => f (y i)) ↔ Hue a (x i) k f := by
  simp_rw [Hue,solo_pi]

variable {kit : Kit C} (c d : Flow.Ctx kit.flow)

lemma hue_rename (r : c.Rename d) (f : d.Ω → A) :
    Hue a (rigSt c) k (f ∘ r.send) ↔ Hue a (rigSt d) k f :=
  hue_iso a (rigSt c) (rigSt d) (r.iso 0) f

lemma hue_prod (f : c.Ω × d.Ω → A) :
    Hue a (rigSt (c.prod d)) k f ↔ Hue a (prodSt (rigSt c) (rigSt d)) k f :=
  hue_iso a (rigSt (c.prod d)) (prodSt (rigSt c) (rigSt d)) (Kit.prod_zero_iso c d) f

lemma hue_sym (i) (f : kit.flow.Sym (c.desk i) → A) :
    Hue a (rigSt c) k (f ∘ c.sym i) ↔ Hue a (Kit.item c i) k f :=
  (hue_iso a (rigSt c) (piSt (Kit.item c)) (Kit.rig_zero_iso c)
    (fun z => f (z i))).trans (hue_pi ..)

end OAI.NumberTheory.EllipticRank.ANG
