module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# Cutting a two-way stop walk into deck moves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open _root_.CategoryTheory LatticeModifications Supply Emission Filter
open scoped Ac
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records} {g : Face}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

lemma Harbor.id : Harbor (g := g) x U m x U m (𝟙 _) := by
  intro b s A h
  exact Beam.home_iso ((DG.DMap.hId _).app A).symm h

structure Pier (x : Years K S) (U : UFrame I) (g : Face) (m : S.Records) (t : Tempo U)
    (n : S.Records) (t' : Tempo U)
    (f : (x.venue U .direct g m).C ⟶ (x.venue U .direct g n).C) : Prop where
  le : t ≤ t'
  harbor : Harbor x U m x U n f
  back : t' ≤ t → ∃ i, f ≫ i = 𝟙 _ ∧ Harbor x U n x U m i

namespace Pier
variable {m' m'' : S.Records} {t t' t'' : Tempo U}

lemma refl : Pier x U g m t m t (𝟙 _) :=
  ⟨le_rfl, .id, fun _ => ⟨_, Category.id_comp _, .id⟩⟩

lemma trans {f f'} (a : Pier x U g m t m' t' f) (b : Pier x U g m' t' m'' t'' f') :
    Pier x U g m t m'' t'' (f ≫ f') := by
  refine ⟨a.le.trans b.le, a.harbor.trans b.harbor, fun h => ?_⟩
  obtain ⟨i,e,H⟩ := a.back (b.le.trans h)
  obtain ⟨j,e',H'⟩ := b.back (h.trans a.le)
  exact ⟨_, by rw [Category.assoc, ← Category.assoc f', e', Category.id_comp, e], H'.trans H⟩

lemma symm {f} (a : Pier x U g m t m' t' f) [IsIso f] (e : t = t') :
    Pier x U g m' t' m t (inv f) := by
  obtain ⟨i,h,H⟩ := a.back e.ge
  have : i = inv f := (cancel_epi f).mp (h.trans (IsIso.hom_inv_id _).symm)
  subst i
  exact ⟨e.ge, H, fun _ => ⟨f, IsIso.inv_hom_id _, a.harbor⟩⟩

variable [BareLaw] [HarborLaw]
variable {p : x.Buttons} {s : ℕ → ℕ}

lemma incl {d d'} {r} (le : t ≤ t')
    (a : x.Incl U p s g m m' r)
    (b : x.Age U p s d g m) (c : x.Age U p s d' g m') (sub : d ⊆ d')
    (early : t' ≤ t → ∃ z ∈ d, ∀ k ∈ d', k.tempo ≤ z.tempo) :
    Pier x U g m t m' t' ((bareDepot K .direct).incl U x g m m') := by
  refine ⟨le, HarborLaw.incl a, fun h => ?_⟩
  have v := (bareLaw K .direct).base.incl_iso a b c sub (early h)
  exact ⟨_, IsIso.hom_inv_id _, HarborLaw.back a b c sub (early h) (IsIso.hom_inv_id _)⟩

variable [Theme.GrowLaw] {β : TempoBand U} {A : S.Patch} {F : Face} {i j : S.Pad U}

lemma edge (h : x.Ground β p s A g F)
    (z : ((A.sector U g F).zone β).Tile i j m) :
    Pier x U g i.data i.tempo j.data j.tempo
      ((bareDepot K .direct).walk x A g F i j) := by
  let l := (bareLaw K .direct).toBasicLaw
  let v := h.proud (bareDepot K .direct)
  have pv := v.valid.pair_active z.toLink
  have q := h.step l z
  have km := v.age z.station pv
  have left := incl z.step.1 q.left (v.age z.src z.src.active) km z.inc₁.deck
    (by
      intro r
      refine ⟨i.card, by simp, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl|rfl)
      · exact le_rfl
      · exact r)
  have right := incl (t := j.tempo) le_rfl q.right
    (v.age z.tgt (v.valid.tgt_active z.toLink)) km z.inc₂.deck
    (by
      intro _
      refine ⟨j.card, by simp, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl|rfl)
      · exact z.step.1
      · exact le_rfl)
  have iso := q.iso
  have b := left.trans (right.symm rfl)
  rw [← q.eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at b
  exact b

end Pier

open Travel
variable [BareLaw] [HarborLaw]
  [Theme.GrowLaw] {β : TempoBand U} {A : S.Patch} {F : Face} {i j : S.Pad U}

lemma Harbor.walk {p s} (h : x.Ground β p s A g F)
    (hi : A.Fits β g F i) (hj : A.Fits β g F j) (le : i.tempo ≤ j.tempo) :
    Harbor (g := g) x U i.data x U j.data ((bareDepot K .direct).walk x A g F i j) := by
  have k := h.tracks (bareLaw K .direct).toBasicLaw
  exact (Tram.Road.rec (motive := fun i j f _ => Pier x U g i.data i.tempo j.data j.tempo f)
    (edge := fun z => k.edge z ▸ Pier.edge h z)
    (refl := fun _ => Pier.refl)
    (symm := fun e _ a => a.symm e)
    (trans := fun _ _ a b => a.trans b) (k.road hi hj le)).harbor

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
