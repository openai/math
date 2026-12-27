module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.LocalMaps

/-!
# Residue on weight-graded pieces

A joint isomorphism to the ordinary forms on the closed strata.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

abbrev grW (D : Boundary X) (v : View R) (m : ℤ) : Sheaf (v.site X) :=
  (D.W v m).layer (D.W v (m-1))

abbrev πW (D : Boundary X) (v : View R) (m : ℤ) :
    (D.W v m).sheaf.Hom (D.grW v m) :=
  (D.W v m).π (D.W v (m-1))

abbrev Markers (D : Boundary X) (m : ℤ) :=
  { J : Finset D.I // (J.card : ℤ) = m }

abbrev weightBase (D : Boundary X) (v : View R) (m : ℤ) (J : D.Markers m) :
    CMap (v.site (D.stratum J)) (v.site X) :=
  v.map (D.stratumι J)

abbrev WeightReach (D : Boundary X) (v : View R) (m : ℤ) :=
  Sheaf.InReach (D.weightBase v m)

lemma closed_weightBase (D : Boundary X) (v : View R) (m : ℤ) (J : D.Markers m) :
    IsClosedEmbedding (D.weightBase v m J) :=
  (D.face J).closed_map v

variable {D B : Boundary X} {E : Boundary Y} {u : Y ⟶ X}
variable {v : View R} {m : ℤ} {x : v.site X} {α β : X.Raw}

lemma Valid.pull_none {y : v.site Y} (h : (none X).Valid v β (v.map u y)) :
    (none Y).Valid v (u.raw β) y :=
  h.pull _ (((none Y).mapsTo_none u).reaches _)

abbrev Weighs.gr (h : D.Weighs v x m α) : (D.grW v m).stalk x :=
  D.πW v m x ⟨D.germ v x α,h.mem_W⟩

lemma Weighs.gr_eq_zero (h : D.Weighs v x m α) :
    h.gr = 0 ↔ D.Weighs v x (m-1) α :=
  (Sheaf.Sub.π_eq_zero _ _).trans (h.valid.mem_W _)

lemma exists_gr (a : (D.grW v m).stalk x) :
    ∃ α, ∃ h : D.Weighs v x m α, h.gr = a := by
  obtain ⟨⟨_,_,h,rfl⟩,rfl⟩ := Sheaf.Sub.surjective_π _ _ x a
  exact ⟨_,h,rfl⟩

variable {J K : Finset D.I}

namespace Plaque

def keys (p : D.Plaque) (m : ℤ) : Finset (Finset D.I) :=
  p.active.powerset.filter (fun K => (K.card : ℤ) ≤ m)

lemma mem_keys (p : D.Plaque) :
    J ∈ p.keys m ↔ J ⊆ p.active ∧ (J.card : ℤ) ≤ m := by
  simp only [keys, Finset.mem_filter, Finset.mem_powerset]

variable [LinearOrder D.I] (p : D.Plaque)

structure Parts (v : View R) (x : v.site X) (m : ℤ) (α : X.Raw) where
  coeff : Finset D.I → X.Raw
  based : p.Based (v.atPt x)
  valid (K : Finset D.I) : (none X).Valid v (coeff K) x
  eqn : X.Match (D.punct v x) α (∑ K ∈ p.keys m, p.log K * coeff K)

lemma exists_parts [GoodBase R] (h : D.Weighs v x m α) :
    ∃ p : D.Plaque, Nonempty (p.Parts v x m α) := by
  obtain ⟨p,hp⟩ := D.exists_plaque (v.atPt x)
  obtain ⟨_,hv,e⟩ := (p.scatter_weight hp.mem h).sum (p.keys m)
    (fun _ => p.mem_keys.mpr)
  exact ⟨p,⟨_,hp,hv,e⟩⟩

lemma weighs_term (hx : v.atPt x ∈ p.c.region)
    (le : (K.card : ℤ) ≤ m) (hb : (none X).Valid v β x) :
    D.Weighs v x m (p.log K * β) :=
  ((p.weighs_log hx K).mul (.of_none hb le_rfl)).mono (by omega)

variable {p}

lemma Scatter.weighs (hx : v.atPt x ∈ p.c.region)
    {S : Set (Finset D.I)} (le : ∀ K ∈ S, (K.card : ℤ) ≤ m)
    (h : p.Scatter (none X) v x S α) : D.Weighs v x m α := by
  induction h with
  | zero => exact .zero
  | add _ _ ih ik => exact ih.add ik
  | term k hb => exact p.weighs_term hx (le _ k) hb
  | congr _ e ih => exact ih.congr e

namespace Parts

variable (a : p.Parts v x m α)

lemma miss_sum (le : m ≤ J.card) (F : Finset (Finset D.I))
    (k : ∀ K ∈ F, K ∈ p.keys m ∧ J ≠ K) :
    D.Miss J v x (∑ K ∈ F, p.log K * a.coeff K) := by
  refine Finset.sum_induction _ _ (fun _ _ => Miss.add) .zero (fun K hk => ?_)
  obtain ⟨hK,ne⟩ := k K hk
  have u := (p.mem_keys.mp hK).2.trans le
  exact (p.miss_log a.based.mem
    (fun e => ne (Finset.eq_of_subset_of_card_le e (by omega)))).mul
      (fun _ _ => (a.valid K).of_none)

include a in
lemma miss (lt : m < J.card) : D.Miss J v x α := by
  refine (a.miss_sum lt.le _ ?_).congr a.eqn
  exact fun _ k => ⟨k, by rintro rfl; exact lt.not_ge (p.mem_keys.mp k).2⟩

lemma candidate [GoodBase R] (k : D.Picks (J : Set D.I)ᶜ B)
    (le : m ≤ J.card) (hj : J ∈ p.keys m) :
    D.Candidate J B v x α (a.coeff J) := by
  refine Candidate.mk_at k p a.based.mem (a.valid J).of_none
    (.congr ?_ (a.eqn.sub .rfl))
  rw [← Finset.sum_erase_add _ _ hj, add_sub_cancel_right]
  apply a.miss_sum le
  exact fun _ h => ⟨(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1.symm⟩

lemma lower
    (k : ∀ J ∈ p.keys m, (J.card : ℤ) = m →
      (none X).FormIdeal v x (fun i : J => p.eqn i) (a.coeff J)) :
    D.Weighs v x (m-1) α := by
  refine Weighs.congr (.sum _ (fun J hj => ?_)) a.eqn
  rcases (p.mem_keys.mp hj).2.lt_or_eq with lt | e
  · exact p.weighs_term a.based.mem (by omega) (a.valid J)
  · exact (p.log_drop a.based.mem (D.mapsTo_none _) (k J hj e)).weighs a.based.mem
      (fun _ s => by have := Finset.card_lt_card s; omega)

end Parts
end Plaque

private lemma through {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {U V : Sheaf P} {G H : Sheaf Q}
    {f : CMap Q P} (t : U.Map f H m) (π : U.Hom V) (j : G.Hom H)
    (hp : π.Surjective) (hj : j.Injective)
    (a : ∀ y c, π (f y) c = 0 → t y c = 0)
    (b : ∀ y c, ∃ d, j y d = t y c) :
    ∃ r : V.Map f G m, ∀ y c, j y (r y (π (f y) c)) = t y c := by
  let g := π.desc t hp a
  have e (y c) : g y (π (f y) c) = t y c := π.desc_apply t hp a y c
  have k (y c) : ∃ d, j y d = g y c := by
    obtain ⟨_,rfl⟩ := hp _ c
    rw [e]
    exact b _ _
  exact ⟨_, fun y c => (j.apply_lift g hj k y _).trans (e y c)⟩

abbrev includeOrd (D : Boundary X) (v : View R) :=
  D.formsIncl (none X) v (D.mapsTo_none _)

namespace Face

variable [LinearOrder D.I] [GoodBase R]
    (k : D.Face J B u E) (v : View R) (e : (J.card : ℤ) = m)

include e in
lemma exists_graded :
    ∃ r : (D.grW v m).Map (v.map u) ((none Y).forms v) (-m),
      ∀ y a, E.includeOrd v y (r y (D.πW v m (v.map u y) a)) =
        k.total v y a.val := by
  subst m
  refine through ((k.total v).composeRight (D.W v J.card).ι)
    (D.πW v J.card) (E.includeOrd v)
    (Sheaf.Sub.surjective_π _ _) (E.formsIncl_injective _ _ _) ?_ ?_
  · rintro y ⟨_,_,h,rfl⟩ z
    obtain ⟨p,⟨a⟩⟩ := Plaque.exists_parts (h.gr_eq_zero.mp z)
    exact k.total_miss h.valid (a.miss (by omega))
  · rintro y ⟨_,_,h,rfl⟩
    obtain ⟨p,⟨a⟩⟩ := Plaque.exists_parts h
    have hj := p.mem_keys.mpr ⟨(k.range_based a.based).mp ⟨y,rfl⟩,le_rfl⟩
    exact ⟨_, ((E.actsIncl ..).germ (a.valid J).pull_none).trans
      (k.total_germ h.valid (a.candidate k.picks le_rfl hj)).symm⟩

def graded : (D.grW v m).Map (v.map u) ((none Y).forms v) (-m) :=
  (k.exists_graded v e).choose

lemma graded_π (y a) :
    E.includeOrd v y (k.graded v e y (D.πW v m (v.map u y) a)) = k.total v y a.val :=
  (k.exists_graded v e).choose_spec y a

lemma graded_linear : (k.graded v e).Linear v.K := by
  intro y s a
  obtain ⟨b,rfl⟩ := (show (D.πW v m).Surjective from Sheaf.Sub.surjective_π _ _) (v.map u y) a
  have hp : (D.πW v m).Linear v.K := Sheaf.Sub.π_linear _ _ _
  have hj : (E.includeOrd v).Linear v.K := E.formsIncl_linear _ _ _
  apply (show (E.includeOrd v).Injective from E.formsIncl_injective _ _ _) y
  change E.includeOrd v y _ = E.includeOrd v y (s • _)
  rw [hj.map_smul, ← hp.map_smul, graded_π, graded_π]
  exact k.total_linear v y s _

variable {v} {y : v.site Y}

lemma graded_gr (h : D.Weighs v (v.map u y) m α)
    (hb : (none X).Valid v β (v.map u y))
    (c : D.Candidate J B v (v.map u y) α β) :
    k.graded v e y h.gr = (none Y).germ v y (u.raw β) :=
  E.formsIncl_injective _ _ (E.mapsTo_none _) y
    ((k.graded_π v e y _).trans ((k.total_germ h.valid c).trans
      ((E.actsIncl ..).germ hb.pull_none).symm))

lemma graded_term (p : D.Plaque)
    (hx : v.atPt (v.map u y) ∈ p.c.region) (le : (K.card : ℤ) ≤ m)
    (hb : (none X).Valid v β (v.map u y)) :
    k.graded v e y (p.weighs_term hx le hb).gr =
      if J = K then (none Y).germ v y (u.raw β) else 0 := by
  split
  · subst K
    exact k.graded_gr e _ hb (.log k.picks p hx hb.of_none)
  · rename_i ne
    have w : ¬ J ⊆ K := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega))
    rw [k.graded_gr e _ .zero (.of_miss ((p.miss_log hx w).mul
      (fun _ _ => hb.of_none))),map_zero,germ_zero]

lemma coeff_ideal {x : v.site X} (h : D.Weighs v x m α) {p : D.Plaque} (a : p.Parts v x m α)
    (hj : J ∈ p.keys m)
    (z : ∀ y hy, (k.graded v e).above y hy h.gr = 0) :
    (none X).FormIdeal v x (fun i : J => p.eqn i) (a.coeff J) := by
  obtain ⟨y,rfl⟩ := (k.range_based a.based).mpr (p.mem_keys.mp hj).1
  apply (k.ker_none p a.based.mem (a.valid J)).mp
  apply ((a.valid J).pull_none.germ_eq .zero).mp
  rw [germ_zero, ← k.graded_gr e h (a.valid J) (a.candidate k.picks e.ge hj)]
  exact z y rfl

end Face

variable (D) [LinearOrder D.I] [GoodBase R] (v m)

/-- Weight-graded residue to the ordinary de Rham complex on a stratum. -/
def weightRes (J : D.Markers m) :
    (D.grW v m).Map (D.weightBase v m J) ((none (D.stratum J)).forms v) (-m) :=
  (D.face J).graded v J.property

lemma weightRes_linear (J : D.Markers m) : (D.weightRes v m J).Linear v.K :=
  (D.face J).graded_linear v J.property

variable {D v m}

lemma see_term (w : D.WeightReach v m x)
    (p : D.Plaque) (hx : v.atPt x ∈ p.c.region) (le : (K.card : ℤ) ≤ m)
    (hb : (none X).Valid v β x) :
    Sheaf.see (D.weightRes v m) w (p.weighs_term hx le hb).gr =
      if w.i.val = K then
        (none _).germ v w.y ((D.stratumι w.i).raw β)
      else 0 := by
  obtain ⟨J,y,hy⟩ := w
  subst x
  exact (D.face J).graded_term J.property p hx le hb

lemma Plaque.see_log (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
    (le : (K.card : ℤ) ≤ m)
    (w : D.WeightReach v m x) :
    Sheaf.see (D.weightRes v m) w ((p.weighs_log hx K).mono le).gr =
      if w.i.val = K then (none _).germ v w.y 1 else 0 := by
  have g {α β : X.Raw} (ha : D.Weighs v x m α) (hb : D.Weighs v x m β)
      (e : α = β) : ha.gr = hb.gr := by subst β; rfl
  rw [g _ (p.weighs_term hx le .one) (mul_one _).symm, see_term w p hx le .one,map_one]

lemma Plaque.weightRes_log (p : D.Plaque) (J : D.Markers m) (y)
    (hx : v.atPt (D.weightBase v m J y) ∈ p.c.region)
    (le : (K.card : ℤ) ≤ m) :
    D.weightRes v m J y ((p.weighs_log hx K).mono le).gr =
      if K = J.val then (none _).germ v y 1 else 0 := by
  simp only [eq_comm (a := K) (b := J.val)]
  exact p.see_log hx le ⟨J,y,rfl⟩

variable (D v m)

theorem weightRes_display : Sheaf.Display (D.weightRes v m) := by
  intro x
  have mono J := (D.closed_weightBase v m J).injective
  have := Sheaf.InReach.finite (x := x) mono
  apply DG.Display.mk_single
  · intro a hz
    obtain ⟨_,h,rfl⟩ := exists_gr a
    obtain ⟨p,⟨b⟩⟩ := Plaque.exists_parts h
    exact h.gr_eq_zero.mpr (b.lower (fun J hj e =>
      (D.face J).coeff_ideal e h b hj (fun y hy => hz ⟨⟨J,e⟩,y,hy⟩)))
  · rintro ⟨J,y,hy⟩ c
    subst x
    let x := D.weightBase v m J y
    obtain ⟨p,hx⟩ := D.exists_plaque (v.atPt x)
    obtain ⟨γ,hg,rfl⟩ := (none _).exists_germ v (x := y) c
    obtain ⟨_,hb,e⟩ := (D.face J).lift_none hg
    refine ⟨(p.weighs_term hx.mem J.property.le hb).gr,?_,?_⟩
    · refine (see_term ⟨J,y,rfl⟩ p hx.mem J.property.le hb).trans ?_
      rw [_root_.ite_eq_left rfl]
      exact (none _).germ_congr v e
    · intro w hw
      exact (see_term w p hx.mem J.property.le hb).trans (_root_.ite_eq_right (fun eq =>
        Sheaf.InReach.ne mono hw (Subtype.ext eq)))

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
