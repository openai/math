module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Scattering
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Clearing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.LocalMaps

/-!
# Total residue along a face

Mapping to log forms on that face (remaining components retained).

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

lemma germ_sign (D : Boundary X) (v : View R) (x : v.site X) (n : ℤ) (α : X.Raw) :
    D.germ v x ((-1:ℂ)^n • α) = tw n (D.germ v x α) := by
  rw [neg_one_zpow_eq_ite, tw]
  split
  · rw [one_smul]
  · rw [neg_smul, one_smul, germ_neg]

namespace Face

variable {D B : Boundary X} {E : Boundary Y} {u : Y ⟶ X} {J : Finset D.I}
variable [LinearOrder D.I] [GoodBase R] (k : D.Face J B u E) (v : View R)
include k

private lemma exists_stalk (y : v.site Y) :
    ∃ r : ((D.forms v).stalk (v.map u y)).Hom ((E.forms v).stalk y) (-J.card : ℤ),
      ∀ {α β}, D.Valid v α (v.map u y) → D.Candidate J B v (v.map u y) α β →
        r (D.germ v (v.map u y) α) =
          E.formsPull B v u k.traces.maps y (B.germ v (v.map u y) β) := by
  let x := v.map u y
  let g := E.formsPull B v u k.traces.maps y
  have hy {β} (h : B.Valid v β x) :
      g (B.germ v x β) = E.germ v y (u.raw β) := (E.actsPull ..).germ h
  have ex (a : (D.forms v).stalk x) :
      ∃ b, ∀ {α β}, D.Valid v α x → D.Candidate J B v x α β →
        D.germ v x α = a → b = g (B.germ v x β) := by
    obtain ⟨α,h,rfl⟩ := D.exists_germ v a
    obtain ⟨β,e⟩ := Candidate.exists_of_valid k.picks h
    refine ⟨E.germ v y (u.raw β), fun ha c h' => ?_⟩
    rw [hy c.valid]
    exact E.germ_congr v (k.unique e (c.congr ((h.germ_eq ha).mp h'.symm)))
  choose r hr using ex
  have eq {α β} (ha : D.Valid v α x) (c : D.Candidate J B v x α β) :
      r (D.germ v x α) = g (B.germ v x β) := hr _ ha c rfl
  refine ⟨⟨⟨⟨r,?_⟩,?_⟩,?_,?_⟩, eq⟩
  · rw [← D.germ_zero v x, eq .zero (Candidate.of_miss .zero), germ_zero, map_zero]
  · intro a b
    change r (a+b) = r a + r b
    obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
    obtain ⟨_,hb,rfl⟩ := D.exists_germ v b
    obtain ⟨_,c⟩ := Candidate.exists_of_valid k.picks ha
    obtain ⟨_,d⟩ := Candidate.exists_of_valid k.picks hb
    rw [← ha.germ_add hb, eq (ha.add hb) (c.add d), c.valid.germ_add d.valid,
      map_add, eq ha c, eq hb d]
  · intro i a d
    change ((E.forms v).stalk y).Deg (i + -(J.card:ℤ)) (r a)
    obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
    obtain ⟨_,c⟩ := Candidate.exists_of_valid k.picks ha
    have e := eq (ha.part i) (c.part i)
    rw [← ha.part_germ,d.eq,← c.valid.part_germ, ← g.part_apply₀, ← eq ha c] at e
    rw [DG.deg_iff, ← sub_eq_add_neg]; exact e.symm
  · intro a
    change ((E.forms v).stalk y).d (r a) = tw _ (r _)
    obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
    obtain ⟨_,c⟩ := Candidate.exists_of_valid k.picks ha
    rw [eq ha c,ha.d_germ,eq ha.d (c.d k.picks),g.d_apply₀,c.valid.d_germ,
      germ_sign,map_tw,tw_neg_apply,tw_tw]

lemma exists_total :
    ∃ r : (D.forms v).Map (v.map u) (E.forms v) (-J.card : ℤ),
      ∀ {y α β}, D.Valid v α (v.map u y) → D.Candidate J B v (v.map u y) α β →
        r y (D.germ v (v.map u y) α) =
          E.formsPull B v u k.traces.maps y (B.germ v (v.map u y) β) := by
  choose r hr using k.exists_stalk v
  refine ⟨⟨r,?_⟩, fun ha c => hr _ ha c⟩
  intro y s hs
  obtain ⟨α,ha,e⟩ := (D.forms_good v).mp hs
  obtain ⟨β,c⟩ := Candidate.exists_of_valid k.picks ha
  refine (E.forms_good v).mpr
    ⟨_, c.valid.pull _ (k.traces.maps.reaches _), ?_⟩
  have t := (v.map u).continuous.tendsto y
  filter_upwards [t.eventually e, t.eventually ha.eventually,
    t.eventually (c.eventually k.picks)] with z ez hz cz
  exact ((congrArg (r z) ez.symm).trans ((hr z hz cz).trans
    ((E.actsPull ..).germ cz.valid))).symm

/-- Residue along the closed face, into log forms there. -/
def total : (D.forms v).Map (v.map u) (E.forms v) (-J.card : ℤ) :=
  (k.exists_total v).choose

variable {v} {y : v.site Y} {α β : X.Raw}

lemma total_candidate (ha : D.Valid v α (v.map u y))
    (c : D.Candidate J B v (v.map u y) α β) :
    k.total v y (D.germ v (v.map u y) α) =
      E.formsPull B v u k.traces.maps y (B.germ v (v.map u y) β) :=
  (k.exists_total v).choose_spec ha c

lemma total_germ (ha : D.Valid v α (v.map u y))
    (c : D.Candidate J B v (v.map u y) α β) :
    k.total v y (D.germ v (v.map u y) α) = E.germ v y (u.raw β) :=
  (k.total_candidate ha c).trans ((E.actsPull ..).germ c.valid)

lemma total_log (p : D.Plaque) (hx : v.atPt (v.map u y) ∈ p.c.region)
    (hb : B.Valid v β (v.map u y)) :
    k.total v y (D.germ v (v.map u y) (p.log J * β)) = E.germ v y (u.raw β) :=
  k.total_germ ((p.valid_log hx J).mul (hb.reaches (k.maps.reaches _)))
    (.log k.picks p hx hb)

lemma total_miss (ha : D.Valid v α (v.map u y))
    (m : D.Miss J v (v.map u y) α) :
    k.total v y (D.germ v (v.map u y) α) = 0 := by
  rw [k.total_germ ha (.of_miss m), map_zero, germ_zero]

lemma total_surjective (v : View R) : (k.total v).Surjective := by
  intro y a
  obtain ⟨_,hg,rfl⟩ := E.exists_germ v a
  obtain ⟨_,hb,e⟩ := k.lift hg
  obtain ⟨p,hp⟩ := D.exists_plaque (v.atPt (v.map u y))
  exact ⟨_, (k.total_log p hp.mem hb).trans (E.germ_congr v e)⟩

lemma total_linear (v : View R) : (k.total v).Linear v.K := by
  intro y s a
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
  obtain ⟨_,c⟩ := Candidate.exists_of_valid k.picks ha
  rw [← ha.germ_smul, k.total_candidate (ha.smul (.val s)) (c.smul (.val s)),
    k.total_candidate ha c, c.valid.germ_smul]
  exact E.formsPull_linear B v u k.traces.maps y s _

lemma total_hol (r : R →+* ℂ) (y : (View.hol r).site Y) (a) :
    E.formsHol r y (k.total .alg (Y.fiberAll r y) a) =
      k.total (.hol r) y (D.formsHol r ((View.hol r).map u y) a) := by
  obtain ⟨α,ha,rfl⟩ := D.exists_germ .alg a
  obtain ⟨β,c⟩ := Candidate.exists_of_valid k.picks ha
  rw [k.total_germ ha c]
  calc
    _ = E.germ (.hol r) y (u.raw β) := (E.actsHol r).germ (y := y)
      (c.valid.pull _ (k.traces.maps.reaches _))
    _ = k.total (.hol r) y (D.germ _ _ α) :=
      (k.total_germ (v := .hol r) (y := y) (.of_alg ha) (.of_alg c)).symm
    _ = _ := congrArg _ ((D.actsHol r).germ (y := (View.hol r).map u y) ha).symm

end Face

namespace Plaque

variable {D B : Boundary X} [LinearOrder D.I] {J : Finset D.I}
variable {v : View R} {x : v.site X} {α β : X.Raw}
variable (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)

include hx

lemma log_mul_df_zero {i} (hi : i ∈ J) :
    X.Match (D.punct v x) (p.log J * X.df (p.eqn i)) 0 := by
  refine ((QP.Match.refl _).mul (p.clears hx i).smul_dLog.symm).trans ?_
  rw [mul_smul_comm,X.mul_deg_one (X.deg_dLog _),X.odd_of_deg (p.deg_log J),
    mul_smul_comm,p.dLog_mul_log_zero hi,smul_zero,smul_zero]
  exact .rfl

lemma log_mul_eqn {i} (hi : i ∈ J) (ha : B.Valid v α x) :
    ∃ β, B.Valid v β x ∧
      X.Match (D.punct v x) (p.log J * (p.eqn i • α)) (p.log (J.erase i) * β) := by
  let K := J.erase i
  let n : ℤ := Blade.crossings i K
  have c := p.clears hx i
  refine ⟨_, (((Valid.df c.reg).mul ha).sign (K.card:ℤ)).sign n, ?_⟩
  let z := p.eqn i
  have h : X.Match (D.punct v x) ((X.dLog z * p.log K) * (z • α))
      (p.log K * ((-1:ℂ)^(K.card:ℤ) • (X.df z * α))) := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc]
    refine ((c.smul_dLog.mul .rfl).mul .rfl).trans (.of_eq ?_)
    rw [X.deg_one_mul (X.deg_df _), X.odd_of_deg (p.deg_log K), mul_assoc,
      smul_mul_assoc,← mul_smul_comm]
  rw [p.log_erase hi, smul_mul_assoc, mul_smul_comm _ (p.log _)]
  exact h.eventual.mono fun _ e => congrArg ((-1:ℂ)^n • ·) e

lemma log_drop (k : D.MapsTo B (𝟙 X))
    (h : B.FormIdeal v x (fun i : J => p.eqn i) α) :
    p.Scatter B v x {K | K ⊂ J} (p.log J * α) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | smul i ha =>
    obtain ⟨_,hb,e⟩ := p.log_mul_eqn hx i.property ha
    exact .congr (.term (Finset.erase_ssubset i.property) hb) e
  | df i _ =>
    rw [← mul_assoc]
    exact .congr .zero (((p.log_mul_df_zero hx i.property).mul .rfl).trans
      (.of_eq (zero_mul _)))
  | congr _ e ih => exact ih.congr ((QP.Match.refl _).mul (e.filter_mono (k.punct_le _ _)))

lemma small_miss (k : D.Picks (J : Set D.I)ᶜ B)
    {S : Set (Finset D.I)} (hne : ∀ K ∈ S, ¬ J ⊆ K)
    (h : p.Scatter B v x S α) : D.Miss J v x α := by
  induction h with
  | zero => exact .zero
  | add _ _ ih ik => exact ih.add ik
  | term m ha =>
    exact (p.miss_log hx (hne _ m)).mul (fun _ => k.valid_minusOne ha)
  | congr _ e ih => exact ih.congr e

end Plaque

lemma Face.total_eq_zero {D B : Boundary X} {E : Boundary Y} {u : Y ⟶ X}
    [LinearOrder D.I] [GoodBase R] {J : Finset D.I}
    (k : D.Face J B u E) {v : View R} {y : v.site Y} {α : X.Raw}
    (ha : D.Valid v α (v.map u y)) :
    k.total v y (D.germ v (v.map u y) α) = 0 ↔ D.Miss J v (v.map u y) α := by
  refine ⟨fun hz => ?_, k.total_miss ha⟩
  obtain ⟨β,c⟩ := Candidate.exists_of_valid k.picks ha
  rw [k.total_candidate ha c, c.valid.pull_germ_eq_zero] at hz
  obtain ⟨p,hp⟩ := D.exists_plaque (v.atPt (v.map u y))
  have m := p.log_drop hp.mem k.maps ((k.ker p hp.mem c.valid).mp hz)
  have r := (c.miss p hp.mem).add (p.small_miss hp.mem k.picks
    (S := {K | K ⊂ J}) (fun _ h => h.2) m)
  rwa [sub_add_cancel] at r


open Function

open scoped Classical in
/-- A linear order on the cuts, chosen for applications where
it plays no role. -/
@[instance_reducible]
def anyOrder (D : Boundary X) : LinearOrder D.I :=
  (Finite.equivFin _).linearOrder

namespace Sheds

variable {D B : Boundary X} {E : Boundary Y} {u : Y ⟶ X} {i : D.I}
variable (h : D.Sheds i B u E)
include h

lemma remaining : D.Picks {i}ᶜ B := by simpa using h.picks

lemma miss_iff {v : View R} {x : v.site X} {α : X.Raw} :
    D.Miss {i} v x α ↔ ∃ β, B.Valid v β x ∧ X.Match (D.punct v x) α β := by
  have g := Picks.minusOne D i
  constructor
  · intro m
    induction m with
    | zero => exact ⟨_, .zero, .rfl⟩
    | add _ _ ih ik =>
      obtain ⟨_,ha,e⟩ := ih; obtain ⟨_,hb,f⟩ := ik
      exact ⟨_,ha.add hb,e.add f⟩
    | congr _ e ih =>
      obtain ⟨_,ha,f⟩ := ih; exact ⟨_,ha,e.trans f⟩
    | absent hi ha =>
      obtain rfl := Finset.mem_singleton.mp hi
      exact ⟨_, ha.reaches ((g.maps_of h.remaining le_rfl).reaches _), .rfl⟩
  · rintro ⟨_,ha,e⟩
    exact .congr (.absent (Finset.mem_singleton_self i)
      (ha.reaches ((h.remaining.maps_of g le_rfl).reaches _))) e

lemma reaches {v : View R} {x : v.site X} (hx : x ∉ Set.range (v.map u)) :
    B.Reaches D (𝟙 X) (v.atPt x) := by
  obtain ⟨p,hp⟩ := D.exists_plaque (v.atPt x)
  have hi : i ∉ p.active := fun k => hx ((h.range_based hp).mpr
    (Finset.singleton_subset_iff.mpr k))
  apply (B.eventually_punct .alg).mpr
  filter_upwards [p.c.region_mem hp.mem] with z hz g
  intro j
  by_cases e : j = i
  · subst j
    exact p.inactive hz hi
  · exact (h.remaining.good _).mp g j e

variable [GoodBase R]

/-- Single residue. -/
def residue (v : View R) : (D.forms v).Map (v.map u) (E.forms v) (-1) :=
  letI := D.anyOrder
  (h.total v).cast (by simp)

lemma residue_linear (v : View R) : (h.residue v).Linear v.K :=
  letI := D.anyOrder
  (h.total_linear v).cast (by simp)

lemma residue_hol (r : R →+* ℂ) (y : (View.hol r).site Y) (a) :
    E.formsHol r y (h.residue .alg (Y.fiberAll r y) a) =
      h.residue (.hol r) y (D.formsHol r ((View.hol r).map u y) a) :=
  letI := D.anyOrder
  h.total_hol r y a

lemma residue_dLog (p : D.Plaque) {v : View R} {y : v.site Y}
    (hx : v.atPt (v.map u y) ∈ p.c.region) {β}
    (hb : B.Valid v β (v.map u y)) :
    h.residue v y (D.germ v (v.map u y) (X.dLog (p.eqn i) * β)) =
      E.germ v y (u.raw β) := by
  let := D.anyOrder
  rw [← p.log_singleton]
  exact h.total_log p hx hb

lemma closedSES (v : View R) :
    Sheaf.ClosedSES (D.formsIncl B v h.maps) (h.residue v) where
  closed := h.closed_map v
  inj := D.formsIncl_injective B v h.maps
  miss x hx := (D.formsIncl_bijective_at B v h.maps (h.reaches hx)).surjective
  exact y := by
    let := D.anyOrder
    intro a
    obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
    exact (h.total_eq_zero ha).trans (h.miss_iff.trans (ha.mem_range_formsIncl h.maps).symm)
  surj := letI := D.anyOrder; h.total_surjective v

end Sheds
end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
