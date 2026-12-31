module

public import OAI.NumberTheory.Langlands.AG.Bend.Virtual
public import OAI.NumberTheory.Langlands.AG.SupOp
public import OAI.NumberTheory.Langlands.AG.RedCore

/-!
# Ordinary deformation lemma
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable (s : QIdeal.Stamp X)

open locus

def supp := s.ideal.goodᶜ

lemma vanish (x : X A) [IsReduced A] (h : ∀ r, point x r ∈ supp s) :
    atForm s x = 0 := by
  apply LinearMap.ext
  intro v
  have i : atForm s x v ∈ nilradical A := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro J j
    exact (show s.ideal.val x ≤ J from not_not.mp (h ⟨J, j⟩)) ⟨v, rfl⟩
  exact (mem_nilradical.mp i).eq_zero

lemma vanish_mem (x : X A) (h : atForm s x = 0) (r) : point x r ∈ supp s := by
  refine not_not.mpr ?_
  rintro _ ⟨v, rfl⟩
  change atForm s x v ∈ _
  rw [h]
  exact r.asIdeal.zero_mem

def region (u : Set X.Pt) : Set (D s).Pt :=
  supp (stamp s) ∩ ptMap (root s) ⁻¹' u

lemma closed_region {u : Set X.Pt} (h : IsClosed u) : IsClosed (region s u) :=
  (stamp s).ideal.isOpen_good.isClosed_compl.inter (h.preimage (continuous_ptMap _))

lemma region_one {u : Set X.Pt} (h : u ⊆ supp s) :
    ptMap (one s) ⁻¹' region s u = u := by
  have r (x) : ptMap (root s) (ptMap (one s) x) = x := by
    rw [←ptMap_comp]
    exact ptMap_id x
  ext x
  cases x
  rename_i x
  simp only [Set.mem_preimage, region, Set.mem_inter_iff, r]
  exact and_iff_right_of_imp (fun v => h v)

abbrev whole (u : Set X.Pt) := ptMap (b X) ⁻¹' u

def walk (u : Set X.Pt) : locus (region s u) ⟶ locus (whole u) :=
  locus.map (proj s) (fun _ e => by
    change ptMap (b X) _ ∈ u
    rw [←ptMap_comp]
    exact e.2)

variable {u : Set X.Pt}
variable (p : ℕ) [Fact p.Prime]

lemma walk_pe (h : u ⊆ supp s) : PerfectEquiv p (walk s u) := by
  intro A ha
  have := isReduced_of_pfrob_bij p A
  constructor
  · intro v w e
    have i : (proj s).app v.val = (proj s).app w.val := congrArg Subtype.val e
    have no (z : locus (region s u) A) : form s z.val = 0 :=
      vanish (stamp s) z.val (fun r => (z.property r).1)
    exact Subtype.ext (ext s (congrArg Sigma.fst i) (congrArg (fun z => (z.2 : A)) i)
      (fun _ => by rw [no v, no w]; rfl))
  · rintro ⟨⟨v, t⟩, i⟩
    have e := vanish s v (fun r => h (i r))
    let z := mk s v t 0 ((smul_zero _).trans e.symm)
    exact ⟨⟨z, fun r => ⟨vanish_mem (stamp s) z rfl r, i r⟩⟩, rfl⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [BMLaws (Space k)]
variable [CycleAPI k] [AffineHomotopyAPI k]

lemma zero_inj (hu : IsClosed u) {W Z : Space k} {g : W ⟶ base X}
    {j : W ⟶ locus (whole u)} (hj : BHomotopy j) (e : j ≫ incl (whole u) = g)
    {c : Z ⟶ W} {r : Z ⟶ X} (sq : IsPullback c r g (atZero X)) :
    Function.Injective (fun a : Op g => a.base sq) := by
  subst g
  have h0 : ptMap (atZero X) ⁻¹' whole u = u := by
    ext x
    change ptMap (b X) (ptMap (atZero X) x) ∈ u ↔ _
    rw [←ptMap_comp, show atZero X ≫ b X = 𝟙 _ from rfl, ptMap_id]
  let bot := EO.change _ h0
  obtain ⟨q, qm, qr⟩ := bot.exists_lift (c ≫ j) r (by rw [Category.assoc, sq.w])
  have top : IsPullback c q j (EO.change_map (atZero X) h0) :=
    .of_bot (by rw [qr];exact sq) qm.symm bot
  have i : Function.Injective (fun a : SupOp (whole u) => a.base bot) := by
    have h := (total_homotopy (QC.unit_isLine X)).bhomotopy.bijective
      (Carries.of_closed hu).rep (EO.change (b X) (t := u) rfl)
    intro α β d
    obtain ⟨x, rfl⟩ := h.2 α
    obtain ⟨y, rfl⟩ := h.2 β
    have l (z) : SupOp.pull (atZero X) h0 (SupOp.pull (b X) rfl z) = z :=
      (SupOp.pull_pull _ _ _ _ (locus.identity u) _).trans (SupOp.pull_id _)
    rw [(l x).symm.trans (d.trans (l y))]
  have rep := (Carries.of_closed (show IsClosed (whole u) from
    hu.preimage (continuous_ptMap _))).rep
  obtain ⟨a, d, t⟩ := hj
  intro α β h
  obtain ⟨x, rfl⟩ := (t.bijective.right_bijective rep t.rep rfl).2 α
  obtain ⟨y, rfl⟩ := (t.bijective.right_bijective rep t.rep rfl).2 β
  dsimp only at h
  rw [Op.thenAs_base _ _ rep t.rep bot top qr,
    Op.thenAs_base _ _ rep t.rep bot top qr] at h
  obtain rfl := i (((t.bijective.base top).right_bijective
    (rep.base bot) (t.rep.base top) qr).injective h)
  rfl

variable [ZeroCast k p] [PerfectRing k p] [ChowModelAPI k]
include p

lemma deform (hu : IsClosed u) (e : u ⊆ supp s) (x : SupOp (region s u))
    (z : SupOp.pull (start s).ι rfl x = 0) :
    SupOp.pull (one s) (region_one s e) x = 0 := by
  have r := proj_rep s
  have c := (Carries.of_closed (closed_region s hu)).rep
  have w := (Carries.of_closed (show IsClosed (whole u) from
    hu.preimage (continuous_ptMap _))).rep
  have hr : BRep (walk s u) := w.of_comp (c.comp r)
  have hh := ((walk_pe s p e).homotopy_rep hr).bhomotopy
  let y := (virtual s).thenAs x rfl
  let v := EO.change (start s).ι (t := region s u) rfl
  have l : y = 0 := zero_inj hu hh rfl (v.paste_vert (fiber_zero s)) (by
    change ((virtual s).thenAs x rfl).base (v.paste_vert (fiber_zero s)) =
      (Op.baseₗ (v.paste_vert (fiber_zero s)) 0)
    rw [map_zero]
    change x.base v = 0 at z
    rw [Op.thenAs_base _ _ r c (fiber_zero s) v rfl, z,
      ←Op.thenAsₗ_apply, map_zero])
  let q := EO.change _ (region_one s e)
  have t := Op.thenAs_base (virtual s) x (e := rfl) r c (fiber_one s) q
    (Category.comp_id _) (q.paste_vert (fiber_one s))
  rw [virtual_one, Op.unit_thenAs _ (c.base q), show (virtual s).thenAs x rfl = 0 from l] at t
  exact t.symm.trans (map_zero (Op.baseₗ _))

end Bend
end OAI.NumberTheory.Langlands.AG
